#!/usr/bin/env python3
r"""
Blueprint ↔ Lean code synchronisation checker.

Parses the blueprint .tex files for \lean{DeclName} and \leanok annotations,
then scans QICLean and, for external names, exact-pinned Mathlib sources.
Source scanning complements, but does not replace, compiled checkdecls. Reports:

  1. Blueprint references whose Lean declaration cannot be found.
  2. \leanok tags on items whose declaration is missing from the Lean source.
  3. lean_decls entries that don't appear in any .tex file (stale entries).
  4. \lean{} refs that are not listed in lean_decls (missing entries).
  5. Declarations tagged in more than one blueprint entry (an error only
     with --report-duplicate-tags).
  6. Summary statistics (formalization progress per chapter).

Exit code 0  → everything in sync (or --ci not passed).
Exit code 1  → mismatches found AND --ci flag is active.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

_LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?"
    r"(?:(?:noncomputable|protected|private|public)\s+)*"
    r"(def|theorem|lemma|abbrev|instance|class|structure|inductive|axiom|opaque|alias)\s+"
    r"((?![\d.])[\w']+(?:\.(?![\d.])[\w']+)*)",
    re.MULTILINE,
)
# Matches a line consisting solely of a declaration keyword (with optional
# attribute/modifier prefixes), used to detect multi-line declarations whose
# name appears on the following line.
_LEAN_DECL_KEYWORD_ONLY_RE = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?"
    r"(?:(?:noncomputable|protected|private|public)\s+)*"
    r"(def|theorem|lemma|abbrev|instance|class|structure|inductive|axiom|opaque|alias)\s*$"
)
_TRACKED_REVERSE_DECL_KINDS = {"def", "theorem", "lemma"}
_DIFF_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")

# Match a `private` modifier appearing before the declaration keyword on a
# single line.  Used to skip private helpers in the "missing blueprint entry"
# check: by project convention, private helpers are internal proof-engineering
# scaffolding and do not require a blueprint anchor.
_LEAN_PRIVATE_RE = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?"
    r"(?:(?:noncomputable|protected|public)\s+)*"
    r"private\s+",
)

_NAMESPACE_OPEN_RE = re.compile(r"^\s*namespace\s+([\w.]+)", re.MULTILINE)
_SECTION_OPEN_RE = re.compile(
    r"^\s*(?:(?:noncomputable|private|protected|local)\s+)*section\s+([\w.]+)",
    re.MULTILINE,
)
_NAMESPACE_CLOSE_RE = re.compile(r"^\s*end\s+([\w.]+)", re.MULTILINE)

_TEX_LEAN_RE = re.compile(r"\\lean\{([^}]*)\}", re.DOTALL)
_TEX_LEANOK_RE = re.compile(r"\\leanok")
_TEX_ENV_BEGIN_RE = re.compile(
    r"\\begin\{(definition|theorem|lemma|proposition|corollary|conjecture|remark|example)\}"
    r"(?:\[.*?\])?"
    r"(?:\\label\{([^}]+)\})?"
)
_TEX_ENV_END_RE = re.compile(
    r"\\end\{(definition|theorem|lemma|proposition|corollary|conjecture|remark|example)\}"
)
_TEX_PROOF_BEGIN_RE = re.compile(r"\\begin\{proof\}")
_TEX_PROOF_END_RE = re.compile(r"\\end\{proof\}")


def _split_lean_decls(payload: str) -> list[str]:
    """Split the contents of a ``\\lean{...}`` tag into declaration names.

    Blueprint tags are often wrapped across several TeX source lines for
    readability.  Normalising whitespace here keeps the sync checker aligned
    with ``leanblueprint web``, whose generated ``lean_decls`` file includes
    declarations from both one-line and multi-line tags.
    """
    payload = re.sub(r"%[^\n]*\n\s*", "", payload)
    payload = re.sub(r"%[^\n]*$", "", payload)
    normalised = re.sub(r"\s+", " ", payload)
    return [decl.strip() for decl in normalised.split(",") if decl.strip()]


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------

@dataclass
class BlueprintEntry:
    """A single blueprint environment that references a Lean declaration."""
    file: str
    line: int
    env_type: str          # definition, theorem, lemma, …
    label: str | None
    lean_decl: str         # the \lean{X} name
    has_leanok: bool       # whether \leanok appears on the statement
    proof_has_leanok: bool  # whether the proof block has \leanok


@dataclass
class LeanDecl:
    """A Lean declaration found in the source tree."""
    file: str
    line: int
    fqn: str  # fully-qualified name including namespace
    kind: str
    short_name: str
    end_line: int
    is_private: bool = False  # declaration carries the `private` modifier


@dataclass
class SyncReport:
    """Aggregated sync report."""
    blueprint_entries: list[BlueprintEntry] = field(default_factory=list)
    lean_decls: dict[str, LeanDecl] = field(default_factory=dict)
    # Problems
    missing_in_lean: list[BlueprintEntry] = field(default_factory=list)
    leanok_but_missing: list[BlueprintEntry] = field(default_factory=list)
    stale_lean_decls: list[str] = field(default_factory=list)
    missing_from_lean_decls_file: list[str] = field(default_factory=list)
    duplicate_lean_tags: list[tuple[str, list[BlueprintEntry]]] = field(
        default_factory=list
    )
    # Whether a declaration tagged in more than one blueprint entry counts as a
    # failure.  Every Lean declaration has exactly one owning entry.
    duplicate_tags_are_errors: bool = False

    @property
    def ok(self) -> bool:
        return not (
            self.missing_in_lean
            or self.leanok_but_missing
            or self.stale_lean_decls
            or self.missing_from_lean_decls_file
            or (self.duplicate_tags_are_errors and self.duplicate_lean_tags)
        )


# ---------------------------------------------------------------------------
# Parse Lean source tree
# ---------------------------------------------------------------------------

def _drop_last(kinds: list[str], kind: str) -> None:
    """Remove the innermost occurrence of `kind` from the scope record."""
    for j in range(len(kinds) - 1, -1, -1):
        if kinds[j] == kind:
            del kinds[j]
            return


def collect_file_lean_decls(lean_file: Path, lean_root: Path) -> list[LeanDecl]:
    """Parse one Lean file and return its declarations with approximate spans."""
    text = lean_file.read_text(errors="replace")
    lines = text.splitlines()
    rel = str(lean_file.relative_to(lean_root.parent))

    # Track namespace and section stacks separately, and the order in which
    # the scopes were opened: `end X` closes the innermost scope, so a section
    # and a namespace of the same name are told apart by their nesting.
    ns_stack: list[str] = []
    section_stack: list[str] = []
    scope_kinds: list[str] = []
    decls: list[LeanDecl] = []

    for i, line in enumerate(lines, 1):
        m = _NAMESPACE_OPEN_RE.match(line)
        if m:
            ns_stack.append(m.group(1))
            scope_kinds.append("namespace")
            continue

        m = _SECTION_OPEN_RE.match(line)
        if m:
            section_stack.append(m.group(1))
            scope_kinds.append("section")
            continue

        m = _NAMESPACE_CLOSE_RE.match(line)
        if m:
            closed = m.group(1)
            innermost = scope_kinds[-1] if scope_kinds else None
            if (innermost == "section" and section_stack
                    and section_stack[-1] == closed):
                section_stack.pop()
                scope_kinds.pop()
                continue
            if (innermost == "namespace" and ns_stack
                    and ns_stack[-1] == closed):
                ns_stack.pop()
                scope_kinds.pop()
                continue
            # Unbalanced input: fall back to the innermost stack whose top
            # matches, and drop the matching scope kind from the record.
            if section_stack and section_stack[-1] == closed:
                section_stack.pop()
                _drop_last(scope_kinds, "section")
                continue
            if ns_stack and ns_stack[-1] == closed:
                ns_stack.pop()
                _drop_last(scope_kinds, "namespace")
            elif ns_stack:
                for j in range(len(ns_stack) - 1, -1, -1):
                    if ns_stack[j] == closed:
                        for _ in range(len(ns_stack) - j):
                            _drop_last(scope_kinds, "namespace")
                        ns_stack = ns_stack[:j]
                        break
            continue

        m = _LEAN_DECL_RE.match(line)
        if not m and _LEAN_DECL_KEYWORD_ONLY_RE.match(line) and i < len(lines):
            # Handle multi-line declarations where the keyword is on its own
            # line and the name is on the following line.
            m = _LEAN_DECL_RE.match(line + " " + lines[i])
        if m:
            kind = m.group(1)
            short_name = m.group(2)
            prefix = ".".join(ns_stack) + "." if ns_stack else ""
            if short_name.startswith("_root_."):
                # an explicitly rooted name ignores the enclosing namespaces
                short_name = short_name[len("_root_."):]
                prefix = ""
            fqn = prefix + short_name
            decl_source = m.string[m.start():m.end(1) + 1]
            is_private = bool(_LEAN_PRIVATE_RE.match(decl_source))
            decls.append(
                LeanDecl(
                    file=rel,
                    line=i,
                    fqn=fqn,
                    kind=kind,
                    short_name=short_name,
                    end_line=len(lines),
                    is_private=is_private,
                )
            )

    for idx, decl in enumerate(decls):
        if idx + 1 < len(decls):
            decl.end_line = decls[idx + 1].line - 1

    return decls


def collect_lean_decls(lean_root: Path) -> dict[str, LeanDecl]:
    """Walk all .lean files and return {fqn: LeanDecl}."""
    decls: dict[str, LeanDecl] = {}

    for lean_file in sorted(lean_root.rglob("*.lean")):
        for decl in collect_file_lean_decls(lean_file, lean_root):
            decls[decl.fqn] = decl
            # Also store without namespace prefix if the name already contains
            # dots (e.g. `Foo.bar` at top level), so both spellings match.
            if "." in decl.short_name and decl.fqn != decl.short_name:
                decls[decl.short_name] = decl

    return decls


def _fetch_mathlib_sources(package_dir: Path, url: str, rev: str) -> None:
    """Fetch source only, atomically, without modifying an existing checkout.

    Like TNLean's blueprint source setup, this needs neither Lake nor artifacts.
    Unlike a tag fallback, fetching and checking out the manifest SHA cannot
    silently select a moved input ref. Network access is explicitly opted into
    by the caller, never enabled merely because this is a GitHub Actions job.
    """
    package_dir.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix=".blueprint-mathlib-", dir=package_dir.parent
    ) as temporary_directory:
        checkout = Path(temporary_directory) / "checkout"
        checkout.mkdir()
        for args in (
            ("init", "-q"),
            ("remote", "add", "origin", url),
            ("fetch", "-q", "--depth", "1", "origin", rev),
            ("checkout", "-q", "--detach", rev),
        ):
            subprocess.run(
                ["git", *args], cwd=checkout, check=True,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
        actual = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=checkout, text=True
        ).strip()
        if actual != rev:
            raise ValueError(f"fetched Mathlib HEAD {actual} does not match {rev}")
        # Do not overwrite a checkout created while the fetch was running.
        if package_dir.exists():
            raise ValueError(f"Mathlib checkout appeared during fetch: {package_dir}")
        checkout.rename(package_dir)


def _resolve_mathlib_lean_root(root: Path) -> Path | None:
    """Resolve only Mathlib's source library at the exact Lake manifest commit.

    An unavailable or mismatched source tree never resolves an external name:
    the normal missing-declaration report (and --ci failure) remains in force.
    Local-only blueprints need no dependency checkout or network access.
    """
    try:
        manifest = json.loads((root / "lake-manifest.json").read_text())
        packages = manifest["packages"]
        if not isinstance(packages, list) or any(not isinstance(p, dict) for p in packages):
            raise ValueError("lake-manifest.json packages must be a list of package objects")
        entries = [p for p in packages if p.get("name") == "mathlib"]
        if len(entries) != 1:
            raise ValueError("expected exactly one Mathlib package in lake-manifest.json")
        entry = entries[0]
        rev = entry.get("rev", "")
        if entry.get("type") != "git" or not re.fullmatch(r"[0-9a-f]{40}", rev):
            raise ValueError("Mathlib must have an exact 40-character git revision")
        if entry.get("subDir"):
            raise ValueError("Mathlib subdirectory checkouts are not supported")
        packages_dir = Path(manifest.get("packagesDir", ".lake/packages"))
        if packages_dir.is_absolute() or ".." in packages_dir.parts:
            raise ValueError("packagesDir must be a relative path inside the repository")
        package_dir = root / packages_dir / "mathlib"
        if not package_dir.exists():
            if os.getenv("BLUEPRINT_SYNC_FETCH_DEPS") != "1":
                raise ValueError(
                    "Mathlib sources are unavailable; resolve the pinned dependency "
                    "or opt into source-only fetching with BLUEPRINT_SYNC_FETCH_DEPS=1"
                )
            url = entry.get("url")
            if not isinstance(url, str) or not url:
                raise ValueError("Mathlib has no git source URL in lake-manifest.json")
            _fetch_mathlib_sources(package_dir, url, rev)
        checkout_root = subprocess.check_output(
            ["git", "rev-parse", "--show-toplevel"], cwd=package_dir,
            stderr=subprocess.PIPE, text=True,
        ).strip()
        if Path(checkout_root).resolve() != package_dir.resolve():
            raise ValueError("Mathlib sources are not a separate git checkout")
        actual = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=package_dir,
            stderr=subprocess.PIPE, text=True,
        ).strip()
        if actual != rev:
            raise ValueError(f"Mathlib HEAD {actual} does not match manifest revision {rev}")
        lean_root = package_dir / "Mathlib"
        if not lean_root.is_dir():
            raise ValueError(f"Mathlib library directory is missing: {lean_root}")
        changes = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=all", "--", "Mathlib"],
            cwd=package_dir, stderr=subprocess.PIPE, text=True,
        )
        if changes.strip():
            raise ValueError("Mathlib sources differ from the manifest-pinned checkout")
        return lean_root
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"  (Mathlib source lookup unavailable: {error})")
        return None


def collect_mathlib_decls(root: Path, names: set[str]) -> dict[str, LeanDecl]:
    """Resolve exact external names, never namespace or short-name allowlists."""
    if not names:
        return {}
    lean_root = _resolve_mathlib_lean_root(root)
    if lean_root is None:
        return {}
    found: dict[str, LeanDecl] = {}
    # Only tracked files belong to the verified revision; in particular, an
    # ignored scratch Lean file must not manufacture a successful citation.
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "Mathlib"],
        cwd=lean_root.parent, text=True,
    )
    for relative in sorted(tracked.split("\0")):
        lean_file = lean_root.parent / relative
        if lean_file.suffix != ".lean":
            continue
        for decl in collect_file_lean_decls(lean_file, lean_root):
            if decl.fqn in names and not decl.is_private:
                found[decl.fqn] = decl
    print(f"  Resolved {len(found)} external names in manifest-pinned Mathlib sources")
    return found


# ---------------------------------------------------------------------------
# Parse blueprint .tex files
# ---------------------------------------------------------------------------

def _blueprint_content_files(blueprint_src: Path) -> list[Path]:
    """Return theorem-bearing chapter, appendix, and fragment sources in stable order."""
    files = list((blueprint_src / "chapter").glob("*.tex"))
    files.extend((blueprint_src / "appendix").rglob("*.tex"))
    files.extend((blueprint_src / "fragment").rglob("*.tex"))
    return sorted(files)


def collect_blueprint_lean_refs(blueprint_src: Path) -> list[BlueprintEntry]:
    """Return all raw declaration references appearing in ``\\lean{...}`` tags."""
    refs: list[BlueprintEntry] = []
    for tex_file in _blueprint_content_files(blueprint_src):
        text = tex_file.read_text(errors="replace")
        rel = str(tex_file.relative_to(blueprint_src.parent))
        for lm in _TEX_LEAN_RE.finditer(text):
            line = text.count("\n", 0, lm.start()) + 1
            for decl in _split_lean_decls(lm.group(1)):
                refs.append(BlueprintEntry(
                    file=rel,
                    line=line,
                    env_type="lean-tag",
                    label=None,
                    lean_decl=decl,
                    has_leanok=False,
                    proof_has_leanok=False,
                ))
    return refs


def find_duplicate_lean_tags(
    refs: list[BlueprintEntry],
) -> list[tuple[str, list[BlueprintEntry]]]:
    """Return declarations whose ``\\lean{...}`` tag occurs in several entries.

    The blueprint convention gives every Lean declaration exactly one owning
    entry; any further entry mentioning the same declaration cites the owner
    through ``\\uses`` instead of repeating the ownership tag.  Two tags for one
    declaration make the owning entry ambiguous, so they are reported here.

    Every ``\\lean{...}`` tag counts, including one written inside a proof body:
    the convention has a proof cite the owning entry through ``\\uses``, so a
    proof-body tag repeating an owned declaration is itself a second anchor on
    that declaration rather than a citation of the owner.
    """
    occurrences: dict[str, list[BlueprintEntry]] = {}
    for ref in refs:
        occurrences.setdefault(ref.lean_decl, []).append(ref)
    return [
        (decl, entries)
        for decl, entries in sorted(occurrences.items())
        if len(entries) > 1
    ]


def collect_blueprint_entries(blueprint_src: Path) -> list[BlueprintEntry]:
    """Parse theorem-like blueprint environments for ``\\lean{}`` and ``\\leanok``."""
    entries: list[BlueprintEntry] = []
    for tex_file in _blueprint_content_files(blueprint_src):
        text = tex_file.read_text(errors="replace")
        lines = text.splitlines()
        lean_decls_by_line: dict[int, list[str]] = {}
        for lm in _TEX_LEAN_RE.finditer(text):
            start_line = text.count("\n", 0, lm.start()) + 1
            lean_decls_by_line.setdefault(start_line, []).extend(
                _split_lean_decls(lm.group(1))
            )

        # State machine: track current environment
        env_stack: list[dict] = []
        in_proof = False
        current_proof: dict | None = None
        last_env: dict | None = None  # last closed environment

        def finish_proof() -> None:
            """Attach proof ``\\leanok`` to the preceding theorem-like environment."""
            nonlocal in_proof, current_proof
            if current_proof and current_proof["has_leanok"] and last_env:
                for idx in range(last_env["_entry_start"], last_env["_entry_end"]):
                    e = entries[idx]
                    entries[idx] = BlueprintEntry(
                        file=e.file,
                        line=e.line,
                        env_type=e.env_type,
                        label=e.label,
                        lean_decl=e.lean_decl,
                        has_leanok=e.has_leanok,
                        proof_has_leanok=True,
                    )
            in_proof = False
            current_proof = None

        for i, line in enumerate(lines, 1):
            # Check for environment begin
            m = _TEX_ENV_BEGIN_RE.search(line)
            if m:
                env = {
                    "type": m.group(1),
                    "label": m.group(2),
                    "file": str(tex_file.relative_to(blueprint_src.parent)),
                    "line": i,
                    "lean_decls": [],
                    "has_leanok": bool(_TEX_LEANOK_RE.search(line)),
                }
                env_stack.append(env)
                # Check rest of line for \\lean{} and \\leanok.  Multi-line tags
                # are attributed to the line where the tag starts.
                env["lean_decls"].extend(lean_decls_by_line.get(i, []))
                continue

            # Check for environment end
            m = _TEX_ENV_END_RE.search(line)
            if m and env_stack:
                env = env_stack.pop()
                env_entry_start = len(entries)
                for decl in env["lean_decls"]:
                    entries.append(BlueprintEntry(
                        file=env["file"],
                        line=env["line"],
                        env_type=env["type"],
                        label=env["label"],
                        lean_decl=decl,
                        has_leanok=env["has_leanok"],
                        proof_has_leanok=False,
                    ))
                env["_entry_start"] = env_entry_start
                env["_entry_end"] = len(entries)
                # Only track as last_env if it produced lean entries, so an
                # intervening remark without \\lean{} doesn't steal the proof.
                if env_entry_start < len(entries):
                    last_env = env
                continue

            # Proof begin.  Handle one-line proofs such as
            # ``\\begin{proof}\\leanok ... \\end{proof}`` without leaving the parser
            # stuck inside proof mode.
            if _TEX_PROOF_BEGIN_RE.search(line):
                in_proof = True
                current_proof = {
                    "has_leanok": bool(_TEX_LEANOK_RE.search(line)),
                }
                if _TEX_PROOF_END_RE.search(line):
                    finish_proof()
                continue

            # Inside a proof block, update the proof-status flag before checking
            # for the proof end, so ``\\leanok`` and ``\\end{proof}`` may share a line.
            # Inline ``\\lean{}`` citations inside proof prose are deliberately not
            # turned into BlueprintEntry values; they are only used when checking
            # blueprint/lean_decls synchronisation via collect_blueprint_lean_refs.
            if in_proof:
                if current_proof and _TEX_LEANOK_RE.search(line):
                    current_proof["has_leanok"] = True
                if _TEX_PROOF_END_RE.search(line):
                    finish_proof()
                continue

            # Inside an environment: collect \\lean{} and \\leanok
            if env_stack:
                env_stack[-1]["lean_decls"].extend(lean_decls_by_line.get(i, []))
                if _TEX_LEANOK_RE.search(line):
                    env_stack[-1]["has_leanok"] = True

    return entries


# ---------------------------------------------------------------------------
# Read lean_decls file
# ---------------------------------------------------------------------------

def read_lean_decls_file(path: Path) -> set[str]:
    if not path.exists():
        return set()
    decls = {line.strip() for line in path.read_text().splitlines() if line.strip()}
    if not decls:
        # leanblueprint web can clobber lean_decls to empty when kpsewhich is
        # missing; fall back to the committed version so the sync check still
        # works after that step.
        try:
            out = subprocess.check_output(
                ["git", "show", "HEAD:blueprint/lean_decls"],
                cwd=path.parent.parent,
                text=True,
                stderr=subprocess.DEVNULL,
            )
            decls = {l.strip() for l in out.splitlines() if l.strip()}
        except (subprocess.CalledProcessError, FileNotFoundError):
            pass
    return decls


def _git_diff_changed_lines(root: Path, rel_path: str, diff_base: str, diff_head: str) -> set[int]:
    """Return changed line numbers in the post-change file using `git diff -U0`."""
    try:
        diff = subprocess.check_output(
            ["git", "diff", "--unified=0", diff_base, diff_head, "--", rel_path],
            cwd=root,
            text=True,
            stderr=subprocess.DEVNULL,
        )
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(
            f"Could not diff {rel_path!r} between {diff_base} and {diff_head}"
        ) from exc

    changed_lines: set[int] = set()
    for line in diff.splitlines():
        m = _DIFF_HUNK_RE.match(line)
        if not m:
            continue
        start = int(m.group(1))
        count = int(m.group(2) or "1")
        if count == 0:
            continue
        changed_lines.update(range(start, start + count))
    return changed_lines


def _decl_blueprint_spellings(decl: LeanDecl) -> set[str]:
    names = {decl.fqn}
    if "." in decl.short_name:
        names.add(decl.short_name)
    return names


def find_changed_decls_missing_from_blueprint(
    root: Path,
    *,
    changed_files: list[str],
    diff_base: str,
    diff_head: str,
) -> list[LeanDecl]:
    """Return changed `def`/`theorem`/`lemma` declarations missing from blueprint."""
    lean_root = root / "QICLean"
    blueprint_src = root / "blueprint" / "src"

    blueprint_decl_names = {
        entry.lean_decl for entry in collect_blueprint_entries(blueprint_src)
    }
    missing: list[LeanDecl] = []
    seen: set[str] = set()

    for rel_path in changed_files:
        if not rel_path.endswith(".lean"):
            continue
        abs_path = root / rel_path
        if not abs_path.is_file():
            continue
        try:
            abs_path.relative_to(lean_root)
        except ValueError:
            continue

        changed_lines = _git_diff_changed_lines(root, rel_path, diff_base, diff_head)
        if not changed_lines:
            continue

        for decl in collect_file_lean_decls(abs_path, lean_root):
            if decl.kind not in _TRACKED_REVERSE_DECL_KINDS:
                continue
            if decl.is_private:
                # By project convention, `private` helpers are internal
                # proof scaffolding and do not require a blueprint anchor.
                continue
            if not any(decl.line <= line <= decl.end_line for line in changed_lines):
                continue
            if _decl_blueprint_spellings(decl) & blueprint_decl_names:
                continue
            if decl.fqn in seen:
                continue
            seen.add(decl.fqn)
            missing.append(decl)

    return missing


def print_missing_blueprint_warnings(missing: list[LeanDecl]) -> None:
    """Print a warning-only report for changed declarations missing blueprint refs."""
    print()
    print("=" * 70)
    print("  CHANGED LEAN DECLARATIONS ↔ BLUEPRINT COVERAGE")
    print("=" * 70)
    print()

    if not missing:
        print("✓ No changed def/theorem/lemma declarations are missing blueprint entries.")
        print()
        return

    print(f"WARNING: Changed declarations not yet in blueprint ({len(missing)}):")
    for decl in missing:
        print(f"  - {decl.fqn}  ({decl.file}:{decl.line})")
        if os.getenv("GITHUB_ACTIONS") == "true":
            print(
                "::warning "
                f"file={decl.file},line={decl.line},title=Blueprint update suggested::"
                f"{decl.fqn} is changed in this PR but has no corresponding "
                "\\lean{} tag in blueprint/src/chapter or blueprint/src/appendix."
            )
    print()


# ---------------------------------------------------------------------------
# Run sync check
# ---------------------------------------------------------------------------

def run_sync(
    root: Path,
    *,
    report_file: Path | None = None,
    update_lean_decls: bool = False,
    report_duplicate_tags: bool = False,
) -> SyncReport:
    lean_root = root / "QICLean"
    blueprint_src = root / "blueprint" / "src"
    lean_decls_path = root / "blueprint" / "lean_decls"

    if not lean_root.is_dir():
        raise FileNotFoundError(f"Lean source directory not found: {lean_root}")
    if not blueprint_src.is_dir():
        raise FileNotFoundError(f"Blueprint source directory not found: {blueprint_src}")

    report = SyncReport(duplicate_tags_are_errors=report_duplicate_tags)

    # 1. Collect Lean declarations
    print("Scanning Lean source tree …")
    report.lean_decls = collect_lean_decls(lean_root)
    print(f"  Found {len(report.lean_decls)} declarations in Lean source")

    # 2. Collect blueprint entries and raw tag names
    print("Scanning blueprint .tex files …")
    all_blueprint_refs = collect_blueprint_lean_refs(blueprint_src)
    all_blueprint_decl_names = {ref.lean_decl for ref in all_blueprint_refs}
    report.blueprint_entries = collect_blueprint_entries(blueprint_src)
    report.duplicate_lean_tags = find_duplicate_lean_tags(all_blueprint_refs)
    print(f"  Found {len(all_blueprint_decl_names)} unique \\lean{{}} references in blueprint")
    print(f"  Found {len(report.blueprint_entries)} theorem-like blueprint entries")

    # Resolve only names absent from QICLean, preserving local-source precedence.
    # Mathlib declarations are genuine source matches, not exempted missing tags.
    report.lean_decls.update(collect_mathlib_decls(
        root, all_blueprint_decl_names - report.lean_decls.keys()
    ))

    # 3. Cross-reference all raw \\lean{} tags against Lean.  Only theorem-like
    # entries contribute to formalization statistics and \\leanok accounting, but
    # proof-prose citations should still fail CI if their declaration name is stale
    # or misspelled.
    missing_seen: set[str] = set()
    for entry in report.blueprint_entries:
        if entry.lean_decl not in report.lean_decls:
            report.missing_in_lean.append(entry)
            missing_seen.add(entry.lean_decl)
            if entry.has_leanok:
                report.leanok_but_missing.append(entry)
    for ref in all_blueprint_refs:
        if ref.lean_decl not in report.lean_decls and ref.lean_decl not in missing_seen:
            report.missing_in_lean.append(ref)
            missing_seen.add(ref.lean_decl)

    # 4. Optionally update lean_decls before checking its generated contents.
    # The report should describe the post-update state, not stale metadata read
    # before this command rewrote the file.
    if update_lean_decls:
        sorted_decls = sorted(all_blueprint_decl_names)
        lean_decls_path.write_text("\n".join(sorted_decls) + "\n")
        print(f"  Updated {lean_decls_path} with {len(sorted_decls)} entries")

    # 5. Check lean_decls file against every raw \\lean{} tag, including inline
    # proof-prose citations that leanblueprint records in blueprint/lean_decls.
    #
    # The file is generated by CI and ignored locally.  In a clean checkout it
    # may therefore be absent; in that case, the Lean-vs-blueprint check above
    # is still meaningful, but lean_decls drift is not.
    if lean_decls_path.exists():
        existing_lean_decls = read_lean_decls_file(lean_decls_path)
        for name in sorted(existing_lean_decls - all_blueprint_decl_names):
            report.stale_lean_decls.append(name)
        for name in sorted(all_blueprint_decl_names - existing_lean_decls):
            report.missing_from_lean_decls_file.append(name)

    # 6. Print report
    _print_report(report, root)

    # 7. Write JSON report
    if report_file:
        _write_json_report(report, report_file, root)

    return report


def _chapter_stats(report: SyncReport) -> dict[str, dict]:
    """Per-chapter formalization progress."""
    stats: dict[str, dict] = {}
    for entry in report.blueprint_entries:
        chapter = entry.file
        if chapter not in stats:
            stats[chapter] = {
                "total": 0,
                "formalized": 0,
                "proof_formalized": 0,
                "missing_lean": 0,
            }
        s = stats[chapter]
        s["total"] += 1
        found = entry.lean_decl in report.lean_decls
        if entry.has_leanok and found:
            s["formalized"] += 1
        if entry.proof_has_leanok and found:
            s["proof_formalized"] += 1
        if not found:
            s["missing_lean"] += 1
    return stats


def _print_report(report: SyncReport, root: Path) -> None:
    print()
    print("=" * 70)
    print("  BLUEPRINT ↔ LEAN SYNC REPORT")
    print("=" * 70)

    # Per-chapter stats
    stats = _chapter_stats(report)
    print()
    print("Per-chapter formalization progress:")
    print(f"  {'Chapter':<50} {'Done':>5} / {'Total':>5}  {'%':>6}")
    print("  " + "-" * 68)
    total_done = 0
    total_all = 0
    for chapter in sorted(stats):
        s = stats[chapter]
        pct = 100 * s["formalized"] / s["total"] if s["total"] else 0
        short = chapter.replace("src/chapter/", "")
        print(f"  {short:<50} {s['formalized']:>5} / {s['total']:>5}  {pct:>5.1f}%")
        total_done += s["formalized"]
        total_all += s["total"]
    pct = 100 * total_done / total_all if total_all else 0
    print("  " + "-" * 68)
    print(f"  {'TOTAL':<50} {total_done:>5} / {total_all:>5}  {pct:>5.1f}%")

    # Missing in Lean
    if report.missing_in_lean:
        print()
        print(f"Blueprint refs with NO matching Lean declaration ({len(report.missing_in_lean)}):")
        seen: set[str] = set()
        for entry in report.missing_in_lean:
            if entry.lean_decl not in seen:
                seen.add(entry.lean_decl)
                ok_tag = " [has \\leanok!]" if entry.has_leanok else ""
                print(f"  ✗ {entry.lean_decl}{ok_tag}")
                print(f"    {entry.file}:{entry.line} ({entry.env_type})")

    # leanok but missing
    if report.leanok_but_missing:
        print()
        print(
            "WARNING: \\leanok on items whose Lean decl is MISSING "
            f"({len(report.leanok_but_missing)}):"
        )
        seen2: set[str] = set()
        for entry in report.leanok_but_missing:
            if entry.lean_decl not in seen2:
                seen2.add(entry.lean_decl)
                print(f"  ⚠ {entry.lean_decl}  ({entry.file}:{entry.line})")

    # Stale lean_decls
    if report.stale_lean_decls:
        print()
        print(f"Stale entries in lean_decls (not in any .tex) ({len(report.stale_lean_decls)}):")
        for name in report.stale_lean_decls:
            print(f"  − {name}")

    # Missing from lean_decls
    if report.missing_from_lean_decls_file:
        print()
        print(
            "Blueprint refs missing from lean_decls file "
            f"({len(report.missing_from_lean_decls_file)}):"
        )
        for name in report.missing_from_lean_decls_file:
            print(f"  + {name}")

    # Duplicate ownership tags
    if report.duplicate_lean_tags:
        print()
        marker = "✗" if report.duplicate_tags_are_errors else "⚠"
        print(
            "Declarations tagged in more than one blueprint entry "
            f"({len(report.duplicate_lean_tags)}):"
        )
        for decl, entries in report.duplicate_lean_tags:
            print(f"  {marker} {decl}")
            for entry in entries:
                print(f"    {entry.file}:{entry.line}")

    # Summary
    print()
    if report.ok:
        print("✓ Blueprint and Lean code are in sync.")
    else:
        problems = (
            len(report.missing_in_lean)
            + len(report.stale_lean_decls)
            + len(report.missing_from_lean_decls_file)
        )
        if report.duplicate_tags_are_errors:
            problems += len(report.duplicate_lean_tags)
        print(f"✗ Found {problems} sync issue(s). See details above.")
    print()


def _write_json_report(report: SyncReport, path: Path, root: Path) -> None:
    data = {
        "sync_ok": report.ok,
        "total_blueprint_refs": len(report.blueprint_entries),
        "total_lean_decls": len(report.lean_decls),
        "missing_in_lean": [
            {"decl": e.lean_decl, "file": e.file, "line": e.line, "has_leanok": e.has_leanok}
            for e in report.missing_in_lean
        ],
        "leanok_but_missing": [
            {"decl": e.lean_decl, "file": e.file, "line": e.line}
            for e in report.leanok_but_missing
        ],
        "duplicate_lean_tags": [
            {
                "decl": decl,
                "entries": [{"file": e.file, "line": e.line} for e in entries],
            }
            for decl, entries in report.duplicate_lean_tags
        ],
        "stale_lean_decls": report.stale_lean_decls,
        "missing_from_lean_decls_file": report.missing_from_lean_decls_file,
        "chapter_stats": _chapter_stats(report),
    }
    path.write_text(json.dumps(data, indent=2) + "\n")
    print(f"JSON report written to {path}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Check synchronisation between blueprint .tex and Lean source."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root (default: auto-detected)",
    )
    parser.add_argument(
        "--report",
        type=Path,
        default=None,
        help="Write JSON report to this file",
    )
    parser.add_argument(
        "--update-lean-decls",
        action="store_true",
        help="Rewrite blueprint/lean_decls from current .tex refs",
    )
    parser.add_argument(
        "--ci",
        action="store_true",
        help="Exit with code 1 on mismatches (for CI)",
    )
    parser.add_argument(
        "--report-duplicate-tags",
        action="store_true",
        help=(
            "Treat a declaration tagged in more than one blueprint entry as a "
            "mismatch; without this flag such declarations are only listed"
        ),
    )
    parser.add_argument(
        "--warn-missing-blueprint",
        action="store_true",
        help=(
            "Warn about changed def/theorem/lemma declarations in changed Lean files "
            "that have no corresponding \\lean{} tag in blueprint chapters"
        ),
    )
    parser.add_argument(
        "--changed-files",
        nargs="*",
        default=None,
        help="Changed Lean files to inspect for reverse blueprint coverage",
    )
    parser.add_argument(
        "--diff-base",
        default=None,
        help="Git base revision for reverse blueprint coverage checks",
    )
    parser.add_argument(
        "--diff-head",
        default="HEAD",
        help="Git head revision for reverse blueprint coverage checks (default: HEAD)",
    )
    args = parser.parse_args()

    should_run_sync = (
        args.update_lean_decls
        or args.ci
        or args.report is not None
        or not args.warn_missing_blueprint
    )

    if should_run_sync:
        report = run_sync(
            args.root,
            report_file=args.report,
            update_lean_decls=args.update_lean_decls,
            report_duplicate_tags=args.report_duplicate_tags,
        )
        if args.ci and not report.ok:
            sys.exit(1)

    if args.warn_missing_blueprint:
        if not args.changed_files:
            parser.error("--warn-missing-blueprint requires --changed-files")
        if not args.diff_base:
            parser.error("--warn-missing-blueprint requires --diff-base")
        missing = find_changed_decls_missing_from_blueprint(
            args.root,
            changed_files=args.changed_files,
            diff_base=args.diff_base,
            diff_head=args.diff_head,
        )
        print_missing_blueprint_warnings(missing)


if __name__ == "__main__":
    main()
