#!/usr/bin/env python3
"""Check the Lean declarations that the blueprint and the paper-gap notes cite.

With ``--write FILE`` the names that the blueprint cites go to FILE, for ``lake exe checkdecls
FILE``: the nightly run checks them against the compiled library. Without it, each name's last
component must occur as an identifier in the sources of QICLean. This takes seconds, needs no
build, and catches the usual mistake: a declaration renamed without its citations. The names of
TNLean that a note cites are not checked here.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COMMENT = re.compile(r"(?<!\\)%.*\n?\s*")
IDENTIFIER = re.compile(r"[\w'!?†]+")
# Namespaces of TNLean, whose declarations some notes cite.
TNLEAN = ("MPOTensor.", "MPSPreparation.", "MPSTensor.", "MPTensor.", "TNLean.")
# Notes about notes; the names in them are placeholders.
GUIDES = {"policy.tex", "template.tex"}
# Declarations of Mathlib, which the source check does not read.
MATHLIB = {"Matrix.reindexStarAlgEquiv_trans_reindexStarAlgEquiv", "Matrix.symm_reindexStarAlgEquiv"}


def tex_names(macro: str, directory: str) -> dict[str, list[str]]:
    r"""The names in ``\macro{A, B x}``, each with the files that cite it."""
    names = {}
    for path in sorted((ROOT / directory).rglob("*.tex")):
        text = COMMENT.sub("", path.read_text(encoding="utf-8"))
        for payload in re.findall(rf"\\{macro}\s*\{{([^{{}}]*)\}}", text):
            for name in payload.replace("\\_", "_").split(","):
                if name.strip() and path.name not in GUIDES:
                    names.setdefault(name.split()[0], []).append(path.name)
    return names


def identifiers(directory: Path) -> set[str]:
    return {word for path in directory.rglob("*.lean")
            for word in IDENTIFIER.findall(path.read_text(encoding="utf-8"))}


def main() -> int:
    tagged = tex_names("lean", "blueprint/src")
    if sys.argv[1:2] == ["--write"]:
        Path(sys.argv[2]).write_text("".join(f"{name}\n" for name in sorted(tagged)), "utf-8")
        return 0
    notes = {name: files for name, files in tex_names("leanid", "docs/paper-gaps").items()
             if not name.startswith(TNLEAN)}
    cited = notes | tagged
    known = identifiers(ROOT / "QICLean")
    problems = [f"{files[0]} cites {name}, which no Lean source declares"
                for name, files in cited.items()
                if name.split(".")[-1].strip("«»") not in known and name not in MATHLIB]
    # One blueprint entry owns a declaration; the others refer to that entry by \uses.
    problems += [f"{' and '.join(files)} both tag {name}"
                 for name, files in tagged.items() if len(files) > 1]
    for problem in problems:
        print(f"::error::{problem}")
    print(f"{len(cited)} cited declarations, {len(problems)} problems")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
