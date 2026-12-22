#!/usr/bin/env python3
"""Enforce the QICLean library layers.

See docs/library_layers.md for the single-system layers and docs/import_structure.md
for the many-body and circuit layers.  Comments are removed before parsing imports, and
import-only aggregators are expanded recursively.

The order of the subdirectories inside each layer is read from
scripts/library_sublayers.json (docs/library_layers.md, "Order inside each layer").  The
same file orders the subdirectories inside some subdirectories of a layer (its "inside"
tables).  Two directories must not import each other, a module outside ``Examples``
must not import one inside, and every module reaches ``INIT_MODULE``.
"""

# Adapted from LionSR/TNLean scripts/check_import_layers.py at
# 7e8438a32f1f0435e3acec579a89656de1b3f07b (Apache-2.0).
# Changes: QICLean layers and the order of their subdirectories.

from __future__ import annotations

import argparse
import json
import subprocess
from collections.abc import Iterable, Mapping
from pathlib import Path

from lean_import_syntax import read_header

PRODUCTION_ROOT = "QICLean/"
ARCHIVE_ROOT = "QICLean/Archive/"


# First matching prefix owns a module; specific circuit layers precede Circuit.
# docs/library_layers.md describes the layers below ManyBody and Circuit;
# docs/import_structure.md describes ManyBody and Circuit.
LAYERS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("init", ("QICLean.Init",)),
    ("sites", ("QICLean.ManyBody.Sites",)),
    ("dynamics", ("QICLean.ManyBody.Dynamics",)),
    ("hamiltonian", ("QICLean.ManyBody.Hamiltonian",)),
    ("manybody_entropy", ("QICLean.ManyBody.Entropy",)),
    ("subspace", ("QICLean.ManyBody.Subspace",)),
    ("replica", ("QICLean.ManyBody.Replica",)),
    ("poisson_word", ("QICLean.ManyBody.PoissonWord",)),
    ("gate", ("QICLean.Circuit.Gate",)),
    ("party_probability", (
        "QICLean.Circuit.Party.Compression.SourceSampling.Law",
        "QICLean.Circuit.Party.Compression.SourceSampling.Integrability",
        "QICLean.Circuit.Party.Compression.SourceSampling.GaussianError",
        "QICLean.Circuit.Party.Compression.SourceSampling.Approximation",
    )),
    ("party", ("QICLean.Circuit.Party",)),
    ("algorithm", ("QICLean.Circuit.Algorithm",)),
    ("model", ("QICLean.Circuit.Model",)),
    ("compile", ("QICLean.Circuit.Compile",)),
    ("protocol", ("QICLean.Circuit.Protocol",)),
    ("simulation", ("QICLean.Circuit.Simulation",)),
    ("circuit", ("QICLean.Circuit",)),
    ("algebra", ("QICLean.Algebra",)),
    ("analysis", ("QICLean.Analysis",)),
    ("spectral", ("QICLean.Spectral",)),
    ("channel", ("QICLean.Channel",)),
    ("kraus", ("QICLean.Kraus",)),
    ("entropy", ("QICLean.Entropy",)),
    ("probability", ("QICLean.Probability",)),
    ("representation", ("QICLean.Representation",)),
)

# Matrices of one system, maps between matrix algebras, and the systems of one or two
# parties that the many-body layers build on.
MATRIX = frozenset({"algebra", "analysis", "spectral"})
CHANNEL = frozenset({"channel", "kraus"})
SINGLE_SYSTEM = MATRIX | CHANNEL | {"entropy"}
ALLOWED: dict[str, frozenset[str]] = {
    # The single-system layers form a chain.
    "algebra": frozenset(),
    "analysis": frozenset({"algebra"}),
    "spectral": frozenset({"algebra", "analysis"}),
    "channel": MATRIX,
    "kraus": MATRIX | {"channel"},
    "entropy": MATRIX | CHANNEL,
    "probability": SINGLE_SYSTEM,
    "representation": SINGLE_SYSTEM | {"probability"},
    "sites": SINGLE_SYSTEM,
    "dynamics": SINGLE_SYSTEM | {"sites"},
    "hamiltonian": SINGLE_SYSTEM | {"sites", "dynamics"},
    "manybody_entropy": SINGLE_SYSTEM | {"sites", "dynamics", "hamiltonian"},
    # Subspaces and replicas of a many-body system are siblings.
    "subspace": SINGLE_SYSTEM | {
        "probability", "sites", "dynamics", "hamiltonian", "manybody_entropy"
    },
    "replica": SINGLE_SYSTEM | {
        "probability", "representation", "sites", "dynamics", "hamiltonian", "manybody_entropy"
    },
    # Poisson words of local channels on a many-body system: the Poisson clocks of
    # Probability with the sites, evolutions and Hamiltonians they act on.
    "poisson_word": SINGLE_SYSTEM | {"probability", "sites", "dynamics", "hamiltonian"},
    "gate": MATRIX,
    "circuit": MATRIX | CHANNEL | {"sites", "gate"},
    "party": MATRIX | CHANNEL | {"sites", "gate", "circuit"},
    "party_probability": MATRIX | CHANNEL | {"sites", "gate", "circuit", "party", "probability"},
    "algorithm": MATRIX | CHANNEL | {"sites", "gate", "circuit"},
    "model": MATRIX | CHANNEL | {"sites", "gate", "circuit"},
    "compile": MATRIX | CHANNEL | {"sites", "gate", "circuit", "model"},
    "protocol": MATRIX | CHANNEL | {"sites", "gate", "circuit", "model", "compile"},
    # QICLean #1062: simulation consumes both circuits and many-body evolution.
    "simulation": MATRIX | CHANNEL | {"sites", "gate", "circuit", "dynamics", "hamiltonian"},
}
# `QICLean.Init` holds library-wide settings below every layer: it imports no other
# QICLean module, and every layer may import it (docs/import_structure.md).
ALLOWED = {layer: allowed | {"init"} for layer, allowed in ALLOWED.items()}
ALLOWED["init"] = frozenset()
# Every module imports this one, directly or through another QICLean module.
INIT_MODULE = "QICLean.Init.Irreducible"
# The order of the subdirectories inside each layer: a module-name prefix (a layer, or a
# part of one such as QICLean.Circuit without its own layers) maps each subdirectory, and
# TOP_LEVEL for the modules directly below the prefix, to the subdirectories it may import
# directly; the relation is closed transitively and must be acyclic. A module belongs to
# the longest prefix that contains it. The tables under "inside" order the subdirectories
# of one subdirectory of a layer (QICLean.Channel.FixedPoint); they are checked in
# addition to the order of the layer, between two modules of that subdirectory.
SUBLAYERS_PATH = Path(__file__).resolve().parent / "library_sublayers.json"
TOP_LEVEL = "(top)"
INSIDE_KEY = "inside"
DEEP_ROOTS: frozenset[str] = frozenset({"ManyBody", "Circuit"})


def layer_of(module: str) -> str | None:
    """Return the layer that owns ``module``, or ``None`` if it is unconstrained."""
    for name, prefixes in LAYERS:
        for prefix in prefixes:
            if module == prefix or module.startswith(prefix + "."):
                return name
    return None


def resolved_imports(sources: Mapping[str, str]) -> dict[str, set[str]]:
    """Return the ``QICLean`` modules each module with declarations depends on.

    An import-only module (an aggregator) has no entry, and an imported
    aggregator is replaced by the modules it re-exports, through nested
    aggregators.
    """
    parsed = {}
    for module, source in sources.items():
        try:
            imports, rest = read_header(source)
        except ValueError as error:
            raise ValueError(f"{module}: {error}") from error
        parsed[module] = imports, bool(imports) and not rest

    def reexports(module: str, seen: frozenset[str]) -> set[str]:
        imports, import_only = parsed.get(module, ((), False))
        if not import_only or module in seen:
            return {module}
        result: set[str] = set()
        for imported in imports:
            result |= reexports(imported, seen | {module})
        return result

    resolved: dict[str, set[str]] = {}
    for module, (imports, import_only) in parsed.items():
        if import_only:
            continue
        targets: set[str] = set()
        for imported in imports:
            if (imported == "QICLean" or imported.startswith("QICLean.")):
                targets |= reexports(imported, frozenset())
        resolved[module] = {target for target in targets if target.startswith("QICLean.")}
    return resolved


def violations(sources: Mapping[str, str]) -> set[str]:
    """Return every ``"A -> B"`` whose import points outside the allowed layers.

    ``A`` is any module that a layer owns. ``B`` is a module with declarations:
    an imported aggregator is replaced by the modules it re-exports, through
    nested aggregators.
    """
    found: set[str] = set()
    for module, targets in resolved_imports(sources).items():
        layer = layer_of(module)
        if layer is None:
            continue
        for target_module in targets:
            target = layer_of(target_module)
            if target is None or (target != layer and target not in ALLOWED[layer]):
                found.add(f"{module} -> {target_module}")
    return found


def missing_init(sources: Mapping[str, str]) -> set[str]:
    """Return every module with declarations outside ``QICLean.Init`` that imports no
    QICLean module.

    Every other module reaches ``INIT_MODULE`` through its QICLean imports, so once each
    module returned here imports it, every module in the tree does.
    """
    return {
        module
        for module, targets in resolved_imports(sources).items()
        if layer_of(module) != "init" and not targets
    }


def directory_of(module: str) -> str | None:
    """Return the directory of a module, or ``None`` for one directly below ``QICLean/``.

    Directories are taken at depth two below the roots in ``DEEP_ROOTS`` and at
    depth one elsewhere.
    """
    parts = module.split(".")[1:-1]
    if not parts:
        return None
    depth = 2 if parts[0] in DEEP_ROOTS else 1
    return "/".join(parts[:depth])


def mutual_directories(sources: Mapping[str, str]) -> dict[str, tuple[str, str]]:
    """Return the pairs of directories that import each other.

    A key is ``"A <-> B"`` with ``A`` before ``B`` in sorted order.  Its value
    is one import from ``A`` into ``B`` and one from ``B`` into ``A``, each
    the first in sorted order, for the error message.
    """
    witness: dict[tuple[str, str], str] = {}
    for module, targets in sorted(resolved_imports(sources).items()):
        source_directory = directory_of(module)
        if source_directory is None:
            continue
        for target_module in sorted(targets):
            target_directory = directory_of(target_module)
            if target_directory is None or target_directory == source_directory:
                continue
            witness.setdefault(
                (source_directory, target_directory), f"{module} -> {target_module}"
            )
    return {
        f"{first} <-> {second}": (forward, witness[second, first])
        for (first, second), forward in witness.items()
        if first < second and (second, first) in witness
    }


def load_sublayers(path: Path = SUBLAYERS_PATH) -> dict[str, dict[str, frozenset[str]]]:
    """Read the table of subdirectory orders and close each relation transitively.

    The result maps a prefix to each listed subdirectory and the subdirectories it may
    import. A cycle, or an allowed import of a subdirectory the table does not list,
    is an error.
    """
    data = json.loads(path.read_text(encoding="utf-8"))
    return close_sublayers({prefix: table for prefix, table in data["layers"].items()})


def load_inner_orders(path: Path = SUBLAYERS_PATH) -> dict[str, dict[str, frozenset[str]]]:
    """Read and close the orders inside single subdirectories of a layer ("inside")."""
    data = json.loads(path.read_text(encoding="utf-8"))
    return close_sublayers(data.get(INSIDE_KEY, {}))


def close_sublayers(
    tables: Mapping[str, Mapping[str, Iterable[str]]]
) -> dict[str, dict[str, frozenset[str]]]:
    """Close each table of directly allowed imports transitively; reject cycles."""
    closed: dict[str, dict[str, frozenset[str]]] = {}
    for prefix, table in tables.items():
        direct = {sub: frozenset(allowed) for sub, allowed in table.items()}
        for sub, allowed in direct.items():
            unknown = allowed - direct.keys()
            if unknown:
                raise ValueError(f"{prefix}: {sub} may import unlisted {sorted(unknown)}")
        reach: dict[str, frozenset[str]] = {}

        def below(sub: str, path: tuple[str, ...]) -> frozenset[str]:
            if sub in path:
                cycle = " -> ".join(path[path.index(sub):] + (sub,))
                raise ValueError(f"{prefix}: the order of subdirectories has a cycle {cycle}")
            if sub not in reach:
                result: set[str] = set()
                for lower in direct[sub]:
                    result |= {lower} | below(lower, path + (sub,))
                reach[sub] = frozenset(result)
            return reach[sub]

        closed[prefix] = {sub: below(sub, ()) for sub in direct}
    return closed


def sublayer_of(module: str, prefixes: Iterable[str]) -> tuple[str, str] | None:
    """Return the prefix owning ``module`` and its subdirectory, or ``None``."""
    owner = max((p for p in prefixes if module.startswith(p + ".")), key=len, default=None)
    if owner is None:
        return None
    rest = module[len(owner) + 1:].split(".")
    return owner, (rest[0] if len(rest) > 1 else TOP_LEVEL)


def sublayer_violations(
    sources: Mapping[str, str],
    tables: Mapping[str, Mapping[str, frozenset[str]]],
    inner: Mapping[str, Mapping[str, frozenset[str]]] | None = None,
) -> set[str]:
    """Return every ``"A -> B"`` between two subdirectories of one layer that the order forbids.

    An import from or into a subdirectory that the table does not list is forbidden. The
    orders ``inner`` inside single subdirectories of a layer are checked as well, for two
    modules of the same such subdirectory.
    """
    found: set[str] = set()
    for module, targets in resolved_imports(sources).items():
        source = sublayer_of(module, tables)
        for target_module in targets:
            if source is None:
                break
            prefix, sub = source
            target = sublayer_of(target_module, tables)
            if target is None or target[0] != prefix or target[1] == sub:
                continue
            if target[1] not in tables[prefix].get(sub, frozenset()):
                found.add(f"{module} -> {target_module}")
        for prefix, table in (inner or {}).items():
            source = sublayer_of(module, [prefix])
            if source is None:
                continue
            for target_module in targets:
                target = sublayer_of(target_module, [prefix])
                if target is None or target[1] == source[1]:
                    continue
                if target[1] not in table.get(source[1], frozenset()):
                    found.add(f"{module} -> {target_module}")
    return found


def in_examples(module: str) -> bool:
    """Whether a module lies in a directory named ``Examples``."""
    return "Examples" in module.split(".")[1:-1]


def examples_imports(sources: Mapping[str, str]) -> set[str]:
    """Return every ``"A -> B"`` with ``B`` inside an ``Examples`` directory and ``A`` outside."""
    return {
        f"{module} -> {target}"
        for module, targets in resolved_imports(sources).items()
        if not in_examples(module)
        for target in targets
        if in_examples(target)
    }


def tracked_sources(root: Path) -> dict[str, str]:
    """Read the Git-tracked, non-archive Lean modules below ``QICLean/``."""
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--", "QICLean", "QICLean.lean"],
        check=True,
        stdout=subprocess.PIPE,
    )
    sources: dict[str, str] = {}
    for path in result.stdout.decode("utf-8").split("\0"):
        if (path != "QICLean.lean" and not path.startswith(PRODUCTION_ROOT)) or path.startswith(ARCHIVE_ROOT):
            continue
        if not path.endswith(".lean"):
            continue
        module = path[: -len(".lean")].replace("/", ".")
        if (root / path).is_file():
            sources[module] = (root / path).read_text(encoding="utf-8")
    return sources


def policy_errors(
    sources: Mapping[str, str],
    tables: Mapping[str, Mapping[str, frozenset[str]]],
    inner: Mapping[str, Mapping[str, frozenset[str]]],
) -> list[str]:
    """Return one message for each violated rule; an empty list means the tree passes."""
    errors = [f"Import points outside the allowed layers: {entry}"
              for entry in sorted(violations(sources))]
    errors += [f"Directories import each other: {pair} (by {forward} and {backward})"
               for pair, (forward, backward) in sorted(mutual_directories(sources).items())]
    errors += [f"Module outside Examples imports a worked example: {entry}"
               for entry in sorted(examples_imports(sources))]
    errors += [f"Import between subdirectories of one layer against their order: {entry}"
               for entry in sorted(sublayer_violations(sources, tables, inner))]
    errors += [f"{module} imports no QICLean module; import {INIT_MODULE}"
               for module in sorted(missing_init(sources))]
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path("."))
    root = parser.parse_args().root.resolve()
    table = root / "scripts" / SUBLAYERS_PATH.name
    errors = policy_errors(tracked_sources(root), load_sublayers(table), load_inner_orders(table))
    for message in errors:
        print(f"::error title=Import layer policy::{message}")
    if errors:
        print(
            "Move the shared declaration to a module both sides may import; see "
            "docs/import_structure.md and docs/library_layers.md."
        )
        return 1
    print("Import layers respected.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as error:
        print(f"::error title=Import layer check failed::{error}")
        raise SystemExit(1)
