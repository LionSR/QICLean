# Import structure and architecture checks

QICLean implements the lower layers of the adopted
[TNLean many-body/circuit architecture](https://github.com/LionSR/TNLean/blob/7e8438a32f1f0435e3acec579a89656de1b3f07b/docs/many_body_circuit_architecture.md#layers),
tracked in [TNLean #10718](https://github.com/LionSR/TNLean/issues/10718).
The declaration-level circuit model migration map and simulation resource
acceptance table live in
[`docs/circuit_models_and_resource_acceptance.md`](circuit_models_and_resource_acceptance.md)
([QICLean #1061](https://github.com/LionSR/QICLean/issues/1061)).
This check implements [QICLean #1053](https://github.com/LionSR/QICLean/issues/1053),
steps 0.4 and 0.6. The source document, rather than the migration-era location
of a theorem, determines its intended layer.

## Library-wide settings

`QICLean/Init` sits below every layer. Its modules import only each other, and every layer may
import them. `QICLean.Init.Irreducible` makes irreducible again the Mathlib
definitions that Mathlib #45063 changed from `irreducible_def` to `@[no_expose] def`: the
functional calculus `cfc` and `cfcₙ`, the eigenvalues and eigenbasis of a symmetric operator,
and the arithmetic and order of `ℝ`.
`no_expose` hides a body only from files that use the module system. Every module of QICLean
does, but the files of TNLean do not yet. Every module imports `QICLean.Init.Irreducible`,
directly or through another QICLean module, so a module that imports no other QICLean module
must import it; `scripts/check_import_layers.py` checks this. When TNLean adopts the module
system, this module can go, and `QICLean.Init.EmptyIndex` takes its place in the rule.

`QICLean.Init.EmptyIndex`, which `Init.Irreducible` imports, adds a simplification procedure to
the default simp set: a side condition `IsEmpty α` is decided by instances alone. Mathlib's lemmas
on empty index types otherwise start a long search for `Nonempty α` at every sum.

## The module system

Every file of the library begins, after the copyright comment, with `module`, then `public import`
lines, the module docstring, and `@[expose] public section`. Three rules follow from this:

* Statements, and the bodies of definitions, may not mention a `private` declaration. Proofs may.
  When only a proof inside the body of a definition uses a private lemma, write it `by exact …`.
* `@[no_expose]` on a definition hides its body from the importing modules. An edit of such a body
  does not rebuild them.
* An edit of a proof or of a docstring rebuilds only the module itself. An edit of a statement or
  of the body of an exposed definition rebuilds every module that imports it.

## New layers

| Directory | May import, besides itself |
|---|---|
| `ManyBody/Sites` | matrix foundations, single-system channels |
| `ManyBody/Dynamics` | matrix foundations, channels, Sites |
| `ManyBody/Hamiltonian` | matrix foundations, channels, Sites, Dynamics |
| `ManyBody/PoissonWord` | matrix foundations, channels, Entropy, Probability, Sites, Dynamics, Hamiltonian |
| `Circuit/Gate` | matrix foundations |
| `Circuit` | matrix foundations, channels, Sites, Gates |
| `Circuit/Party` | matrix foundations, channels, Sites, Gates, Circuits |
| Gaussian laws and integrals in `Circuit/Party/Compression/SourceSampling` | the party-circuit layer and Probability, together with the layers allowed by party circuits |
| `Circuit/Algorithm` | matrix foundations, channels, Sites, Gates, Circuits |
| `Circuit/Model` | matrix foundations, channels, Sites, Gates, Circuits |
| `Circuit/Compile` | matrix foundations, channels, Sites, Gates, Circuits, Model |
| `Circuit/Protocol` | matrix foundations, channels, Sites, Gates, Circuits, Model, Compile |
| `Circuit/Simulation` | matrix foundations, channels, Sites, Gates, Circuits, Dynamics, Hamiltonians |

The source-sampling law, integrability, Gaussian error and approximation modules may import
Probability. The sample coordinates, Schmidt frames and endpoint operators belong to the
deterministic party-circuit layer. They can be used without importing measures or integrals.

`Circuit/Simulation` owns statements comparing circuit simulation with many-body
Hamiltonian evolution. This is a separate upper integration layer, as specified
by [QICLean #1062, “Where the planned modules go”](https://github.com/LionSR/QICLean/issues/1062):
“Product formulas, simulation error bounds, simulation by circuits” belong on the
circuit side, importing Hamiltonians and Dynamics. It implements the adopted TN
architecture's statement-based ownership rule; the sibling relationship between
circuit primitives and Hamiltonians remains unchanged. Only the specific
`Circuit/Simulation` prefix gains those imports. Core, ordinary Circuit,
Algorithm, Party, Model, Compile, Protocol, Sites, Dynamics and Hamiltonian
cannot import Simulation. Simulation
cannot import Algorithm, Party, Model, Compile or Protocol. Low-level matrix
product-formula results stay in Analysis, and generic circuit construction stays
in Circuit. The integration layer introduces no
alternative interaction, support or evolution definitions.

Matrix foundations means `Algebra`, `Analysis`, `Spectral`; single-system
channels means `Channel`, `Kraus`. `Sites`, `Dynamics` and `Hamiltonian` may
also import `Entropy` (entropy of one or two systems). The single-system layers
below, and the many-body layers `ManyBody/Entropy`, `ManyBody/Subspace`,
`ManyBody/Replica` and `ManyBody/PoissonWord` that hold the regional modules moved out of them, are
described in `docs/library_layers.md`. Lower prerequisites remain available at
higher layers. Specific prefixes own modules before the enclosing `Circuit`
prefix does. Nothing below `Circuit/Model` (Core, Geometry, Gate, Party,
Algorithm) imports it; only `Circuit/Compile` and `Circuit/Protocol` do. Other
QICLean targets are rejected from these new layers. Imports of external
dependencies such as Mathlib are outside this local layer check. The
repository rule that QICLean never depends on TNLean still applies.

`scripts/check_import_layers.py` holds this order in its table `BELOW`, together with the
single-system layers of `docs/library_layers.md`, and checks the imports of every module.

## Directories, examples and exceptions

The subdirectories of a directory must not import each other in a cycle, at any depth, and theory
must not depend on a worked-example directory. The check keeps no recorded exceptions.

A declaration that only applies another one to its own arguments is not added: the
caller uses the original name. A module holds one coherent interface, and a module
of one or two declarations is merged into the module of its object. Review enforces
both.

`scripts/check_policies.sh` runs this check in pull requests and in the nightly run.
