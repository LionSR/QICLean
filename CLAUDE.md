# CLAUDE.md

This file provides guidance to AI coding assistants working with code in this repository.

## Project Overview

QICLean is a Lean 4 formalization of finite-dimensional **quantum-channel
theory** (following Wolf's *Quantum Channels & Operations*), **quantum
Wielandt theory**, and the **spectral / quantum Perron-Frobenius (QPF)
theory** that channel irreducibility and primitivity rest on. Built on
Mathlib v4.38.0-rc1.

QICLean was extracted from TNLean (the tensor-network / matrix-product-state
library), which formalizes the fundamental theorem of matrix product states
on top of the channel and Wielandt theory that now lives here. TNLean
consumes QICLean as a Lake dependency, pinned to a released tag; it does not
vendor or duplicate this source. QICLean itself never imports TNLean —
channel and Wielandt theory is stated over finite Kraus families and words,
never over matrix-product-state vocabulary.

**The extraction-era `QICLean.MPS` compatibility layer is dissolved.** Its
channel-generic declarations now live under `QICLean.Kraus`; pure delegation
wrappers were deleted, and genuinely matrix-product-*state* vocabulary was
re-homed in TNLean, including the tensor types `MPTensor` and `MPSTensor`,
which TNLean defines as abbreviations of the family type `α → Matrix β β ℂ`.
QICLean states its Kraus-family theory on that type directly, for an arbitrary
index type and finite basis. Do not add matrix-product-state vocabulary or new
compatibility wrappers here.

## Build Commands

Never build Mathlib from source: run `lake exe cache get` before the first build and after every
dependency update.

```bash
lake exe cache get
lake build                                 # everything
lake build QICLean.Path.To.File            # one module, with the linters
lake env lean QICLean/Path/To/File.lean    # fast elaboration, without the package options

# Source policies: root import file, import layers, file lengths.
# --fix updates QICLean.lean after adding, moving or deleting a module.
scripts/check_policies.sh [--fix]

# Do the declarations cited in the blueprint and the paper-gap notes exist?
python3 scripts/blueprint_decls.py

# After a build: what is proved or defined twice, already proved in a dependency, or never used?
lake env lean --run scripts/redundant.lean QICLean

# Blueprint; after pip install leanblueprint 'git+https://github.com/LionSR/texra-blueprint@v0.3.8'
python3 scripts/fetch_tenkz.py
(cd blueprint && leanblueprint web && leanblueprint pdf)
```

QICLean's Mathlib pin moves in **lockstep** with TNLean's: QICLean upgrades
first, tags a release, and only then does TNLean copy the new
`lean-toolchain` byte-for-byte and bump its `QICLean` and `mathlib`
lake-manifest revisions in the same PR. See
[`docs/UPGRADE_RUNBOOK.md`](docs/UPGRADE_RUNBOOK.md).

## Lean Toolchain & Dependencies

- **Lean**: v4.38.0-rc1 (pinned in `lean-toolchain`; TNLean follows the released
  upgrade according to `docs/UPGRADE_RUNBOOK.md`)
- **Mathlib**: v4.38.0-rc1
- **checkdecls**: Blueprint declaration checker (PatrickMassot/checkdecls)

### Lean Options (lakefile.toml)

- `relaxedAutoImplicit = false` — strict implicit arguments, no auto-implicit
- `pp.unicode.fun = true` — pretty-prints `fun a ↦ b`
- `maxSynthPendingDepth = 3` — typeclass synthesis depth limit

## Architecture

The source lives in `QICLean/` and is organized into layers checked by
`scripts/check_import_layers.py`: the single-system layers of
`docs/library_layers.md` form a chain below the many-body and circuit layers of
`docs/import_structure.md`.

| Layer | Modules | Content |
|-------|---------|---------|
| **Algebra** | `Algebra/` | Exact algebra of matrices: entries, reindexing, rank, Kronecker products, partial traces, polynomials, words, star subalgebras, Skolem–Noether; no norms (layers and subdirectories: `docs/library_layers.md`) |
| **Analysis** | `Analysis/` | Norms, the Loewner order, functional calculus, exponentials, convexity, majorization, scalar real analysis, fixed-point theorems |
| **Spectral** | `Spectral/` | The spectrum of one matrix: eigenvalues, gaps above a kernel, spectral projections, filters and truncations, low-energy subspaces, Jordan forms |
| **Channel** | `Channel/` | Linear maps on matrix algebras: positive and CP maps, Kraus representations of maps (`Channel/KrausMap`), Choi, dilations, Kadison–Schwarz, fixed points, peripheral spectrum, GKSL semigroups (Wolf Ch. 2–7) |
| **Kraus** | `Kraus/` | Finite Kraus families as families: words, word spans, transfer maps, blocking, injectivity, primitive fixed points, mixed transfer maps, the quantum Wielandt inequality |
| **Entropy, Probability, Representation** | `Entropy/`, `Probability/`, `Representation/` | Entropies and information of one, two or three systems; measures and random matrices; group actions on tensor powers and Schur–Weyl duality |
| **Gates** | `Circuit/Gate/` | Unitaries on an arbitrary finite basis, with no sites: two-level and Givens words, controlled elements of a ring, the dilation of a partial isometry, exact amplification. Imports matrix modules only; nothing here mentions sites, layers, depth or supported operators (plan: `docs/many_body_circuit_architecture.md` in TNLean) |
| **Sites** | `ManyBody/Sites/` | Systems of sites with finite basis types `X : V → Type*`: configurations and cuts along a region, the terms of a family of supports crossing a cut, the `*`-subalgebra `supportedOperators X D`, the placement `place D K = K ⊗ 1`, the product-span description, nets of local algebras `IsLocalNet region` with commuting site algebras `SiteAlgebras` and the operators of one site on a tensor product of arbitrary modules `siteEnd`, the region expectation `regionExpectation D` (the normalized partial trace onto a region), its localization error through on-site commutators, regional pure states and their entropy, disjoint-region placement, operators on one of two systems of sites `A ⊕ B` and the two replicas `V ⊕ V` (their exchange on a region, the pairing with the alphabet `α × α` and the support transfer), covariance under site and basis relabelling, sums over a partition of the sites into blocks, and the lattice geometry of the models (`Sites/Lattice`: chain intervals, finite domains of `ℤ` and `ℤ × ℤ`, oriented edges `Edge G`, the square lattice, and their supports of bounded range). Imports the single-system layers up to `Entropy` only; nothing here mentions circuits, layers, depth, Hamiltonians or Kraus families (plan: `docs/many_body_circuit_architecture.md` in TNLean) |
| **Dynamics** | `ManyBody/Dynamics/` | Interactions `Interaction X T` (terms indexed by any type, each in `supportedOperators X (T i)`; Hermiticity and norm bounds are hypotheses) and their Hamiltonian `Φ.hamiltonian`, the case of the supported operators of `LocalInteraction region T` (terms localized for any family `region` of local operators, a net when `IsLocalNet region`), the one spelling of the sum of the terms; two interactions side by side `Φ.sum Ψ` on `A ⊕ B` (for `Φ` beside itself, the doubled Hamiltonian of two replicas); the Heisenberg picture `heisenbergEvolution` (the evolution itself is `Matrix.hermitianUnitaryPath`); the commutator recursion, exact locality on interaction-closed regions, the Lieb–Robinson bounds in graph distance, graph balls and localization onto them, the growth of graph balls and connected sets under a degree bound, the graph of a metric interaction range; imaginary-time conjugation by sums of positive contractions of bounded support and degree; relative evolutions projected onto a region, their products over disjoint regions, and supported Gaussian averages. Imports Sites and the matrix layers only; nothing here mentions ground states, gaps, circuits or layers (plan: `docs/many_body_circuit_architecture.md` in TNLean) |
| **Hamiltonians** | `ManyBody/Hamiltonian/` | Spectral notions of a Hamiltonian, over any `Matrix n n ℂ`: the ground space `groundSpace H E₀` and the gap predicate `IsGapped H E₀ Δ` (a nonzero ground space and every other eigenvalue at least `E₀ + Δ`), with the operator form of a gapped unique ground state as a theorem; the factorization of a gapped unique ground vector of a Kronecker sum or of a sum of single-site terms; common ground vectors on disjoint regions and the hard truncation of a region; frustration-free interactions `Φ.IsFrustrationFree` (one nonzero vector minimizing every term), with the ground space of the Hamiltonian as the intersection of the ground spaces of the terms and additivity of the least eigenvalue; the Gaussian-filtered terms `gaussianFilteredTerm` of a gapped Hamiltonian, their locality for an interaction, and Hastings' truncated filters on graphs and finite metric spaces; the Hermitian parts `Φ.hermitianPart` of the terms of an interaction; the lattice models as `Interaction` types (`ChainInteraction`, `DomainInteraction`, `PlaneInteraction`, `RectangleInteraction`, `SquareInteraction`), with Hermiticity and norm bounds as hypotheses. Imports Sites, Dynamics and the matrix layers only; nothing here mentions circuits or layers (plan: `docs/many_body_circuit_architecture.md` in TNLean) |
| **Charge transport** | `ManyBody/ChargeTransport/` | On-site charges with integer eigenvalues (`IsOnSiteCharge`, `regionCharge`) and the many-body index: the charge that an almost local, charge-conserving unitary moves through one boundary of a region, in an approximately invariant clustering state, is close to an integer; for `p` low-energy states below a gap the trace over them is. The argument itself is stated for two commuting `*`-algebras in `Analysis/Exponential/CommutingTransport` (one vector) and `Analysis/Exponential/CommutingTransportTrace` (a projection). Imports Hamiltonians and the layers below them |
| **Circuits** | `Circuit/Geometry/`, `Circuit/Core/` | Geometries of cells with costs; gate families with interpretations (`KrausGate` the plain one); `Layer` (gates on disjoint cells, Kraus families at the other sites, basis types may change) and `inductive Circuit` (`done`, `step L next` with `next` depending on the outcome); their Kraus family, map and Heisenberg picture; adaptive composition `append`/`comp`; depth, gate count and participation as one cost `total`; local properties `Forall ev P`; trace preservation and the backward light cone, proved once; gates from matrices on a local basis, operations at one site controlled by a configuration (`ctrlOp`), and registers of qudits with their gate set (`Core/Qudit`). The finite Kraus family `KrausFamily` itself lives in `Channel/KrausMap/KrausFamily`. Imports Sites, channels and matrix modules; nothing here mentions a tensor network or a specific model (plan: `docs/many_body_circuit_architecture.md` in TNLean, steps 3C) |
| **Algorithms** | `Circuit/Algorithm/` | Specific circuits on their own sites, written in the circuit core and proved to compute their matrices, on the qudit registers of `Circuit/Core/Qudit` (the base-`d` encoding, the Fourier matrix, the gates `hadamard`, `phaseShift`, `controlled` and the swap `Matrix.swapMatrix 2` on the geometry of sites and pairs), which protocols use as well: the quantum Fourier transform of Nielsen–Chuang Fig. 5.1 from one gate table `qftGate`, proved once for every admissible order of the gates (`IsGateOrder`, `prod_gateOp_eq_dft`), with the textbook circuit (`kraus_qft`, gate count `n(n+1)/2 + n/2`) and its scheduling in `2n` layers of disjoint gates (`kraus_qftPar`, `depth_qftPar_le`, `gateCount_qftPar`). Imports the circuit core, Gates, Sites, channels and matrix modules; nothing in Core, Gate or Geometry imports it |

TNLean's tensor-network layers (`Network/`, `MPS/`, `PEPS/`, `QCA/`) are
**downstream** of this library, never upstream. TNLean consumes the generic
`Kraus.mapLM` / `IsIrreducibleMap` APIs directly; do not add a channel-side
dependency on any matrix-product-state notion or recreate compatibility
wrappers for downstream notation.

### Key Types and Definitions

- `Kraus.map` / `Kraus.mapLM` — the CP map of a finite Kraus family, and its linear-map form
- `Kraus.adjointMap`, `Kraus.IsUnital`, `Kraus.IsTP` — the adjoint family and unital/trace-preserving predicates
- `Choi` — the Choi-Jamiolkowski matrix of a linear map
- `IsIrreducibleMap`, `IsPrimitive` — channel-level irreducibility and primitivity (Wolf Ch. 6)
- `channelPeriod`, `peripheralEigenvalues` — the peripheral spectrum of a channel
- `evalWord` — product of Kraus operators along a word `w : List ι`
- `block` — the family of products of `L` Kraus operators, indexed by words `Fin L → ι`
- `IsInjective` — the Kraus family spans the full matrix algebra
- `IsNormal` — the quantum Wielandt normality predicate
- `cumulativeSpan` — span of all products of Kraus operators of length `<= n`

## Blueprint

`blueprint/` holds the reader-facing mathematical account, extracted from
TNLean's blueprint. `blueprint/src/content.tex`
arranges the chapters in eight parts, ordered by dependency as far as
possible; the first three parts follow M. Wolf's *Quantum Channels &
Operations: A Guided Tour*, Chapters 1--7. The comment at the top of that file
lists every part and chapter. See `blueprint/README.md` for layout and build commands.

## Conventions & Style Guides

Shared conventions (Mathlib style, naming, documentation, PR review, proof
integrity, prose style) live in the `lean-conventions` skill of
texra-ai/texra-lean-skills, auto-installed via `.claude/settings.json` —
consult the skill, and `docs/project_conventions.md` for QICLean-local
addenda. Repo-specific conventions live in `docs/`; read the relevant file
before working in that area:

| File | Covers |
|------|--------|
| `lean-conventions` skill | Mathlib style, naming, documentation, PR review, proof integrity, prose style (canonical; installed) |
| [`docs/project_conventions.md`](docs/project_conventions.md) | QICLean-local addenda to the shared conventions |
| [`docs/blueprint_style_guide.md`](docs/blueprint_style_guide.md) | LaTeX conventions, `\lean{}`/`\leanok` tags, notation table, `\uses` rules, blueprint build commands |
| [`docs/UPGRADE_RUNBOOK.md`](docs/UPGRADE_RUNBOOK.md) | The two-repo Mathlib upgrade procedure and lockstep invariants with TNLean |

### Quick Reference (from the docs above)

- **PR titles**: `type(scope): description` -- types: `feat`, `fix`, `refactor`,
  `doc`, `style`, `ci`, `chore`; scope is shortened module path without
  `QICLean/` prefix
- **Issue titles**: plain mathematical titles, not `type(scope): ...`; use
  `Tracking: <area>` for trackers and keep titles bracket-free
- **Naming**: Definitions `camelCase`, predicates `IsPrefix`, theorems `snake_case`, files `CamelCase.lean`
- **Proof integrity blockers**: `sorry`, `admit`, `native_decide`, `unsafeCast`, `axiom`, circular reasoning
- **Blueprint prose**: Pure mathematics only — no Lean identifiers in text, no software jargon (see banned terms list in blueprint style guide)
- **Paper references**: Cite theorem numbers in docstrings (e.g., "Wolf Thm 6.3", "arXiv:1606.00608 Appendix A")
- **Adapted code**: Apache-2.0 code adapted from another repository carries a source notice in its module docstring or header naming the upstream file, the commit, and the changes; no separate attribution files are kept
- **Mathematical renames**: When renaming a declaration whose old name encodes misleading terminology (banned vocabulary in the lean-conventions prose_style reference, §2), skip the `@[deprecated] alias` and state the reason in the PR body.

## Workflow

### Before writing a proof

- Search Mathlib (`.lake/packages/mathlib/Mathlib/`, `exact?`, `rw?`) and this library
  before proving a lemma from scratch.
- The ledger at the end of this file lists the shared lemmas that replace proof patterns
  already met; use them.
- When the same block turns up a third time, state it once as a lemma (a simp set or a
  tactic only if no lemma does it), rewrite the call sites, and add it to the ledger.
- `scripts/redundant.lean` lists the statements that have several proofs. Keep the proof in the
  lowest layer, make it public, and delete the others.

### Blueprint Updates

When adding or completing (removing sorry from) theorems/lemmas:
1. Update the corresponding entry in `blueprint/src/chapter/*.tex`
2. Add `\lean{DeclarationName}` and `\leanok` tags for new results
3. Add `\leanok` to `\begin{proof}` for newly proven results
4. Validate with `python3 scripts/blueprint_decls.py`

### General Rules

- Prefer minimal diffs
- Do not leave unrelated new sorrys
- Before changing theorem statements, first try to complete the proof using existing lemmas
- If a mathematical result looks wrong or suspiciously general, check the LaTeX sources in
  `Notes/` for the original theorems (QICLean's copy of Wolf's lecture notes; see
  `docs/paper-gaps/policy.tex`)
- Do not write Lean test fixtures: no `QICLeanTest/` or `scripts/Tests/` files and no per-theorem `#print axioms` / `#guard_msgs` files. Run `#print axioms` locally
  while proving if needed, then delete it; see `docs/project_conventions.md`

### Faithfulness rule

**A theorem is "formalized" only when its Lean signature has no hypothesis
absent from the cited source's statement.** Adding hypotheses — even
mathematically natural ones — produces a *different* theorem and must
not be marked `\leanok` against the source's blueprint label.

This applies to every formalized result, not only those undergoing active
paper-realignment. The check is on hypotheses, not just conclusions:

- A Lean theorem whose conclusion matches the source but whose hypotheses
  are stricter than the source's is **not** the formalization of the source
  theorem. It is a different theorem (a corollary or specialization).
- The blueprint label citing the source must point to a Lean statement
  with the source's hypothesis set, not to a stronger-hypothesis variant.
- If the only available Lean theorem has extra hypotheses, the blueprint
  must either: (a) drop the `\leanok` and `\lean{...}` tags from the
  source-labelled entry, or (b) state the source's theorem as a
  separate blueprint entry with `\leanok` only after a faithful Lean
  version exists.

Scope-restricted theorems may be marked `\leanok` only against a blueprint
statement that explicitly states the restriction. Such an entry must not be
presented as the source theorem itself. The unrestricted source theorem remains
unformalized until a Lean statement with the source's hypothesis set exists.

A paper-gap note in `docs/paper-gaps/` is required whenever a
stricter-hypothesis Lean version is the *only* available formalization of
a source theorem. The note must identify the missing hypothesis and the
elimination plan (formalize the source-faithful version, derive the
stricter version inside a particular argument, etc.).

### Paper-realignment mode

When the formalization has drifted from the cited source and the work is
**realigning the Lean development to the paper** (replacing wrong hypotheses,
removing divergent structures, restating theorems to match the source), the
default `sorry`/`axiom` blockers from the lean-conventions proof-integrity rules are temporarily
relaxed. The priority is **getting the statements right**; proofs are
restored after.

#### Source-citation requirement

In paper-realignment mode every restated definition, hypothesis field, or
theorem **must carry a docstring referencing the source by paper label or line
range**. The minimum acceptable forms:

- `arXiv:1606.00608, eq:II_CF1` — equation/theorem label
- `arXiv:1606.00608, lines 1170–1192` — line range in the local source PDF/tex
- `CPSV16, Lemma Lem1` — paper short name plus internal label
- `Wolf §6.2` — published section reference

For Lean fields and theorems whose mathematical content is being aligned to a
specific paper passage, the docstring must say *which* passage. Inline
identifiers without a source reference are unreviewable in this mode: a
reviewer cannot tell whether the field/theorem is faithful or invented.

This rule applies whether or not the proof is `sorry` — the *statement* is
the load-bearing artifact during realignment.

#### Marking unfaithful theorems

A theorem or lemma is **unfaithful** when its proof relies on a hypothesis or
intermediate lemma that is known to deviate from the cited source — typically
because the hypothesis was smuggled into the formalization, the proof
shortcuts a load-bearing source step, or the result is restated more weakly
than the paper would prove. Unfaithful theorems must carry a docstring
marker so a future reader (or a follow-up PR) can locate them.

The marker is a docstring section starting with `**Unfaithful:**` that names
the load-bearing deviation, cites the paper-gap note documenting it, and
sketches the elimination plan. Minimum form:

```
**Unfaithful:** This proof currently relies on `<hypothesis or lemma>`,
which deviates from `<paper, label or line range>`. Documented in
`docs/paper-gaps/<note>.tex`. Elimination: replace by `<faithful
substitute>`; tracked in `<issue or PR>`.
```

The marker propagates to dependent theorems: any theorem whose proof
transitively calls an unfaithful one is itself unfaithful and must carry its
own marker. The marker is removed only when every transitively-cited
dependency is faithful.

Reviewers should not approve a paper-realignment PR that introduces an
unfaithful theorem without the marker. The marker makes the deviation
auditable and keeps the elimination plan visible.

#### Locally-fixable deviations

Not every paper deviation rises to **Unfaithful**. When the cited source
contains a small typo, a locally-fixable gap (a missing or off-by-one
constant, a clarification needed at one step), or a scope restriction that
the paper proves more generally but the local result handles only a
sub-case, the formalization may proceed without the full **Unfaithful**
ceremony. These cases must still:

- Cite a paper-gap document (under `docs/paper-gaps/`) that records the
  deviation in mathematical terms; if no note exists, write a short one
  before merging.
- Use a lighter-weight in-source marker. The recommended forms are
  `**Scope restriction (...):**` for sub-case proofs, or
  `**Local fix (...):**` for typo/constant adjustments. Both forms must
  reference the paper-gap document by file path.
- Be inline-readable: the marker should let a reader recognize the
  deviation without leaving the file.

The **Unfaithful** marker is reserved for deviations that would be
mathematically wrong without follow-up work (the proof is unprovable, or
the statement smuggles an unwarranted hypothesis). The lighter markers
are for deviations that are mathematically correct as stated, just
narrower or differently phrased than the source.

#### Permanently corrected false-source theorems

When a printed source claim or hypothesis has been refuted by a counterexample
and replaced by a permanent, faithful corrected statement — backed by a
paper-gap note classified `\gapnote{false-source}{resolved}` — neither
`**Unfaithful:**` (which requires an elimination plan toward a missing faithful
substitute) nor `**Local fix (...):**` (small typo/off-by-one/constant
adjustments) fits. Use:

- `**Corrected (false-source):**` or `**Corrected (false-source, <brief topic>):**`

naming the refuted printed claim or hypothesis, the permanent corrected
statement, and the `docs/paper-gaps/<note>.tex` file (plus any formalized
counterexample declaration). Because the correction is permanent, no
elimination plan is attached and the marker does not propagate as an
unfaithfulness defect.

A paper-realignment PR may:

- Delete fields, hypotheses, or whole theorems that are documented as
  divergent from the cited source (with the divergence recorded in
  `docs/paper-gaps/`).
- Leave `sorry` in proof bodies whose old proof depended on the deleted
  data, when the paper-faithful replacement is the next step.
- Cascade signature changes through downstream consumers, also using
  `sorry` if necessary, rather than reverting to keep the build proof-clean.

A paper-realignment PR must:

- Cite the relevant `docs/paper-gaps/*.tex` note documenting the divergence
  in the PR description.
- Identify, in the PR description, every `sorry` introduced and the
  paper-faithful theorem that will discharge it.
- Be scoped tightly — no unrelated refactors or feature additions.
- Be followed by tracked implementation issues for the missing
  paper-faithful proofs.

In paper-realignment mode the standard "do not add sorry" rule is the
*wrong* heuristic: keeping a divergent proof intact to avoid `sorry`
preserves a result the source does not assert. Reviewers should evaluate
paper-realignment PRs against the paper-gap note and the planned
follow-up, not against the temporary `sorry` count.

### Downstream-compatibility rule

TNLean consumes this library as a Lake dependency pinned to a released tag,
not as a vendored copy. **Renaming, removing, or changing the signature of
any declaration that TNLean imports requires a coordinated TNLean tag-bump
PR** landed together with (or immediately after) the QICLean change: TNLean
must not be left pointing at a tag whose public surface it can no longer
build against. When a declaration used across the boundary must change,
either keep a `@[deprecated] alias` for one release cycle, or open the
TNLean-side PR in the same batch and merge them together. Before making a
breaking change here, check TNLean's import surface of this library (grep
`import QICLean` and the relevant consuming declarations on the TNLean side)
for consumers.

## Lean proof automation ledger

| Name | Kind | Use when | Defined in |
|---|---|---|---|
| `Kraus.map_compressed_fixedPoint` | helper theorem | Preserving a supported fixed point under finite-Kraus compression along an isometry | `QICLean/Channel/KrausMap/KrausCornerCompression.lean` |
| `Matrix.isSimpleModule_pi` | helper theorem | Using simplicity of the defining module of a full matrix algebra over a field | `QICLean/Algebra/MatrixAlgebra/MatrixAlgHomCentralizer.lean` |
| `IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule` | helper theorem | Identifying two simple modules over a simple Artinian ring, instead of rebuilding the ideal/isotypic comparison | Mathlib, `Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean` |
| `Matrix.IsHermitian.apply_of_map_conjTranspose` | helper theorem | Showing a map that commutes with `ᴴ` (placement, region expectation, local lift) sends Hermitian matrices to Hermitian matrices, instead of `rw [IsHermitian, ← f_conjTranspose, hA.eq]` | `QICLean/Spectral/Eigenvalue/HermitianExtremalEigenvalues.lean` |
| `ManyBody.Interaction.norm_exp_conjugation_shift_le_two`, `ManyBody.Interaction.norm_exp_conjugation_shift_sum_le`, `Matrix.norm_exp_conjugation_le_two_of_growth` | helper theorems | Bounding `‖e^{t(H−z)} O e^{−t(H−z)}‖ ≤ 2‖O‖` (or `2|J|` for a sum of `J` terms) for a sum `H = ∑_{i ∈ s} Φ.term i` of positive contractions on at most `k` sites with every site in at most `g` terms and `2gkt ≤ 1`, instead of a new commutator count; the last lemma turns any factorial growth `a^m m!` into the conjugation bound | `QICLean/ManyBody/Dynamics/BoundedDegreeImaginaryTime.lean`, `QICLean/Analysis/Exponential/ExpConjugation.lean` |
| `Matrix.norm_partially_clipped_truncation_low_le`, `Matrix.exists_weighted_low_restriction_of_conjugation_le` | helper theorems | Bounding a regional clipping error `‖(A_j − min(A_j, e_j + t))|_G‖` on the low spectral span `G` of a centered partially clipped sum plus `Y`, from commuting Hermitian regional operators and only a conjugation bound on `Y`, instead of rerunning the weighted Sylvester argument | `QICLean/Spectral/LowEnergy/WeightedLowRestriction.lean` |
| `Matrix.exists_unitary_diagonal_of_pairwise_commute`, `Matrix.exists_unitary_diagonal_of_commute_conjTranspose` | helper theorems | Diagonalizing a commuting family of Hermitian matrices, or a normal matrix, by one unitary, instead of choosing a joint eigenbasis | `QICLean/Spectral/Eigenvalue/MatrixSpectralDecomp.lean` |
| `Matrix.linearMap_ext_of_posSemidef`, `Matrix.linearMap_ext_of_density` | helper theorems | Showing two linear maps of matrices are equal from their values on positive semidefinite or density matrices, instead of a polarization argument | `QICLean/Analysis/Order/DensityMatrix.lean` |
| `Matrix.exists_isHermitian_mem_notMem`, `Matrix.exists_isHermitian_mem_ne_zero`, `Submodule.le_of_forall_isSelfAdjoint_mem` | helper theorems | Choosing a Hermitian element of a subspace closed under adjoints, instead of splitting an element into its real and imaginary parts | `QICLean/Algebra/Hermitian/HermitianPartSum.lean` |
| `Matrix.rank_add_finrank_ker`, `LinearIndependent.span_range_eq_of_finrank_le` | helper theorems | Counting the dimension of a matrix kernel; showing an independent family of full size spans a subspace | `QICLean/Algebra/Matrix/MatrixRankBaseChange.lean`, `QICLean/Algebra/Module/FinSpanOfFinrank.lean` |
| `StarAlgEquiv.ofSchwarz`, `Matrix.exists_starAlgEquiv_of_traceAdjoint_schwarz`, `Matrix.exists_perm_unitary_of_starAlgEquiv_pi_matrix` | definition and helper theorems | Showing mutually inverse Schwarz maps, or trace adjoints of such maps, are star-isomorphisms, and writing a star-isomorphism of direct sums of matrix algebras as a block permutation followed by unitary conjugations | `QICLean/Analysis/Order/SchwarzIsomorphism.lean`, `QICLean/Channel/FixedPoint/DirectSum/DirectSumBlockPermutation.lean` |
| `Matrix.densityBlockMap` and its lemmas | definition | Working with matrices `W (⨁ₖ σₖ ⊗ Xₖ) W†` as a linear function of the blocks `Xₖ` | `QICLean/Channel/FixedPoint/DirectSum/DensityBlockMap.lean` |
| `Submodule.exists_nonneg_extension` | helper theorem | Extending a positive functional from a subspace containing the unit to the whole algebra | `QICLean/Analysis/Order/PositiveExtension.lean` |
| `Matrix.PosSemidef.supportInvSqrt_normalization` | helper theorem | Proving positivity of a relative density and recovering the original matrix by conjugating with the square root of the reference on its support | `QICLean/Analysis/Support/InverseSandwich.lean` |
| `Matrix.PosSemidef.supportProj_absorb_of_le_smul`, `Matrix.PosSemidef.SupportCorner` | helper theorem and definition | Showing that a matrix below a multiple of `σ` lives on the support of `σ`; working on that corner as an algebra | `QICLean/Analysis/Support/InverseSandwich.lean`, `QICLean/Channel/FixedPoint/Weighted/CornerAlgebra.lean` |
| `Matrix.PosSemidef.mul_eq_zero_of_trace_mul_eq_zero` | helper theorem | Two positive semidefinite matrices with `tr(AB) = 0` have `AB = 0` | `QICLean/Algebra/Matrix/MatrixAux.lean` |
| `Matrix.PosSemidef.sqrt_eq_cfc_real_sqrt`, `Matrix.transpose_cfc` | helper theorems | Changing between the two spellings of the square root; the functional calculus of a transpose | `QICLean/Analysis/FunctionalCalculus/TraceCFC.lean`, `QICLean/Analysis/Isometry/UnitaryCongruence.lean` |
| `Matrix.IsHermitian.rank_posPart_add_rank_negPart`, `Matrix.IsHermitian.mul_eq_zero_iff_posPart_negPart` | helper theorems | Counting positive and negative eigenvalues by the ranks of `H⁺` and `H⁻` | `QICLean/Analysis/TraceNorm/JordanSupport.lean` |
| `Matrix.rank_add_le`, `Matrix.rank_sub_le`, `Matrix.rank_mul_mul_eq_of_mul_eq_one`, `Matrix.isUnit_iff_rank_eq_card` | helper theorems | Elementary rank estimates, and the rank under multiplication by isometries | `QICLean/Algebra/Matrix/MatrixRankBaseChange.lean` |
| `Matrix.hasDerivAt_exp_mul_mul_exp` | helper theorem | The derivative at `0` of `e^{tX} P e^{tY}` | `QICLean/Analysis/Exponential/ExpConjugation.lean` |
| `Kraus.finrank_map_add_inf_ker`, `Kraus.finrank_map_of_forall_eq_zero`, `Kraus.finrank_map_of_inj` | helper theorems | Rank and nullity for the image of a subspace, and the dimension of an image under a map injective on it, instead of `domRestrict` and `LinearMap.finrank_range_of_inj` | `QICLean/Kraus/Wielandt/ConfusabilitySpan.lean` |
| `Kraus.gramSpan` | definition | The span of the products `A† B` with `A, B` in a matrix space | `QICLean/Kraus/Wielandt/ConfusabilitySpan.lean` |
| `Matrix.PosDef.exists_simulDiag` | helper theorem | Diagonalizing two positive definite matrices by one congruence `Mᴴ G M`, instead of conjugating by `G₀^{-1/2}` and diagonalizing by hand | `QICLean/Analysis/FunctionalCalculus/SimultaneousCongruence.lean` |
| `LinearMap.exists_pencil_kernel`, `Matrix.exists_mulVec_eq_smul` | helper theorems | A nontrivial combination `α f + β g` of maps into a space of no larger dimension with a kernel; an eigenvector of a complex square matrix, instead of `Module.End.exists_eigenvalue` on `mulVecLin` | `QICLean/Algebra/Module/PencilKernel.lean` |
| `Submodule.exists_mem_notMem_span_range`, `LinearIndependent.exists_snoc_mem` | helper theorems | Choosing an element outside the span of fewer vectors than the dimension, or extending an independent family inside a larger subspace | `QICLean/Algebra/Module/FinSpanOfFinrank.lean` |
| `Submodule.finrank_inf_selfAdjoint`, `finrank_selfAdjoint` | helper theorems | The real dimension of the Hermitian part of a subspace closed under `star`, or of a whole complex star algebra | `QICLean/Algebra/Hermitian/HermitianPartSum.lean` |
| `Matrix.quantumRelativeEntropy_map_le_of_ker_le`, `quantumRelativeEntropy_product_marginals` | helper theorems | Data processing for the mutual information or another entropy inequality that is a relative entropy, on singular states, instead of a Stinespring dilation followed by strong subadditivity | `QICLean/Entropy/Relative/TensorAdditivity.lean`, `QICLean/Entropy/MutualInformation/ProductMarginals.lean` |
| `Matrix.PosSemidef.supportProj_posSemidef`, `Matrix.IsHermitian.mul_supportProj_self`, `Matrix.IsHermitian.supportProj_mulVec_eq_zero_of_mulVec_eq_zero` | helper theorems | Separating the kernel of a matrix from its support by the projection `supportProj`, instead of normalizing a kernel vector and forming its rank-one projection | `QICLean/Analysis/FunctionalCalculus/MatrixSqrt.lean`, `QICLean/Analysis/Projection/PosSemidefSupport.lean` |
| `Entropy.IsClippedFilter` | definition | Stating that a regional filter commutes with the regional state and that its logarithmic spectrum is clipped with weight `a` against that of the state, instead of repeating the common diagonalization | `QICLean/ManyBody/Entropy/Filter/Optimizer.lean` |
| `Matrix.piKronecker_mul`, `ManyBody.linearMap_ext_piKronecker` | helper theorems | Computing with operators that are products over the sites: multiply them site by site, and compare two linear maps on product operators, instead of summing over configurations | `QICLean/Algebra/Kronecker/PiKronecker.lean`, `QICLean/ManyBody/Sites/Product/ProductOperatorTrace.lean` |
| `ManyBody.cutRank_tensor`, `ManyBody.cutRank_comp_blockConfigEquiv`, `QuantumCircuit.Layer.cutRank_conjTranspose_kraus_mulVec_le` | helper theorems | Bounding the cut rank of a tensor product of vectors, of a blocked vector, or after a branch of a layer or its adjoint, instead of a new Schmidt decomposition | `QICLean/ManyBody/Sites/CutMatrix.lean`, `QICLean/Circuit/Compile/PortLightCone.lean` |
| `QuantumInfo.IsNDistillable.of_localFilter`, `QuantumInfo.IsNDistillable.of_submatrix` | helper theorems | Pulling an `n`-copy distillation witness back along a local filter or a local relabelling | `QICLean/Circuit/Model/DistillationRateEquivalence.lean` |
| `QuantumCircuit.isAchievableDistillationRate_of_tendsto` | helper theorem | Showing a distillation rate achievable from a sequence of protocols whose errors tend to zero, instead of choosing thresholds | `QICLean/Circuit/Model/Distillation.lean` |
| `QuantumCircuit.IsPolylogAsymptoticBy.mul_depth`, `QuantumCircuit.traceNorm_map_encode_sub_encode` | helper theorems | Passing from a one-shot compilation to an asymptotic one: a constant factor in the depth, and the error of a compiled map on encoded states | `QICLean/Circuit/Model/Approximate.lean`, `QICLean/Circuit/Compile/PortCode.lean` |
| `Fintype.sum_prod_le_div_sq_of_le_abs` | helper theorem | Chebyshev's inequality for a finite product weight | `QICLean/Analysis/Real/IndependentSums.lean` |
| `TensorPower.exists_replicaMetric_square_and_inv_le_exp` | helper theorem | Comparing `(W_A⁻¹ W_B⁻¹ W_D)²` and its inverse with exponentials of label entropies when the label projections commute | `QICLean/ManyBody/Replica/Metric/Similarity.lean` |
| `ClusterExpansion.setPart`, `ClusterExpansion.norm_le_exp_sum_largeConnected_sub_one` | definition and helper theorem | Bounding a function of a set of terms that vanishes when no cluster is large by the exponential of the sum over large connected sets, instead of redoing the inclusion--exclusion over admissible families | `QICLean/Analysis/ClusterExpansion/SetFunction.lean` |
| `ManyBody.HasClusterWeight` | definition | Stating a high-temperature result for any bound `K w^{#C}` of the contribution of a cluster, and proving it once for both ways of paying for the boundary of a cluster | `QICLean/ManyBody/Thermal/ClusterWeight.lean` |
| `NormedSpace.hasDerivAt_exp_add_smul`, `NormedSpace.exp_sub_exp_eq_integral` | helper theorems | The derivative of `s ↦ e^{x + s w}` and the Duhamel formula for `e^y - e^x` when the exponents do not commute | `QICLean/Analysis/Exponential/DuhamelDerivative.lean` |
| `ManyBody.trace_mul_mul_trace_one_of_disjoint` | helper theorem | Factorizing the trace of a product of two operators supported on disjoint regions | `QICLean/ManyBody/Sites/Product/ProductOperatorTrace.lean` |
| `ManyBody.exists_isGapped_factor_of_place_add` | helper theorem | Factorizing a gapped unique ground vector along a cut when the Hamiltonian is a sum of one operator on the region and one on its complement, instead of passing to a Kronecker sum by hand | `QICLean/ManyBody/Hamiltonian/KroneckerSum.lean` |
| `Matrix.isOperatorMonotoneOn_integral`, `Matrix.IsOperatorConvexOn.add`, `.const_mul`, `.add_const`, `.comp_add_const`, `Matrix.isOperatorConvexOn_affine`, `Matrix.isOperatorConvexOn_sq` | helper theorems | Showing an integral of operator-monotone functions is operator monotone, or building operator-convex functions from sums, nonnegative multiples, shifts, affine functions and the square, instead of re-diagonalizing | `QICLean/Channel/Convexity/IntegralJensen.lean`, `QICLean/Channel/Convexity/OperatorMonotoneDual.lean` |
| `PermutationRepresentation.exists_labelResolution_three` | helper theorem | Working with the joint label projections `π^α π^β π^γ` of three permutation representations whose label projections commute: the orthogonal resolution, Hermiticity of its members, and functions of one label as functions of that representation, instead of nesting `IsOrthogonalResolution.prod` and `prod_hom_fst/snd` | `QICLean/Representation/Permutation/SchurSurprisal.lean` |
| `ManyBody.IsGapped.isLowEnergyPatch_vecMulVec`, `Matrix.trace_vecMulVec_star_mul`, `Matrix.norm_commutator_vecMulVec_le` | helper theorems | Deriving a statement on a unique gapped ground state from the one on a low-energy patch of rank `p`, with `p = 1` and width `0`, instead of a second proof | `QICLean/ManyBody/Hamiltonian/GroundPatch.lean`, `QICLean/Analysis/Exponential/AlmostInvariantProjection.lean` |
| `Matrix.mulVec_mem_of_mem_span` | helper theorem | Showing a matrix maps the span of a set into a submodule from its values on the set, instead of a `Submodule.span_induction` with zero, add and smul cases | `QICLean/Algebra/Matrix/MatrixAux.lean` |
| `Matrix.quantumRelativeEntropy_spectral`, `Matrix.eigenvalues_mul_normSq_eq_zero_of_ker_le` | helper theorems | Writing `D(ρ‖σ)` as the double sum of `pᵢ (log pᵢ − log qⱼ) |⟨eᵢ, fⱼ⟩|²`, and dropping its terms with `qⱼ = 0` under the kernel condition, instead of expanding the two traces | `QICLean/Entropy/Relative/KleinInequality.lean`, `QICLean/Entropy/Relative/Relations.lean` |
| `Matrix.piKronecker_spectral_form` | helper theorem | Diagonalizing a product operator by the products of the eigenvectors of its factors | `QICLean/Analysis/FunctionalCalculus/FiniteKroneckerPowers.lean` |
| `ManyBody.nonempty_config_of_norm_eq_one`, `Matrix.IsHermitian.nonempty_of_spectralRestrictionMass_pos` | helper theorems | Obtaining a configuration from a unit vector, or a selected eigenvalue from a positive spectral mass, instead of an argument by contradiction | `QICLean/ManyBody/Sites/RegionState.lean`, `QICLean/Entropy/Typical/Density.lean` |
| `ManyBody.exists_norm_heisenbergEvolution_sub_le_of_radius_le`, `ManyBody.exists_norm_propagator_sub_le_of_radius`, `ManyBody.exists_norm_heisenbergAverage_sub_le_rpow` | helper theorems | Localizing the evolution, a flow or a time average for terms on balls of bounded radius whose norms about a site decay with an exponent `p > kg + 1` in the radius, up to powers of `(R + 1)^{1 + ε} / (l + 1)`, instead of a decay function of the distance, which needs `p > 2 (kg + 1)` | `QICLean/ManyBody/Dynamics/MultiscalePropagation.lean`, `QICLean/ManyBody/Hamiltonian/SpectralFlow/MultiscaleLocality.lean` |
| `Matrix.IsOperatorMonotoneOn.isOperatorConvexOn_id_mul` | helper theorem | Showing `x h(x)` is operator convex on `[0, ∞)` from operator monotonicity of `h` | `QICLean/Channel/Convexity/OperatorMonotoneDual.lean` |
| `Matrix.conjTranspose_mul_cfc_mul_of_intertwine` | helper theorem | Evaluating `Wᴴ f(Y) W = f(X)` for an isometry with `Y W = W X`, instead of block matrices or a unitary dilation | `QICLean/Channel/Convexity/OperatorConvexJensen.lean` |
| `IsStarProjection.list_prod`, `IsStarProjection.one_sub_list_prod_le` | helper theorems | Showing a product of commuting projections is a projection, or the union bound `1 - ∏ Pᵢ ≤ ∑ (1 - Pᵢ)`, instead of an induction over the factors | `QICLean/Analysis/Projection/CommutingProjectionProduct.lean` |
| `BinaryRearrangement.linearFormSum_le_of_isBinaryDecreasing` | helper theorem | Bounding `∑ x, ∏ j, f j (L j x)` over bit strings, for linear forms `L j` over `ZMod 2` and nonnegative `f j`, by the same sum for the rearrangements decreasing in the binary order, instead of a compression argument for each form | `QICLean/Algebra/Combinatorics/BinaryRearrangement.lean` |
| `ThermalSpectrum.sum_weighted_sq` | helper theorem | Writing the weighted squared deviation from one in terms of the first three power sums | `QICLean/Spectral/LowEnergy/TraceRank.lean` |
| `ManyBody.LatticeSystem.IsSmoothChain` with `.ad`, `.evolve`, `.average`, `.smul`, `.add` | definition and helper theorems | Showing that commutators, evolutions and time averages of extensive operators with quasi-local terms are again of this kind, uniformly in the system and with a fixed number of derivatives in a parameter, instead of carrying decay functions through each step | `QICLean/ManyBody/Dynamics/AlmostLocal/Chain.lean`, `QICLean/ManyBody/Dynamics/AlmostLocal/Evolution.lean`, `QICLean/ManyBody/Hamiltonian/Adiabatic/Average.lean` |
| `ManyBody.norm_conj_sub_conj_le_of_commutator` | helper theorem | Bounding the difference of two evolutions of one observable by the commutators of the evolved observable with the difference of the generators, instead of by the norm of that difference | `QICLean/ManyBody/Hamiltonian/Adiabatic/LocalTheorem.lean` |
