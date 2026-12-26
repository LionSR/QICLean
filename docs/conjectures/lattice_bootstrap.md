# Convergence of the lattice bootstrap

## Sources and the claims

* V. Kazakov, Z. Zheng, *Bootstrap for Finite N Lattice Yang-Mills Theory*, arXiv:2404.16925,
  `Finite_N_bootstrap.tex`.
  * Line 575: the convergence of the bootstrap based on Hermitian-conjugation positivity "has been
    demonstrated in several model examples".
  * Line 922: "It is generally believed that merely imposing Hermitian conjugation positivity
    ensures the convergence of the bootstrap procedure."
  * Line 581, on `m`-trace positivity (Eq. `eq: HerPos`): "Intuitively, it appears sufficient to
    consider m=N-1 for the SU(N) matrix model [...] Further numerical analysis of the SU(N) toy
    model (`eq: onematrixsun`) indicates that the imposition of N-traces positivity conditions does
    not introduce additional constraints beyond those imposed by (N-1)-traces positivity conditions.
    A more systematic exploration of this truncation phenomenon remains an open question."
* arXiv:2502.14421 (SU(3)), line 2566: "A fundamental question is how the convergence properties
  evolve as more paths and loops are included."

Literature check (2026-12-25): no convergence theorem for the lattice gauge bootstrap was found.
Recent papers (2502.14421 in JHEP 12 (2025) 033, 2601.04316, 2404.17071, 2612.35624) report
numerical convergence or rigorous bounds at fixed truncation only.

## The (N-1)-trace truncation for the one-matrix model `Z = ∫ dU exp((N/λ)(tr U + tr U†))`

Setting: a real linear functional `ω` on the class functions of `SU(N)`. This builds in every
trace identity. `ω` satisfies `ω(1) = 1` and the multi-trace loop equations of the source
(Eq. `eq: su3toyloopeq`, checked against Weyl-integration quadrature to 1e-16) whose terms have
degree at most `2Λ`. The `m`-trace positivity at truncation `Λ` is
`[ω(Tr U^{a₁-b₁} ⋯ Tr U^{a_m-b_m})] ⪰ 0` over `|a₁| + ⋯ + |a_m| ≤ Λ`, with `Tr = tr/N`.

**SU(2): N-trace positivity is implied by (N-1)-trace positivity (proof).** The 1-trace matrix is
the Toeplitz matrix of the numbers `ω(Tr U^k) = ω(cos kθ)`, `|k| ≤ 2Λ`. By the
Carathéodory–Toeplitz theorem, a positive semidefinite Toeplitz matrix is the moment matrix of a
positive measure on the circle. The 2-trace matrix has entries
`ω(cos(pθ) cos(qθ)) = ½ ω(cos((p+q)θ) + cos((p-q)θ))` with `|p| + |q| ≤ 2Λ`. It is therefore the
average, over that measure, of the Hadamard product of two positive semidefinite kernels, hence
positive semidefinite. Numerically the bounds coincide for `Λ = 1, 2, 3` and `λ = 1, 2, 4`.

**SU(3): the claim fails at the same truncation (exact counterexample; arithmetic checked in Lean,
`QICLean/Analysis/Order/BootstrapTraceCounterexample.lean`).** For `Λ = 1`, `λ = 1`, the loop
equations leave two free parameters, as the source states. The functional with
`⟨Tr U⟩ = 3/4` (free parameters `3/20`, `3/5` in the notation of the script) has a 2-trace
matrix that is exactly positive semidefinite:

```
[[1, 13/30, 3/4, 7/10, 3/5], [13/30, 1, 3/4, 3/5, 7/10], [3/4, 3/4, 1, 3/4, 3/4],
 [7/10, 3/5, 3/4, 1, 13/30], [3/5, 7/10, 3/4, 13/30, 1]]
```

Its 3-trace matrix,

```
[[1, 13/30, 13/30, 3/4, 7/10, 7/10, 3/5], [13/30, 1, 13/30, 3/4, 7/10, 3/5, 7/10],
 [13/30, 13/30, 1, 3/4, 3/5, 7/10, 7/10], [3/4, 3/4, 3/4, 1, 3/4, 3/4, 3/4],
 [7/10, 7/10, 3/5, 3/4, 1, 13/30, 13/30], [7/10, 3/5, 7/10, 3/4, 13/30, 1, 13/30],
 [3/5, 7/10, 7/10, 3/4, 13/30, 13/30, 1]]
```

has `vᵀ G v = -156816/1176125` for a rational `v`. The bounds on `⟨Tr U⟩` differ too
(SDP, Clarabel):

| Λ | λ | (N-1)-trace bounds | N-trace bounds | exact |
|---|---|---|---|---|
| 1 | 1 | [0, 0.8352] | [0, 0.8052] | 0.7818 |
| 1 | 2 | [0, 0.6971] | [0, 0.6460] | 0.5804 |
| 1 | 4 | [0, 0.4950] | [0, 0.4274] | 0.3173 |
| 2 | 1 | [0.7604, 0.7837] | [0.7617, 0.7826] | 0.7818 |
| 2 | 2 | [0.5493, 0.5913] | [0.5511, 0.5874] | 0.5804 |
| 2 | 4 | [0.3060, 0.3295] | [0.3068, 0.3252] | 0.3173 |
| 3 | 1 | [0.78138, 0.78189] | [0.78140, 0.78188] | 0.7818 |

So for SU(3), at a fixed truncation, 3-trace positivity is not implied by 2-trace positivity
and the loop equations. The truncation convention is the source's own: its example
`eq: toypossu3` (2404.16925, lines 584–600) is exactly the 2-trace matrix at `Λ = 1` used here.
Script: `lattice_bootstrap_traces.py` (argument `2` or `3`).

What this means: the sentence of the source is a remark on a numerical observation, and it is not
true at fixed truncation. The gap closes quickly as the level grows: it is about `10⁻⁵` at `Λ = 3`.

An independent check by the coordinating session reproduced the `Λ = 1` numbers. It also found
that four-trace positivity improves the upper bound further (`λ = 1`: 0.835225, 0.805192, 0.795334
for 2, 3, 4 traces; `λ = 2`: 0.628667 with four traces; `λ = 3`: 0.500000), while six traces give
the same as four. So at a fixed level the number of traces that saturates the bound is not `N`
either. Why it saturates at four is open.

For contrast, single-trace positivity alone (operators `U^k_{ab}`, `|k| ≤ Λ`) already converges in
this one-matrix model. The SU(3) bounds on `⟨Tr U⟩` at `λ = 1` for `Λ = 1, …, 5` are
`[-1, 1]`, `[0.0420, 0.7880]`, `[0.7676, 0.7826]`, `[0.78140, 0.78185]`, `[0.78175, 0.78185]`
(exact 0.781848). The multi-trace conditions sharpen each level but are not needed in the limit
here.

## Convergence of the hierarchy: statement and proof on paper

This makes precise the belief of 2404.16925, line 922, for the full Hermitian-positivity
hierarchy, and proves it by the standard argument for moment hierarchies (Lasserre;
Schmüdgen, *The Moment Problem*, 2017, Ch. 12). It is not a new idea, only the application.

**Setting.** `G = U(N)` or `SU(N)`, with Lie algebra `𝔤`. `E` is a countable, locally finite
set of edges with vertex set `V`, and `K = G^E` with the product topology, which is compact and
metrizable. The gauge group `G^V` acts by `U_e ↦ g_{s(e)} U_e g_{t(e)}^{-1}`. `A` is the
algebra of complex polynomial functions on `K` in finitely many entries of the `U_e` and
`U_e†`. `avg : A → A` is the average over the gauge group of finitely many vertices; it preserves
degree and support up to the neighbouring edges. The action is
`S = ∑_{X} S_X`, a sum of real gauge-invariant polynomials on finite sets of edges, with every
edge in finitely many `X` (finite range). Fix finite sets `E₁ ⊆ E₂ ⊆ ⋯` with union `E`, and let
`A_n` be the polynomials of degree at most `2n` in the edges of `E_n`.

**Hierarchy at level `n`.** `H_n` is the set of real linear functionals `ω` on the
gauge-invariant elements of `A_n`, extended to all of `A_n` by `ω ∘ avg`, such that:

1. `ω(1) = 1`;
2. `ω(avg(X_e f + f X_e S)) = 0` for every edge `e ∈ E_n`, every `X ∈ 𝔤` acting as the
   left-invariant derivative in `U_e`, and every `f` for which the argument lies in `A_n`
   (Schwinger–Dyson);
3. `ω(avg |p|²) ≥ 0` for every `p ∈ A` of degree at most `n` in the edges of `E_n` (Hermitian
   positivity). Equivalently, `ω(tr P†P) ≥ 0` for every gauge-covariant tensor `P`. This
   contains the `m`-trace conditions `eq: HerPos` of the source.

For a gauge-invariant `W ∈ A` (a Wilson loop, say) let `I_n(W) = {ω(W) : ω ∈ H_n}`.

**Theorem.** Each `I_n(W)` is a compact interval, `I_{n+1}(W) ⊆ I_n(W)` once `W ∈ A_n`, and
`⋂_n I_n(W) = { E_μ W : μ a gauge-invariant Gibbs (DLR) measure for e^{S} ∏ dU_e }`. This set
is a compact interval `[min, max]`. In particular the bounds converge to the exact value if and only
if all gauge-invariant Gibbs measures give `W` the same expectation. This always happens on a
finite lattice.

**Proof.**

1. *Uniform bound.* Every row of `U_e` satisfies `∑_j |U_{e,ij}|² = 1` on `K`. For a monomial `m`
   of degree at most `n - 1` and a matrix entry `x = U_{e,ij}`, the function
   `|m|² - |x m|² = ∑_{j' ≠ j} |U_{e,ij'} m|²` is a sum of squares of degree at most `n`. So
   `ω(avg|x m|²) ≤ ω(avg|m|²)`, and by induction `ω(avg|m|²) ≤ 1` for all monomials of degree
   at most `n`. By Cauchy–Schwarz for the positive form `(p, q) ↦ ω(avg(p̄ q))`, we get
   `|ω(avg m)| ≤ 1` for every monomial of degree at most `2n`. The bound does not depend on `n`.
2. *Compactness.* `H_n` is a closed bounded convex subset of a finite-dimensional space, so
   `I_n(W)` is a compact interval. Restricting from `A_{n+1}` to `A_n` maps `H_{n+1}` into `H_n`,
   because the conditions at level `n` are among those at level `n + 1`. Hence the `I_n` decrease.
3. *Limit.* Let `x ∈ ⋂ I_n(W)` and choose `ω_n ∈ H_n` with `ω_n(W) = x`. The monomials form a
   countable set, so by step 1 and a diagonal argument a subsequence converges on every
   monomial. The limit `ω` is a gauge-invariant state on `A`: linear, `ω(1) = 1`, `ω(|p|²) ≥ 0`
   for all `p`, and satisfying every Schwinger–Dyson equation.
4. *Measure.* In `A` the quadratic module of sums of squares is Archimedean, since
   `1 - |U_{e,ij}|² = ∑_{j' ≠ j} |U_{e,ij'}|²`, and its positivity set is `K`. By the Archimedean
   representation theorem (Schmüdgen 2017, Thm. 12.36 or Cor. 12.47; equivalently by the GNS
   construction followed by Gelfand duality), `ω(p) = ∫ p dμ` for a unique Radon probability
   measure `μ` on `K`. It is gauge invariant because `ω` is.
5. *DLR.* Fix an edge `e`. Every function `f(U_e) h(U_{E∖e})`, with `f, h` polynomials, satisfies
   `∫ (X f + f X S) h dμ = 0`. Polynomials are dense in `C(G^{E∖e})`, so for `μ`-almost every
   outer configuration the conditional law `ν` of `U_e` satisfies `∫ (X f + f X S) dν = 0` for
   all polynomials `f`, hence for all smooth `f`. Then the distribution `e^{-S} ν` is annihilated
   by every left-invariant vector field, so it is a constant multiple of Haar measure, because
   `G` is connected. Hence `ν ∝ e^{S} dU_e`, which is the DLR condition for single edges. That
   suffices because the specification is a product of single-edge kernels. So `μ` is a Gibbs
   measure, and `x = ω(W) = E_μ W`.
6. *Converse.* Every gauge-invariant Gibbs measure satisfies 1–3 at every level, by integration
   by parts with respect to Haar measure on each edge. Its expectation of `W` therefore lies in
   every `I_n(W)`. The set of such measures is convex and weak-* compact, so the set of values
   is a compact interval.

**Remarks.**
* *Which operators are needed.* Fix a base vertex `x` and gauge-fix on a spanning tree. The
  gauge-invariant polynomials are then the polynomials in the holonomies `U_γ` of a set of
  generating loops based at `x` that are invariant under simultaneous conjugation. For such
  `p`, decompose `p` into isotypic components under conjugation. Then `avg |p|²` is a sum
  `∑_ρ d_ρ⁻¹ tr(P_ρ† P_ρ)`, where `P_ρ` runs over covariant tensors in the irreducible
  representations `ρ` of `G` with trivial central character. Each such `ρ` lies in
  `End(V^{⊗m}) = (V ⊗ V*)^{⊗m}` for some `m`. Hence condition 3 is equivalent to the `m`-index
  conditions `eq: HerPos` of the source **for all `m`**, with `O_i` open lines based at `x` and
  coefficients that are polynomials in Wilson loops. The theorem holds for this hierarchy.
* *Single-trace operators (`m = 1`).* These are `O = ∑ c_C U_C` over lines based at `x`, the
  practice of the source for lattice YM. Their positivity controls only the trivial and adjoint
  isotypic parts. Whether, together with all Schwinger–Dyson equations and trace identities, they
  still force a measure in the limit is **open**. In the SU(3) one-matrix model they do
  numerically: the bounds above converge with single-trace positivity alone. No counterexample in a
  system with two or more independent holonomies was attempted.
* *Bounded `m` is not enough at fixed level.* At level 1, positivity with 3 and with 4 index pairs
  strictly sharpens the bound obtained with 2 (SU(3), above). So the number of traces needed at
  fixed level exceeds `N - 1`, and also exceeds `N`.
* *Reflection positivity and symmetries.* Adding constraints that hold for the Gibbs measures of
  interest keeps the argument. If reflection positivity and lattice symmetries are imposed at every
  level, the intervals decrease to the range of `E_μ W` over the gauge-invariant Gibbs measures
  that are reflection positive and symmetric. Step 6 then applies to those measures only.
* For `W` a Wilson loop, the gauge-invariant polynomials are spanned by products of Wilson loops
  (first fundamental theorem of invariant theory for `U(N)`, `SU(N)`; Procesi). This is needed
  only to phrase the hierarchy in loop variables, not for the proof.

**Finite lattice: an elementary proof with a rate** (proposed by the coordinating session,
checked here). On a finite edge set the boundedness of step 1 and the Schwinger–Dyson equations
already determine `ω`; positivity is used for nothing else. Let `ν` be the `ℓ¹` norm of the
coefficients of a polynomial in `U_ij`, `conj U_ij`, so `|ω(p)| ≤ ν(p)` and `ν(pq) ≤ ν(p)ν(q)`.
Put `ω'(f) = ∑_k (-1)^k/k! ω(f S^k)`. Schwinger–Dyson for `S^k f` telescopes to `ω'(X f) = 0`
for every left-invariant `X`. The polynomials of degree at most `m` form a finite-dimensional
space stable under translations. So `ω'(f ∘ R_{exp tX})` is constant in `t`, and since `exp` is
onto for `U(N)`, `SU(N)`, `ω'` is translation invariant. Averaging over Haar measure edge by edge
gives `ω'(f) = ω'(1) ∫ f`, and inverting the weight gives `ω(f) = ∫ f e^S / ∫ e^S`. At level `n`
the series is cut at `K ≈ 2n / deg S`, and the width of the interval is at most
`C_f e^{2ν(S)} ν(S)^K / K!`: faster than exponential, for every coupling, but not uniform in the
volume.

**Lean status.**
* Formalized, as general algebra in QICLean:
  * the truncated telescoping `SchwingerDyson.truncatedWeight_derivation`: for a derivation `D` of
    a commutative algebra, `ω'_K(D f) = -(-1)^K/K! ω(S^K f DS)` whenever the Schwinger–Dyson
    equations hold for `S^k f`, `k ≤ K`
    (`QICLean/Algebra/Module/SchwingerDysonTelescoping.lean`);
  * the inversion `SchwingerDyson.sum_truncatedWeight_mul_pow`, with the exact remainder of
    total order above `K`;
  * the rate `SchwingerDyson.norm_truncatedWeight_derivation_le`: the boundary term is at most
    `ν(S)^K/K! · ν(f DS)` for any nonnegative submultiplicative bound `ν`
    (`QICLean/Analysis/Norm/SchwingerDysonRate.lean`).
  * `exp` onto `U(N)` and `SU(N)`: `Matrix.exists_skewHermitian_exp_eq`,
    `Matrix.exists_skewHermitian_trace_zero_exp_eq`
    (`QICLean/Spectral/Eigenvalue/UnitaryLogarithm.lean`).
  * Haar averaging: `HaarInvariant.eq_smul_integral` (a translation-invariant functional on a
    finite-dimensional translation-stable space of continuous functions on a compact group is
    `φ(1)·∫ f dμ`), and `HaarInvariant.eq_smul_integral_of_derivations` (the same conclusion
    when the functional annihilates the derivatives along one-parameter subgroups covering the
    group, as `exp` gives for `U(N)` and `SU(N)`)
    (`QICLean/Analysis/Topology/HaarInvariantFunctional.lean`).
  * The full weight `ω' f = ∑ₖ (-1)^k/k! ω(f S^k)`: it converges, vanishes on derivatives
    (`SchwingerDyson.weight_derivation`), and inverts, `ω f = ∑ₖ ω'(f S^k)/k!`
    (`SchwingerDyson.eq_tsum_weight`) (`QICLean/Analysis/Norm/SchwingerDysonRate.lean`).
  * Polynomial functions in the matrix coefficients of a representation and their conjugates,
    of bounded degree (finite-dimensional) and in all, with the derivative along a
    one-parameter subgroup as a derivation (`MatrixCoefficient.derivation`,
    `QICLean/Analysis/Calculus/MatrixCoefficientDerivation.lean`).
  * **One link, any compact group:** `SchwingerDyson.eq_gibbs`
    (`QICLean/Analysis/Norm/SchwingerDysonGibbs.lean`). A linear functional `ω`, `ω 1 = 1`, on
    the polynomial functions of a continuous representation of a compact group, bounded by a
    nonnegative submultiplicative `ν`, satisfying `ω(Dg + g DS) = 0` for the derivatives along
    one-parameter subgroups that generate the group, satisfies `∫ e^S ≠ 0` and
    `ω f = ∫ f e^S / ∫ e^S`.
  * **Finite lattice, `U(N)` links:** `SchwingerDyson.eq_gibbs_unitaryLattice`
    (`QICLean/Probability/Haar/SchwingerDysonLattice.lean`). The configuration space is
    `E → U(N)` with the product of Haar measures. The links are one block-diagonal
    representation, and the variations `U_e ↦ U_e e^{εX}` for every link `e` and
    skew-Hermitian `X` give the derivations. Standard axioms only.
  * **Finite lattice, `SU(N)` links:** `SchwingerDyson.eq_gibbs_specialUnitaryLattice` (same
    file), with traceless skew-Hermitian `X`. The compact-group and Haar instances for `SU(N)`
    are in `QICLean/Probability/Haar/UnitaryHaar.lean`; `det e^X = e^{tr X}` for skew-Hermitian
    `X` is `Matrix.det_exp_of_conjTranspose_eq_neg`.
  * **Gauge-invariant functionals, `U(N)` links:**
    `SchwingerDyson.eq_gibbs_unitaryLattice_gaugeInvariant` (same file). Here `ω` is defined only
    on the gauge-invariant polynomial functions, with `‖ω(f S^k)‖ ≤ C_f R^k`. It satisfies the
    Schwinger–Dyson equations averaged over gauge transformations,
    `ω(P(D g + g DS)) = 0` for every link variation `D` and polynomial function `g`. The
    conclusion is that `ω` is the Gibbs state on the invariant functions.
    * The gauge average `P` is a conditional expectation:
      `GroupAverage.conditionalExpectation`, `QICLean/Analysis/Norm/GroupAverage.lean`.
    * It is defined for any compact group acting by `ρ(x·h) = M₁(h) ρ(x) M₂(h)`.
    * The abstract step is `SchwingerDyson.eq_gibbs_of_conditionalExpectation`.
  * **Convergence of the levels** (the word "convergence" of the source):
    * `SchwingerDyson.tendsto_gibbs` (`QICLean/Analysis/Norm/SchwingerDysonLimit.lean`). Hypotheses:
      * `ω_k 1 = 1`;
      * the Schwinger–Dyson equations for `g` of degree `≤ k`;
      * `|ω_k m| ≤ 1` for every monomial `m` in the entries and their conjugates and all large
        `k`.

      Conclusion: `ω_k f → ∫ f e^S / ∫ e^S` for every polynomial function `f`.

      Proof: take the limit along an arbitrary ultrafilter. It exists by compactness, since
      `|ω_k a|` is at most the ℓ¹ norm of the coefficients of `a` in monomials
      (`MatrixCoefficient.HasL1Rep`). It is linear, satisfies all the equations and has the
      growth bound, so `eq_gibbs` identifies it.
    * `MatrixCoefficient.norm_apply_le_one_of_nonneg`
      (`QICLean/Analysis/Norm/SchwingerDysonPositivity.lean`). For a unitary representation,
      Hermitian-conjugation positivity `ω(p̄ p) ≥ 0` for `deg p ≤ k`, together with `ω 1 = 1`,
      gives `|ω m| ≤ 1` for monomials of degree `≤ 2k`. Two steps:
      * the rows of a unitary are unit vectors, so `ω(|p|²)` does not grow when a factor is
        removed;
      * Cauchy–Schwarz, in the form `2|ω(p̄q)| ≤ ω(p̄p) + ω(q̄q)`.
    * Hence `SchwingerDyson.tendsto_gibbs_of_nonneg` and its version with a projection onto a
      subalgebra, `tendsto_gibbs_of_nonneg_of_projection`.
    * On the lattice (`QICLean/Probability/Haar/SchwingerDysonLattice.lean`):
      * `tendsto_gibbs_unitaryLattice` and `tendsto_gibbs_specialUnitaryLattice`;
      * the gauge-invariant versions `tendsto_gibbs_unitaryLattice_gaugeInvariant` and
        `tendsto_gibbs_specialUnitaryLattice_gaugeInvariant`. In these, `ω_k` lives on the
        gauge-invariant functions, with `ω_k(P(p̄ p)) ≥ 0` and `ω_k(P(Dg + g DS)) = 0` at level
        `k`. The SU(N) gauge-invariant theorem is the source's own setting.
    * Standard axioms only.

    This proves, on finite lattices, the sentence after eq. 2.11 of the source: "It is generally
    believed that merely imposing Hermitian conjugation positivity ensures the convergence of
    the bootstrap procedure". Two qualifications:
    * The positivity is imposed on `P(p̄ p)` for every polynomial `p` of degree `≤ k`, not only
      for gauge-invariant `p`. In the source's language this is the hierarchy with open lines
      of all index types (the `m`-index structure of the Remarks above). Whether single-trace
      positivity suffices remains open.
    * The averaged equations `ω(P(Dg + gDS)) = 0` must be identified with the loop equations.
* Not yet formalized:
  * The identification of the span of the averaged equations `ω(P(Dg + gDS)) = 0` with the
    span of the loop equations of the source. This is the first fundamental theorem of invariant
    theory, on paper only. Also on paper: Wilson loops span the invariant polynomial functions.
  * The rate at finite level `K` as one statement for the lattice. The ingredient
    `SchwingerDyson.norm_truncatedWeight_derivation_le` is proved.
  * The converse, "a bounded solution exists iff `Z ≠ 0`": the Gibbs functional satisfies the
    growth bound and, by integration by parts, the equations. Paper only.

## Reflection positivity alone (torus)

**In Lean.** Standard axioms only.
* `ReflectionBound.norm_le_one` (`QICLean/Analysis/Norm/ReflectionPositivityBound.lean`). This is
  the combinatorial core, on exponent vectors. Its hypotheses are reflection positivity on
  combinations of two monomials, the row identity for links in the fixed planes, and an abstract
  geometry of reflections and planes. The proof chooses, among the maximizers, one with the most
  empty planes summed over all directions. One potential replaces the two-stage argument (3)–(4)
  below, since a reflection in direction `ν` keeps the empty planes of the other directions.
* `ReflectionTorus.geometry` (`QICLean/Analysis/Norm/ReflectionTorus.lean`) checks this geometry
  on the torus `(ℤ_{2h})^D` with `D ≥ 2`, including the reversal of `ν`-links.
* `ReflectionTorus.norm_monomial_le_one` and `eventually_norm_le_one`
  (`QICLean/Analysis/Norm/ReflectionPositivityMonomial.lean`). The hypothesis is the function-level
  statement `ω(Θ F · F) ≥ 0` for every combination `F` of monomials of the closed half `Λ₊` with
  degree `≤ k` on every link, where `ΘF(x) = conj(F(θx))`. The file proves `Θ X^a = X^{a∘σ}` and
  the row identity.
* On the lattice:
  * `SchwingerDyson.tendsto_gibbs_torus_of_reflection`: `U(N)` links, all polynomial functions.
  * `SchwingerDyson.tendsto_gibbs_torus_of_reflection_gaugeInvariant`: `SU(N)` links, functionals
    on gauge-invariant functions, with `ω_k(P(Θ F · F)) ≥ 0` and the averaged equations. This is
    the source's setting.
  * In both, the Schwinger–Dyson equations and site-reflection positivity at level `k` give
    convergence to the Gibbs state, with no Hermitian-conjugation positivity.
* Credit: the maximizer argument is the chessboard estimate.

**On paper.**

The source says, after eq. 2.11: "The convergence of the bootstrap based on the reflection
positivity is also non-conclusive". On a torus the monomial bound, and hence convergence, follows
from site-reflection positivity alone, together with the loop equations. This was proposed by the
coordinating session and checked here.

**Setting.**
* The lattice is the torus `(ℤ_L)^D` with `L` even and `D ≥ 2`; `U_e ∈ U(N)` or `SU(N)`.
* For each direction `ν` and each `p`, θ is the site reflection in the planes `x_ν = p` and
  `x_ν = p + L/2`. `Λ₊` is one closed half between them.
* `Θ` is antilinear and multiplicative. It sends `U_e` for a link in a fixed plane to
  `conj(U_e)`, and a link of `Λ₊` to the reflected link, with the orientation reversed for
  `ν`-links: `conj(U^†) = Uᵀ`. So it maps monomials to monomials, keeping the degree on each
  link.
* Hypothesis: `ω(ΘF · F) ≥ 0` for polynomials `F` in the links of `Λ₊`, up to the level.

**Claim.** `|ω(m)| ≤ 1` for every monomial `m` of degree `≤ d` on each link, once the level
reaches the total degree `d · |links|`.

**Proof.**
1. *Factors in the fixed planes can be deleted.* For a plane link `e`, `θe = e` and
   `Θ(U_{e,ij}) = conj(U_{e,ij})`. So `Σ_j ω(Θ(U_{e,ij}F) · U_{e,ij}F) = ω(ΘF · F)`, with every
   term `≥ 0`. Hence `ω(Θ(uF) · uF) ≤ ω(ΘF · F)` for every entry `u`, and the same holds for
   conjugate entries.
2. *Maximizers.* Let `M = max |ω(m)|` over the finite set of monomials of degree `≤ d` on each
   link; `M ≥ ω(1) = 1`. Let `m` be a maximizer.
   * A site plane contains no `ν`-link. So `m = m₋ · m₊ · m₀`, with `m₀` the factors in the fixed
     planes and `m₋`, `m₊` in the open halves. Put `F = Θ⁻¹ m₋` and `G = m₊ m₀`.
   * The form `(A, B) ↦ ω(ΘA · B)` is Hermitian (positivity on `A + B` and `A + iB`). By
     Cauchy–Schwarz and step 1:
     `M² ≤ ω(ΘF·F) · ω(ΘG'·G') ≤ M²`, with `G' = m₊`.
     Both `ΘF·F` and `ΘG'·G'` are again monomials of degree `≤ d` on each link. Hence both are
     maximizers.
3. *Empty planes.* Let `E(m)` be the set of `t` such that `m` has no factor on links in the plane
   `x_ν = t`, and choose a maximizer with `|E|` maximal. Then
   `|E(ΘF·F)| + |E(ΘG'·G')| ≥ 2|E| - 2|E ∩ {p, p + L/2}| + 4`.
   Maximality forces `p, p + L/2 ∈ E`. Since `p` is arbitrary, only `ν`-links remain.
4. *Second direction.* Repeat in a direction `ν' ≠ ν`, among the maximizers with only `ν`-links.
   This class is preserved by the reflections, and `ν`-links lie in the planes `x_ν' = t`. So
   `m = 1` and `M = 1`.

With the convergence theorem above (whose positivity enters only through the monomial bound),
the levels of the bootstrap with loop equations and site-reflection positivity converge on the
torus.

**What is used, and what this does not contradict.**
* The torus, `L` even (so that `p + L/2` is a site plane), `D ≥ 2`, and levels growing with
  `d · |links|` are all used.
* The source's remark concerns `N = ∞`, an infinite lattice and a fixed level.
* The source imposes three reflection positivities: "site-reflection, link-reflection, and
  diagonal-reflection" (`.tex` lines 622–625; table at line 705; line 797: "four types of
  positivity conditions are imposed, three of which are reflection positivities"). Site
  reflection alone, used here, is one of them. The sentence answered is at line 924. Lines
  625–655 define the inner product.
* For a functional on gauge-invariant polynomials the hypothesis is `ω(P(ΘF · F)) ≥ 0` for `F`
  in the half `Λ₊`. This is what the source imposes for open Wilson lines ending in the plane.
  Averaging over the gauge transformations at interior sites of the two halves acts on `F` and
  `ΘF` separately. Averaging over the sites in the fixed planes contracts the open ends of `F`
  with those of `ΘF`, which gives the sum over the components of the source's inner product.

**Prior work.**
* The maximizer argument is the standard proof of the chessboard estimate: Fröhlich, Israel,
  Lieb and Simon (1978), and Fröhlich and Lieb (1978).
* For gauge fields with site reflections: Osterwalder and Seiler (1978), and Seiler, Lecture Notes
  in Physics 159.
* The new point is that the argument uses positivity only on a finite class of monomials, so it
  applies at a finite level, without a state.
* No convergence statement was found in the bootstrap literature: Kazakov–Zheng
  arXiv:2203.11360 and arXiv:2404.16925, and the SU(3) paper arXiv:2502.14421.

**What could replace positivity.** Positivity enters only through `|ω(f S^k)| ≤ C_f R^k`. Any
condition that gives an exponential bound on the monomials would do, for example a direct
constraint `|ω(m)| ≤ 1` on monomials. Such a constraint is linear in `ω`, so it is an LP
constraint, much cheaper than an SDP block. It suffices for convergence on a finite lattice.

* For infinite lattices, steps 4–5 of the first proof would need an Archimedean representation
  theorem and the uniqueness of left-invariant distributions. Neither is in Mathlib; this part
  stays on paper.

## Averaged Schwinger–Dyson equations and loop equations (paper)

The Lean theorems impose `ω(P(D_{e,X} g + g D_{e,X} S)) = 0` for every link `e`, generator `X`
and polynomial `g`. The two directions relating these to the loop equations differ in difficulty:

* **Loop equations lie in this span (short).** Take a loop through `e`, `W = tr(U_e A)` with `A`
  the open line from `t(e)` back to `s(e)`, and let `g_a = tr(T_a U_e A)` for an orthonormal basis
  `T_a` of the Lie algebra. The loop equation of the source (eqs. 2.4–2.6) is
  `Σ_a ω(D_{e,T_a} g_a + g_a D_{e,T_a} S) = 0`. The sum over `a` is the Casimir contraction. It is
  gauge invariant, so `P` fixes it, and the loop equation is the sum over `a` of averaged
  equations.
* **The span is spanned by loop equations (needs the first fundamental theorem).** For an
  arbitrary polynomial `g`, `P(D g + g DS)` is an invariant polynomial. To write it as a
  combination of loop equations one needs that invariant polynomials of the links are spanned by
  products of Wilson loops, and that averaging the covariant pieces produces only Casimir
  contractions. This is the first fundamental theorem of invariant theory for `U(N)` / `SU(N)`.
  Its tensor form is in the library: `Matrix.mem_span_matching`
  (`QICLean/Representation/SpecialUnitary/Matching.lean`) for equal numbers of factors, and
  `QICLean/Representation/SpecialUnitary/Junction.lean` for the determinants. What is missing is
  the translation from polynomials in the links to tensors, and from matchings to Wilson loops on
  the lattice. That is a substantial formalization, not done here.
  For `SU(N)` it includes the ε-tensor invariants: baryonic loops, or equivalently the trace
  relations from `det U = 1`. It is not in Mathlib, so this direction stays on paper.

## Is `m = 1` positivity enough? (paper)

**With polynomial-in-loop coefficients: yes, on a finite lattice.**

*Setting.* Positivity at `m = 1` with polynomial-in-loop coefficients means
`ω(tr(O†O)) ≥ 0` for `O = Σ_i q_i L_i`. Here the `L_i` are open lines based at a site `x`, and
the `q_i` are polynomials in Wilson loops.

*The bound.*
1. With `O = q·1`: `N ω(|q|²) ≥ 0`, so `ω` is positive on polynomials in loops.
2. For a loop `W = tr L` based at `x`, put `M = L - (tr L / N)·1`. Then
   `N² - |W|² = N tr(M†M)`, because `tr(L†L) = N` for a unitary word. With `O = qM`, which is
   allowed:
   `ω((N² - |W|²)|q|²) = N ω(tr((qM)†(qM))) ≥ 0`.
3. By induction on the number of traces, `ω(|W_1 ⋯ W_l|²) ≤ N^{2l}`.
4. Write a product of traces as `p̄ q` with `p`, `q` products of traces; `p̄` is again a product of
   traces, of the reversed loops. Cauchy–Schwarz gives `|ω(W_1 ⋯ W_l)| ≤ N^l`.

*Convergence.* `N^l` is exponential in the degree. Run the ultrafilter argument of
`SchwingerDyson.tendsto_gibbs` on the invariant algebra, with ℓ¹ norms in products of traces;
these are submultiplicative. Then `eq_gibbs_of_conditionalExpectation` identifies the limit.

*What is used.* That products of traces span the invariant algebra is again the first fundamental
theorem. The bound itself uses only `m = 1` positivity.

**Constant coefficients only (pure single trace): yes for `U(1)` and `SU(2)`, open for
`N ≥ 3`.**

* `U(1)`: a product of traces is a single trace, so single-trace positivity is full positivity.
* `SU(2)`: for `B ∈ SU(2)`, `B + B⁻¹ = tr(B)·1`. With the trace relations imposed this gives
  `tr A · tr B = tr(AB) + tr(AB⁻¹)`.
  1. By induction on the number of traces, a product of `l` traces is a sum of `2^{l-1}` single
     traces, each with total length at most the sum of the lengths.
  2. Single-trace positivity with `O = L` and `O = 1` gives `|ω(tr L)| ≤ N = 2`, since
     `tr(L†L) = 2`.
  3. Hence `|ω(W_1 ⋯ W_l)| ≤ 2^l`. This is exponential in the degree, so the convergence argument
     applies: pure `m = 1` positivity with the `SU(2)` trace relations converges on a finite
     lattice.
* `SU(N)`, `N ≥ 3`: open. For `N ≥ 3`, positivity of `ω(tr(O†O))` for
`O = Σ c_i L_i` with constant `c_i` bounds single traces, `|ω(tr L)| ≤ N`. It says nothing
directly about products of traces, which enter only through the loop equations at finite `N`. In
the one-matrix model the single-trace bootstrap does converge numerically (the table above), but
neither a proof nor a counterexample is known.

## The `ℤ₂` gauge bootstrap of arXiv:2404.17071 on a finite torus (Lean)

**Source.** Li–Zhou, arXiv:2404.17071. The source's bootstrap has three constraint families:

- the link-flip equations (eq. `flipeq`, tex line 381);
- square positivity (eq. `sqmatrix`, line 459);
- reflection positivity.

The convergence expectation is at line 1000.

**Proved in Lean** (standard axioms only; `QICLean/Probability/Gibbs/`):

- `FlipEquations.eq_smul_gibbs`, `eq_smul_gibbs_of_mulUpdate`: on a finite configuration space, a
  linear functional satisfying the flip equations of moves that connect all configurations is
  `ω 1` times the Gibbs expectation. For a finite group, the moves multiply one link by a group
  element. This is the finite-group counterpart of the one-parameter-subgroup engine
  `SchwingerDyson.eq_gibbs_unitaryLattice`.
- `Z2Gauge.weight_flip`: the source's flip factor, `weight(flip_ℓ σ)/weight(σ) = exp(−2J σ_ℓ w_ℓ)`,
  with the staple sum `w_ℓ` over `±ν` exactly as in the source, for `L ≥ 2`.
- `Z2Gauge.mem_span_wilsonLoops_of_isGaugeInvariant`: the Wilson loops of closed paths of length at
  most `|links|(2DL+1)` span all gauge-invariant functions.
- `Z2Gauge.IsLoopSolution`, `IsSquarePositive`, `IsBootstrapFeasible`: the source's bootstrap at
  cutoff `n` (flip equations and square positivity, without reflection positivity).
- `Z2Gauge.isBootstrapFeasible_gibbs`: the Gibbs state is feasible at every cutoff.
- `Z2Gauge.eq_gibbs_of_isLoopSolution`, `bootstrap_exact`: from `n ≥ |links|(2DL+1)` on, every
  feasible point is the Gibbs state, so the two-sided bounds are exact. Positivity is not used.

**Scope restriction.** Documented in `docs/paper-gaps/lz24_z2_bootstrap_finite_torus.tex`.

- The result holds on a finite torus, not in infinite volume.
- The cutoff `D L^D (2DL+1)` grows with the volume: 312 for `D = 3`, `L = 2`, against the source's
  `L_max = 12, 16`.
- No rate is proved, and no statement uniform in `L`.
- Reflection positivity is dropped from the constraint set. Uniqueness does not need it, but
  feasibility of the Gibbs state would then need RP of the `ℤ₂` Gibbs state on even tori, which is
  not formalized.
- The source's `χ_𝒞(σ_ℓ)` is read as the parity of the number of crossings of `ℓ`.

## Two dimensions, infinite volume: assessment (paper and numerics)

### U(1): the source's own 2D bootstrap (arXiv:2404.17071, Sec. 4.2)

**The source's system.** After temporal gauge fixing, the source's 2D system has one unknown,
`w_1`. The constraints are:

- the loop equations `w_m − w_{m−2} + (m−1) λ w_{m−1} = 0`, `w_0 = 1` (eq. `lpeq2d`);
- the Toeplitz matrix `[w_{|i−j|}]_{i,j ≤ n}` is PSD (eq. `sqmatrix2d`), with `n = L_max/4`,
  since `P^m` has length `4m`.

**Mechanism, on paper.**

1. The general solution of the recursion is `w_m = w*_m + (w_1 − w*_1) d_m`, where
   `w*_m = I_m(2/λ)/I_0(2/λ)` and `d` solves the recursion with `d_0 = 0`, `d_1 = 1`.
2. By induction `sign d_m = (−1)^{m−1}` and `|d_m| = |d_{m−2}| + (m−1)λ|d_{m−1}|`, so
   `|d_m| ≥ (m−1)! λ^{m−1}`.
3. The 2×2 principal minor of the Toeplitz matrix gives `|w_n| ≤ 1`, and also `|w*_n| ≤ 1`.
4. Hence every feasible `w_1` satisfies `|w_1 − w*_1| ≤ 2/|d_n| ≤ 2/((n−1)! λ^{n−1})`.
5. `w*` is feasible: its Toeplitz matrix is that of the Fourier coefficients of the positive
   measure `e^{(2/λ) cos θ} dθ`, and integration by parts gives the recursion.
6. Conclusion: for every fixed `λ > 0`, the two-sided bounds converge to the exact value
   superexponentially in `n`.
7. The bound is not uniform in `λ`. At weak coupling it is vacuous at the source's cutoffs: about
   4.6e3 for `λ = 0.1`, `n = 15`. It therefore does not explain the precision the source reports
   there. The source's exponential law in `L_max` concerns the maximum of the width over `λ`.
8. The identification `w*_m = I_m/I_0` is at tex line 719 (and eq. `wlthetap`). The printed
   eq. `factorize` (line 715) carries an exponent `|m_i|` on each factor that contradicts both;
   it is a misprint.
9. An independent audit (120 digits) confirms the bound, within about a factor 2, and confirms
   that the source's `L_max = 60` intervals contain the true ones.

**Numerics** (`u1_2d_bootstrap.py`, 80 digits).

- `L_max = 8` (`n = 2`): lower bound 0. This matches the source's figure ("no lower bound above
  `w_1 = 0`").
- `λ = 1`: the width is 4.6e−2 at `n = 4`, 6.5e−5 at `n = 8`, 7.3e−10 at `n = 13`, and 4.1e−12 at
  `n = 15` (`L_max = 60`). The bound `4/|d_15|` is 2.2e−11.
- The source's `L_max = 60` table shows spreads of about 1e−9. These are consistent with an SDP
  solver precision floor above the true width.

### `ℤ₂`: the full Wilson-loop bootstrap on the infinite square lattice (paper)

The source's own 2D `ℤ₂` system is just the plaquette equation, which positivity already decides
(`w_1 = tanh J`). The nontrivial question is the full bootstrap, without gauge fixing.

**Mechanism.**

1. Take a snake `S` of `s` plaquettes containing a set `A`. The span of the characters of subsets
   of `S` is closed under the flip equations of the `s − 1` internal links. In 2D,
   `σ_ℓ w_ℓ = p_P + p_Q`, so these equations involve only loops of length at most `4s`.
2. The engine (`FlipEquations.eq_smul_gibbs`, applied within each parity class of `S`) shows that
   `ω` restricted to these characters is `a ν(·|Y=+1) + b ν(·|Y=−1)`. Here `ν` is the product
   measure, `Y = ∏_S p`, `a + b = 1` and `a − b = ω(W_{∂S})`.
3. Square positivity gives `|ω(W_{∂S})| ≤ 1`, from loop length `2|∂S|`.
4. Hence `|ω(W_A) − u^{|A|}| ≤ 2|u|^{s−|A|}/(1−|u|^s)`, with `u = tanh J`.
5. Since `s` can be of order `L_max/8`, the error is exponentially small in `L_max`, uniformly in
   the volume, on the infinite lattice and on every torus.

### U(1) full loop bootstrap in 2D (not gauge-fixed)

The same snake argument needs, in place of finite-dimensionality, the truncated SD equations on
trigonometric polynomials of the snake. This is not done.

### Lean status of the 2D results

- **U(1)**, the source's own system (eqs. `lpeq2d` and `sqmatrix2d`):
  `QICLean/Probability/Gibbs/U1PlaneBootstrap.lean`. The exact moments are feasible
  (`isFeasible_wstar`), and every feasible point has
  `|w_1 − w*_1| ≤ 2/((n−1)! λ^{n−1})` (`abs_sub_wstar_le`). The reduction of the infinite 2D
  lattice to the one-plaquette law (temporal gauge, tex lines 655–671) is taken as the definition
  of `w*`.
- **`ℤ₂`, chain core:** `QICLean/Probability/Gibbs/PlaquetteChain.lean`,
  `abs_sub_tanh_pow_le`. A linear functional on functions of `n` plaquette signs with `ω 1 = 1`,
  the adjacent pair-flip equations and `|ω(∏ q)| ≤ 1` has
  `|ω(∏_A q) − tanh(J)^{|A|}| ≤ |tanh J|^{n−|A|}/(1 − |tanh J|^n)`.
  - The engine gives constancy of the density on parity classes
    (`FlipEquations.single_div_eq_of_reflTransGen`).
  - Connectivity within a parity class is `reflTransGen_pairFlip`.
  - The passage from the Wilson-loop bootstrap on the square-lattice torus to this functional is
    `QICLean/Probability/Gibbs/Z2GaugeStrip.lean`, `Z2Gauge.abs_bootstrap_strip_sub_le`.
    - The setting is `(ℤ/L)²`, a strip of `1 ≤ n < L` plaquettes, and a feasible point at cutoff
      `m ≥ 12n` (the flip equations and square positivity of `Z2GaugeBootstrap`).
    - The conclusion is `|ω(∏_A σ_P) − tanh(J)^{|A|}| ≤ |tanh J|^{n−|A|}/(1 − |tanh J|^n)`,
      uniformly in `L`.
    - The ingredients are: the strip characters are Wilson loops of length `≤ 6n`
      (`wilson_stripLoop`); `σ_ℓ w_ℓ = σ_{P_k} + σ_{P_{k+1}}` (`sv_mul_staple_stripLink`); and the
      2×2 square-positivity minor of the strip loop.
    - The infinite plane `ℤ²` is not formalized; it would need a `ℤ²` copy of the `Z2Gauge`
      definitions.
- **U(1) full loop bootstrap in 2D** (without the source's gauge fixing): open.

#### Audit notes on the `ℤ₂` strip theorem

- The source does not bootstrap 2D `ℤ₂` (tex line 650). Its `ℤ₂` numerics are 3D, with
  `L_max = 12, 16`, so the theorem has no numerical counterpart there.
- At the source's cutoffs the theorem is empty: `m = 12, 16` allow only `n = 1`, and the bound
  `1/(1 − t) > 1`. It first says something at `m = 24`.
- **Its content.** `⟨σ_P⟩ → tanh J` follows from the flip equations and positivity alone, without
  the factorization `⟨σ_P σ_{P'}⟩ = w_1²` that the source assumes in 2D (tex lines 430–436).
- **Sharpness.** For the constraints the proof uses, the bound is sharp up to the factor
  `1 − t^{2|A|}`: the conditional state of odd strip parity attains it.
- **Misprint.** The printed flip equation (line 381) has both `1/Z_J` and `⟨…⟩`, one
  normalization too many.
