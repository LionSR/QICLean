/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Constraint.PositiveConstraints
public import QICLean.ManyBody.Hamiltonian.Constraint.FiniteSetTruncationGap
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Hamiltonian.Constraint.CrossingBudget
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import QICLean.ManyBody.Dynamics.ChannelWord.LocalRootChannel
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
import QICLean.ManyBody.Hamiltonian.PlaneLocality

/-!
# Positive constraints and truncation on an induced lattice domain

Proposition 4.3, Lemma 4.4 and Proposition 4.5 of the area-law manuscript, stated for the
model of Theorem 1.1: an arbitrary finite domain `Λ ⊂ ℤ²` with its induced nearest-neighbour
graph, a family `h` of Hermitian terms indexed by the nonempty supports of induced-graph
diameter at most `R` with `‖hᵢ‖ ≤ J`, an anchor `aᵢ ∈ Xᵢ` for every support, and a gapped
ground vector `Ω` of `H = ∑ᵢ hᵢ` with gap `Δ`. The graph counts that the general-graph
versions take as hypotheses (support size `v_R`, site budget `μ_R J`, ball and sphere growth
`2 (d + 1)²`, anchor multiplicity `μ_R`) are discharged by the lattice counts of `IntegerRectangle`.
The constants are explicit: those of Proposition 4.3 and Lemma 4.4 are functions of `p, R, J, Δ`,
the constant `C₁` of Proposition 4.5 of `R, J, Δ, C₀`, and the crossing constant of `q, R`; the
source allows `q, R, J, Δ` (`03-quasilocal.tex`, lines 41–42).

## Main results

* `ManyBody.latticePositiveConstraints`: Proposition 4.3.
* `ManyBody.latticeQuasilocalRoots`: Lemma 4.4.
* `ManyBody.latticeFiniteSetTruncation`: Proposition 4.5, truncation and ground-state part, with
  the uniqueness of the truncated ground vector.
* `ManyBody.latticeCrossingCount`, `ManyBody.cutLogBudget_le_latticeCutCoefficient` and
  `ManyBody.latticeCutBudget_le_log`: Proposition 4.5, crossing count and cut budget.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.3 (`prop:positive`), Lemma 4.4 (`lem:quasilocal-roots`) and Proposition 4.5
  (`prop:truncation`), section file `03-quasilocal.tex`, lines 220–534.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Independently
  formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

section LatticeConstraints

open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

open QuantumCircuit SpectralFilter
open Matrix (rootChannel)

variable {q R p : ℕ} {J Δ E₀ : ℝ} {Λ : Finset (ℤ × ℤ)} {h : PlaneInteraction Λ q R}
  {Ω : EuclideanSpace ℂ (↥Λ → Fin q)}

/-- The prefactor `C₃` of the tail of the positive constraints on a lattice domain: the
filter-locality constant at the lattice localization prefactor
`localizationPrefactor R 2 2` and rate `c = 1/2` (Proposition 4.3, `prop:positive`,
`eq:quasilocal-positive-tail`, `03-quasilocal.tex`, lines 240–243 and 285–334). It depends only
on `R, J, Δ, p`. -/
noncomputable def latticePositiveConstraintConst (R : ℕ) (J Δ : ℝ) (p : ℕ) : ℝ :=
  positiveConstraintLocalityConst p Δ J (localizationPrefactor R 2 2) (1 / 2)

/-- The rate `c₃` of the tail of the positive constraints on a lattice domain: the
filter-locality rate at the lattice velocity `localizationVelocity R v_R (μ_R J)`, with
`v_R = 1 + 2R(R + 1)` and `μ_R = 2^{2R(R+1)}`, and rate `c = 1/2` (Proposition 4.3,
`prop:positive`, `eq:quasilocal-positive-tail`, `03-quasilocal.tex`, lines 240–243 and
285–334). It depends only on `R, J, Δ, p`. -/
noncomputable def latticePositiveConstraintRate (R : ℕ) (J Δ : ℝ) (p : ℕ) : ℝ :=
  positiveConstraintLocalityRate p Δ
    (localizationVelocity R (1 + 2 * R * (R + 1))
      (((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) * J)) (1 / 2)

/-- The prefactor `latticePositiveConstraintConst R J Δ p` is nonnegative. -/
theorem latticePositiveConstraintConst_nonneg (R : ℕ) (J Δ : ℝ) (p : ℕ) :
    0 ≤ latticePositiveConstraintConst R J Δ p :=
  positiveConstraintLocalityConst_nonneg p Δ J (localizationPrefactor R 2 2) (1 / 2)

/-- The rate `latticePositiveConstraintRate R J Δ p` is positive for `p ≥ 1` and `Δ > 0`. -/
theorem latticePositiveConstraintRate_pos {p : ℕ} (hp : 1 ≤ p) (R : ℕ) (J : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) : 0 < latticePositiveConstraintRate R J Δ p :=
  positiveConstraintLocalityRate_pos hp hΔ (localizationVelocity_pos R (1 + 2 * R * (R + 1))
    (((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) * J)) one_half_pos

/-- **Tail of the positive constraints on a lattice domain** (Proposition 4.3,
`eq:quasilocal-positive-tail`, `03-quasilocal.tex`, lines 239–243 and 285–334):
`‖kᵢ - E_{N_l(a)}(kᵢ)‖ ≤ C e^{-c l^α}` for every site `a` of the support of the term `i`, with
`C = latticePositiveConstraintConst R J Δ p` and `c = latticePositiveConstraintRate R J Δ p`. -/
theorem norm_latticePositiveTerm_sub_regionExpectation_le (hp : 1 ≤ p) (hΔ : 0 < Δ)
    (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J) (hΩ : ‖Ω‖ = 1)
    {i : AdmissibleSupport Λ R} {a : ↥Λ} (ha : a ∈ i.val) (l : ℕ) :
    ‖h.positiveTerm p J Δ Ω i -
        regionExpectation (graphBall (planeDomainGraph Λ) a l) (h.positiveTerm p J Δ Ω i)‖ ≤
      latticePositiveConstraintConst R J Δ p *
        Real.exp (-(latticePositiveConstraintRate R J Δ p * (l : ℝ) ^ kernelExponent p)) :=
  (h.isUniformlyLocal hhJ
    (h.normBound_nonneg hhJ i)).norm_positiveTerm_sub_regionExpectation_graphBall_le hp hΔ hh
      hhJ hΩ ha l

/-- On a lattice domain each positive constraint acts on the connected component of every site
of its support (Proposition 4.3, `03-quasilocal.tex`, lines 244–245 and 330–334). -/
theorem latticePositiveTerm_mem_supportedOperators_component (hp : 1 ≤ p) (hΔ : 0 < Δ)
    (hh : ∀ X, (h.term X).IsHermitian) (J : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    {i : AdmissibleSupport Λ R} {a : ↥Λ} (ha : a ∈ i.val) :
    h.positiveTerm p J Δ Ω i ∈
      supportedOperators (fun _ ↦ Fin q) (componentFinset (planeDomainGraph Λ) a) :=
  Interaction.positiveTerm_mem_supportedOperators_component hp hΔ hh _
    (fun X ↦ X.property.edist_le) J Ω ha

section Gapped

variable (hΔ : 0 < Δ) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
  {a : AdmissibleSupport Λ R → ↥Λ} (ha : ∀ X, a X ∈ X.val) (hΩ : ‖Ω‖ = 1)
  (hgap : IsGapped h.hamiltonian E₀ Δ) (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
include hΔ hh hhJ ha hΩ hgap hspan

/-- **Positive replacement of the Hamiltonian on a lattice domain** (Proposition 4.3,
`prop:positive`, `03-quasilocal.tex`, lines 220–246). Let `h` be an interaction of range `R` and
strength `J` on a finite domain `Λ`, `aᵢ ∈ Xᵢ` a choice of anchors, `Ω` a ground vector of `H`,
unique up to a scalar, with gap `Δ > 0`, and `p ≥ 1`, `α = p / (p + 1)`. With `δ = Δ / 2`,
`c_* > 0` and `kᵢ = |Mᵢ| / c_*`, one has `0 ≤ kᵢ ≤ I`, `kᵢ Ω = 0`,
`∑ᵢ kᵢ ≥ c_*⁻¹ (H - E₀ I)` and `∑ᵢ kᵢ ≥ (Δ / c_*) (I - |Ω⟩⟨Ω|)` (`eq:quasilocal-positive`), so
`H_F = ∑ᵢ kᵢ` has the ground vector `Ω`, ground energy zero and gap at least `g = Δ / c_*`
(lines 237–238); the ball expectations `k_{i,l} = E_{N_l(aᵢ)}(kᵢ)` lie in `[0, I]` with
`‖kᵢ - k_{i,l}‖ ≤ C e^{-c l^α}` (`eq:quasilocal-positive-tail`); and `kᵢ` acts on the
connected component of `aᵢ`. The constants `C = latticePositiveConstraintConst R J Δ p` and
`c = latticePositiveConstraintRate R J Δ p` depend only on `R, J, Δ, p`. -/
theorem latticePositiveConstraints (hp : 1 ≤ p) :
    let cs := positiveNormalization p (Δ / 2) J
    let k := h.positiveTerm p J Δ Ω
    (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) ∧
    cs⁻¹ • (h.hamiltonian - (E₀ : ℂ) • 1) ≤ ∑ i, k i ∧
    ((Δ / cs : ℝ) : ℂ) • (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
      ∑ i, k i ∧
    (∀ i (l : ℕ), 0 ≤ regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i) ∧
      regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i) ≤ 1 ∧
      ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
        latticePositiveConstraintConst R J Δ p *
          Real.exp (-(latticePositiveConstraintRate R J Δ p * (l : ℝ) ^ kernelExponent p))) ∧
    (∀ i, k i ∈
      supportedOperators (fun _ ↦ Fin q) (componentFinset (planeDomainGraph Λ) (a i))) := by
  have hHΩ := mulVec_eq_of_groundSpace_eq_span hspan
  have hgap := hgap.posSemidef_sub_smul_one (Interaction.isHermitian_hamiltonian hh) hΩ hspan
  have hk₀ := h.positiveTerm_nonneg p J Δ Ω
  have hk₁ := Interaction.positiveTerm_le_one hp hh hhJ hΔ hΩ
  exact ⟨fun i ↦ ⟨hk₀ i, hk₁ i,
      Interaction.positiveTerm_mulVec_eq_zero hp hh hΔ hΩ hHΩ hgap i⟩,
    Interaction.smul_sub_le_sum_positiveTerm hp hh hhJ hΔ hΩ hHΩ hgap,
    Interaction.smul_one_sub_vecMulVec_le_sum_positiveTerm hp hh hhJ hΔ hΩ hHΩ hgap,
    fun i l ↦ ⟨Matrix.nonneg_iff_posSemidef.mpr
        (posSemidef_regionExpectation (Matrix.nonneg_iff_posSemidef.mp (hk₀ i))),
      (regionExpectation_mono (hk₁ i)).trans_eq regionExpectation_one,
      norm_latticePositiveTerm_sub_regionExpectation_le hp hΔ hh hhJ hΩ (ha i) l⟩,
    fun i ↦ latticePositiveTerm_mem_supportedOperators_component hp hΔ hh J Ω (ha i)⟩

/-- **Square roots and local channels on a lattice domain** (Lemma 4.4,
`lem:quasilocal-roots`, `03-quasilocal.tex`, lines 336–389). For the constraints `kᵢ` of
`latticePositiveConstraints` and every radius `l`, with `k_{i,l} = E_{N_l(aᵢ)}(kᵢ)`,
`Gᵢ = (I - kᵢ)^{1/2}`, `Kᵢ = kᵢ^{1/2}`, `G_{i,l} = (I - k_{i,l})^{1/2}`,
`K_{i,l} = k_{i,l}^{1/2}` and `ε = 4 √C e^{-(c/2) l^α}`: the four roots are positive contractions,
`Gᵢ Ω = Ω`, `Kᵢ Ω = 0`, `‖Gᵢ - G_{i,l}‖ + ‖Kᵢ - K_{i,l}‖ ≤ ε` and `G_{i,l}² + K_{i,l}² = I`
(`eq:quasilocal-root-tail`); the channels `ℰᵢ(B) = Gᵢ B Gᵢ + Kᵢ B Kᵢ` and `ℰ_{i,l}` are unital,
and after adjoining any finite auxiliary system they are positive, contractive, and differ by at
most `ε ‖B‖` (`eq:quasilocal-channel-tail`); and `ℰ_{i,l}` fixes every operator
commuting with all operators acting on `N_l(aᵢ)`, also with an auxiliary system adjoined. -/
theorem latticeQuasilocalRoots (hp : 1 ≤ p) (i : AdmissibleSupport Λ R) (l : ℕ) :
    let k := h.positiveTerm p J Δ Ω i
    let kl := regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) k
    let G := CFC.sqrt (1 - k)
    let Kr := CFC.sqrt k
    let Gl := CFC.sqrt (1 - kl)
    let Kl := CFC.sqrt kl
    let ε := 4 * Real.sqrt (latticePositiveConstraintConst R J Δ p) *
      Real.exp (-(latticePositiveConstraintRate R J Δ p / 2 * (l : ℝ) ^ kernelExponent p))
    (0 ≤ G ∧ G ≤ 1) ∧ (0 ≤ Kr ∧ Kr ≤ 1) ∧ (0 ≤ Gl ∧ Gl ≤ 1) ∧ (0 ≤ Kl ∧ Kl ≤ 1) ∧
    G *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω ∧ Kr *ᵥ WithLp.ofLp Ω = 0 ∧
    ‖G - Gl‖ + ‖Kr - Kl‖ ≤ ε ∧ Gl * Gl + Kl * Kl = 1 ∧
    rootChannel G Kr 1 = 1 ∧ rootChannel Gl Kl 1 = 1 ∧
    (∀ (κ : Type*) [Fintype κ] [DecidableEq κ]
        (B : Matrix ((↥Λ → Fin q) × κ) ((↥Λ → Fin q) × κ) ℂ),
      (0 ≤ B → 0 ≤ rootChannel (G ⊗ₖ (1 : Matrix κ κ ℂ)) (Kr ⊗ₖ 1) B ∧
        0 ≤ rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B) ∧
      ‖rootChannel (G ⊗ₖ (1 : Matrix κ κ ℂ)) (Kr ⊗ₖ 1) B‖ ≤ ‖B‖ ∧
      ‖rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B‖ ≤ ‖B‖ ∧
      ‖rootChannel (G ⊗ₖ (1 : Matrix κ κ ℂ)) (Kr ⊗ₖ 1) B -
          rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B‖ ≤ ε * ‖B‖ ∧
      ((∀ A ∈ supportedOperators (fun _ ↦ Fin q) (graphBall (planeDomainGraph Λ) (a i) l),
          Commute (A ⊗ₖ (1 : Matrix κ κ ℂ)) B) →
        rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B = B)) ∧
    (∀ B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ,
      (∀ A ∈ supportedOperators (fun _ ↦ Fin q) (graphBall (planeDomainGraph Λ) (a i) l),
        Commute A B) → rootChannel Gl Kl B = B) := by
  intro k kl G Kr Gl Kl ε
  obtain ⟨hk, -, -, htail, -⟩ := latticePositiveConstraints hΔ hh hhJ ha hΩ hgap hspan hp
  have hsq := sqrt_mul_exp_neg (latticePositiveConstraintConst R J Δ p)
    (latticePositiveConstraintRate R J Δ p) ((l : ℝ) ^ kernelExponent p)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    quasilocalRoots (graphBall (planeDomainGraph Λ) (a i) l) (hk i).1 (hk i).2.1 (hk i).2.2
      (htail i l).2.2
  refine ⟨h1, h2, h3, h4, h5, h6, h7.trans ?_, h8, h9, h10, fun κ _ _ B => ?_, h12⟩
  · rw [hsq]
    have : 0 ≤ ε := by positivity
    simp only [ε] at this ⊢
    linarith
  · obtain ⟨b1, b2, b3, b4⟩ := h11 κ B
    refine ⟨b1, b2, b3, b4.trans (le_of_eq ?_), fun hB =>
      localRootChannel_eq_self_of_forall_commute _ (hk i).1 (hk i).2.1 hB⟩
    rw [hsq]; simp only [ε]; ring

end Gapped

/-- The truncation constant `C₁ = finiteSetTruncationConstant C₃ c₃ (Δ / c_*) μ_R 2 C₀` of
Proposition 4.5 on a lattice domain, with `c_* = positiveNormalization 1 (Δ / 2) J`, anchor
multiplicity `μ_R = 2^{2R(R+1)}`, ball growth `2 (d + 1)²`, and the constants
`C₃ = latticePositiveConstraintConst R J Δ 1`, `c₃ = latticePositiveConstraintRate R J Δ 1` of
Proposition 4.3 at `p = 1`. It depends only on `R, J, Δ, C₀`, and the base truncation radius is
`r₀ = ⌈C₁ (log n)²⌉` (`03-quasilocal.tex`, lines 220–334 and 405–505). -/
noncomputable def latticeTruncationRadiusConstant (R : ℕ) (J Δ C₀ : ℝ) : ℝ :=
  finiteSetTruncationConstant (latticePositiveConstraintConst R J Δ 1)
    (latticePositiveConstraintRate R J Δ 1) (Δ / positiveNormalization 1 (Δ / 2) J)
    ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) 2 C₀

/-- The truncation constant `latticeTruncationRadiusConstant R J Δ C₀` is positive for `Δ > 0`
and `C₀ ≥ 0`. -/
theorem latticeTruncationRadiusConstant_pos (R : ℕ) {J Δ C₀ : ℝ} (hΔ : 0 < Δ) (hC₀ : 0 ≤ C₀) :
    0 < latticeTruncationRadiusConstant R J Δ C₀ :=
  finiteSetTruncationConstant_pos (latticePositiveConstraintConst_nonneg R J Δ 1)
    (latticePositiveConstraintRate_pos (le_refl 1) R J hΔ)
    (div_pos hΔ (positiveNormalization_pos 1 _ J)) (Nat.cast_nonneg _) zero_le_two hC₀

/-- **Truncation near a finite set on a lattice domain** (Proposition 4.5, `prop:truncation`,
first part, `03-quasilocal.tex`, lines 405–433 and 457–505). Let `kᵢ` be the constraints of
`latticePositiveConstraints` at `p = 1`, so `α = 1/2`. For every real `n ≥ 2` and every `S₀` with
`|S₀| ≤ C₀ n²`, with `r₀ = ⌈C₁ (log n)²⌉`, `C₁ = latticeTruncationRadiusConstant R J Δ C₀`,
`g = Δ / c_*` and `ε = min {n^{-1000}, g/4}`: each truncated constraint acts on its
designated support (`eq:quasilocal-variable-radius`) and is a positive contraction,
`‖H' - H_F‖ ≤ ε` for the truncated sum `H'` (`eq:quasilocal-truncation-error`), and `H'` has
a ground vector `Ω₀`, unique up to a scalar, with ground energy in `[0, ε]`, gap at least `g/2`,
`‖Ω₀ - e^{iθ} Ω‖ ≤ 2 √(ε / g)` for some phase and trace distance at most `√(2 ε / g)` from
`Ω` (`eq:quasilocal-ground-distance`). The source assumes `S₀` nonempty; the statement holds
without that assumption. -/
theorem latticeFiniteSetTruncation (hΔ : 0 < Δ) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) {a : AdmissibleSupport Λ R → ↥Λ} (ha : ∀ X, a X ∈ X.val)
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {n : ℝ} (hn : 2 ≤ n) {S₀ : Finset ↥Λ} (hS₀ : (S₀.card : ℝ) ≤ C₀ * n ^ 2) :
    let G := planeDomainGraph Λ
    let g := Δ / positiveNormalization 1 (Δ / 2) J
    let r₀ := ⌈latticeTruncationRadiusConstant R J Δ C₀ * Real.log n ^ 2⌉₊
    let ε := min (n ^ (-1000 : ℝ)) (g / 4)
    let kt := fun i ↦ truncatedConstraint q G S₀ r₀ (a i) (h.positiveTerm 1 J Δ Ω i)
    (∀ i, kt i ∈ supportedOperators (fun _ ↦ Fin q) (designatedSupport G S₀ r₀ (a i))) ∧
    (∀ i, 0 ≤ kt i ∧ kt i ≤ 1) ∧
    ‖∑ i, kt i - ∑ i, h.positiveTerm 1 J Δ Ω i‖ ≤ ε ∧
    ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω₀‖ = 1 ∧
      IsGapped (∑ i, kt i) e (g / 2) ∧ groundSpace (∑ i, kt i) e = Submodule.span ℂ {Ω₀} ∧
      0 ≤ e ∧ e ≤ ε ∧
      (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
      Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
          (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
        Real.sqrt (2 * ε / g) := by
  obtain ⟨hk, -, hgapk, htail, hcomp⟩ :=
    latticePositiveConstraints hΔ hh hhJ ha hΩ hgap hspan le_rfl
  exact ⟨fun i ↦ truncatedConstraint_mem_supportedOperators _ S₀ _ (a i) (hcomp i),
    fun i ↦ truncatedConstraint_mem_Icc _ S₀ _ (a i) (hk i).1 (hk i).2.1,
    finiteSetTruncation (latticePositiveConstraintConst_nonneg R J Δ 1)
      (latticePositiveConstraintRate_pos (le_refl 1) R J hΔ)
      (div_pos hΔ (positiveNormalization_pos 1 _ J)) (Nat.cast_nonneg _) zero_le_two hC₀
      (planeDomainGraph Λ) a hΩ (fun i ↦ (hk i).1) (fun i ↦ (hk i).2.1) (fun i ↦ (hk i).2.2) hgapk
      (fun i l ↦ by simpa only [kernelExponent_one] using (htail i l).2.2)
      card_graphBall_planeDomainGraph_le
      (fun x ↦ by exact_mod_cast card_anchor_fiber_le a ha x) hn hS₀⟩

/-- **Crossing count on a lattice domain** (Proposition 4.5, `prop:truncation`,
`eq:quasilocal-crossing-count`, `03-quasilocal.tex`, lines 434–447 and 505–518). For every choice
of anchors, every `S₀`, every `r₀` and every `X ⊆ S₀`, with `b_X = |∂_Λ X|` and
`μ_R = 2^{2R(R+1)}`: every designated support meeting both `X` and its complement
is the ball of radius `r₀` about its anchor, `|𝒞_X| ≤ 4 μ_R b_X (r₀ + 1)²`, and
`log dᵢ ≤ 2 log q (r₀ + 1)²` for `i ∈ 𝒞_X`. -/
theorem latticeCrossingCount (hq : 1 ≤ q) {a : AdmissibleSupport Λ R → ↥Λ}
    (ha : ∀ X, a X ∈ X.val) {S₀ : Finset ↥Λ} (r₀ : ℕ) {X : Finset ↥Λ} (hX : X ⊆ S₀) :
    let D := fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ r₀ (a i)
    (∀ i ∈ crossingTerms D X, D i = graphBall (planeDomainGraph Λ) (a i) r₀) ∧
    ((crossingTerms D X).card : ℝ) ≤ 4 * ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) *
      (edgeBoundary (planeDomainGraph Λ) X).card * ((r₀ : ℝ) + 1) ^ 2 ∧
    (∀ i ∈ crossingTerms D X,
      Real.log ((q : ℝ) ^ (D i).card) ≤ 2 * Real.log q * ((r₀ : ℝ) + 1) ^ 2) := by
  refine ⟨fun i hi ↦ (truncationRadius_eq_of_mem_crossingTerms hX hi).2.2, ?_, fun i hi ↦
    log_dim_le_of_mem_crossingTerms hq hX card_graphBall_planeDomainGraph_le hi⟩
  have hb : (((planeDomainGraph Λ).interedges X Xᶜ).card : ℝ) ≤
      (edgeBoundary (planeDomainGraph Λ) X).card := by
    exact_mod_cast card_interedges_compl_le_card_edgeBoundary X
  refine (card_crossingTerms_designatedSupport_le (planeDomainGraph Λ) S₀ r₀ a hX
    (Nat.cast_nonneg _) card_graphBall_planeDomainGraph_le
    fun x ↦ by exact_mod_cast card_anchor_fiber_le a ha x).trans ?_
  calc _ ≤ 2 * ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) * 2 * ((r₀ : ℝ) + 1) ^ 2 *
        (edgeBoundary (planeDomainGraph Λ) X).card := by gcongr
    _ = _ := by ring

/-- The explicit cut-budget coefficient `max 1 (4 μ_R (1 + 2 log q)²)` on a lattice domain,
where `μ_R = 2^(2R(R+1))` bounds the labels per anchor and balls of radius `d` have at most
`2 (d + 1)²` sites (`03-quasilocal.tex`, lines 434–451 and 505–518). -/
noncomputable def latticeCutCoefficient (q R : ℕ) : ℝ :=
  max 1 (2 * ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) * 2 * (1 + 2 * Real.log q) ^ 2)

/-- **The cut budget on a lattice domain, with an explicit coefficient**
(Proposition 4.5, `eq:quasilocal-cut-budget`, `03-quasilocal.tex`, lines 434–451 and
505–518): `ℬ_X ≤ latticeCutCoefficient q R (1 + b_X) (r₀ + 1)⁶` for every `X ⊆ S₀`. -/
theorem cutLogBudget_le_latticeCutCoefficient (hq : 1 ≤ q) (R : ℕ)
    (Λ : Finset (ℤ × ℤ)) (a : AdmissibleSupport Λ R → ↥Λ) (ha : ∀ X, a X ∈ X.val)
    (S₀ : Finset ↥Λ) (r₀ : ℕ) {X : Finset ↥Λ} (hX : X ⊆ S₀) :
    ManyBody.cutLogBudget (fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ r₀ (a i))
        (fun _ ↦ q) X ≤
      latticeCutCoefficient q R * (1 + (edgeBoundary (planeDomainGraph Λ) X).card) *
        ((r₀ : ℝ) + 1) ^ 6 := by
  refine (cutLogBudget_designatedSupport_le hq (planeDomainGraph Λ) S₀ r₀ a hX zero_le_two
    (Nat.cast_nonneg _) card_graphBall_planeDomainGraph_le
    fun x => by exact_mod_cast card_anchor_fiber_le a ha x).trans ?_
  have hb : (((planeDomainGraph Λ).interedges X Xᶜ).card : ℝ) ≤
      (edgeBoundary (planeDomainGraph Λ) X).card := by
    exact_mod_cast card_interedges_compl_le_card_edgeBoundary X
  unfold latticeCutCoefficient
  gcongr

/-- The explicit constant `latticeCutCoefficient q R (1 + C₂) (C₁ + 2 / (log 2)²)⁶` of the
cut budget in terms of `n` (Proposition 4.5, last sentence, `03-quasilocal.tex`,
lines 452–455 and 519–520). -/
noncomputable def latticeCutBudgetConstant (q R : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  latticeCutCoefficient q R * (1 + C₂) * (C₁ + 2 / Real.log 2 ^ 2) ^ 6

/-- The lattice cut-budget constant is nonnegative. -/
theorem latticeCutBudgetConstant_nonneg (q R : ℕ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 ≤ latticeCutBudgetConstant q R C₁ C₂ := by
  have : 0 ≤ latticeCutCoefficient q R := zero_le_one.trans (le_max_left _ _)
  unfold latticeCutBudgetConstant
  positivity

/-- **The cut budget in terms of `n`, with an explicit constant** (Proposition 4.5, last
sentence, `03-quasilocal.tex`, lines 452–455 and 519–520): with `r₀ = ⌈C₁ (log n)²⌉`, every
`X ⊆ S₀` with `b_X ≤ C₂ n D`, `n ≥ 2` and `D ≥ 1` has
`ℬ_X ≤ latticeCutBudgetConstant q R C₁ C₂ · n D (log n)¹²`. -/
theorem latticeCutBudget_le_log {q : ℕ} (hq : 1 ≤ q) (R : ℕ) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (Λ : Finset (ℤ × ℤ)) (a : AdmissibleSupport Λ R → ↥Λ)
    (ha : ∀ X, a X ∈ X.val) (S₀ X : Finset ↥Λ) (hX : X ⊆ S₀) {n D : ℝ} (hn : 2 ≤ n)
    (hD : 1 ≤ D) (hb : ((edgeBoundary (planeDomainGraph Λ) X).card : ℝ) ≤ C₂ * n * D) :
    ManyBody.cutLogBudget
        (fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ ⌈C₁ * Real.log n ^ 2⌉₊ (a i))
        (fun _ ↦ q) X ≤
      latticeCutBudgetConstant q R C₁ C₂ * (n * D * Real.log n ^ 12) :=
  le_of_cutBudget_le (zero_le_one.trans (le_max_left _ _)) hC₁ hC₂ hn hD hb
    (cutLogBudget_le_latticeCutCoefficient hq R Λ a ha S₀ _ hX)

end ManyBody

end LatticeConstraints
