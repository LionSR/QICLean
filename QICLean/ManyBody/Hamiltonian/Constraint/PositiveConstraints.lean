/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.RootChannel
public import QICLean.Spectral.Filter.FilterLocality
public import QICLean.ManyBody.Hamiltonian.PositiveTerm
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.ManyBody.Dynamics.GraphLocalization
import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.FunctionalCalculus.SqrtHolder

/-!
# Positive quasi-local constraints from a global gap

Let `H = ∑ₖ hₖ` be the Hamiltonian of a finite-range interaction on a finite graph, with a unit
ground vector `Ω` and the global gap `H - E₀ I ≥ Δ (I - |Ω⟩⟨Ω|)`. Filtering each term with the
spectral filter of width `Δ / 2`, centering it at `Ω`, and taking absolute values gives positive
contractions `kᵢ = |Mᵢ| / c_*` with `kᵢ Ω = 0` and `∑ᵢ kᵢ ≥ c_*⁻¹ (H - E₀ I) ≥ g (I - P_Ω)`,
`g = Δ / c_*` (`ManyBody.Interaction.positiveTerm`). This file proves their locality: each `kᵢ`
acts on the connected component of its support, and its expectation onto the graph ball of radius
`l` around a site of the support satisfies `‖kᵢ - E_l(kᵢ)‖ ≤ C e^{-c l^α}`, `α = p / (p + 1)`,
with constants chosen before the graph and the interaction.

The locality estimate is `SpectralFilter.norm_positiveConstraint_sub_map_le` for the normalized
site expectation onto the graph ball, whose localization hypothesis is
`ManyBody.norm_heisenberg_sub_regionExpectation_graphBall_le`.

The graph is a general finite graph with the support, multiplicity and sphere-growth bounds
used by the propagation estimate, `ManyBody.IsUniformlyLocal`; the induced lattice domains of the
source satisfy them.

## Main results

* `ManyBody.Interaction.positiveTerm_mem_supportedOperators_component`: exact support
  in the connected component of the support of the term.
* `ManyBody.IsUniformlyLocal.norm_positiveTerm_sub_regionExpectation_graphBall_le`: the tail of
  Proposition 4.3.
* `ManyBody.sqrt_mul_exp_neg`, `ManyBody.quasilocalRoots`: square roots of the
  positive constraints and their local channels.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.3 (`prop:positive`), section file `03-quasilocal.tex`, lines 220–334.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Independently
  formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

section PositiveConstraints

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

open QuantumCircuit SpectralFilter

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- If every evolved operator `τ_t(A)` commutes with `B`, so does the filtered operator. -/
theorem commute_filterIntegral_of_forall_commute {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {H A B : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : ∀ t : ℝ, Commute (Matrix.hermitianUnitaryPath H t * A *
      Matrix.hermitianUnitaryPath H (-t)) B) :
    Commute (filterIntegral p δ H A) B := by
  let Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    (ContinuousLinearMap.mul ℂ _).flip B - ContinuousLinearMap.mul ℂ _ B
  have hΦ : ∀ X, Φ X = X * B - B * X := fun X => rfl
  have h0 : Φ (filterIntegral p δ H A) = 0 := by
    rw [filterIntegral, ← Φ.integral_comp_comm (integrable_filterIntegrand hp hδ hH A)]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero ℝ _)
    change Φ ((spectralKernel p δ t : ℂ) • _) = 0
    rw [map_smul, hΦ, (h t).eq, sub_self, smul_zero]
  rw [hΦ, sub_eq_zero] at h0
  exact h0

namespace Interaction

variable {κ : Type*} [Fintype κ] {S : κ → Finset V} {Φ : Interaction X S} {p R : ℕ} {J Δ : ℝ}

/-- **Exact component support** (Proposition 4.3, `03-quasilocal.tex`, lines 244–245 and
330–334): if the supports have finite graph diameter, each positive constraint acts on the
connected component of every site of its support. -/
theorem positiveTerm_mem_supportedOperators_component (hp : 1 ≤ p) (hΔ : 0 < Δ)
    (hHerm : ∀ k, (Φ.term k).IsHermitian) (G : SimpleGraph V)
    (hDiam : ∀ k, ∀ x ∈ S k, ∀ z ∈ S k, G.edist x z ≤ R) (J : ℝ) (Ω : EuclideanSpace ℂ (Config X))
    {i : κ} {a : V} (ha : a ∈ S i) :
    Φ.positiveTerm p J Δ Ω i ∈
      supportedOperators X (componentFinset G a) := by
  set K := componentFinset G a
  have hReach : ∀ k, ∀ x ∈ S k, ∀ z ∈ S k, G.Reachable x z := fun k x hx z hz =>
    SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top R) (hDiam k x hx z hz))
  have hClosed : ∀ k, S k ⊆ K ∨ Disjoint (S k) K := by
    intro k
    by_cases hk : ∃ x ∈ S k, G.Reachable a x
    · obtain ⟨x, hx, hax⟩ := hk
      exact Or.inl fun z hz => mem_componentFinset.mpr (hax.trans (hReach k x hx z hz))
    · push Not at hk
      exact Or.inr (Finset.disjoint_left.mpr fun x hx hxK =>
        hk x hx (mem_componentFinset.mp hxK))
  have hiK : Φ.term i ∈ supportedOperators X K :=
    supportedOperators_mono (fun z hz => mem_componentFinset.mpr (hReach i a ha z hz)) (Φ.mem i)
  have hH := isHermitian_hamiltonian hHerm
  refine mem_supportedOperators_iff_forall_commute.mpr fun B hB => ?_
  have hF : Commute (filterIntegral p (Δ / 2) Φ.hamiltonian (Φ.term i)) B :=
    commute_filterIntegral_of_forall_commute hp (half_pos hΔ) hH fun t =>
      commute_heisenbergEvolution_of_closed Φ K Kᶜ hClosed disjoint_compl_right hiK hB t
  have hM : Commute (centeredFilter p (Δ / 2) Φ.hamiltonian Ω (Φ.term i)) B :=
    hF.sub_left ((Commute.one_left B).smul_left _)
  have hMh := isHermitian_centeredFilter p (Δ / 2) hH Ω (hHerm i)
  have hA : Commute (CFC.abs (centeredFilter p (Δ / 2) Φ.hamiltonian Ω (Φ.term i))) B := by
    rw [CFC.abs_eq_cfc_norm _ hMh.isSelfAdjoint]
    exact hM.cfc_real _
  exact hA.smul_left _

end Interaction

/-- The prefactor of the graph-ball localization estimate, with `|K_g|` in place of `K_g`. -/
noncomputable def localizationPrefactor (R : ℕ) (Kg : ℝ) (kg : ℕ) : ℝ :=
  2 * Real.exp R * |Kg| * (2 ^ kg * kg.factorial * Real.exp (1 / 2) /
    (1 - Real.exp (-(1 / 2))))

theorem localizationPrefactor_nonneg (R : ℕ) (Kg : ℝ) (kg : ℕ) :
    0 ≤ localizationPrefactor R Kg kg := by
  have : 0 < 1 - Real.exp (-(1 / 2) : ℝ) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-(1 / 2) : ℝ) < 0); linarith
  unfold localizationPrefactor; positivity

/-- The time rate `v = |2 v_R b₀ e^{2R}| + 1` of the graph-ball localization estimate
(`eq:quasilocal-lr-ce`, `03-quasilocal.tex`, lines 53–66), raised by one so that it is
positive. It is the velocity fed to the filter-locality estimate in the proof of
Proposition 4.3 (`03-quasilocal.tex`, lines 270–285). -/
noncomputable def localizationVelocity (R vR : ℕ) (b₀ : ℝ) : ℝ :=
  |2 * vR * b₀ * Real.exp (2 * R)| + 1

theorem localizationVelocity_pos (R vR : ℕ) (b₀ : ℝ) : 0 < localizationVelocity R vR b₀ := by
  unfold localizationVelocity; positivity

/-- **Tail of the positive constraints on graph balls** (Proposition 4.3,
`eq:quasilocal-positive-tail`, `03-quasilocal.tex`, lines 239–243 and 285–334). For a uniformly
local interaction with Hermitian terms of norm at most `J`, a unit vector `Ω`, a site `a` of the
support of the term `i` and every radius `l`, the constraint `kᵢ` satisfies
`‖kᵢ - E_{N_l(a)}(kᵢ)‖ ≤ C e^{-c l^α}`, `α = p / (p + 1)`, with the constants
`C = positiveConstraintLocalityConst p Δ J C₀ (1 / 2)`, `C₀ = localizationPrefactor R K_g k_g`,
and `c = positiveConstraintLocalityRate p Δ v (1 / 2)`, `v = localizationVelocity R v_R b₀`,
which do not depend on the graph or the interaction. -/
theorem IsUniformlyLocal.norm_positiveTerm_sub_regionExpectation_graphBall_le {κ : Type*}
    [Fintype κ] {S : κ → Finset V} {Φ : Interaction X S} {G : SimpleGraph V} {R vR : ℕ}
    {b₀ Kg : ℝ} {kg p : ℕ} {J Δ : ℝ} (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) (hp : 1 ≤ p)
    (hΔ : 0 < Δ) (hHerm : ∀ k, (Φ.term k).IsHermitian) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {i : κ} {a : V} (ha : a ∈ S i) (l : ℕ) :
    ‖Φ.positiveTerm p J Δ Ω i -
        regionExpectation (graphBall G a l) (Φ.positiveTerm p J Δ Ω i)‖ ≤
      positiveConstraintLocalityConst p Δ J (localizationPrefactor R Kg kg) (1 / 2) *
        Real.exp (-(positiveConstraintLocalityRate p Δ (localizationVelocity R vR b₀) (1 / 2) *
          (l : ℝ) ^ kernelExponent p)) := by
  set K := graphBall G a l
  set v := localizationVelocity R vR b₀ with hv
  refine norm_positiveConstraint_sub_map_le hp hΔ ((norm_nonneg _).trans (hJ i))
    (localizationPrefactor_nonneg R Kg kg) (localizationVelocity_pos R vR b₀) one_half_pos
    (Interaction.isHermitian_hamiltonian hHerm) hΩ (hHerm i) (hJ i) (regionExpectationLM K)
    (fun B ↦ norm_regionExpectation_le B) regionExpectation_one
    (fun Y hY => isHermitian_regionExpectation hY) ?_ (Nat.cast_nonneg l) fun t => ?_
  · simp only [regionExpectationLM_apply]
    exact regionExpectation_of_mem_supportedOperators
      (abs_mem_supportedOperators (regionExpectation_mem_supportedOperators K _))
  · refine (norm_heisenberg_sub_regionExpectation_graphBall_le G Φ hHerm R hΦ.edist_le vR
      hΦ.card_le b₀ hΦ.sum_norm_le Kg kg hΦ.card_sphere_le ha (Φ.mem i) l t).trans ?_
    have hpos : 0 < 1 - Real.exp (-(1 / 2) : ℝ) := by
      have := Real.exp_lt_one_iff.mpr (by norm_num : (-(1 / 2) : ℝ) < 0); linarith
    have hexp : 2 * vR * b₀ * Real.exp (2 * R) * |t| - l / 2 ≤ v * |t| - 1 / 2 * (l : ℝ) := by
      have h1 : 2 * vR * b₀ * Real.exp (2 * R) ≤ v := by
        have := le_abs_self (2 * vR * b₀ * Real.exp (2 * R))
        rw [hv, localizationVelocity]; linarith
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
      linarith
    have hpre := localizationPrefactor_nonneg R Kg kg
    gcongr
    unfold localizationPrefactor
    gcongr
    exact le_abs_self Kg

end ManyBody

end PositiveConstraints

section QuasilocalRoots

/-!
## Square roots of the positive constraints and their local channels

For a positive contraction `k` with `k Ω = 0` and its expectation `k_l = E_K(k)` onto a set
of sites `K`, the square roots `G = (I - k)^{1/2}`, `K = k^{1/2}` and their local versions are
positive contractions, `G Ω = Ω`, `K Ω = 0`, and the root tails are bounded by the square
root of `‖k - k_l‖`. The root channels `ℰ(B) = G B G + K B K` are unital, completely
positive, and contractive after adjoining an arbitrary auxiliary system, and their
difference is bounded uniformly in the auxiliary dimension. The local channel fixes every
operator commuting with all operators acting on `K`, in particular every operator acting
outside `K`. Applied to the constraints of Proposition 4.3, whose tails are
`C e^{-c l^α}`, all these bounds are `C' e^{-(c/2) l^α}`.

### Main results

* `ManyBody.quasilocalRoots`: Lemma 4.4 for one constraint and one radius.
* `ManyBody.sqrt_mul_exp_neg`: `√(C e^{-c x}) = √C e^{-(c/2) x}`.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Lemma 4.4 (`lem:quasilocal-roots`), section file `03-quasilocal.tex`, lines 336–389.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Independently
  formalized from the manuscript; no upstream Lean proof text is reused.
-/

open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

open QuantumCircuit Matrix

variable {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `√(C e^{-c x}) = √C e^{-(c/2) x}`. -/
theorem sqrt_mul_exp_neg (C c x : ℝ) :
    Real.sqrt (C * Real.exp (-(c * x))) = Real.sqrt C * Real.exp (-(c / 2 * x)) := by
  rw [Real.sqrt_mul' _ (Real.exp_pos _).le]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- **Square roots and local channels** (Lemma 4.4, `lem:quasilocal-roots`,
`03-quasilocal.tex`, lines 336–389), for one constraint `k` with `0 ≤ k ≤ I`, `k Ω = 0`,
and its expectation `k_l = E_K(k)` with `‖k - k_l‖ ≤ ε`. With `G = (I - k)^{1/2}`,
`K = k^{1/2}`, `G_l = (I - k_l)^{1/2}`, `K_l = k_l^{1/2}`:
the four roots are positive contractions; `G Ω = Ω`, `K Ω = 0`;
`‖G - G_l‖ + ‖K - K_l‖ ≤ 2 √ε` and `G_l² + K_l² = I` (`eq:quasilocal-root-tail`);
both root channels are unital, and for every finite auxiliary system they are positive and
contractive on the extended algebra, with
`‖(ℰ - ℰ_l) ⊗ id‖ ≤ 4 √ε` (`eq:quasilocal-channel-tail`); and `ℰ_l` fixes every operator
commuting with all operators acting on `K`. -/
theorem quasilocalRoots (K : Finset ι) {k : Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) {Ω : (ι → Fin q) → ℂ} (hkΩ : k *ᵥ Ω = 0) {ε : ℝ}
    (hε : ‖k - ManyBody.regionExpectation K k‖ ≤ ε) :
    let kl := ManyBody.regionExpectation K k
    let G := CFC.sqrt (1 - k)
    let Kr := CFC.sqrt k
    let Gl := CFC.sqrt (1 - kl)
    let Kl := CFC.sqrt kl
    (0 ≤ G ∧ G ≤ 1) ∧ (0 ≤ Kr ∧ Kr ≤ 1) ∧ (0 ≤ Gl ∧ Gl ≤ 1) ∧ (0 ≤ Kl ∧ Kl ≤ 1) ∧
      G *ᵥ Ω = Ω ∧ Kr *ᵥ Ω = 0 ∧
      ‖G - Gl‖ + ‖Kr - Kl‖ ≤ 2 * Real.sqrt ε ∧ Gl * Gl + Kl * Kl = 1 ∧
      rootChannel G Kr 1 = 1 ∧ rootChannel Gl Kl 1 = 1 ∧
      (∀ (κ : Type*) [Fintype κ] [DecidableEq κ] (B : Matrix ((ι → Fin q) × κ) _ ℂ),
        (0 ≤ B → 0 ≤ rootChannel (G ⊗ₖ (1 : Matrix κ κ ℂ)) (Kr ⊗ₖ 1) B ∧
          0 ≤ rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B) ∧
        ‖rootChannel (G ⊗ₖ (1 : Matrix κ κ ℂ)) (Kr ⊗ₖ 1) B‖ ≤ ‖B‖ ∧
        ‖rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B‖ ≤ ‖B‖ ∧
        ‖rootChannel (G ⊗ₖ (1 : Matrix κ κ ℂ)) (Kr ⊗ₖ 1) B -
            rootChannel (Gl ⊗ₖ (1 : Matrix κ κ ℂ)) (Kl ⊗ₖ 1) B‖ ≤
          4 * Real.sqrt ε * ‖B‖) ∧
      (∀ B : Matrix (ι → Fin q) (ι → Fin q) ℂ,
        (∀ A ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) K, Commute A B) →
            rootChannel Gl Kl B = B) := by
  intro kl G Kr Gl Kl
  have hl₀ : 0 ≤ kl := Matrix.nonneg_iff_posSemidef.mpr (ManyBody.posSemidef_regionExpectation (D
      := K) (Matrix.nonneg_iff_posSemidef.mp hk₀))
  have hl₁ : kl ≤ 1 := (ManyBody.regionExpectation_mono (D := K) hk₁).trans_eq
      ManyBody.regionExpectation_one
  have hG : 0 ≤ G := CFC.sqrt_nonneg _
  have hKr : 0 ≤ Kr := CFC.sqrt_nonneg _
  have hGl : 0 ≤ Gl := CFC.sqrt_nonneg _
  have hKl : 0 ≤ Kl := CFC.sqrt_nonneg _
  have hG1 : G ≤ 1 := sqrt_le_one (sub_le_self _ hk₀)
  have hKr1 : Kr ≤ 1 := sqrt_le_one hk₁
  have hGl1 : Gl ≤ 1 := sqrt_le_one (sub_le_self _ hl₀)
  have hKl1 : Kl ≤ 1 := sqrt_le_one hl₁
  have hGn : ‖G‖ ≤ 1 := norm_le_one_of_nonneg_of_le_one hG hG1
  have hKrn : ‖Kr‖ ≤ 1 := norm_le_one_of_nonneg_of_le_one hKr hKr1
  have hGln : ‖Gl‖ ≤ 1 := norm_le_one_of_nonneg_of_le_one hGl hGl1
  have hKln : ‖Kl‖ ≤ 1 := norm_le_one_of_nonneg_of_le_one hKl hKl1
  have hsq : G * G + Kr * Kr = 1 := sqrt_one_sub_mul_add_sqrt_mul hk₀ hk₁
  have hsql : Gl * Gl + Kl * Kl = 1 := sqrt_one_sub_mul_add_sqrt_mul hl₀ hl₁
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have htG : ‖G - Gl‖ ≤ Real.sqrt ε :=
    (norm_sqrt_one_sub_sub_le hk₁ hl₁).trans (Real.sqrt_le_sqrt hε)
  have htK : ‖Kr - Kl‖ ≤ Real.sqrt ε :=
    (CFC.norm_sqrt_sub_sqrt_le hk₀ hl₀).trans (Real.sqrt_le_sqrt hε)
  have hGh : G.IsHermitian := hG.isSelfAdjoint
  have hKh : Kr.IsHermitian := hKr.isSelfAdjoint
  have hGlh : Gl.IsHermitian := hGl.isSelfAdjoint
  have hKlh : Kl.IsHermitian := hKl.isSelfAdjoint
  refine ⟨⟨hG, hG1⟩, ⟨hKr, hKr1⟩, ⟨hGl, hGl1⟩, ⟨hKl, hKl1⟩,
    sqrt_one_sub_mulVec_eq_self hk₁ hkΩ, sqrt_mulVec_eq_zero hk₀ hkΩ, by linarith, hsql,
    rootChannel_one hsq, rootChannel_one hsql, fun κ _ _ B => ⟨fun hB =>
      ⟨rootChannel_kronecker_nonneg hGh hKh hB, rootChannel_kronecker_nonneg hGlh hKlh hB⟩,
      norm_rootChannel_kronecker_le hGh hKh hsq B, norm_rootChannel_kronecker_le hGlh hKlh hsql B,
      ?_⟩, fun B hB => ?_⟩
  · refine (norm_rootChannel_kronecker_sub_le G Kr Gl Kl B).trans ?_
    have hs := Real.sqrt_nonneg ε
    have hB := norm_nonneg B
    have h1 : (‖G‖ + ‖Gl‖) * ‖G - Gl‖ + (‖Kr‖ + ‖Kl‖) * ‖Kr - Kl‖ ≤ 4 * Real.sqrt ε := by
      have a1 : (‖G‖ + ‖Gl‖) * ‖G - Gl‖ ≤ 2 * Real.sqrt ε :=
        mul_le_mul (by linarith) htG (norm_nonneg _) (by norm_num)
      have a2 : (‖Kr‖ + ‖Kl‖) * ‖Kr - Kl‖ ≤ 2 * Real.sqrt ε :=
        mul_le_mul (by linarith) htK (norm_nonneg _) (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right h1 hB
  · exact rootChannel_sqrt_eq_self_of_commute hl₀ hl₁
      (hB _ (ManyBody.regionExpectation_mem_supportedOperators K k))

end ManyBody

end QuasilocalRoots
