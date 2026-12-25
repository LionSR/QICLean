/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Dynamics.LocalInteraction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
import Mathlib.Analysis.Convex.Integral
import QICLean.Analysis.Exponential.CommutingTransport
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator

/-!
# Averaging the terms of an interaction over the charge

Let `Q` be a Hermitian matrix with integer eigenvalues, in the form `e^{2πiQ} = 1`. The average
`(2π)⁻¹ ∫_0^{2π} e^{iθQ} A e^{-iθQ} dθ` of the conjugations of `A` commutes with `Q`, equals `A`
when `A` commutes with `Q`, and has norm at most `‖A‖`. For charges `Q_Λ = ∑_Z q_Z` of range
`R_q`, the average of an operator localized in `S` is localized in the `R_q`-neighbourhood of `S`.

Averaging every term of an interaction whose Hamiltonian commutes with the total charge therefore
gives an interaction with the same Hamiltonian whose terms commute with the total charge one by
one. Its supports are the `R_q`-neighbourhoods of the old ones, so a uniformly local interaction
stays uniformly local, with the diameter of the supports increased by `2R_q`.

## Main definitions

* `ManyBody.chargeAverage` — the average of the conjugations by `e^{iθQ}`.
* `ManyBody.LocalInteraction.chargeAverage` — the interaction with averaged terms.

## Main results

* `ManyBody.commute_chargeAverage`, `ManyBody.chargeAverage_of_commute`,
  `ManyBody.norm_chargeAverage_le` — the average commutes with the charge, fixes what commutes
  with it, and does not increase the norm.
* `ManyBody.chargeAverage_totalCharge_mem` — locality of the average for charges of finite range.
* `ManyBody.LocalInteraction.hamiltonian_chargeAverage` — averaging the terms does not change a
  Hamiltonian that commutes with the total charge.
* `ManyBody.IsUniformlyLocal.chargeAverage` — the constants of uniform locality of the averaged
  interaction.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec:charge`, the decomposition
  `H = ∑_Z h_Z` with `[Q_Λ, h_Z] = 0` chosen from `[Q_Λ, H] = 0`.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The average of the conjugations of `A` by `e^{iθQ}` over `θ ∈ [0, 2π]`. -/
noncomputable def chargeAverage (Q A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, heisenbergEvolution Q θ A

/-- An interval integral over `[0, 2π]` of a function with values in a closed convex set `s`,
divided by `2π`, lies in `s`. -/
theorem inv_two_pi_smul_intervalIntegral_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) (hsc : IsClosed s) {f : ℝ → E}
    (hf : Continuous f) (hfs : ∀ θ, f θ ∈ s) :
    (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f θ ∈ s := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set μ : Measure ℝ := ENNReal.ofReal ((2 * Real.pi)⁻¹ : ℝ) • volume.restrict (Ioc 0 (2 * Real.pi))
    with hμ
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one]⟩
  have h := hs.integral_mem (μ := μ) hsc (Filter.Eventually.of_forall hfs)
    (((hf.integrableOn_Icc (μ := volume) (a := 0) (b := 2 * Real.pi)).mono_set
      Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le hpi.le] at h

/-- The average lies in every `*`-subalgebra containing `Q` and `A`. -/
theorem chargeAverage_mem (𝓐 : StarSubalgebra ℂ (Matrix n n ℂ)) {Q A : Matrix n n ℂ}
    (hQ : Q ∈ 𝓐) (hA : A ∈ 𝓐) : chargeAverage Q A ∈ 𝓐 := by
  let W := (Subalgebra.toSubmodule 𝓐.toSubalgebra).restrictScalars ℝ
  exact inv_two_pi_smul_intervalIntegral_mem (s := (W : Set (Matrix n n ℂ))) W.convex
    (Submodule.isClosed_of_finiteDimensional W)
    (SpectralFilter.continuous_hermitianUnitaryPath_conj Q Q A)
    fun θ ↦ show _ ∈ 𝓐 from mul_mem (mul_mem (Matrix.hermitianUnitaryPath_mem 𝓐 hQ θ) hA)
      (Matrix.hermitianUnitaryPath_mem 𝓐 hQ _)

/-- An operator that commutes with `Q` is its own average. -/
theorem chargeAverage_of_commute {Q A : Matrix n n ℂ} (h : Commute A Q) :
    chargeAverage Q A = A := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [chargeAverage, heisenbergEvolution_of_commute h, intervalIntegral.integral_const,
    sub_zero, smul_smul, inv_mul_cancel₀ hpi, one_smul]

/-- **The average commutes with the charge**, when the eigenvalues of `Q` are integers in the
form `e^{2πiQ} = 1`. -/
theorem commute_chargeAverage {Q : Matrix n n ℂ} (hQ : hermitianUnitaryPath Q (2 * Real.pi) = 1)
    (A : Matrix n n ℂ) : Commute (chargeAverage Q A) Q := by
  have hQ' : hermitianUnitaryPath Q (-(2 * Real.pi)) = 1 := by
    have h := SpectralFilter.hermitianUnitaryPath_neg_mul Q (2 * Real.pi)
    rwa [hQ, mul_one] at h
  have hint := heisenbergEvolution_sub_eq_integral Q A (2 * Real.pi)
  rw [heisenbergEvolution, hQ, hQ', one_mul, mul_one, sub_self] at hint
  have hcomm (θ : ℝ) : heisenbergEvolution Q θ (Complex.I • (Q * A - A * Q)) =
      Complex.I • (Q * heisenbergEvolution Q θ A - heisenbergEvolution Q θ A * Q) := by
    simp only [heisenbergEvolution, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc,
      (commute_hermitianUnitaryPath (Commute.refl Q) θ).symm.eq]
    rw [mul_assoc _ Q, ← (commute_hermitianUnitaryPath (Commute.refl Q) (-θ)).symm.eq, ← mul_assoc]
  have hcont : Continuous fun θ ↦ heisenbergEvolution Q θ A :=
    SpectralFilter.continuous_hermitianUnitaryPath_conj Q Q A
  have hL := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) Q).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
  have hR := ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Q).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hL hR
  simp only [hcomm] at hint
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
    ((hcont.const_mul _).intervalIntegrable _ _) ((hcont.mul_const _).intervalIntegrable _ _),
    hL, hR] at hint
  have h0 : Q * (∫ θ in (0 : ℝ)..2 * Real.pi, heisenbergEvolution Q θ A) =
      (∫ θ in (0 : ℝ)..2 * Real.pi, heisenbergEvolution Q θ A) * Q := by
    have := hint.symm
    rw [smul_eq_zero] at this
    exact sub_eq_zero.mp (this.resolve_left Complex.I_ne_zero)
  simp only [Commute, SemiconjBy, chargeAverage, smul_mul_assoc, mul_smul_comm, h0]

/-- Averaging does not increase the norm. -/
theorem norm_chargeAverage_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) :
    ‖chargeAverage Q A‖ ≤ ‖A‖ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  unfold chargeAverage
  rw [← Complex.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_pos hpi]
  have h : ‖∫ θ in (0 : ℝ)..2 * Real.pi, heisenbergEvolution Q θ A‖ ≤ ‖A‖ * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦
      (norm_heisenbergEvolution hQ θ A).le
  rw [sub_zero, abs_of_pos hpi] at h
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, heisenbergEvolution Q θ A‖
      ≤ (2 * Real.pi)⁻¹ * (‖A‖ * (2 * Real.pi)) := by gcongr
    _ = ‖A‖ := by field_simp

/-- The average of a Hermitian matrix is Hermitian. -/
theorem isHermitian_chargeAverage {Q A : Matrix n n ℂ} (hQ : Q.IsHermitian) (hA : A.IsHermitian) :
    (chargeAverage Q A).IsHermitian := by
  let W := selfAdjoint.submodule ℝ (Matrix n n ℂ)
  exact inv_two_pi_smul_intervalIntegral_mem (s := (W : Set (Matrix n n ℂ))) W.convex
    (Submodule.isClosed_of_finiteDimensional W)
    (SpectralFilter.continuous_hermitianUnitaryPath_conj Q Q A) fun θ ↦ show IsSelfAdjoint _ by
      rw [IsSelfAdjoint, star_eq_conjTranspose, ← heisenbergEvolution_conjTranspose hQ, hA.eq]

/-- The average is additive. -/
theorem chargeAverage_sum {ι : Type*} (s : Finset ι) (Q : Matrix n n ℂ) (A : ι → Matrix n n ℂ) :
    chargeAverage Q (∑ i ∈ s, A i) = ∑ i ∈ s, chargeAverage Q (A i) := by
  have hcont (i : ι) : Continuous fun θ ↦ heisenbergEvolution Q θ (A i) :=
    SpectralFilter.continuous_hermitianUnitaryPath_conj Q Q (A i)
  simp only [chargeAverage, heisenbergEvolution, Finset.mul_sum, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun i θ ↦ hermitianUnitaryPath Q θ * A i *
    hermitianUnitaryPath Q (-θ)) fun i _ ↦ (hcont i).intervalIntegrable _ _, Finset.smul_sum]

section LocalNet

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {q : Finset V → Matrix n n ℂ} {R : ℕ}

/-- **Locality of the average.** For charges of range `R`, the average over the conjugations by
`e^{iθQ_Λ}` of an operator localized in `S` is localized in the `R`-neighbourhood of `S`: only the
charges of the regions meeting `S` act on it. -/
theorem chargeAverage_totalCharge_mem (hR : IsLocalNet region) (hq : IsLocalCharge region q)
    (hqR : HasChargeRange G q R) {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ region S) :
    chargeAverage (totalCharge q Finset.univ) A ∈ region (graphNeighborhood G S R) := by
  classical
  set s₁ := Finset.univ.powerset.filter fun Z ↦ ¬Disjoint Z S
  set s₂ := Finset.univ.powerset.filter fun Z ↦ Disjoint Z S
  have hsplit : totalCharge q Finset.univ = ∑ Z ∈ s₁, q Z + ∑ Z ∈ s₂, q Z := by
    rw [totalCharge, add_comm, Finset.sum_filter_add_sum_filter_not]
  have hmem₁ : ∑ Z ∈ s₁, q Z ∈ region (graphNeighborhood G S R) := by
    refine _root_.sum_mem fun Z hZ ↦ ?_
    by_cases h0 : q Z = 0
    · rw [h0]; exact zero_mem _
    · exact hR.mono (hqR.subset_graphNeighborhood h0 (Finset.mem_filter.mp hZ).2) (hq.mem Z)
  have hc₁₂ : Commute (∑ Z ∈ s₁, q Z) (∑ Z ∈ s₂, q Z) :=
    Commute.sum_left _ _ _ fun Z _ ↦ Commute.sum_right _ _ _ fun Z' _ ↦ hq.commute Z Z'
  have hc₂A : Commute (∑ Z ∈ s₂, q Z) A :=
    Commute.sum_left _ _ _ fun Z hZ ↦
      hR.commute_of_disjoint (Finset.mem_filter.mp hZ).2 (hq.mem Z) hA
  have heq : chargeAverage (totalCharge q Finset.univ) A = chargeAverage (∑ Z ∈ s₁, q Z) A := by
    simp only [chargeAverage, hsplit, heisenbergEvolution_add_of_commute hc₁₂ hc₂A]
  rw [heq]
  exact chargeAverage_mem _ hmem₁ (hR.mono subset_graphNeighborhood hA)

namespace LocalInteraction

variable {ι : Type*} {T : ι → Finset V}

/-- **The averaged interaction.** The terms of `Φ` averaged over the conjugations by `e^{iθQ_Λ}`,
for charges of range `R`; the term `i` is localized in the `R`-neighbourhood of `T i`.
Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec:charge`, the choice of the
decomposition `H = ∑_Z h_Z` with `[Q_Λ, h_Z] = 0`. -/
noncomputable def chargeAverage (hR : IsLocalNet region) (hq : IsLocalCharge region q)
    (hqR : HasChargeRange G q R) (Φ : LocalInteraction region T) :
    LocalInteraction region fun i ↦ graphNeighborhood G (T i) R where
  term i := ManyBody.chargeAverage (totalCharge q Finset.univ) (Φ.term i)
  mem i := chargeAverage_totalCharge_mem hR hq hqR (Φ.mem i)

variable (hR : IsLocalNet region) (hq : IsLocalCharge region q) (hqR : HasChargeRange G q R)
  (Φ : LocalInteraction region T)

@[simp] theorem chargeAverage_term (i : ι) : (Φ.chargeAverage hR hq hqR).term i =
    ManyBody.chargeAverage (totalCharge q Finset.univ) (Φ.term i) := rfl

/-- The terms of the averaged interaction commute with the total charge. -/
theorem commute_chargeAverage_term (i : ι) :
    Commute ((Φ.chargeAverage hR hq hqR).term i) (totalCharge q Finset.univ) :=
  commute_chargeAverage (hq.hermitianUnitaryPath_two_pi _) _

/-- The averaged terms have no larger norms. -/
theorem norm_chargeAverage_term_le (i : ι) : ‖(Φ.chargeAverage hR hq hqR).term i‖ ≤ ‖Φ.term i‖ :=
  norm_chargeAverage_le (hq.isHermitian_totalCharge _) _

/-- The average of a Hermitian term is Hermitian. -/
theorem isHermitian_chargeAverage_term {i : ι} (h : (Φ.term i).IsHermitian) :
    ((Φ.chargeAverage hR hq hqR).term i).IsHermitian :=
  isHermitian_chargeAverage (hq.isHermitian_totalCharge _) h

/-- If the Hamiltonian commutes with the total charge, averaging its terms does not change it. -/
theorem hamiltonian_chargeAverage [Fintype ι]
    (h : Commute Φ.hamiltonian (totalCharge q Finset.univ)) :
    (Φ.chargeAverage hR hq hqR).hamiltonian = Φ.hamiltonian := by
  simp only [hamiltonian, chargeAverage_term, ← chargeAverage_sum]
  exact chargeAverage_of_commute h

end LocalInteraction

end LocalNet

section UniformlyLocal

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V}
  {q : Finset V → Matrix (Config X) (Config X) ℂ} {Rq : ℕ}

/-- **The averaged interaction is uniformly local.** If `Φ` has supports of diameter at most `R`
and at most `v_R` sites, with norms summing to at most `b₀` at each site, then for charges of range
`R_q` the averaged interaction has supports of diameter at most `R + 2R_q` and at most `v_R N`
sites, with norms summing to at most `N b₀` at each site, where `N = ⌈|K_g| (R_q + 1)^{k_g + 1}⌉`
bounds the balls of radius `R_q`. -/
theorem IsUniformlyLocal.chargeAverage {R vR : ℕ} {b₀ Kg : ℝ} {kg : ℕ} {Φ : Interaction X T}
    (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) (hq : IsLocalCharge (supportedOperators X) q)
    (hqR : HasChargeRange G q Rq) :
    IsUniformlyLocal G (Φ.chargeAverage (isLocalNet_supportedOperators X) hq hqR) (R + 2 * Rq)
      (vR * ⌈|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1)⌉₊)
      (⌈|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1)⌉₊ * b₀) Kg kg where
  nonempty i := (hΦ.nonempty i).mono subset_graphNeighborhood
  edist_le i x hx y hy := by
    obtain ⟨x', hx', hxx'⟩ := mem_graphNeighborhood.mp hx
    obtain ⟨y', hy', hyy'⟩ := mem_graphNeighborhood.mp hy
    calc G.edist x y ≤ G.edist x x' + G.edist x' y' + G.edist y' y :=
          G.edist_triangle.trans (by rw [add_assoc]; exact add_le_add le_rfl G.edist_triangle)
      _ ≤ Rq + R + Rq := by
          rw [SimpleGraph.edist_comm] at hxx'
          gcongr
          exact hΦ.edist_le i x' hx' y' hy'
      _ = ((R + 2 * Rq : ℕ) : ℕ∞) := by push_cast; ring
  card_le i := (card_graphNeighborhood_le fun x _ ↦ by
    exact_mod_cast (card_graphBall_le_of_card_sphere_le hΦ.card_sphere_le x Rq).trans
      (Nat.le_ceil _)).trans (Nat.mul_le_mul_right _ (hΦ.card_le i))
  sum_norm_le x := by
    classical
    set N := ⌈|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1)⌉₊
    have hball : ((graphBall G x Rq).card : ℝ) ≤ N :=
      (card_graphBall_le_of_card_sphere_le hΦ.card_sphere_le x Rq).trans (Nat.le_ceil _)
    have hb₀ : 0 ≤ b₀ := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hΦ.sum_norm_le x)
    calc ∑ i with x ∈ graphNeighborhood G (T i) Rq,
          ‖(Φ.chargeAverage (isLocalNet_supportedOperators X) hq hqR).term i‖
        ≤ ∑ i with x ∈ graphNeighborhood G (T i) Rq, ‖Φ.term i‖ :=
          Finset.sum_le_sum fun i _ ↦ Φ.norm_chargeAverage_term_le _ hq hqR i
      _ ≤ ∑ y ∈ graphBall G x Rq, ∑ i with y ∈ T i, ‖Φ.term i‖ := by
          rw [Finset.sum_comm' (t' := Finset.univ.filter fun i ↦ x ∈ graphNeighborhood G (T i) Rq)
            (s' := fun i ↦ graphBall G x Rq ∩ T i) (by
              intro y i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
              constructor
              · rintro ⟨hy, hi⟩; exact ⟨⟨hy, hi⟩, mem_graphNeighborhood.mpr ⟨y, hi,
                  by rw [SimpleGraph.edist_comm]; exact mem_graphBall.mp hy⟩⟩
              · rintro ⟨⟨hy, hi⟩, -⟩; exact ⟨hy, hi⟩)]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨y, hy, hyx⟩ := mem_graphNeighborhood.mp (Finset.mem_filter.mp hi).2
          have hyB : y ∈ graphBall G x Rq ∩ T i := Finset.mem_inter.mpr
            ⟨mem_graphBall.mpr (by rw [SimpleGraph.edist_comm]; exact hyx), hy⟩
          rw [Finset.sum_const, nsmul_eq_mul]
          exact le_mul_of_one_le_left (norm_nonneg _)
            (by exact_mod_cast Finset.card_pos.mpr ⟨y, hyB⟩)
      _ ≤ ∑ _y ∈ graphBall G x Rq, b₀ := Finset.sum_le_sum fun y _ ↦ hΦ.sum_norm_le y
      _ ≤ N * b₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hball hb₀
  card_sphere_le := hΦ.card_sphere_le

end UniformlyLocal

end ManyBody
