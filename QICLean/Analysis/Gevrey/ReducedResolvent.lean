/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Gevrey.Jet
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Topology.ContinuousMap.Units

/-!
# Derivatives of the reduced resolvent of a gapped path

Let `g` be a path in a complex Banach algebra with an isolated spectral point `0`, spectral
projection `p` and reduced resolvent `q`, so that `g q = q g = 1 - p` and `p q = q p = 0`. The
mean value property on the circle of radius `Δ / 2` writes `q` as the average of `(g - z)⁻¹`.
Averages preserve the Gevrey bounds, hence `q` satisfies those of the resolvent.

This is Lemma `lem:inverse` of Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material.
The resolvents at the points of the circle are treated as one path in the Banach algebra of
continuous functions on the circle parameter, so no differentiation under the integral is needed.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ContDiff Real

namespace Gevrey

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `p` and `q` are the spectral projection at `0` and the reduced resolvent of `g`. -/
structure IsReducedResolvent (g p q : A) : Prop where
  g_mul_p : g * p = 0
  g_mul_q : g * q = 1 - p
  q_mul_g : q * g = 1 - p
  p_mul_q : p * q = 0
  q_mul_p : q * p = 0

namespace IsReducedResolvent

variable {g p q : A}

omit [NormedAlgebra ℂ A] in
theorem p_mul_p (h : IsReducedResolvent g p q) : p * p = p := by
  have := congrArg (· * p) h.q_mul_g
  simp only [mul_assoc, h.g_mul_p, mul_zero, sub_mul, one_mul] at this
  exact (sub_eq_zero.mp this.symm).symm

/-- The resolvent off the spectrum, in terms of the spectral projection and the reduced
resolvent. -/
theorem resolvent_mul {z : ℂ} (h : IsReducedResolvent g p q) (hz : z ≠ 0) {r w : A}
    (hr : r * (g - z • 1) = 1) (hw : (1 - z • q) * w = 1) : r = q * w - z⁻¹ • p := by
  have h1 : (g - z • 1) * (q * w - z⁻¹ • p) = 1 := by
    have e1 : (g - z • 1) * q = (1 - z • q) - p := by
      rw [sub_mul, h.g_mul_q, smul_mul_assoc, one_mul]; abel
    have e2 : p * w = p := by
      calc p * w = p * ((1 - z • q) * w) := by
            rw [← mul_assoc, mul_sub, mul_one, mul_smul_comm, h.p_mul_q, smul_zero, sub_zero]
        _ = p := by rw [hw, mul_one]
    have e3 : (g - z • 1) * (z⁻¹ • p) = -p := by
      rw [mul_smul_comm, sub_mul, h.g_mul_p, smul_mul_assoc, one_mul, zero_sub, smul_neg,
        smul_smul, inv_mul_cancel₀ hz, one_smul]
    rw [mul_sub, ← mul_assoc, e1, sub_mul, hw, e2, e3]; abel
  calc r = r * ((g - z • 1) * (q * w - z⁻¹ • p)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, hr, one_mul]

end IsReducedResolvent

/-- The parameter interval of a circle. -/
abbrev CircleParam : Type := Icc (0 : ℝ) (2 * π)

instance : Nonempty CircleParam := ⟨⟨0, by constructor <;> positivity⟩⟩

theorem two_pi_nonneg : (0 : ℝ) ≤ 2 * π := by positivity

/-- The average over the parameter of a circle, a linear map of norm at most one. -/
noncomputable def paramAverage : C(CircleParam, A) →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (projIcc 0 (2 * π) two_pi_nonneg θ)
      map_add' := fun f g ↦ by
        have hc (f : C(CircleParam, A)) :
            Continuous fun θ ↦ f (projIcc 0 (2 * π) two_pi_nonneg θ) :=
          f.continuous.comp continuous_projIcc
        simp only [add_apply]
        rw [intervalIntegral.integral_add ((hc f).intervalIntegrable _ _)
          ((hc g).intervalIntegrable _ _), smul_add]
      map_smul' := fun c f ↦ by
        simp only [smul_apply, RingHom.id_apply]
        rw [intervalIntegral.integral_smul, smul_comm] } 1 fun f ↦ by
    have h : ‖∫ θ in (0 : ℝ)..2 * π, f (projIcc 0 (2 * π) two_pi_nonneg θ)‖ ≤
        ‖f‖ * |2 * π - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ f.norm_coe_le_norm _
    have hpi : (0 : ℝ) < 2 * π := by positivity
    change ‖(2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (projIcc 0 (2 * π) two_pi_nonneg θ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
    rw [sub_zero, abs_of_pos hpi] at h
    calc _ ≤ (2 * π)⁻¹ * (‖f‖ * (2 * π)) := by gcongr
      _ = ‖f‖ := by field_simp

theorem norm_paramAverage_le : ‖(paramAverage : C(CircleParam, A) →L[ℝ] A)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem paramAverage_eq_circleAverage (f : C(CircleParam, A)) (F : ℂ → A) (R : ℝ)
    (h : ∀ θ : CircleParam, f θ = F (circleMap 0 R θ)) :
    paramAverage f = Real.circleAverage F 0 R := by
  change (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (projIcc 0 (2 * π) two_pi_nonneg θ) = _
  rw [Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le two_pi_nonneg] at hθ
  simp only [h, projIcc_of_mem two_pi_nonneg hθ]

private theorem circleAverage_inv_smul [CompleteSpace A] {R : ℝ} (hR : R ≠ 0) (p : A) :
    Real.circleAverage (fun z : ℂ ↦ z⁻¹ • p) 0 R = 0 := by
  rw [Real.circleAverage_eq_circleIntegral hR]
  have : (fun z : ℂ ↦ (z - 0)⁻¹ • z⁻¹ • p) = fun z : ℂ ↦ (z - 0) ^ (-2 : ℤ) • p := by
    funext z
    rw [smul_smul, sub_zero, ← mul_inv, ← sq, zpow_neg]; norm_cast
  rw [this, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num), zero_smul, smul_zero]

variable [CompleteSpace A]

/-- The reduced resolvent is the average of the resolvent over the circle of radius `Δ / 2`. -/
theorem IsReducedResolvent.circleAverage_eq {g p q : A} (h : IsReducedResolvent g p q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hq : ‖q‖ ≤ 1 / Δ) {r : ℂ → A}
    (hr : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), r z * (g - z • 1) = 1) :
    Real.circleAverage r 0 (Δ / 2) = q := by
  have hΔ2 : |Δ / 2| = Δ / 2 := abs_of_pos (by positivity)
  let w : ℂ → A := fun z ↦ Ring.inverse (1 - z • q)
  have hsmall : ∀ z ∈ closedBall (0 : ℂ) (Δ / 2), ‖z • q‖ < 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    calc ‖z • q‖ ≤ Δ / 2 * (1 / Δ) := by rw [norm_smul]; gcongr
      _ < 1 := by field_simp; norm_num
  have hunit : ∀ z ∈ closedBall (0 : ℂ) (Δ / 2), IsUnit (1 - z • q) :=
    fun z hz ↦ isUnit_one_sub_of_norm_lt_one (hsmall z hz)
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) (Δ / 2), DifferentiableAt ℂ (fun z ↦ q * w z) z := by
    intro z hz
    obtain ⟨u, hu⟩ := hunit z hz
    have h1 : DifferentiableAt ℂ Ring.inverse (1 - z • q) := by
      rw [← hu]
      exact (contDiffAt_ringInverse ℂ (n := 1) u).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z • q) z := by fun_prop
    exact (h1.comp z h2).const_mul q
  have hdc : DiffContOnCl ℂ (fun z ↦ q * w z) (ball 0 |Δ / 2|) := by
    rw [hΔ2]
    refine ⟨fun z hz ↦ (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    rw [closure_ball _ (by positivity)]
    exact fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt
  have hcongr : EqOn r (fun z ↦ q * w z - z⁻¹ • p) (sphere 0 |Δ / 2|) := by
    rw [hΔ2]
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith
    exact h.resolvent_mul hz0 (hr z hz)
      (Ring.mul_inverse_cancel _ (hunit z (sphere_subset_closedBall hz)))
  have hi1 : CircleIntegrable (fun z ↦ q * w z) 0 (Δ / 2) := by
    refine ContinuousOn.circleIntegrable (by positivity) fun z hz ↦ ?_
    exact (hdiff z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hi2 : CircleIntegrable (fun z : ℂ ↦ z⁻¹ • p) 0 (Δ / 2) := by
    refine ContinuousOn.circleIntegrable (by positivity) fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith
    exact ((continuousAt_inv₀ hz0).smul continuousAt_const).continuousWithinAt
  rw [Real.circleAverage_congr_sphere hcongr, Real.circleAverage_fun_sub hi1 hi2,
    circleAverage_inv_smul (by positivity), sub_zero, hdc.circleAverage]
  simp [w]

/-- **Lemma `lem:inverse`** of arXiv:1508.00570v2 (Supplemental Material). If the derivatives of
positive order of `g` satisfy the Gevrey bound with constants `K, c`, and the resolvent of `g` has
norm at most `2 / Δ` on the circle of radius `Δ / 2`, then the reduced resolvent is smooth and its
derivatives satisfy the bound with constants `2 / Δ` and `(K / Δ) 2 c (4π²/3)`.

**Local fix (size of `K`):** the condition `Δ ≤ 2 (4π²/3) K` is used in the printed induction but
not stated there; see `docs/paper-gaps/gmc15_gevrey_constants.tex`. -/
theorem exists_isJet_reducedResolvent {α : ℝ} (hα : 0 ≤ α) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {g : ℕ → ℝ → A} (hg : IsJet I g) {p q : ℝ → A} {Δ K c : ℝ} (hΔ : 0 < Δ) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hpq : ∀ s ∈ I, IsReducedResolvent (g 0 s) (p s) (q s))
    (hq : ∀ s ∈ I, ‖q s‖ ≤ 1 / Δ)
    (hres : ∀ s ∈ I, ∀ z ∈ sphere (0 : ℂ) (Δ / 2), ∃ r : A, (g 0 s - z • 1) * r = 1 ∧
      r * (g 0 s - z • 1) = 1 ∧ ‖r‖ ≤ 2 / Δ)
    (hgb : ∀ k, ∀ s ∈ I, ‖g (k + 1) s‖ ≤ K * c ^ (k + 1) * weight α (k + 1))
    (hKΔ : Δ ≤ 2 * sumConst * K) :
    ∃ Q : ℕ → ℝ → A, IsJet I Q ∧ EqOn (Q 0) q I ∧
      Bound α I 0 (2 / Δ) (2 * c * (K / Δ) * sumConst) Q := by
  have hmem (θ : CircleParam) : circleMap 0 (Δ / 2) θ ∈ sphere (0 : ℂ) (Δ / 2) :=
    circleMap_mem_sphere _ (by positivity) _
  let ζ : C(CircleParam, A) :=
    ⟨fun θ ↦ circleMap 0 (Δ / 2) θ • 1, by fun_prop⟩
  let κ : A →L[ℝ] C(CircleParam, A) := ContinuousLinearMap.const ℝ CircleParam
  have hκ (x : A) (θ : CircleParam) : κ x θ = x := rfl
  let a : ℕ → ℝ → C(CircleParam, A) := fun k s ↦ if k = 0 then κ (g 0 s) - ζ else κ (g k s)
  have ha : IsJet I a := by
    intro k s hs
    have h := hg.clm κ k s hs
    rcases k with _ | k
    · simpa [a] using h.sub_const ζ
    · simpa [a] using h
  have hunit : ∀ s ∈ I, IsUnit (a 0 s) := by
    intro s hs
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    intro θ
    obtain ⟨r, h1, h2, -⟩ := hres s hs _ (hmem θ)
    exact ⟨⟨_, r, h1, h2⟩, rfl⟩
  let r0 : ℝ → C(CircleParam, A) := fun s ↦ Ring.inverse (a 0 s)
  have har : ∀ s ∈ I, a 0 s * r0 s = 1 := fun s hs ↦ Ring.mul_inverse_cancel _ (hunit s hs)
  have hra : ∀ s ∈ I, r0 s * a 0 s = 1 := fun s hs ↦ Ring.inverse_mul_cancel _ (hunit s hs)
  have hsmooth : ContDiffOn ℝ ∞ (a 0) I := ha.contDiffOn hI
  let r : ℕ → ℝ → C(CircleParam, A) := fun k ↦ iteratedDerivWithin k r0 I
  have hr : IsJet I r := isJet_iteratedDerivWithin hI (contDiffOn_inverse hsmooth har hra)
  have hr0 (s : ℝ) : r 0 s = r0 s := by simp [r]
  have hinv : ∀ s ∈ I, ∀ θ : CircleParam, (r0 s θ) * (g 0 s - circleMap 0 (Δ / 2) θ • 1) = 1 :=
    fun s hs θ ↦ by simpa [a, ζ, hκ] using congrArg (fun f : C(CircleParam, A) ↦ f θ) (hra s hs)
  have hrnorm : ∀ s ∈ I, ‖r 0 s‖ ≤ 2 / Δ := by
    intro s hs
    rw [hr0, ContinuousMap.norm_le _ (by positivity)]
    intro θ
    obtain ⟨x, h1, -, h3⟩ := hres s hs _ (hmem θ)
    have : r0 s θ = x := by
      calc r0 s θ = r0 s θ * ((g 0 s - circleMap 0 (Δ / 2) θ • 1) * x) := by rw [h1, mul_one]
        _ = x := by rw [← mul_assoc, hinv s hs θ, one_mul]
    rwa [this]
  have hb := bound_inverse hα hI ha hr (fun s hs ↦ by rw [hr0]; exact har s hs)
    (fun s hs ↦ by rw [hr0]; exact hra s hs) hK hc (by positivity) hrnorm
    (fun k s hs ↦ by
      refine le_trans ?_ (hgb k s hs)
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro θ
      simp [a, hκ])
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hΔ]; linarith)
  refine ⟨fun k s ↦ paramAverage (r k s), hr.clm paramAverage, ?_, ?_⟩
  · intro s hs
    let F : ℂ → A := fun z ↦ Ring.inverse (g 0 s - z • 1)
    have hF : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), F z * (g 0 s - z • 1) = 1 := by
      intro z hz
      obtain ⟨x, h1, h2, -⟩ := hres s hs z hz
      exact Ring.inverse_mul_cancel _ ⟨⟨_, x, h1, h2⟩, rfl⟩
    have h1 : paramAverage (r 0 s) = Real.circleAverage F 0 (Δ / 2) := by
      refine paramAverage_eq_circleAverage _ F _ fun θ ↦ ?_
      obtain ⟨x, h1, -, -⟩ := hres s hs _ (hmem θ)
      rw [hr0]
      calc r0 s θ = r0 s θ * ((g 0 s - circleMap 0 (Δ / 2) θ • 1) * x) := by rw [h1, mul_one]
        _ = x := by rw [← mul_assoc, hinv s hs θ, one_mul]
        _ = F _ * ((g 0 s - circleMap 0 (Δ / 2) θ • 1) * x) := by
          rw [← mul_assoc, hF _ (hmem θ), one_mul]
        _ = F _ := by rw [h1, mul_one]
    exact h1.trans ((hpq s hs).circleAverage_eq hΔ (hq s hs) hF)
  · have e : 2 * c * (K / Δ) * sumConst = 2 / Δ * K * c * sumConst := by ring
    intro k s hs
    rw [e]
    refine le_trans ?_ (hb k s hs)
    exact ((paramAverage (A := A)).le_of_opNorm_le norm_paramAverage_le (r k s)).trans_eq
      (one_mul _)

end Gevrey
