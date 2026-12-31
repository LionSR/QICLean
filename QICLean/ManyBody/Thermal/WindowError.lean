/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.OptimalWindow
public import QICLean.Analysis.Real.ExponentialWindowError
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Stability of the optimal Gibbs comparison in matrix order

A common majorant on the energy differences of two Hamiltonians gives
an inequality for a signed sum of forward correlations. This includes
the three simultaneous errors from the optimal window estimate. The mean
and the exterior mass constraints are needed only after testing.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}
  [Nonempty α] [Nonempty δ]

/-- Joint comparison of filtered correlations. Each filter may have its
own real coefficient. It suffices to check a single scalar inequality on
the dimensionless energy differences. -/
theorem sum_forwardCorrelation_filterTransition_le (β : ℝ) (hH : H.IsHermitian)
    (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) {κ : Type*} [Fintype κ]
    (f : κ → ℂ → ℂ) (w : κ → ℝ) (u v b : ℝ)
    (hf : ∀ x ∈ spectrum ℝ (β • transitionGenerator H K),
      ∑ i, w i * ‖f i x‖ ^ 2 ≤ u + v * x + b * Real.exp (-x)) :
    ∑ i, w i • forwardCorrelation (gibbsState β H) (filterTransition β H K (f i) a) ≤
      u • forwardCorrelation (gibbsState β H) a +
      v • (β • energyChange (gibbsState β H) H K a) +
      (b * (gibbsPartition β K / gibbsPartition β H)) • backwardCorrelation (gibbsState β K) a := by
  let V := thermalColumns β K a
  let X := β • transitionGenerator H K
  let z := (gibbsPartition β H)⁻¹
  have hh : X.IsHermitian := (transitionGenerator_isHermitian hH hK).smul (IsSelfAdjoint.all β)
  have hm {B C : Matrix (α × δ) (α × δ) ℂ} (h : B ≤ C) :
      z • (Vᴴ * B * V) ≤ z • (Vᴴ * C * V) := by
    rw [Matrix.le_iff, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same V).smul
      (inv_nonneg.mpr (gibbsPartition_pos β hH).le)
  have h := hm (hh.cfc_sum_le_affine_exp f w u v b hf)
  obtain ⟨ha, hb, hc⟩ := thermalColumns_gibbs_gram β H hK a
  have he (i : κ) :
      w i • forwardCorrelation (gibbsState β H) (filterTransition β H K (f i) a) =
      z • (w i • ((cfc (f i) X * V)ᴴ * exp X * (cfc (f i) X * V))) := by
    rw [(thermalColumns_gibbs_gram β H hK _).1, thermalColumns_filterTransition β hH hK,
      smul_comm (w i) z]
  simp only [he]
  rw [ha, hc, mul_smul b, hb, smul_comm u z, smul_comm β z, smul_comm v z, smul_comm b z]
  simpa only [X, V, z, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Finset.smul_sum, smul_add, conjTranspose_mul,
    Matrix.mul_assoc] using h

/-- Filter retaining the low energy ray, including the endpoint. -/
noncomputable def lowerEnergyRay (l : ℝ) (x : ℂ) : ℂ := if x.re ≤ l then 1 else 0

/-- The change of half exponential when a dimensionless transfer is
assigned to the contact point in its region. -/
noncomputable def energyWindowAmplitude (t r z : ℝ) (x : ℂ) : ℂ :=
  ↑(Real.exp (-(x.re - t) / 2) - Real.exp (-Real.expWindowAtom r z (x.re - t) / 2))

private theorem window_filter_estimate (t : ℝ) {r z : ℝ} (hr : 0 < r)
    (hz : 0 ≤ z) (hk : z ≤ Real.expWindowBalance r) (x : ℝ) :
    Real.exp z * Real.expForwardCost (r + z) * ‖outsideEnergyWindow (t - r) (t + r) x‖ ^ 2 +
      Real.expWindowLeftCost r z * ‖lowerEnergyRay (t - r) x‖ ^ 2 +
      ‖energyWindowAmplitude t r z x‖ ^ 2 ≤
        Real.exp z * (z - 1 - t) + Real.exp z * x + Real.exp t * Real.exp (-x) := by
  have he := Real.expWindow_error hr hz hk (x - t)
  rw [show -(x - t) = t + -x by ring, Real.exp_add] at he
  have h1 : x - t ≤ -r ↔ x ≤ t - r := by constructor <;> intro <;> linarith
  have h2 : r ≤ x - t ↔ t + r ≤ x := by constructor <;> intro <;> linarith
  simp only [h1, h2] at he
  simp only [outsideEnergyWindow, lowerEnergyRay, energyWindowAmplitude, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show -(x - t) = t + -x by ring]
  split_ifs at he ⊢ <;> simp only [norm_zero, norm_one, one_pow, zero_pow (by decide : 2 ≠ 0)]
    <;> linarith

/-- Three simultaneous estimates in matrix order. Each exterior component
incurs the common window cost, the low ray incurs an additional cost,
and the error in the thermal amplitude contributes its own Gram matrix. -/
theorem gibbs_energyWindow_stability (β t : ℝ) {r z : ℝ} (hr : 0 < r)
    (hz : 0 ≤ z) (hk : z ≤ Real.expWindowBalance r)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let A := fun f ↦ forwardCorrelation (gibbsState β H) (filterTransition β H K f a)
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    (Real.exp z * Real.expForwardCost (r + z)) • A (outsideEnergyWindow (t - r) (t + r)) +
        Real.expWindowLeftCost r z • A (lowerEnergyRay (t - r)) +
        A (energyWindowAmplitude t r z) ≤
      (Real.exp z * (z - 1 - t)) • forwardCorrelation (gibbsState β H) a +
        Real.exp z • (β • energyChange (gibbsState β H) H K a) +
        c • backwardCorrelation (gibbsState β K) a := by
  let f : Fin 3 → ℂ → ℂ :=
    ![outsideEnergyWindow (t - r) (t + r), lowerEnergyRay (t - r), energyWindowAmplitude t r z]
  let w : Fin 3 → ℝ :=
    ![Real.exp z * Real.expForwardCost (r + z), Real.expWindowLeftCost r z, 1]
  have h := sum_forwardCorrelation_filterTransition_le β hH hK a f w
    (Real.exp z * (z - 1 - t)) (Real.exp z) (Real.exp t) (fun x _ ↦ by
      rw [Fin.sum_univ_three, show w 2 = 1 from rfl, one_mul]
      exact window_filter_estimate t hr hz hk x)
  rw [Fin.sum_univ_three, show w 2 = 1 from rfl, one_smul] at h
  exact h


/-- The gap from the optimal Gibbs comparison bounds the change in
half exponential and the low energy ray penalty in the same inequality.
No division by the tested forward weight is required. -/
theorem trace_mul_gibbs_energyWindow_stability [Fintype ι] (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ)
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re)
    (he : p * (P * forwardCorrelation (gibbsState β H) a).trace.re ≤
      (P * forwardCorrelation (gibbsState β H)
        (filterTransition β H K (outsideEnergyWindow (t - r) (t + r)) a)).trace.re) :
    let A := fun f ↦ (P * forwardCorrelation (gibbsState β H) (filterTransition β H K f a)).trace.re
    let z := Real.expWindowShift r p
    Real.expWindowBound r p * (P * forwardCorrelation (gibbsState β H) a).trace.re +
        Real.expWindowLeftCost r z * A (lowerEnergyRay (t - r)) +
        A (energyWindowAmplitude t r z) ≤
      Real.exp t * (gibbsPartition β K / gibbsPartition β H) *
        (P * backwardCorrelation (gibbsState β K) a).trace.re := by
  obtain ⟨hz, hk, _, _⟩ := Real.expWindowShift_spec hr hp.1
  have h := hP.re_trace_mul_le_re_trace_mul (gibbs_energyWindow_stability β t hr hz hk hH hK a)
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_left hC (Real.exp_pos (Real.expWindowShift r p)).le
  have h2 := mul_le_mul_of_nonneg_left he
    (mul_nonneg (Real.exp_pos (Real.expWindowShift r p)).le
      (Real.expForwardCost_nonneg (r + Real.expWindowShift r p)))
  dsimp only [Real.expWindowBound]
  linarith only [h, h1, h2]


variable [Fintype ι] {P : Matrix ι ι ℂ}

omit [Nonempty δ] [DecidableEq δ] in
/-- The kernel of a positive test of the forward Gibbs correlation is
independent of the inverse temperature. -/
theorem trace_mul_forwardCorrelation_gibbs_nonpos_iff (β : ℝ) (hH : H.IsHermitian)
    (a : ι → Matrix δ α ℂ) (hP : P.PosSemidef) :
    (P * forwardCorrelation (gibbsState β H) a).trace.re ≤ 0 ↔
      ∀ i, transitionCombination a P i = 0 := by
  let S := exp ((-β / 2) • H)
  let T := exp ((β / 2) • H)
  let b := fun i ↦ a i * S
  have hs : S.IsHermitian := (hH.smul (IsSelfAdjoint.all (-β / 2))).exp
  have he (x y : ℝ) : exp (x • H) * exp (y • H) = exp ((x + y) • H) := by
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _)]
  have hs2 : S * S = exp (-β • H) := by
    unfold S
    rw [he, show -β / 2 + -β / 2 = -β by ring]
  have hi : S * T = 1 := by
    unfold S T
    rw [he, show -β / 2 + β / 2 = 0 by ring, zero_smul, NormedSpace.exp_zero]
  have ha : forwardCorrelation (exp (-β • H)) a = forwardCorrelation 1 b := by
    ext i j
    simp only [forwardCorrelation, of_apply, b, Matrix.one_mul, conjTranspose_mul, hs.eq]
    rw [← hs2, Matrix.mul_assoc S S, Matrix.trace_mul_comm S]
    simp only [Matrix.mul_assoc]
  have hc : gibbsState β H = (gibbsPartition β H)⁻¹ • exp (-β • H) := rfl
  have hg (i : ι) : transitionCombination b P i = transitionCombination a P i * S := by
    simp only [transitionCombination, b, Matrix.sum_mul, Matrix.smul_mul]
  have hz := inv_pos.mpr (gibbsPartition_pos β hH)
  have heq (x : ℝ) : (gibbsPartition β H)⁻¹ * x ≤ 0 ↔ x ≤ 0 :=
    ⟨fun h ↦ nonpos_of_mul_nonpos_right h hz, mul_nonpos_of_nonneg_of_nonpos hz.le⟩
  rw [hc, forwardCorrelation_smul, ha, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul,
    heq, trace_mul_forwardCorrelation_one_nonpos_iff b hP]
  constructor
  · intro h i
    have hh := congrArg (fun M ↦ M * T) (h i)
    simpa only [hg, Matrix.mul_assoc, hi, Matrix.mul_one, Matrix.zero_mul] using hh
  · intro h i
    rw [hg, h, Matrix.zero_mul]


/-- Equality in the optimal bound forces the amplitude error to vanish
on every combination in the range of the test. Before balance all these
combinations have zero component on the lower ray as well. -/
theorem filterTransition_eq_zero_of_expWindowBound_eq (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ)
    (hP : P.PosSemidef) {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re)
    (he : p * (P * forwardCorrelation (gibbsState β H) a).trace.re ≤
      (P * forwardCorrelation (gibbsState β H)
        (filterTransition β H K (outsideEnergyWindow (t - r) (t + r)) a)).trace.re)
    (h : Real.expWindowBound r p * (P * forwardCorrelation (gibbsState β H) a).trace.re =
      Real.exp t * (gibbsPartition β K / gibbsPartition β H) *
        (P * backwardCorrelation (gibbsState β K) a).trace.re) :
    let z := Real.expWindowShift r p
    (∀ i, transitionCombination (filterTransition β H K (energyWindowAmplitude t r z) a) P i = 0) ∧
    (z ≠ Real.expWindowBalance r →
      ∀ i, transitionCombination (filterTransition β H K (lowerEnergyRay (t - r)) a) P i = 0) := by
  classical
  let z := Real.expWindowShift r p
  let A := fun f ↦ (P * forwardCorrelation (gibbsState β H) (filterTransition β H K f a)).trace.re
  have hn (f : ℂ → ℂ) : 0 ≤ A f :=
    hP.re_trace_mul_nonneg
      (energyEntropyBound_between_gibbsStates β hH hK (filterTransition β H K f a)).left
  have hz : 0 ≤ Real.expWindowLeftCost r z :=
    Real.expWindowLeftCost_nonneg hr (Real.expWindowShift_spec hr hp.1).2.1
  have hh := trace_mul_gibbs_energyWindow_stability β t hH hK a hP hr hp hC he
  dsimp only at hh
  rw [← h] at hh
  have ha : Real.expWindowLeftCost r z * A (lowerEnergyRay (t - r)) +
      A (energyWindowAmplitude t r z) ≤ 0 := by
    unfold A z
    linarith only [hh]
  constructor
  · apply (trace_mul_forwardCorrelation_gibbs_nonpos_iff β hH _ hP).mp
    exact (le_add_of_nonneg_left (mul_nonneg hz (hn _))).trans ha
  · intro hne
    have hl := lt_of_le_of_ne hz (Ne.symm (mt (Real.expWindowLeftCost_eq_zero_iff hr).mp hne))
    apply (trace_mul_forwardCorrelation_gibbs_nonpos_iff β hH _ hP).mp
    exact nonpos_of_mul_nonpos_right ((le_add_of_nonneg_right (hn _)).trans ha) hl


end ManyBody
