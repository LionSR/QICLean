/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PinskerRemainder

/-!
# Vajda's sharp lower bound

The argument `d` uses the full ℓ¹ norm, twice total variation. We take
the dual definition by a supremum and prove attainment on `[0,2)`.
The two-level experiment attaining the minimum in the primal problem
is constructed in `Entropy.Relative.OptimalPinsker`.
-/

@[expose] public section

open Set

namespace Real

/-- Vajda's function on `0 ≤ d < 2`, with the convention that the
distance is the full trace norm. -/
noncomputable def vajda (d : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ d * t - logSpecht (2 * t)) '' Ici 0)

/-- Trace norm attained at dual parameter `t ≥ 0`. -/
noncomputable def spechtResponse (t : ℝ) : ℝ :=
  t * (1 - (cosh t / sinh t - 1 / t) ^ 2)

variable {d t : ℝ}

@[simp]
theorem spechtResponse_zero : spechtResponse 0 = 0 := by simp [spechtResponse]

/-- The response is no larger than the parameter. -/
theorem spechtResponse_le (ht : 0 ≤ t) : spechtResponse t ≤ t :=
  mul_le_of_le_one_right ht (sub_le_self _ (sq_nonneg _))

/-- All distances below two are realized. -/
theorem exists_spechtResponse (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ t ≥ (0 : ℝ), spechtResponse t = d := by
  rcases hd.1.eq_or_lt with h | h
  · exact ⟨0, le_rfl, spechtResponse_zero.trans h⟩
  obtain ⟨w, hw, he⟩ := exists_spechtTilt_sub_eq
    (show d / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by positivity, by linarith [hd.2]⟩)
  refine ⟨w / 2, by positivity, ?_⟩
  rw [spechtResponse, ← spechtTilt_deriv (by positivity), show 2 * (w / 2) = w by ring, he]
  ring

/-- The stationary point is a global maximum in the dual problem. -/
theorem isGreatest_vajda (ht : 0 ≤ t) (he : spechtResponse t = d) :
    IsGreatest ((fun s : ℝ ↦ d * s - logSpecht (2 * s)) '' Ici 0)
      (d * t - logSpecht (2 * t)) := by
  refine ⟨⟨t, ht, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp only [spechtResponse_zero] at he
    subst d
    simpa using logSpecht_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
  have h := logSpecht_tangent ht hs
  unfold spechtResponse at he
  rw [he] at h
  linarith only [h]

/-- Closed form of the optimum given a solution of the scalar equation. -/
theorem vajda_eq (ht : 0 ≤ t) (he : spechtResponse t = d) :
    vajda d = d * t - logSpecht (2 * t) :=
  (isGreatest_vajda ht he).csSup_eq

@[simp]
theorem vajda_zero : vajda 0 = 0 := by
  simp [vajda_eq le_rfl spechtResponse_zero]

/-- All affine minorants in the dual definition. -/
theorem le_vajda (hd : d ∈ Ico (0 : ℝ) 2) (ht : 0 ≤ t) :
    d * t - logSpecht (2 * t) ≤ vajda d := by
  obtain ⟨s, hs, he⟩ := exists_spechtResponse hd
  rw [vajda_eq hs he]
  exact (isGreatest_vajda hs he).2 ⟨t, ht, rfl⟩

/-- The explicit curve is globally below Vajda's sharp function. -/
theorem pinskerCurve_le_vajda (hd : d ∈ Ico (0 : ℝ) 2) :
    pinskerCurve d ≤ vajda d := by
  obtain ⟨t, ht, he⟩ := pinskerCurve_le_dual hd
  exact he.trans (le_vajda hd ht)

/-- **Twelfth-order expansion with explicit error** on the full unit interval. -/
theorem vajda_remainder (hd : d ∈ Icc (0 : ℝ) 1) :
    0 ≤ vajda d - pinskerPoly d ∧ vajda d - pinskerPoly d ≤ d ^ 14 / 100000 := by
  have h : d ∈ Ico (0 : ℝ) 2 := ⟨hd.1, hd.2.trans_lt (by norm_num)⟩
  refine ⟨sub_nonneg.mpr ((pinskerPoly_le_pinskerCurve h).trans (pinskerCurve_le_vajda h)), ?_⟩
  obtain ⟨t, ht, he⟩ := exists_spechtResponse h
  rw [vajda_eq ht he]
  linarith only [pinsker_dual_le_poly_add hd ht]

end Real
