/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OverlapExponent
import QICLean.Analysis.Real.BinaryTilt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform bounds in the overlap order

Compare derivatives on `[0, 1/2]`, then use reflection. The global
sixth-order remainder tends to zero at both endpoint powers. The
best uniform bound over powers is attained at `1/2`.
-/

@[expose] public section

open Set

namespace Real

variable {s r : ℝ}

private theorem half_mono {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f (d x) x)
    (hn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ d x) : MonotoneOn f (Icc 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hn x (interior_subset hx)

private theorem half_sub {f g d e : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f (d x) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (e x) x)
    (h0 : f 0 = g 0) (hle : ∀ x ∈ Icc (0 : ℝ) (1 / 2), d x ≤ e x)
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : f s ≤ g s := by
  have h := half_mono (f := fun x ↦ g x - f x) (d := fun x ↦ e x - d x)
    (fun x hx ↦ (hg x hx).fun_sub (hf x hx)) (fun x hx ↦ sub_nonneg.mpr (hle x hx))
  simpa only [h0, sub_self, sub_nonneg] using h (left_mem_Icc.mpr (by norm_num)) hs hs.1

private theorem in_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨hx.1, hx.2.trans (by norm_num)⟩

private theorem ordered {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hr : 0 ≤ r) :
    x * r ≤ (1 - x) * r :=
  mul_le_mul_of_nonneg_right (by linarith only [hx.2]) hr

/-- The optimal cost is monotone up to power one half. -/
theorem monotoneOn_overlapExponent (hr : 0 ≤ r) :
    MonotoneOn (fun x ↦ overlapExponent x r) (Icc 0 (1 / 2)) :=
  half_mono (fun _ hx ↦ hasDerivAt_overlapExponent (in_unit hx) hr) fun _ hx ↦
    sub_nonneg.mpr (logSpecht_mono (mul_nonneg (by norm_num) (mul_nonneg hx.1 hr))
      (mul_le_mul_of_nonneg_left (ordered hx hr) (by norm_num)))

/-- Uniform optimal exponent for the Chernoff overlap. -/
theorem overlapExponent_le_log_cosh (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    overlapExponent s r ≤ log (cosh (r / 2)) := by
  rw [← overlapExponent_half hr]
  rcases le_total s (1 / 2) with h | h
  · exact monotoneOn_overlapExponent hr ⟨hs.1, h⟩ (right_mem_Icc.mpr (by norm_num)) h
  rw [← overlapExponent_one_sub s]
  have h' : 1 - s ≤ 1 / 2 := by linarith only [h]
  exact monotoneOn_overlapExponent hr ⟨sub_nonneg.mpr hs.2, h'⟩ (right_mem_Icc.mpr (by norm_num)) h'

private theorem half_sq (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hr : 0 ≤ r) :
    overlapExponent s r ≤ s * (1 - s) * r ^ 2 / 2 := by
  have hg (x : ℝ) (_ : x ∈ Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt (fun t ↦ t * (1 - t) * r ^ 2 / 2)
        (((1 - x) * r) ^ 2 / 2 - (x * r) ^ 2 / 2) x := by
    refine ((((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).mul_const
      (r ^ 2)).div_const 2).congr_deriv ?_
    ring
  refine half_sub (fun _ hx ↦ hasDerivAt_overlapExponent (in_unit hx) hr) hg
    (by simp) ?_ hs
  intro x hx
  linarith only [logSpecht_sub_le_sq (mul_nonneg hx.1 hr) (ordered hx hr)]

/-- Subgaussian estimate with exact dependence on the power. -/
theorem overlapExponent_le_sq (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    overlapExponent s r ≤ s * (1 - s) * r ^ 2 / 2 := by
  rcases le_total s (1 / 2) with h | h
  · exact half_sq ⟨hs.1, h⟩ hr
  rw [← overlapExponent_one_sub s, mul_comm s]
  simpa only [sub_sub_cancel] using
    half_sq (s := 1 - s) ⟨sub_nonneg.mpr hs.2, by linarith⟩ hr

private theorem half_remainder (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hr : 0 ≤ r) :
    overlapExponent s r - s * (1 - s) * r ^ 2 / 2 +
        (1 - s ^ 5 - (1 - s) ^ 5) * r ^ 4 / 180 ∈
      Icc 0 ((1 - s ^ 7 - (1 - s) ^ 7) * r ^ 6 / 2835) := by
  let P (x : ℝ) := x * (1 - x) * r ^ 2 / 2 - (1 - x ^ 5 - (1 - x) ^ 5) * r ^ 4 / 180
  let Q (x : ℝ) := (1 - x ^ 7 - (1 - x) ^ 7) * r ^ 6 / 2835
  let U (x : ℝ) := (x * r) ^ 2 / 2 - (x * r) ^ 4 / 36
  let W (x : ℝ) := (x * r) ^ 6 / 405
  have hd (n : ℕ) (x a : ℝ) :
      HasDerivAt (fun y ↦ (1 - y ^ n - (1 - y) ^ n) * a)
        ((n * (1 - x) ^ (n - 1) - n * x ^ (n - 1)) * a) x := by
    refine (((((hasDerivAt_id' x).fun_pow n).const_sub 1).fun_sub
      (((hasDerivAt_id' x).const_sub 1).fun_pow n)).mul_const a).congr_deriv ?_
    ring
  have hp (x : ℝ) (_ : x ∈ Icc (0 : ℝ) (1 / 2)) : HasDerivAt P (U (1 - x) - U x) x := by
    refine (((((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).mul_const
      (r ^ 2)).div_const 2).fun_sub ((hd 5 x (r ^ 4)).div_const 180)).congr_deriv ?_
    unfold U
    norm_num
    ring
  have hq (x : ℝ) : HasDerivAt Q (W (1 - x) - W x) x := by
    refine ((hd 7 x (r ^ 6)).div_const 2835).congr_deriv ?_
    unfold W
    norm_num
    ring
  have hpq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt (fun y ↦ P y + Q y) (U (1 - x) - U x + (W (1 - x) - W x)) x :=
    (hp x hx).fun_add (hq x)
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :=
    hasDerivAt_overlapExponent (in_unit hx) hr
  have hl : P s ≤ overlapExponent s r := by
    refine half_sub hp he (by simp [P]) ?_ hs
    intro x hx
    unfold U
    linarith only [(logSpecht_remainder_sub (mul_nonneg hx.1 hr) (ordered hx hr)).1]
  have hu : overlapExponent s r ≤ P s + Q s := by
    refine half_sub he hpq (by norm_num [P, Q]) ?_ hs
    intro x hx
    unfold U W
    linarith only [(logSpecht_remainder_sub (mul_nonneg hx.1 hr) (ordered hx hr)).2]
  unfold P at hl
  unfold P Q at hu
  constructor <;> linarith only [hl, hu]

/-- **Global fourth-order correction with sixth-order error.**
Both polynomial coefficients vanish at the two endpoint powers. -/
theorem overlapExponent_remainder (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    overlapExponent s r - s * (1 - s) * r ^ 2 / 2 +
        (1 - s ^ 5 - (1 - s) ^ 5) * r ^ 4 / 180 ∈
      Icc 0 ((1 - s ^ 7 - (1 - s) ^ 7) * r ^ 6 / 2835) := by
  rcases le_total s (1 / 2) with h | h
  · exact half_remainder ⟨hs.1, h⟩ hr
  have hu := half_remainder (s := 1 - s) ⟨sub_nonneg.mpr hs.2, by linarith⟩ hr
  rw [overlapExponent_one_sub, sub_sub_cancel] at hu
  convert hu using 1 <;> ring_nf

end Real
