/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.AnalyticClustering
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A tangent bound for analytic clustering

A single affine lower bound for a propagation cost gives an upper bound
for the best exponent over *all* spatial tilts. Equality at a trial
point certifies global optimality and uniqueness. This also gives
two-sided estimates from approximate solutions of the balance equation.
-/

@[expose] public section

open Real

namespace SineStrip

variable {x s u d c v A : ℝ}

/-- Exact discrepancy between the tangent bound and the achieved exponent.
Both terms on the right are nonnegative for `0 ≤ s d ≤ v + c`. -/
theorem stripPower_discrepancy (hx : 0 < x) (s v c d : ℝ) :
    ((x ^ 2 + c ^ 2) - d ^ 2 * (s * stripPower x v) ^ 2) * (x ^ 2 + v ^ 2) =
      (v * c - x ^ 2) ^ 2 + x ^ 2 * ((v + c) ^ 2 - (s * d) ^ 2) := by
  have hp : 0 < x ^ 2 + v ^ 2 := by positivity
  rw [stripPower, mul_pow s, div_pow, sq_sqrt hp.le, sub_mul, mul_assoc (d ^ 2),
    mul_assoc (s ^ 2), div_mul_cancel₀ _ hp.ne']
  ring

/-- **Tangent certificate.** If `s d - c` is below the propagation cost
`v`, the optimized rate cannot exceed `√(x²+c²) / d`. Equality requires
both contact with the line and the scalar balance equation. -/
theorem stripPower_le_of_line (hx : 0 < x) (hs : 0 ≤ s) (hd : 0 < d)
    (hl : s * d ≤ v + c) :
    s * stripPower x v ≤ √(x ^ 2 + c ^ 2) / d ∧
      (s * stripPower x v = √(x ^ 2 + c ^ 2) / d ↔ v * c = x ^ 2 ∧ s * d = v + c) := by
  let R := s * stripPower x v
  have hR : 0 ≤ R := mul_nonneg hs (stripPower_pos hx v).le
  have hn := mul_nonneg hs hd.le
  have h₁ : 0 ≤ (v + c) ^ 2 - (s * d) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hn hl _)
  have hp : 0 < x ^ 2 + v ^ 2 := by positivity
  have he := stripPower_discrepancy hx s v c d
  change R ≤ _ ∧ (R = _ ↔ _)
  rw [le_div_iff₀' hd, eq_div_iff hd.ne', mul_comm R d,
    ← sq_le_sq₀ (mul_nonneg hd.le hR)
    (sqrt_nonneg _), ← sq_eq_sq₀ (mul_nonneg hd.le hR) (sqrt_nonneg _),
    mul_pow, sq_sqrt (by positivity)]
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (he.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h₁)) hp)
  rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_right hp.ne', he,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h₁),
    sq_eq_zero_iff, sub_eq_zero, mul_eq_zero_iff_left (by positivity : x ^ 2 ≠ 0),
    sub_eq_zero, sq_eq_sq₀ (hn.trans hl) hn]
  exact and_congr_right fun _ ↦ eq_comm

/-- **Unique optimum for a supporting line**. The propagation cost can be
nonsmooth. One supporting slope at `u` suffices. -/
theorem stripPower_optimal_of_tangent (hx : 0 < x) (hs : 0 ≤ s) (hu : 0 ≤ u) (hA : 0 < A)
    (hd : 0 < d) (hb : A * (u * d - A) = x ^ 2)
    (ht : A + d * (s - u) ≤ v) (heq' : s = u → v = A) :
    s * stripPower x v ≤ u * stripPower x A ∧
      (s * stripPower x v = u * stripPower x A ↔ s = u) := by
  have hc : 0 < u * d - A := pos_of_mul_pos_right (hb.symm ▸ sq_pos_of_pos hx) hA.le
  have he := (stripPower_le_of_line hx hu hd (show u * d ≤ A + (u * d - A) by linarith)).2.mpr
    ⟨hb, by ring⟩
  rw [he]
  obtain ⟨hl, heq⟩ := stripPower_le_of_line hx hs hd
    (show s * d ≤ v + (u * d - A) by linarith)
  refine ⟨hl, heq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hv := mul_right_cancel₀ hc.ne' (h.1.trans hb.symm)
    exact mul_right_cancel₀ hd.ne' (by rw [h.2, hv]; ring)
  rw [heq' h, h]
  exact ⟨hb, by ring⟩

/-- Supporting line for a spatial exponential at any reference tilt. -/
theorem exp_tangent (r s u : ℝ) :
    exp (r * u) + r * exp (r * u) * (s - u) ≤ exp (r * s) := by
  have h := (le_div_iff₀ (exp_pos (r * u))).mp
    ((add_one_le_exp (r * s - r * u)).trans_eq (exp_sub _ _))
  linarith

end SineStrip
