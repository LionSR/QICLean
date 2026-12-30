/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.PetzLogWidth
public import QICLean.Entropy.Relative.OptimalPinsker
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.MatrixPowers

/-!
# Equality witnesses for log-likelihood intervals

There is a unique binary pair of probabilities with distinct prescribed
log-likelihood endpoints straddling zero. Its two diagonal density
matrices attain the fixed-interval overlap bound for every power at once.
-/

@[expose] public section

open Real Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- Two interior binary distributions whose pointwise log likelihoods
are the upper and lower endpoints of an interval. -/
structure BinaryLogPair (a b c r : ℝ) : Prop where
  left : a ∈ Ioo (0 : ℝ) 1
  right : b ∈ Ioo (0 : ℝ) 1
  upper : log a - log b = c + r
  lower : log (1 - a) - log (1 - b) = c - r

namespace BinaryLogPair

variable {a b c r : ℝ}

/-- Any interval with zero in its interior is realized by two
strictly positive binary distributions. -/
theorem exists_of_lt (h : |c| < r) : ∃ a b, BinaryLogPair a b c r := by
  have hu := one_lt_exp_iff.mpr (show 0 < c + r by linarith only [(abs_lt.mp h).1])
  have hl := exp_lt_one_iff.mpr (sub_neg.mpr (abs_lt.mp h).2)
  let b := (1 - exp (c - r)) / (exp (c + r) - exp (c - r))
  have hd := sub_pos.mpr (hl.trans hu)
  have hb : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hl) hd, (div_lt_one hd).mpr (by linarith)⟩
  have he : 1 - exp (c + r) * b = exp (c - r) * (1 - b) := by
    unfold b
    field_simp
    ring
  have ha : exp (c + r) * b < 1 :=
    sub_pos.mp (he.trans_gt (mul_pos (exp_pos _) (sub_pos.mpr hb.2)))
  refine ⟨exp (c + r) * b, b, ⟨mul_pos (exp_pos _) hb.1, ha⟩, hb, ?_, ?_⟩
  · rw [log_mul (exp_pos _).ne' hb.1.ne', log_exp, add_sub_cancel_right]
  rw [he, log_mul (exp_pos _).ne' (sub_pos.mpr hb.2).ne', log_exp, add_sub_cancel_right]

/-- The center selected by any order is feasible, including at radius zero. -/
theorem exists_optimal {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    ∃ a b, BinaryLogPair a b (overlapCenter s r) r := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨1 / 2, 1 / 2, ?_⟩
    constructor <;> norm_num [overlapCenter]
  exact exists_of_lt (abs_overlapCenter_lt hs hr)

variable (h : BinaryLogPair a b c r)
include h

/-- In configuration coordinates this is a log-likelihood norm bound. -/
theorem norm_sub_log_le (hr : 0 ≤ r) :
    ‖CFC.log (Matrix.binaryState a) - CFC.log (Matrix.binaryState b) -
      c • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ r := by
  rw [Matrix.binaryState, Matrix.binaryState, CFC.log, CFC.log,
    Matrix.cfc_diagonal _ Real.log ((Set.finite_range _).continuousOn _),
    Matrix.cfc_diagonal _ Real.log ((Set.finite_range _).continuousOn _),
    Matrix.diagonal_sub, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
  intro i
  fin_cases i <;>
    simp [← Complex.ofReal_sub, ← Complex.coe_smul, Complex.norm_real,
      h.upper, h.lower, Real.norm_eq_abs, abs_of_nonneg hr]

end BinaryLogPair

namespace Matrix

/-- Petz overlap on a finite diagonal alphabet. -/
theorem petzOverlap_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ) :
    petzOverlap s (diagonal fun i ↦ (p i : ℂ)) (diagonal fun i ↦ (q i : ℂ)) =
      ∑ i, p i ^ s * q i ^ (1 - s) := by
  have h {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) :
      0 ≤ diagonal fun i ↦ (x i : ℂ) :=
    posSemidef_diagonal_iff.mpr (fun i ↦ Complex.zero_le_real.mpr (hx i)) |>.nonneg
  rw [petzOverlap, CFC.rpow_eq_cfc_real (h hp), CFC.rpow_eq_cfc_real (h hq),
    cfc_diagonal p _ ((Set.finite_range p).continuousOn _),
    cfc_diagonal q _ ((Set.finite_range q).continuousOn _),
    diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Petz overlap on the binary simplex. -/
theorem petzOverlap_binaryState {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    petzOverlap s (binaryState a) (binaryState b) =
      a ^ s * b ^ (1 - s) + (1 - a) ^ s * (1 - b) ^ (1 - s) := by
  have h {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (i : Fin 2) : 0 ≤ ![x, 1 - x] i := by
    fin_cases i
    · exact hx.1.le
    exact sub_nonneg.mpr hx.2.le
  rw [binaryState, binaryState, petzOverlap_diagonal_ofReal (h ha) (h hb), Fin.sum_univ_two]
  rfl

end Matrix

namespace BinaryLogPair

open Matrix

variable {a b c r s : ℝ}

private theorem endpoint (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : |log x - log y - c| = r) :
    let d := overlapCenter s r - c
    exp (overlapExponent s r) * (x ^ s * y ^ (1 - s)) =
      s * exp ((1 - s) * d) * x + (1 - s) * exp (-s * d) * y := by
  intro d
  rw [← overlapMix_endpoint hs hr h, overlapMix, Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos hy, ← exp_add, add_mul, mul_assoc s, mul_assoc (1 - s),
    ← exp_add, ← exp_add, mul_assoc s, mul_assoc (1 - s)]
  have he (u v z : ℝ) (hz : 0 < z) (heq : u = v + log z) : exp u = exp v * z := by
    rw [heq, exp_add, exp_log hz]
  congr 2 <;> apply he <;> first | assumption | unfold d; ring

/-- For a fixed interval the same binary pair attains equality at
all orders simultaneously. -/
theorem petzOverlap_eq (h : BinaryLogPair a b c r) (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    exp (overlapExponent s r) * petzOverlap s (binaryState a) (binaryState b) =
      overlapMix s (overlapCenter s r - c) := by
  have h₁ := endpoint (c := c) hs hr h.left.1 h.right.1
    (by rw [h.upper, add_sub_cancel_left, abs_of_nonneg hr])
  have h₂ := endpoint (c := c) hs hr (sub_pos.mpr h.left.2) (sub_pos.mpr h.right.2)
    (by rw [h.lower, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hr])
  rw [petzOverlap_binaryState h.left h.right, mul_add, h₁, h₂, overlapMix]
  ring

end BinaryLogPair
