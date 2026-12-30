/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.TracePowerBound
import QICLean.Algebra.PerronFrobenius.RankOne
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Exponential.ReflectionPositiveTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Dyadic trace refinements of Golden–Thompson

Doubling the step count decreases the partition function computed by a
Lie product formula. The first decrease is exactly half the squared
Hilbert–Schmidt norm of the commutator of the two half exponentials.
This also characterizes equality in Golden–Thompson.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

/-- Real part of the trace of the `m`-step Lie product formula. -/
noncomputable def traceLieProduct (A B : Mat) (m : ℕ) : ℝ :=
  ((exp ((1 / (m : ℝ)) • A) * exp ((1 / (m : ℝ)) • B)) ^ m).trace.re

/-- The partition function is the limit of the trace products. -/
theorem tendsto_traceLieProduct (A B : Mat) :
    Tendsto (traceLieProduct A B) atTop (𝓝 (exp (A + B)).trace.re) := by
  cases isEmpty_or_nonempty n with
  | inl _ => unfold traceLieProduct; simp [Matrix.trace]
  | inr _ =>
    have hd : HasDerivAt (fun t : ℝ ↦ exp (t • A) * exp (t • B)) (A + B) 0 := by
      simpa using (hasDerivAt_exp_smul_const A (0 : ℝ)).fun_mul
        (hasDerivAt_exp_smul_const B (0 : ℝ))
    exact (Complex.continuous_re.comp continuous_id.matrix_trace |>.tendsto _).comp
      (NormedSpace.tendsto_pow_exp_of_hasDerivAt (by simp) hd)

private theorem square_slices (A : Mat) (m : ℕ) :
    exp ((1 / ((2 * m : ℕ) : ℝ)) • A) ^ 2 = exp ((1 / (m : ℝ)) • A) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [sq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  ring

private theorem gram_trace (hA : A.IsHermitian) (hB : B.IsHermitian) {m : ℕ} (hm : 0 < m) :
    (((A * B)ᴴ * (A * B)) ^ m).trace = ((A ^ 2 * B ^ 2) ^ m).trace := by
  rw [conjTranspose_mul, hA.eq, hB.eq, Matrix.mul_assoc, trace_pow_mul_comm _ _ hm, sq, sq]
  simp only [Matrix.mul_assoc]

/-- **Monotonicity under doubling** for every positive starting step count. -/
theorem traceLieProduct_double_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {m : ℕ} (hm : 0 < m) : traceLieProduct A B (2 * m) ≤ traceLieProduct A B m := by
  let s := 1 / ((2 * m : ℕ) : ℝ)
  refine (Complex.re_le_norm _).trans
    ((norm_trace_even_pow_le_re_trace_gram_pow (exp (s • A) * exp (s • B)) m).trans_eq ?_)
  rw [gram_trace (hA.smul (IsSelfAdjoint.all s)).exp (hB.smul (IsSelfAdjoint.all s)).exp hm]
  unfold s
  rw [square_slices, square_slices]
  rfl

/-- Every finite step count gives an upper bound on the exact partition function. -/
theorem re_trace_exp_add_le_traceLieProduct (hA : A.IsHermitian) (hB : B.IsHermitian)
    {m : ℕ} (hm : 0 < m) : (exp (A + B)).trace.re ≤ traceLieProduct A B m := by
  have ht : Tendsto (fun k : ℕ ↦ 2 ^ k * m) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_right _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  refine le_of_tendsto ((tendsto_traceLieProduct A B).comp ht)
    (Eventually.of_forall fun k ↦ ?_)
  change traceLieProduct A B (2 ^ k * m) ≤ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (traceLieProduct_double_le hA hB (by positivity)).trans ih

omit [DecidableEq n] in
private theorem gram_sub_trace (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B - B * A)ᴴ * (A * B - B * A)).trace.re / 2 =
      ((A * A) * (B * B)).trace.re - (A * B * (A * B)).trace.re := by
  have he : (B * A * (A * B)).trace = (A * A * (B * B)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have hf : (A * B * (B * A)).trace = (A * A * (B * B)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  have hg : (B * A * (B * A)).trace = (A * B * (A * B)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hB.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, he, hf, hg]
  simp only [Complex.sub_re]
  ring

/-- The exact improvement of the two-step trace over one step. -/
theorem traceLieProduct_two_gap (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let P := exp ((1 / 2 : ℝ) • A)
    let Q := exp ((1 / 2 : ℝ) • B)
    traceLieProduct A B 1 - traceLieProduct A B 2 =
      ((P * Q - Q * P)ᴴ * (P * Q - Q * P)).trace.re / 2 := by
  intro P Q
  have hp : P.IsHermitian := (hA.smul (IsSelfAdjoint.all _)).exp
  have hq : Q.IsHermitian := (hB.smul (IsSelfAdjoint.all _)).exp
  have hs (M : Mat) : exp ((1 / 2 : ℝ) • M) * exp ((1 / 2 : ℝ) • M) = exp M := by
    simpa [sq] using square_slices M 1
  rw [gram_sub_trace hp hq]
  unfold P Q
  rw [hs, hs]
  simp [traceLieProduct, sq]

/-- **Golden–Thompson inequality** for arbitrary Hermitian matrices. -/
theorem IsHermitian.goldenThompson (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (exp (A + B)).trace.re ≤ (exp A * exp B).trace.re := by
  simpa [traceLieProduct] using re_trace_exp_add_le_traceLieProduct hA hB (m := 1) one_pos

/-- A positive remainder in Golden–Thompson. -/
theorem half_commutator_sq_le_trace_exp_gap (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let P := exp ((1 / 2 : ℝ) • A)
    let Q := exp ((1 / 2 : ℝ) • B)
    ((P * Q - Q * P)ᴴ * (P * Q - Q * P)).trace.re / 2 ≤
      (exp A * exp B).trace.re - (exp (A + B)).trace.re := by
  intro P Q
  rw [← traceLieProduct_two_gap hA hB]
  exact sub_le_sub (by simp [traceLieProduct]) (re_trace_exp_add_le_traceLieProduct hA hB
    (by decide))

/-- **Equality in Golden–Thompson** holds precisely for commuting Hermitian
matrices. It suffices to examine the first dyadic refinement. -/
theorem re_trace_exp_add_eq_iff_commute (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (exp (A + B)).trace.re = (exp A * exp B).trace.re ↔ Commute A B := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine ⟨fun h ↦ ?_, fun hc ↦ by rw [Matrix.exp_add_of_commute A B hc]⟩
  let c := (1 / 2 : ℝ)
  let P := exp (c • A)
  let Q := exp (c • B)
  let D := P * Q - Q * P
  have hg : (Dᴴ * D).trace.re / 2 ≤ 0 := by
    simpa only [h, sub_self] using half_commutator_sq_le_trace_exp_gap hA hB
  have hp := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self D).trace_nonneg
  have he : (Dᴴ * D).trace = 0 :=
    Complex.ext (show (Dᴴ * D).trace.re = 0 by linarith [hp.1]) hp.2.symm
  have hc : Commute P Q := sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp he)
  have hl : Commute (CFC.log P) (CFC.log Q) :=
    ((hc.cfc_real Real.log).symm.cfc_real Real.log).symm
  unfold P Q at hl
  rw [CFC.log_exp _ (hA.smul (IsSelfAdjoint.all c)).isSelfAdjoint,
    CFC.log_exp _ (hB.smul (IsSelfAdjoint.all c)).isSelfAdjoint] at hl
  simpa only [smul_smul, show (2 : ℝ) * c = 1 by unfold c; norm_num, one_smul] using
    (hl.smul_left (2 : ℝ)).smul_right (2 : ℝ)

end Matrix
