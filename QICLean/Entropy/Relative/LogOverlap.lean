/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OverlapChord
public import QICLean.Entropy.Relative.GoldenThompson
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Analysis.TraceNorm.JordanSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Sharp reverse log convexity of the partition function

Apply the optimal scalar exponential estimate to a centered difference,
then use Golden–Thompson twice with the interpolated Hamiltonian.
There is no commutation hypothesis. The result retains the shift of
the actual spectral interval, allowing an asymmetric refinement.
-/

@[expose] public section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A B D : Matrix n n ℂ} {s r c : ℝ}
local notation "Mat" => Matrix n n ℂ

/-- The balanced exponential estimate in Loewner order. -/
theorem IsHermitian.overlapMix_le (hD : D.IsHermitian) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : ‖D‖ ≤ r) :
    let X := Real.overlapCenter s r • (1 : Mat) + D
    s • exp ((1 - s) • X) + (1 - s) • exp ((-s) • X) ≤
      Real.exp (Real.overlapExponent s r) • (1 : Mat) := by
  intro X
  let m := Real.overlapCenter s r
  have hx := (isHermitian_one.smul (IsSelfAdjoint.all m)).add hD
  have he (a : ℝ) : exp (a • X) = cfc (fun x : ℝ ↦ Real.exp (a * (m + x))) D := by
    rw [← CFC.real_exp_eq_normedSpace_exp (hx.smul (IsSelfAdjoint.all a)).isSelfAdjoint,
      cfc_comp' Real.exp (fun x : ℝ ↦ a * (m + x)) D (ha := hD.isSelfAdjoint),
      cfc_const_mul .., cfc_add .., cfc_const .., cfc_id' ℝ D, Algebra.algebraMap_eq_smul_one]
  have h : cfc (fun x : ℝ ↦ Real.overlapMix s (m + x)) D ≤
      cfc (fun _ : ℝ ↦ Real.exp (Real.overlapExponent s r)) D := by
    unfold Real.overlapMix
    exact cfc_mono (fun x hx' ↦ Real.overlapMix_le_exp hs
      ((spectrum.norm_le_norm_of_mem hx').trans hr))
  rw [cfc_const .., Algebra.algebraMap_eq_smul_one] at h
  unfold Real.overlapMix at h
  rw [cfc_add .., cfc_const_mul .., cfc_const_mul ..] at h
  rw [he, he]
  exact h

variable (hA : A.IsHermitian) (hB : B.IsHermitian) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : ‖A - B - c • (1 : Matrix n n ℂ)‖ ≤ r)

include hA hB hs hr

/-- **Sharp trace interpolation inequality.** The left side contains both
endpoint partition functions, with weights adjusted for the spectral center. -/
theorem trace_exp_interpolate_lower :
    let d := Real.overlapCenter s r - c
    s * Real.exp ((1 - s) * d) * (exp A).trace.re +
        (1 - s) * Real.exp (-s * d) * (exp B).trace.re ≤
      Real.exp (Real.overlapExponent s r) * (exp (s • A + (1 - s) • B)).trace.re := by
  intro d
  let C := s • A + (1 - s) • B
  let X := Real.overlapCenter s r • (1 : Mat) + (A - B - c • (1 : Mat))
  have hC : C.IsHermitian := (hA.smul (IsSelfAdjoint.all s)).add
    (hB.smul (IsSelfAdjoint.all (1 - s)))
  have hD := (hA.sub hB).sub (isHermitian_one.smul (IsSelfAdjoint.all c))
  have hX : X.IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all (Real.overlapCenter s r))).add hD
  have h := hC.posDef_exp.posSemidef.re_trace_mul_le_re_trace_mul (hD.overlapMix_le hs hr)
  have ha := hC.goldenThompson (hX.smul (IsSelfAdjoint.all (1 - s)))
  have hb := hC.goldenThompson (hX.smul (IsSelfAdjoint.all (-s)))
  have he : C + (1 - s) • X = A + ((1 - s) * d) • (1 : Mat) := by
    unfold C X d
    module
  have he' : C + (-s) • X = B + (-s * d) • (1 : Mat) := by
    unfold C X d
    module
  rw [he, exp_add_smul_one, trace_smul, Complex.smul_re, smul_eq_mul] at ha
  rw [he', exp_add_smul_one, trace_smul, Complex.smul_re, smul_eq_mul] at hb
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul] at h
  rw [mul_assoc s, mul_assoc (1 - s)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hs.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2))).trans h

/-- **Sharp reverse log convexity** of the partition function up to an
additive cost depending only on the power and log-likelihood radius. -/
theorem log_trace_exp_interpolate [Nonempty n] :
    s * Real.log (exp A).trace.re + (1 - s) * Real.log (exp B).trace.re -
      Real.log (exp (s • A + (1 - s) • B)).trace.re ≤ Real.overlapExponent s r := by
  let a := Real.log (exp A).trace.re
  let b := Real.log (exp B).trace.re
  let d := Real.overlapCenter s r - c
  let y := s * a + (1 - s) * b
  have hC := (hA.smul (IsSelfAdjoint.all s)).add (hB.smul (IsSelfAdjoint.all (1 - s)))
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add (Real.overlapExponent s r),
    Real.exp_log (Complex.pos_iff.mp hC.posDef_exp.trace_pos).1]
  refine le_trans ?_ (trace_exp_interpolate_lower hA hB hs hr)
  have ha : (exp A).trace.re = Real.exp a :=
    (Real.exp_log (Complex.pos_iff.mp hA.posDef_exp.trace_pos).1).symm
  have hb : (exp B).trace.re = Real.exp b :=
    (Real.exp_log (Complex.pos_iff.mp hB.posDef_exp.trace_pos).1).symm
  change Real.exp y ≤ _
  rw [ha, hb, mul_assoc s, mul_assoc (1 - s), ← Real.exp_add, ← Real.exp_add]
  have h := mul_le_mul_of_nonneg_right (Real.one_le_overlapMix hs (a - b + d)) (Real.exp_pos y).le
  rw [one_mul, Real.overlapMix, add_mul, mul_assoc s, mul_assoc (1 - s), ← Real.exp_add,
    ← Real.exp_add] at h
  convert h using 1
  unfold y d
  ring_nf

end Matrix
