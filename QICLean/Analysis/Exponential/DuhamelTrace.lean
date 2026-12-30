/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.TraceHolderSchatten
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.Exponential.ProductFormula
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# A trace estimate for a commutator of two exponentials

Use two Duhamel expansions before taking norms. The four remaining
exponential times sum to one, so trace Hölder gives the interpolated
partition functions with no ambient dimension factor.
-/

@[expose] public section

open NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B H K : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

private theorem four_exp_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (M N : Mat) {s t u v : ℝ} (hu : u ∈ Icc 0 s) (hv : v ∈ Icc 0 t) (hst : s + t = 1) :
    ‖(M * exp ((s - u) • H) * (exp ((t - v) • K) * N * exp (v • K)) * exp (u • H)).trace‖ ≤
      ‖M‖ * ‖N‖ * ((exp H).trace.re ^ s * (exp K).trace.re ^ t) := by
  have h := norm_trace_list_prod_mul_exp_smul_le ![M, 1, N, 1] ![H, K, K, H]
    (by intro i; fin_cases i <;> first | exact hH | exact hK)
    ![s - u, t - v, v, u] (by
      intro i
      fin_cases i
      · exact sub_nonneg.mpr hu.2
      · exact sub_nonneg.mpr hv.2
      · exact hv.1
      · exact hu.1) (by simp [Fin.sum_univ_succ]; linarith)
  have he : (exp H).trace.re ^ s * (exp K).trace.re ^ t =
      (exp H).trace.re ^ (s - u) * ((exp K).trace.re ^ (t - v) *
        ((exp K).trace.re ^ v * (exp H).trace.re ^ u)) := by
    have h1 := Real.rpow_add_of_nonneg hH.re_trace_exp_nonneg (sub_nonneg.mpr hu.2) hu.1
    have h2 := Real.rpow_add_of_nonneg hK.re_trace_exp_nonneg (sub_nonneg.mpr hv.2) hv.1
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2]
    ring
  rw [he]
  simpa [List.ofFn_succ, Fin.prod_univ_succ, Matrix.mul_assoc] using h

omit [Nonempty n] in
private noncomputable def test (P Q : Mat) : Mat →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (traceLinearMap n ℝ ℂ ∘ₗ LinearMap.mulRight ℝ Q ∘ₗ LinearMap.mulLeft ℝ P)

omit [Nonempty n] in
private theorem test_apply (P Q Y : Mat) : test P Q Y = (P * Y * Q).trace := rfl

/-- A dimension-free commutator estimate against an arbitrary test matrix.
In particular, it bounds the trace norm by trace duality. -/
theorem norm_trace_mul_exp_commutator_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (M : Mat) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ‖(M * (exp (t • K) * exp (s • H) - exp (s • H) * exp (t • K))).trace‖ ≤
      ‖M‖ * ‖H * K - K * H‖ * ((exp H).trace.re ^ s * (exp K).trace.re ^ t) * t * s := by
  have htst (Y : Mat) : test M 1 Y = (M * Y).trace := by rw [test_apply, Matrix.mul_one]
  rw [← htst]
  refine ProductFormula.norm_map_mul_exp_sub_exp_mul_le (test M 1) _ _ hs ?_
  intro u hu
  rw [htst, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← test_apply,
    map_sub, norm_sub_rev, ← map_sub]
  refine ProductFormula.norm_map_mul_exp_sub_exp_mul_le _ _ _ ht ?_
  intro v hv
  rw [test_apply]
  exact four_exp_le hH hK M _ hu hv hst

/-- Trace-norm form of the two-exponential estimate. In particular
for normalized Boltzmann weights the partition function factors are one. -/
theorem traceNorm_exp_commutator_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    traceNorm (exp (t • K) * exp (s • H) - exp (s • H) * exp (t • K)) ≤
      ‖H * K - K * H‖ * ((exp H).trace.re ^ s * (exp K).trace.re ^ t) * t * s := by
  rw [← traceNorm_conjTranspose]
  apply traceNorm_le_of_forall_contraction
  intro U hu
  rw [conjTranspose_conjTranspose, trace_mul_comm]
  refine (norm_trace_mul_exp_commutator_le hH hK U hs ht hst).trans ?_
  have := hH.re_trace_exp_nonneg
  have := hK.re_trace_exp_nonneg
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) hu

end Matrix
