/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Projection.KernelCompletion
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# The ground projection and the limit of zero temperature

For a Hermitian matrix `H` with least eigenvalue `E₀`, the operators `e^{-β(H - E₀)}` tend to the
projection onto the eigenspace of `E₀` as `β → ∞`, so the thermal expectations
`Tr(e^{-βH} A) / Tr e^{-βH}` tend to the average over the ground states.

## Main definitions

* `Matrix.groundProjection`: the projection onto the eigenspace of the least eigenvalue.

## Main results

* `Matrix.IsHermitian.tendsto_trace_exp_mul_div`: the limit of zero temperature.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projection onto the eigenspace of the least eigenvalue of a Hermitian matrix. -/
noncomputable def groundProjection (H : Matrix n n ℂ) : Matrix n n ℂ :=
  kernelProjection (H - sInf (spectrum ℝ H) • 1)

theorem isHermitian_groundProjection (H : Matrix n n ℂ) : (groundProjection H).IsHermitian :=
  kernelProjection_isHermitian _

theorem groundProjection_mul_self (H : Matrix n n ℂ) :
    groundProjection H * groundProjection H = groundProjection H :=
  kernelProjection_mul_kernelProjection _

private theorem isHermitian_sub_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (e : ℝ) :
    (H - e • 1).IsHermitian :=
  hH.isSelfAdjoint.sub ((IsSelfAdjoint.all e).smul (IsSelfAdjoint.one (Matrix n n ℂ)))

/-- `H P = E₀ P` for the ground projection `P` and the least eigenvalue `E₀`. -/
theorem IsHermitian.mul_groundProjection {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H * groundProjection H = sInf (spectrum ℝ H) • groundProjection H := by
  have h := congrArg (fun M : Matrix n n ℂ ↦ Mᴴ)
    (kernelProjection_mul_self (isHermitian_sub_smul hH (sInf (spectrum ℝ H))))
  rw [conjTranspose_mul, (isHermitian_sub_smul hH _).eq, (kernelProjection_isHermitian _).eq,
    conjTranspose_zero, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
  exact sub_eq_zero.mp h

open scoped Matrix.Norms.L2Operator in
/-- `e^{-β(H - E₀)}` tends to the ground projection as `β → ∞`. -/
theorem IsHermitian.tendsto_exp_neg_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Tendsto (fun β : ℝ ↦ NormedSpace.exp (-(β • (H - sInf (spectrum ℝ H) • 1)))) atTop
      (𝓝 (groundProjection H)) := by
  set e := sInf (spectrum ℝ H) with he
  set A := H - e • (1 : Matrix n n ℂ) with hAdef
  have hA : A.IsHermitian := isHermitian_sub_smul hH e
  have hfin := finite_real_spectrum (A := A)
  have hnn : ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun x hx ↦ by
    have h1 : x + e ∈ spectrum ℝ H := by
      have h := (spectrum.add_mem_add_iff (R := ℝ) (a := A) (r := x) (s := e)).mpr hx
      rwa [hAdef, Algebra.algebraMap_eq_smul_one, add_sub_cancel] at h
    have h2 := csInf_le (finite_real_spectrum (A := H)).bddBelow h1
    linarith
  have hexp : ∀ β : ℝ, NormedSpace.exp (-(β • A)) = cfc (fun x : ℝ ↦ Real.exp (-(β * x))) A :=
    fun β ↦ by
    rw [cfc_comp' Real.exp (fun x : ℝ ↦ -(β * x)) A (ha := hA.isSelfAdjoint),
      cfc_neg (fun x : ℝ ↦ β * x) A, cfc_const_mul β (fun x : ℝ ↦ x) A (by fun_prop),
      cfc_id' ℝ A hA.isSelfAdjoint]
    exact (CFC.real_exp_eq_normedSpace_exp (((IsSelfAdjoint.all β).smul
      hA.isSelfAdjoint).neg)).symm
  simp only [hexp]
  refine tendsto_cfc_fun (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_)
    (.of_forall fun β ↦ by fun_prop)
  refine (Filter.eventually_all_finite hfin).mpr fun x hx ↦ ?_
  have hlim : Tendsto (fun β : ℝ ↦ Real.exp (-(β * x))) atTop (𝓝 (if x = 0 then 1 else 0)) := by
    split_ifs with h
    · simp [h]
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const ((hnn x hx).lt_of_ne' h))
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with β hβ
  rwa [dist_comm]

/-- The trace of the ground projection is positive. -/
theorem IsHermitian.re_trace_groundProjection_pos [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : 0 < (groundProjection H).trace.re := by
  have hne : groundProjection H ≠ 0 := fun h0 ↦ by
    set e := sInf (spectrum ℝ H) with he
    have hA := isHermitian_sub_smul hH e
    have hmem : e ∈ spectrum ℝ H := by
      have hr := hH.spectrum_real_eq_range_eigenvalues
      exact Set.Nonempty.csInf_mem (hr ▸ Set.range_nonempty _) (finite_real_spectrum (A := H))
    have h1 : (0 : ℝ) ∈ spectrum ℝ (H - e • (1 : Matrix n n ℂ)) := by
      have h := (spectrum.add_mem_add_iff (R := ℝ) (a := H - e • (1 : Matrix n n ℂ))
        (r := 0) (s := e)).mp
      rw [Algebra.algebraMap_eq_smul_one, add_sub_cancel, zero_add] at h
      exact h hmem
    have h2 := cfc_map_spectrum (R := ℝ) (fun t : ℝ ↦ if t = 0 then (1 : ℝ) else 0)
      (H - e • (1 : Matrix n n ℂ)) (ha := hA.isSelfAdjoint)
      (hf := (finite_real_spectrum).continuousOn _)
    change spectrum ℝ (groundProjection H) = _ at h2
    have h3 : (1 : ℝ) ∈ spectrum ℝ (groundProjection H) := h2 ▸ ⟨0, h1, by simp⟩
    rw [h0, spectrum.zero_eq] at h3
    simp at h3
  have hP : (groundProjection H).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (groundProjection H)
    rwa [(isHermitian_groundProjection H).eq, groundProjection_mul_self] at h
  have h := Complex.nonneg_iff.mp hP.trace_nonneg
  refine h.1.lt_of_ne' fun h' ↦ hne (hP.trace_eq_zero_iff.mp (Complex.ext h' h.2.symm))

/-- **The limit of zero temperature.** The thermal expectations of a Hermitian matrix `H` tend to
the average over the eigenspace of its least eigenvalue. -/
theorem IsHermitian.tendsto_trace_exp_mul_div [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    Tendsto (fun β : ℝ ↦ ((NormedSpace.exp (-β • H)).trace.re)⁻¹ *
        (NormedSpace.exp (-β • H) * A).trace.re) atTop
      (𝓝 (((groundProjection H).trace.re)⁻¹ * (groundProjection H * A).trace.re)) := by
  have hexp : ∀ β : ℝ, NormedSpace.exp (-β • H) = Real.exp (-(β * sInf (spectrum ℝ H))) •
      NormedSpace.exp (-(β • (H - sInf (spectrum ℝ H) • 1))) := fun β ↦ by
    rw [← exp_add_smul_one]
    congr 1
    module
  have hlim := hH.tendsto_exp_neg_smul
  have h1 : Tendsto (fun β : ℝ ↦ (NormedSpace.exp
      (-(β • (H - sInf (spectrum ℝ H) • 1)))).trace.re) atTop
      (𝓝 (groundProjection H).trace.re) :=
    ((Complex.continuous_re.comp (continuous_id.matrix_trace)).tendsto _).comp hlim
  have h2 : Tendsto (fun β : ℝ ↦ (NormedSpace.exp
      (-(β • (H - sInf (spectrum ℝ H) • 1))) * A).trace.re) atTop
      (𝓝 (groundProjection H * A).trace.re) :=
    ((Complex.continuous_re.comp
      ((continuous_id.matrix_mul continuous_const).matrix_trace)).tendsto _).comp hlim
  refine ((h1.inv₀ hH.re_trace_groundProjection_pos.ne').mul h2).congr fun β ↦ ?_
  have hc := Real.exp_ne_zero (-(β * sInf (spectrum ℝ H)))
  rw [hexp, trace_smul, Matrix.smul_mul, trace_smul, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]
  field_simp

end Matrix
