/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.HermitianMatrixCone
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
public import QICLean.Channel.LorentzNormalForm.SpinorAction
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry

/-!
# Hilbert's projective metric for a qubit

In Pauli coordinates the positive semidefinite cone of Hermitian \(2\times2\) matrices is the
forward light cone. For two points \(x,y\) of its interior, with Lorentz product
\(p=\langle x,y\rangle\) and \(s=\sqrt{p^2-\langle x,x\rangle\langle y,y\rangle}\), the largest
\(t\) with \(ty\le x\) is \((p-s)/\langle y,y\rangle\), and
\[\mathfrak h(x,y)=\log\frac{p+s}{p-s}.\]
For density matrices with Bloch vectors \(\vec r,\vec t\) this is the formula of Reeb, Kastoryano
and Wolf, arXiv:1102.5170, Equation (A1).
-/

@[expose] public section

open Matrix SemidefiniteProgram
open scoped ENNReal

namespace Wolf

variable {x y : MinkowskiSpace}

/-- The Lorentz product of two points of the forward cone is nonnegative. -/
theorem InFutureCone.minkowskiForm_nonneg (hx : InFutureCone x) (hy : InFutureCone y) :
    0 ≤ minkowskiForm x y := by
  obtain ⟨hx₀, hx⟩ := hx
  obtain ⟨hy₀, hy⟩ := hy
  rw [minkowskiQuadratic] at hx hy
  rw [minkowskiForm_eq]
  have h : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    have h₁ : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
      nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
        sq_nonneg (x 2 * y 3 - x 3 * y 2)]
    rw [mul_pow]
    exact h₁.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have := (abs_le_of_sq_le_sq' h (mul_nonneg hx₀ hy₀)).2
  linarith

/-- The discriminant \(\langle x,y\rangle^2-\langle x,x\rangle\langle y,y\rangle\) of the pencil
\(x-ty\). -/
noncomputable def lorentzGap (x y : MinkowskiSpace) : ℝ :=
  √(minkowskiForm x y ^ 2 - minkowskiQuadratic x * minkowskiQuadratic y)

theorem lorentzGap_comm (x y : MinkowskiSpace) : lorentzGap x y = lorentzGap y x := by
  rw [lorentzGap, lorentzGap, minkowskiForm_symm, mul_comm (minkowskiQuadratic x)]

private theorem sq_sub_le (hy : 0 ≤ minkowskiQuadratic y) :
    (minkowskiForm x y * y 0 - minkowskiQuadratic y * x 0) ^ 2 ≤
      y 0 ^ 2 * (minkowskiForm x y ^ 2 - minkowskiQuadratic x * minkowskiQuadratic y) := by
  have h : y 0 ^ 2 * (minkowskiForm x y ^ 2 - minkowskiQuadratic x * minkowskiQuadratic y) -
      (minkowskiForm x y * y 0 - minkowskiQuadratic y * x 0) ^ 2 = minkowskiQuadratic y *
        ((y 0 * x 1 - x 0 * y 1) ^ 2 + (y 0 * x 2 - x 0 * y 2) ^ 2 +
          (y 0 * x 3 - x 0 * y 3) ^ 2) := by
    rw [minkowskiForm_eq, minkowskiQuadratic, minkowskiQuadratic]
    ring
  have := mul_nonneg hy (by positivity : 0 ≤ (y 0 * x 1 - x 0 * y 1) ^ 2 +
    (y 0 * x 2 - x 0 * y 2) ^ 2 + (y 0 * x 3 - x 0 * y 3) ^ 2)
  linarith

/-- The reversed Cauchy–Schwarz inequality in the forward cone. -/
theorem lorentzGap_sq (hy₀ : 0 < y 0) (hy : 0 ≤ minkowskiQuadratic y) :
    lorentzGap x y ^ 2 =
      minkowskiForm x y ^ 2 - minkowskiQuadratic x * minkowskiQuadratic y :=
  Real.sq_sqrt (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (sq_sub_le hy))
    (by positivity : 0 < y 0 ^ 2))

/-- For interior points of the forward cone, \((p-s)/\langle y,y\rangle\) is the largest \(t\) with
\(x-ty\) in the cone. -/
theorem isGreatest_lorentz_scale (hx₀ : 0 < x 0) (hx : 0 < minkowskiQuadratic x) (hy₀ : 0 < y 0)
    (hy : 0 < minkowskiQuadratic y) :
    IsGreatest {t : ℝ | 0 ≤ t ∧ InFutureCone (x - t • y)}
      ((minkowskiForm x y - lorentzGap x y) / minkowskiQuadratic y) := by
  have hs := lorentzGap_sq (x := x) hy₀ hy.le
  have hs₀ : 0 ≤ lorentzGap x y := Real.sqrt_nonneg _
  have hp := InFutureCone.minkowskiForm_nonneg ⟨hx₀.le, hx.le⟩ ⟨hy₀.le, hy.le⟩
  have hq (t : ℝ) : minkowskiQuadratic y * minkowskiQuadratic (x - t • y) =
      (minkowskiForm x y - minkowskiQuadratic y * t) ^ 2 - lorentzGap x y ^ 2 := by
    rw [hs]
    simp only [minkowskiForm_eq, minkowskiQuadratic, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨div_nonneg (sub_nonneg.2 ?_) hy.le, ?_, ?_⟩, fun t ⟨_, ht⟩ ↦ ?_⟩
  · exact (abs_le_of_sq_le_sq' (by nlinarith [mul_pos hx hy]) hp).2
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, sub_nonneg,
      div_le_iff₀ hy]
    have h := (abs_le_of_sq_le_sq' ((sq_sub_le hy.le).trans_eq (by rw [mul_pow, hs]))
      (mul_nonneg hy₀.le hs₀)).2
    linarith
  · refine le_of_mul_le_mul_left ?_ hy
    rw [hq, mul_div_cancel₀ _ hy.ne']
    linarith
  · rw [le_div_iff₀ hy]
    have h₁ : 0 ≤ minkowskiForm x y - minkowskiQuadratic y * t := by
      have h := ht.minkowskiForm_nonneg (y := y) ⟨hy₀.le, hy.le⟩
      rw [minkowskiForm_sub_left, minkowskiForm_smul_left,
        ← minkowskiQuadratic_eq_minkowskiForm_self] at h
      linarith
    have h₂ := mul_nonneg hy.le ht.2
    rw [hq] at h₂
    have h₃ := (abs_le_of_sq_le_sq' (sub_nonneg.1 h₂) h₁).2
    linarith

/-- A Hermitian qubit matrix in Pauli coordinates, as an element of the real space of Hermitian
matrices. -/
noncomputable def pauliHermitian (x : MinkowskiSpace) : HermitianMatrix (Fin 2) :=
  HermitianMatrix.ofMatrix (Fin 2) (pauliMatrixOfMinkowski x) (pauliMatrixOfMinkowski_isHermitian x)

theorem pauliHermitian_mem_iff : pauliHermitian x ∈ HermitianMatrix.psdCone (Fin 2) ↔
    InFutureCone x := by
  rw [HermitianMatrix.mem_psdCone_iff, pauliHermitian, HermitianMatrix.toMatrix_ofMatrix,
    posSemidef_pauliMatrixOfMinkowski_iff]

theorem pauliHermitian_sub_smul (t : ℝ) :
    pauliHermitian x - t • pauliHermitian y = pauliHermitian (x - t • y) := by
  apply HermitianMatrix.toMatrix_injective
  simp only [pauliHermitian, HermitianMatrix.toMatrix_sub, HermitianMatrix.toMatrix_smul,
    HermitianMatrix.toMatrix_ofMatrix, pauliMatrixOfMinkowski, Finset.smul_sum, Pi.sub_apply,
    Pi.smul_apply, ← Finset.sum_sub_distrib, Complex.ofReal_sub, sub_smul, smul_eq_mul,
    Complex.ofReal_mul, smul_smul]

theorem lowerRatio_pauliHermitian (hx₀ : 0 < x 0) (hx : 0 < minkowskiQuadratic x) (hy₀ : 0 < y 0)
    (hy : 0 < minkowskiQuadratic y) :
    (HermitianMatrix.psdCone (Fin 2)).lowerRatio (pauliHermitian x) (pauliHermitian y) =
      (minkowskiForm x y - lorentzGap x y) / minkowskiQuadratic y := by
  rw [ProperCone.lowerRatio, ← (isGreatest_lorentz_scale hx₀ hx hy₀ hy).csSup_eq]
  simp only [pauliHermitian_sub_smul, pauliHermitian_mem_iff]

theorem pauliHermitian_ne_zero (hx₀ : 0 < x 0) : pauliHermitian x ≠ 0 := by
  intro h
  have h' := congrArg (fun A ↦ (HermitianMatrix.toMatrix (Fin 2) A).trace) h
  simp only [pauliHermitian, HermitianMatrix.toMatrix_ofMatrix, trace_pauliMatrixOfMinkowski,
    HermitianMatrix.toMatrix_zero, Matrix.trace_zero] at h'
  have := Complex.ofReal_eq_zero.1 h'
  linarith

theorem lorentzGap_lt (hx₀ : 0 < x 0) (hx : 0 < minkowskiQuadratic x) (hy₀ : 0 < y 0)
    (hy : 0 < minkowskiQuadratic y) : lorentzGap x y < minkowskiForm x y :=
  lt_of_pow_lt_pow_left₀ 2
    (InFutureCone.minkowskiForm_nonneg ⟨hx₀.le, hx.le⟩ ⟨hy₀.le, hy.le⟩)
    (by rw [lorentzGap_sq hy₀ hy.le]; linarith [mul_pos hx hy])

/-- Hilbert's projective distance of two positive definite qubit matrices is
\(\log((p+s)/(p-s))\). -/
theorem projectiveEDist_pauliHermitian (hx₀ : 0 < x 0) (hx : 0 < minkowskiQuadratic x)
    (hy₀ : 0 < y 0) (hy : 0 < minkowskiQuadratic y) :
    (HermitianMatrix.psdCone (Fin 2)).projectiveEDist (pauliHermitian x) (pauliHermitian y) =
      ENNReal.ofReal (Real.log ((minkowskiForm x y + lorentzGap x y) /
        (minkowskiForm x y - lorentzGap x y))) := by
  have hlt := sub_pos.2 (lorentzGap_lt hx₀ hx hy₀ hy)
  have h₁ := lowerRatio_pauliHermitian hx₀ hx hy₀ hy
  have h₂ := lowerRatio_pauliHermitian hy₀ hy hx₀ hx
  rw [minkowskiForm_symm, lorentzGap_comm] at h₂
  rw [ProperCone.projectiveEDist_eq_ofReal (pauliHermitian_ne_zero hx₀)
    (pauliHermitian_ne_zero hy₀) (h₁ ▸ div_pos hlt hy) (h₂ ▸ div_pos hlt hx),
    ProperCone.finiteProjectiveDistance, h₁, h₂, ← Real.log_inv]
  have hs := lorentzGap_sq (x := x) hy₀ hy.le
  have hprod : (minkowskiForm x y + lorentzGap x y) * (minkowskiForm x y - lorentzGap x y) =
      minkowskiQuadratic x * minkowskiQuadratic y := by linear_combination -hs
  congr 2
  rw [div_mul_div_comm, inv_div, div_eq_div_iff (mul_pos hlt hlt).ne' hlt.ne', ← mul_assoc,
    hprod]
  ring

end Wolf
