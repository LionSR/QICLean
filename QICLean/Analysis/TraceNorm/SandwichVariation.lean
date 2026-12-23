/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Hermitian.HermitianPartSum
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# When the identity maximizes a Hermitian sandwich norm

For a finite family of Hermitian matrices, the Frobenius-normalized
identity maximizes the sum of the nuclear norms of the sandwiches
if and only if the sum of the absolute values of the matrices is scalar.
The necessity uses a traceless perturbation of the identity and does not
require the individual matrices to be invertible. This is the matrix
variation behind the maximally entangled test for measurement discrimination.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
variable {A : Matrix n n ℂ}

/-- The sign that equals minus one also on the kernel is a Hermitian unitary
and multiplies a Hermitian matrix to its absolute value on either side. -/
theorem IsHermitian.exists_unitary_mul_eq_abs (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U.IsHermitian ∧ U ∈ unitaryGroup n ℂ ∧
      U * A = CFC.abs A ∧ A * U = CFC.abs A := by
  let P := hA.posPartSupportProj
  let U : Matrix n n ℂ := (2 : ℂ) • P - 1
  have hP : P.IsHermitian := hA.posPartSupportProj_posSemidef.isHermitian
  have hPP : P * P = P := hA.posPartSupportProj_mul_posPartSupportProj
  have hPA : P * A = A⁺ := hA.posPartSupportProj_mul_self
  have hU : U.IsHermitian := by
    change Uᴴ = U
    simp [U, conjTranspose_smul, hP.eq]
  have hUU : U * U = 1 := by
    simp only [U, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPP, mul_one, one_mul]
    module
  have hUL : U * A = CFC.abs A := by
    simp only [U, sub_mul, smul_mul_assoc, hPA, one_mul]
    rw [← CFC.posPart_add_negPart A (isSelfAdjoint_iff.mpr hA)]
    have hh := CFC.posPart_sub_negPart A (isSelfAdjoint_iff.mpr hA)
    -- Replace only the isolated matrix, not its positive part.
    calc
      (2 : ℂ) • A⁺ - A = (2 : ℂ) • A⁺ - (A⁺ - A⁻) :=
        congrArg ((2 : ℂ) • A⁺ - ·) hh.symm
      _ = A⁺ + A⁻ := by module
  have habs : (CFC.abs A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)).isHermitian
  refine ⟨U, hU, mem_unitaryGroup_iff.mpr ?_, hUL, ?_⟩
  · simpa only [star_eq_conjTranspose, hU.eq] using hUU
  · simpa only [conjTranspose_mul, hA.eq, hU.eq, habs.eq] using
      congrArg (fun X : Matrix n n ℂ ↦ Xᴴ) hUL

omit [DecidableEq n] in
private theorem re_trace_square_pos {H : Matrix n n ℂ} (hH : H.IsHermitian) (hn : H ≠ 0) :
    0 < (H * H).trace.re := by
  have hpos : 0 ≤ (H * H).trace := by
    simpa only [hH.eq] using (posSemidef_conjTranspose_mul_self H).trace_nonneg
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hpos
  refine lt_of_le_of_ne hr fun h ↦ hn (trace_conjTranspose_mul_self_eq_zero_iff.mp ?_)
  rw [hH.eq]
  exact Complex.ext h.symm hi.symm

private theorem trace_sandwich_polynomial (A H U : Matrix n n ℂ) (t : ℝ) :
    ((1 + (t : ℂ) • H) * A * (1 + (t : ℂ) • H) * U).trace.re =
      (A * U).trace.re +
        t * ((H * A * U).trace.re + (A * H * U).trace.re) +
        t ^ 2 * (H * A * H * U).trace.re := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem trace_square_polynomial (H : Matrix n n ℂ) (t : ℝ) :
    ((1 + (t : ℂ) • H) * (1 + (t : ℂ) • H)).trace.re =
      Fintype.card n + 2 * t * H.trace.re + t ^ 2 * (H * H).trace.re := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    trace_add, trace_smul, trace_one, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero]
  ring

private theorem traceNorm_sandwich_ge_sign_pairing
    {B U : Matrix n n ℂ} (hB : B.IsHermitian) (hA : A.IsHermitian)
    (hU : U ∈ unitaryGroup n ℂ) :
    (B * A * B * U).trace.re ≤ traceNorm (B * A * B) := by
  have h : (B * A * B)ᴴ = B * A * B := by
    simp only [conjTranspose_mul, hB.eq, hA.eq, mul_assoc]
  have hb := norm_trace_conjTranspose_mul_le_traceNorm (B * A * B) U
    (l2_opNorm_unitary_le_one hU)
  rw [h] at hb
  exact (Complex.re_le_norm _).trans hb

/-- If the sum of absolute values is nonscalar, a Hermitian perturbation of
the identity strictly improves the normalized sum. The inequality is
cross-multiplied by the positive squared Frobenius norm. -/
theorem exists_hermitian_sandwich_strictly_above_identity [Nonempty n]
    (F : ι → Matrix n n ℂ) (hF : ∀ i, (F i).IsHermitian)
    (hne : ¬ ∃ c : ℝ, (∑ i, CFC.abs (F i)) = (c : ℂ) • 1) :
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧ 0 < (B * B).trace.re ∧
      ((∑ i, CFC.abs (F i)).trace.re / Fintype.card n) * (B * B).trace.re <
        ∑ i, traceNorm (B * F i * B) := by
  classical
  let S := ∑ i, CFC.abs (F i)
  let c : ℝ := S.trace.re / Fintype.card n
  let H : Matrix n n ℂ := S - (c : ℂ) • 1
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : c * Fintype.card n = S.trace.re := div_mul_cancel₀ _ hn.ne'
  have hS : S.IsHermitian := isHermitian_sum _ fun i _ ↦
    (nonneg_iff_posSemidef.mp (CFC.abs_nonneg (F i))).isHermitian
  have hH : H.IsHermitian := by
    refine hS.sub ?_
    change ((c : ℂ) • (1 : Matrix n n ℂ))ᴴ = _
    simp [conjTranspose_smul]
  have h0 : H ≠ 0 := fun h ↦ hne ⟨c, sub_eq_zero.mp h⟩
  have htr : H.trace.re = 0 := by
    simp [H, trace_sub, trace_smul, Complex.mul_re, hc]
  let q : ℝ := (H * H).trace.re
  have hq : 0 < q := re_trace_square_pos hH h0
  have hHS : (H * S).trace.re = q := by
    have hsum : S = H + (c : ℂ) • 1 := by simp [H]
    calc
      (H * S).trace.re = (H * (H + (c : ℂ) • 1)).trace.re :=
        congrArg (fun X ↦ (H * X).trace.re) hsum
      _ = q := by
        simp [q, mul_add, trace_add, trace_smul,
          Complex.mul_re, htr]
  choose U _hUherm hU hUL hUR using fun i ↦ (hF i).exists_unitary_mul_eq_abs
  let R : ℝ := ∑ i, (H * F i * H * U i).trace.re
  let W : ℝ := R - c * q
  let ε : ℝ := q / (1 + |W|)
  have hp : 0 < 1 + |W| := by positivity
  have he : 0 < ε := div_pos hq hp
  have heq : ε * (1 + |W|) = q := div_mul_cancel₀ _ hp.ne'
  have hgain : 0 < 2 * ε * q + ε ^ 2 * W := by
    have hlow : -(ε * |W|) ≤ ε * W := by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le W) he.le
    have hh : 0 < 2 * q + ε * W := by linarith
    nlinarith only [mul_pos he hh]
  let B : Matrix n n ℂ := 1 + (ε : ℂ) • H
  have hB : B.IsHermitian := by
    change Bᴴ = B
    simp [B, conjTranspose_smul, hH.eq]
  have hBs : (B * B).trace.re = Fintype.card n + ε ^ 2 * q := by
    rw [show B = 1 + (ε : ℂ) • H from rfl, trace_square_polynomial, htr, mul_zero, add_zero]
  have hLin (i : ι) : (H * F i * U i).trace.re + (F i * H * U i).trace.re =
      (H * CFC.abs (F i)).trace.re + (H * CFC.abs (F i)).trace.re := by
    rw [mul_assoc, hUR, trace_mul_cycle, hUL, trace_mul_comm (CFC.abs (F i)) H]
  have hPair :
      ∑ i, (B * F i * B * U i).trace.re = S.trace.re + 2 * ε * q + ε ^ 2 * R := by
    have hR : (∑ i, H * F i * H * U i).trace.re = R := by
      simp only [R, trace_sum, Complex.re_sum]
    simp only [B, trace_sandwich_polynomial, hUR, hLin, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, hR]
    change S.trace.re + ε * ((H * S).trace.re + (H * S).trace.re) + ε ^ 2 * R = _
    rw [hHS]
    ring
  refine ⟨B, hB, ?_, ?_⟩
  · rw [hBs]
    positivity
  · change c * (B * B).trace.re < _
    calc
      _ < ∑ i, (B * F i * B * U i).trace.re := by
        rw [hBs, hPair]
        dsimp only [W] at hgain
        nlinarith only [hgain, hc]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦
        traceNorm_sandwich_ge_sign_pairing hB (hF i) (hU i)

-- The matrix functional-calculus instance uses the column index decidability.
set_option linter.unusedDecidableInType false in
/-- For a rectangular sandwich, the trace of the sandwich of the absolute
value bounds the nuclear norm. No normality of the sandwich matrix is needed. -/
theorem traceNorm_sandwich_le_trace_abs {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m n ℂ) (hA : A.IsHermitian) :
    traceNorm (B * A * Bᴴ) ≤ (B * CFC.abs A * Bᴴ).trace.re := by
  let P := B * A⁺ * Bᴴ
  let N := B * A⁻ * Bᴴ
  have hp : P.PosSemidef := by
    simpa only [P, conjTranspose_conjTranspose, mul_assoc] using
      (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).conjTranspose_mul_mul_same Bᴴ
  have hn : N.PosSemidef := by
    simpa only [N, conjTranspose_conjTranspose, mul_assoc] using
      (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)).conjTranspose_mul_mul_same Bᴴ
  have hd : P - N = B * A * Bᴴ := by
    rw [← CFC.posPart_sub_negPart A (isSelfAdjoint_iff.mpr hA), Matrix.mul_sub, Matrix.sub_mul]
  have hs : P + N = B * CFC.abs A * Bᴴ := by
    rw [← CFC.posPart_add_negPart A (isSelfAdjoint_iff.mpr hA), Matrix.mul_add, Matrix.add_mul]
  rw [← hd, ← hs]
  apply (hermitian_traceNorm_le_iff_exists_posSemidef_sub
    (hp.isHermitian.sub hn.isHermitian) _).2
  exact ⟨P, N, hp, hn, rfl, by rw [trace_add, Complex.add_re]⟩

/-- A scalar sum of absolute values controls all Frobenius-normalized
rectangular sandwiches, even if the row dimension differs. -/
theorem sum_traceNorm_sandwich_le_of_sum_abs_scalar
    {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m n ℂ)
    (F : ι → Matrix n n ℂ) (hF : ∀ i, (F i).IsHermitian) {c : ℝ}
    (hc : (∑ i, CFC.abs (F i)) = (c : ℂ) • 1) :
    ∑ i, traceNorm (B * F i * Bᴴ) ≤ c * (B * Bᴴ).trace.re := by
  calc
    _ ≤ ∑ i, (B * CFC.abs (F i) * Bᴴ).trace.re :=
      Finset.sum_le_sum fun i _ ↦ traceNorm_sandwich_le_trace_abs B (hF i)
    _ = (B * (∑ i, CFC.abs (F i)) * Bᴴ).trace.re := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
    _ = _ := by
      rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul]
      simp

/-- A Hermitian witness with unit squared Frobenius norm strictly improves
on the normalized identity whenever the sum of absolute values is nonscalar. -/
theorem exists_normalized_hermitian_sandwich_strictly_above_identity [Nonempty n]
    (F : ι → Matrix n n ℂ) (hF : ∀ i, (F i).IsHermitian)
    (hne : ¬ ∃ c : ℝ, (∑ i, CFC.abs (F i)) = (c : ℂ) • 1) :
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧ (B * B).trace = 1 ∧
      (∑ i, CFC.abs (F i)).trace.re / Fintype.card n <
        ∑ i, traceNorm (B * F i * B) := by
  obtain ⟨B, hB, htr, hlt⟩ := exists_hermitian_sandwich_strictly_above_identity F hF hne
  let s := (B * B).trace.re
  let c := (Real.sqrt s)⁻¹
  have hs : 0 < s := htr
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have hc2 : c * c = s⁻¹ := by
    simpa only [c, ← mul_inv] using congrArg Inv.inv (Real.mul_self_sqrt hs.le)
  have htrace : (B * B).trace = (s : ℂ) := by
    have hpos : 0 ≤ (B * B).trace := by
      simpa only [hB.eq] using (posSemidef_conjTranspose_mul_self B).trace_nonneg
    exact Complex.ext rfl (Complex.nonneg_iff.mp hpos).2.symm
  let B₀ := (c : ℂ) • B
  have hprod (A₀ : Matrix n n ℂ) : B₀ * A₀ * B₀ = ((s⁻¹ : ℝ) : ℂ) • (B * A₀ * B) := by
    simp only [B₀, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul, hc2]
  refine ⟨B₀, ?_, ?_, ?_⟩
  · change B₀ᴴ = B₀
    simp [B₀, conjTranspose_smul, hB.eq]
  · simpa only [mul_one, trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hs.ne', Complex.ofReal_one] using congrArg Matrix.trace (hprod 1)
  · simp only [hprod, traceNorm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ← Finset.mul_sum]
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀ hs).2 hlt

/-- The normalized identity is optimal among square Hermitian tests exactly
when the sum of absolute values is a real scalar matrix. -/
theorem normalized_identity_sandwich_optimal_iff [Nonempty n]
    (F : ι → Matrix n n ℂ) (hF : ∀ i, (F i).IsHermitian) :
    (∀ B : Matrix n n ℂ, B.IsHermitian → (B * B).trace = 1 →
      ∑ i, traceNorm (B * F i * B) ≤
        (∑ i, CFC.abs (F i)).trace.re / Fintype.card n) ↔
      ∃ c : ℝ, (∑ i, CFC.abs (F i)) = (c : ℂ) • 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨B, hB, htr, hlt⟩ :=
      exists_normalized_hermitian_sandwich_strictly_above_identity F hF hn
    exact (not_lt_of_ge (h B hB htr)) hlt
  · rintro ⟨c, hc⟩ B hB htr
    have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h := sum_traceNorm_sandwich_le_of_sum_abs_scalar B F hF hc
    rw [hB.eq, htr, Complex.one_re, mul_one] at h
    rw [hc, trace_smul, trace_one]
    simpa [Complex.mul_re, hn] using h

/-- The normalized identity test realizes the trace average of the
absolute values, regardless of whether a different sandwich does better. -/
theorem sum_traceNorm_normalized_identity [Nonempty n] (F : ι → Matrix n n ℂ) :
    let B : Matrix n n ℂ := (((Real.sqrt (Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) • 1
    B.IsHermitian ∧ (B * B).trace = 1 ∧
      ∑ i, traceNorm (B * F i * B) =
        (∑ i, CFC.abs (F i)).trace.re / Fintype.card n := by
  let d : ℝ := Fintype.card n
  let c : ℝ := (Real.sqrt d)⁻¹
  let B : Matrix n n ℂ := (c : ℂ) • 1
  change B.IsHermitian ∧ (B * B).trace = 1 ∧
    ∑ i, traceNorm (B * F i * B) = (∑ i, CFC.abs (F i)).trace.re / d
  have hd : 0 < d := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card n)
  have hc : c * c = d⁻¹ := by
    simpa only [c, ← mul_inv] using congrArg Inv.inv (Real.mul_self_sqrt hd.le)
  have hB (X : Matrix n n ℂ) : B * X * B = ((d⁻¹ : ℝ) : ℂ) • X := by
    simp only [B, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
      ← Complex.ofReal_mul, hc]
  refine ⟨?_, ?_, ?_⟩
  · change Bᴴ = B
    simp [B, conjTranspose_smul]
  · have ht := congrArg Matrix.trace (hB 1)
    rw [mul_one, trace_smul, trace_one] at ht
    simpa [d, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hd.ne'] using ht
  · simp only [hB, traceNorm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    simp only [traceNorm_eq_re_trace_abs, ← Finset.mul_sum, trace_sum, Complex.re_sum,
      div_eq_inv_mul]

end Matrix
