/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import QICLean.Algebra.PartialTrace
public import QICLean.Analysis.Norm.SchattenNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.WeightedRectangular
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Product tests on Werner states

With `F` the swap and `d` the local dimension, write the Werner line as
`ρ(t) = I/d² + t (F - I/d)`. Both marginals are maximally mixed.
For every pair on this line the trace norm of the difference is
`(d² - 1) |t - u|`, whereas the largest pairing against a product of
two contractions is `d |t - u|` for `d ≥ 2`. Hence even for states with
identical marginals a linear loss in the smaller dimension is necessary.

The norm tested here uses single products of contractions. It does
not quantify over arbitrary local measurement protocols.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Matrix

variable {d : ℕ}

theorem partialTraceRight_swapMatrix (d : ℕ) :
    partialTraceRight (swapMatrix d) = 1 := by
  ext i j
  simp [partialTraceRight_apply, swapMatrix_apply, ite_and, Matrix.one_apply, eq_comm]

theorem partialTraceLeft_swapMatrix (d : ℕ) :
    partialTraceLeft (swapMatrix d) = 1 := by
  ext i j
  simp [partialTraceLeft_apply, swapMatrix_apply, ite_and, Matrix.one_apply, eq_comm]

theorem traceNorm_swapMatrix (d : ℕ) : traceNorm (swapMatrix d) = (d : ℝ) ^ 2 := by
  rw [← traceNorm_unitary_mul swapMatrix_mem_unitaryGroup (swapMatrix d), swapMatrix_mul_self,
    traceNorm_eq_re_trace_of_posSemidef PosSemidef.one]
  simp [sq]

/-- The Werner family parametrized by the coefficient of the swap.
The positivity condition is given in `werner_posSemidef`. -/
noncomputable def werner (d : ℕ) (t : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((d : ℝ)⁻¹ ^ 2 - t * (d : ℝ)⁻¹) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
    t • swapMatrix d

/-- Positivity throughout the Werner interval, including its endpoints. -/
theorem werner_posSemidef {t : ℝ} (ht : |t| ≤ (d : ℝ)⁻¹ ^ 2 - t * (d : ℝ)⁻¹) :
    (werner d t).PosSemidef := by
  let x := (d : ℝ)⁻¹ ^ 2 - t * (d : ℝ)⁻¹
  rcases le_total 0 t with h | h
  · have he : werner d t = (x - t) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
        t • (1 + swapMatrix d) := by
      rw [sub_smul, smul_add, ← add_assoc, sub_add_cancel]
      rfl
    rw [he]
    exact (PosSemidef.one.smul (sub_nonneg.mpr ((le_abs_self _).trans ht))).add
      ((one_add_swapMatrix_posSemidef _).smul h)
  · have he : werner d t = (x + t) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
        (-t) • (1 - swapMatrix d) := by
      unfold werner x
      rw [add_smul, neg_smul, smul_sub]
      abel
    rw [he]
    exact (PosSemidef.one.smul (show 0 ≤ x + t by
      rw [← neg_le_iff_add_nonneg]
      exact (neg_le_abs _).trans ht)).add
      ((one_sub_swapMatrix_posSemidef _).smul (neg_nonneg.mpr h))

private theorem mixed (hd : 0 < d) (t : ℝ) :
    ((d : ℝ)⁻¹ ^ 2 - t * (d : ℝ)⁻¹) • ((d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
      t • (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← Complex.ofReal_natCast, Complex.coe_smul, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

theorem partialTraceRight_werner (hd : 0 < d) (t : ℝ) :
    partialTraceRight (werner d t) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [werner, partialTraceRight_add, partialTraceRight_real_smul, partialTraceRight_real_smul,
    partialTraceRight_one, partialTraceRight_swapMatrix, Fintype.card_fin]
  exact mixed hd t

theorem partialTraceLeft_werner (hd : 0 < d) (t : ℝ) :
    partialTraceLeft (werner d t) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [werner, partialTraceLeft_add, partialTraceLeft_real_smul, partialTraceLeft_real_smul,
    partialTraceLeft_one, partialTraceLeft_swapMatrix, Fintype.card_fin]
  exact mixed hd t

theorem trace_werner (hd : 0 < d) (t : ℝ) : (werner d t).trace = 1 := by
  rw [← trace_partialTraceRight, partialTraceRight_werner hd, trace_smul, trace_one,
    Fintype.card_fin, Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hd.ne')

private theorem difference (d : ℕ) (t u : ℝ) :
    werner d t - werner d u = (t - u) •
      (swapMatrix d - (d : ℝ)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) := by
  unfold werner
  module

/-- Exact trace norm along the Werner line. -/
theorem traceNorm_werner_sub (hd : 0 < d) (t u : ℝ) :
    traceNorm (werner d t - werner d u) = |t - u| * ((d : ℝ) ^ 2 - 1) := by
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (1 - (d : ℝ)⁻¹ • swapMatrix d).PosSemidef := by
    have he : 1 - (d : ℝ)⁻¹ • swapMatrix d =
        (1 - (d : ℝ)⁻¹) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
          (d : ℝ)⁻¹ • (1 - swapMatrix d) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact (PosSemidef.one.smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd1))).add
      ((one_sub_swapMatrix_posSemidef d).smul (by positivity))
  rw [difference, ← Complex.coe_smul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    ← traceNorm_unitary_mul swapMatrix_mem_unitaryGroup, Matrix.mul_sub, swapMatrix_mul_self,
    Matrix.mul_smul, Matrix.mul_one, traceNorm_eq_re_trace_of_posSemidef hp,
    trace_sub, trace_one, trace_smul, trace_swapMatrix, Complex.sub_re, Complex.smul_re,
    smul_eq_mul, Complex.natCast_re, Complex.natCast_re, inv_mul_cancel₀ (by positivity)]
  simp [sq]

/-- The product pairing on the Werner line is a centered trace. -/
theorem trace_werner_sub_mul_kronecker (t u : ℝ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ((werner d t - werner d u) * (X ⊗ₖ Y)).trace = (t - u) •
      ((X * Y).trace - (X.trace / (d : ℂ)) * Y.trace) := by
  rw [difference, Matrix.smul_mul, Matrix.sub_mul, trace_smul, trace_sub,
    trace_swapMatrix_mul_kronecker, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    trace_kronecker]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem gram_trace_le (X : Matrix n n ℂ) :
    (Xᴴ * X).trace.re ≤ Fintype.card n * ‖X‖ ^ 2 := by
  refine (Complex.re_le_norm _).trans ((norm_trace_le_card_mul_norm _).trans ?_)
  rw [l2_opNorm_conjTranspose_mul_self, sq]

/-- **Covariance in the tracial state.** The estimate also holds
on an empty index set with Lean's convention for division by zero. -/
theorem norm_trace_sub_product_le (X Y : Matrix n n ℂ) :
    ‖(X * Y).trace - (X.trace / (Fintype.card n : ℂ)) * Y.trace‖ ≤
      (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖ := by
  rcases isEmpty_or_nonempty n with h | h
  · simp [trace]
  let a := X.trace / (Fintype.card n : ℂ)
  let Z := X - a • (1 : Matrix n n ℂ)
  have ht : Z.trace = 0 := by
    rw [show Z = X - a • 1 from rfl, trace_sub, trace_smul, trace_one, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  have he : (Zᴴ * Z).trace = (Xᴴ * X).trace - star a * X.trace := by
    calc
      _ = (Zᴴ * X).trace := by
        conv_lhs => rhs; rhs; unfold Z
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
          trace_conjTranspose, ht, star_zero, smul_zero, sub_zero]
      _ = _ := by
        rw [show Z = X - a • 1 from rfl, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul]
  have ha : 0 ≤ (star a * X.trace).re := by
    unfold a
    rw [star_div₀, star_natCast, Complex.star_def, div_mul_eq_mul_div, Complex.conj_mul',
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have hz : frobeniusNormSq Zᴴ ≤ Fintype.card n * ‖X‖ ^ 2 := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, conjTranspose_conjTranspose, he,
      Complex.sub_re]
    exact (sub_le_self _ ha).trans (gram_trace_le _)
  have hy : frobeniusNormSq Y ≤ Fintype.card n * ‖Y‖ ^ 2 := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, trace_mul_comm]
    exact gram_trace_le _
  have hcs := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq Zᴴ Y
  rw [conjTranspose_conjTranspose, show Z = X - a • 1 from rfl, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at hcs
  refine le_of_sq_le_sq (hcs.trans ?_) (by positivity)
  refine (mul_le_mul hz hy (by unfold frobeniusNormSq; positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- No product of contractions distinguishes the two operators by
more than `d |t - u|` in trace pairing. -/
theorem norm_trace_werner_sub_mul_kronecker_le (t u : ℝ)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ‖((werner d t - werner d u) * (X ⊗ₖ Y)).trace‖ ≤
      |t - u| * d * ‖X‖ * ‖Y‖ := by
  have h := norm_trace_sub_product_le X Y
  rw [Fintype.card_fin] at h
  rw [trace_werner_sub_mul_kronecker, norm_smul, Real.norm_eq_abs, mul_assoc,
    mul_assoc |t - u|, ← mul_assoc (d : ℝ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- A traceless unitary and its adjoint attain the product bound
simultaneously for every pair of parameters. -/
theorem exists_unitary_werner_eq (hd : 2 ≤ d) :
    ∃ U : unitaryGroup (Fin d) ℂ, ∀ t u : ℝ,
      ‖((werner d t - werner d u) * (U.val ⊗ₖ U.valᴴ)).trace‖ = |t - u| * d := by
  have he := (isHermitian_one (n := Fin d) (α := ℂ)).exists_unitary_trace_mul_eq_zero
    (by simpa)
  have heq : (fun i j : Fin d ↦ Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Fin d)) := Subsingleton.elim _ _
  rw [heq] at he
  obtain ⟨U, hu⟩ := he
  rw [Matrix.one_mul] at hu
  refine ⟨U, fun t u ↦ ?_⟩
  rw [trace_werner_sub_mul_kronecker, hu, zero_div, zero_mul, sub_zero,
    show U.val * U.valᴴ = 1 from U.property.2, trace_one, norm_smul, Real.norm_eq_abs,
    Complex.norm_natCast, Fintype.card_fin]

/-- The product of either state's two marginals is the center of the line. -/
theorem werner_marginals (hd : 0 < d) (t : ℝ) :
    partialTraceRight (werner d t) ⊗ₖ partialTraceLeft (werner d t) = werner d 0 := by
  rw [partialTraceRight_werner hd, partialTraceLeft_werner hd, smul_kronecker, kronecker_smul,
    smul_smul, one_kronecker_one, werner, zero_mul, sub_zero, zero_smul, add_zero, sq]

private theorem interval {x : ℝ} (hx : 1 < x) :
    |1 / (x * (x + 1))| ≤ x⁻¹ ^ 2 - 1 / (x * (x + 1)) * x⁻¹ ∧
    |-(1 / (x * (x - 1)))| ≤ x⁻¹ ^ 2 - -(1 / (x * (x - 1))) * x⁻¹ ∧
    |1 / (x * (x + 1)) - -(1 / (x * (x - 1)))| = 2 / (x ^ 2 - 1) := by
  have h : 0 < x := by linarith
  have hm : 0 < x - 1 := by linarith
  rw [abs_neg, sub_neg_eq_add, abs_of_pos (by positivity), abs_of_pos (by positivity),
    abs_of_pos (by positivity), show x ^ 2 - 1 = (x + 1) * (x - 1) by ring]
  refine ⟨le_of_eq ?_, le_of_eq ?_, ?_⟩ <;> field_simp <;> ring

/-- The two endpoints of the Werner interval are perfectly distinguishable
globally. Even the optimal product of two contractions has trace pairing only
`2d/(d² - 1)` against their difference, and their two marginals agree. -/
theorem exists_werner_extremes (hd : 2 ≤ d) :
    ∃ A B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      partialTraceRight A = partialTraceRight B ∧ partialTraceLeft A = partialTraceLeft B ∧
      traceNorm (A - B) = 2 ∧
      (∀ X Y : Matrix (Fin d) (Fin d) ℂ, ‖((A - B) * (X ⊗ₖ Y)).trace‖ ≤
        2 * d / ((d : ℝ) ^ 2 - 1) * ‖X‖ * ‖Y‖) ∧
      ∃ U : unitaryGroup (Fin d) ℂ,
        ‖((A - B) * (U.val ⊗ₖ U.valᴴ)).trace‖ = 2 * d / ((d : ℝ) ^ 2 - 1) := by
  have hd' : 0 < d := by omega
  have hd1 : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨ha, hb, he⟩ := interval hd1
  refine ⟨_, _, werner_posSemidef ha, werner_posSemidef hb, trace_werner hd' _,
    trace_werner hd' _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialTraceRight_werner hd', partialTraceRight_werner hd']
  · rw [partialTraceLeft_werner hd', partialTraceLeft_werner hd']
  · rw [traceNorm_werner_sub hd', he, div_mul_cancel₀ _ (by nlinarith)]
  · intro X Y
    rw [← div_mul_eq_mul_div, ← he]
    exact norm_trace_werner_sub_mul_kronecker_le _ _ _ _
  · obtain ⟨U, hU⟩ := exists_unitary_werner_eq hd
    exact ⟨U, by rw [hU, he, div_mul_eq_mul_div]⟩

/-- Any coefficient bounding the trace distance to the product of the
marginals by the largest product correlation must grow at least linearly.
The test state is the symmetric Werner endpoint. -/
theorem productCorrelation_constant_ge (hd : 2 ≤ d) {C : ℝ}
    (hC : ∀ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ X Y : Matrix (Fin d) (Fin d) ℂ,
        ‖((ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) * (X ⊗ₖ Y)).trace‖ ≤
          ε * ‖X‖ * ‖Y‖) →
      traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) ≤ C * ε) :
    (d : ℝ) - (d : ℝ)⁻¹ ≤ C := by
  have hd' : 0 < d := by omega
  have hd1 : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  let t := 1 / ((d : ℝ) * (d + 1))
  have ht : 0 < t := by unfold t; positivity
  have h := hC (werner d t) (werner_posSemidef (interval hd1).1) (trace_werner hd' _)
    (|t - 0| * d) (by positivity)
  rw [werner_marginals hd', traceNorm_werner_sub hd'] at h
  specialize h (norm_trace_werner_sub_mul_kronecker_le t 0)
  rw [mul_left_comm C, sub_zero, abs_of_pos ht] at h
  have h' := (mul_le_mul_iff_right₀ ht).mp h
  rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < d by positivity), sub_mul,
    inv_mul_cancel₀ (by positivity), ← sq]
  exact h'

end Matrix
