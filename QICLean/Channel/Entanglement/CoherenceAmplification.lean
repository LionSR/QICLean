/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Order.PowerAmplification
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.Entanglement.CoherenceCopies

/-! # Amplification of dimension-free trace-norm coherence bounds -/

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace QuantumInfo

section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A homogeneous two-sided product-Kraus coherency matrix on a block of copies. -/
noncomputable def filteredCopies (R : Matrix (A × B) (A × B) ℂ) (n : ℕ)
    (X X' : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y Y' : Matrix (Fin n → B) (Fin n → B) ℂ) :=
  (X ⊗ₖ Y) * bipartiteCopies n R * (X' ⊗ₖ Y')ᴴ

omit [DecidableEq A] [DecidableEq B] in
private theorem filteredCopies_smul (R : Matrix (A × B) (A × B) ℂ) (n : ℕ)
    (X X' : Matrix (Fin n → A) (Fin n → A) ℂ)
    (Y Y' : Matrix (Fin n → B) (Fin n → B) ℂ) (c d : ℝ) :
    filteredCopies R n ((c : ℂ) • X) ((d : ℂ) • X') Y Y' =
      ((c * d : ℝ) : ℂ) • filteredCopies R n X X' Y Y' := by
  simp only [filteredCopies, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.ofReal_mul, mul_comm (c : ℂ) (d : ℂ)]

/-- The trace norm of bipartite copies is the corresponding power. -/
theorem rectangularTraceNorm_bipartiteCopies (n : ℕ) (X : Matrix (A × B) (A × B) ℂ) :
    rectangularTraceNorm (bipartiteCopies n X) = rectangularTraceNorm X ^ n := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ B)
  change rectangularTraceNorm (Matrix.reindex e e (Matrix.piKronecker (fun _ : Fin n ↦ X))) = _
  rw [Matrix.rectangularTraceNorm_reindex, Matrix.rectangularTraceNorm_piKronecker]
  simp

/-- Any dimension-free four-term trace-norm bound on copies sharpens to a
geometric mean. Only the scalar Cauchy bound for zero populations is needed
in addition to that four-term bound. -/
theorem traceNorm_pow_four_le_of_four_term_on_copies (R : Matrix (A × B) (A × B) ℂ)
    (hR : R.PosSemidef)
    (hweak : ∀ n (a₀ a₁ : Matrix (Fin n → A) (Fin n → A) ℂ)
      (b₀ b₁ : Matrix (Fin n → B) (Fin n → B) ℂ),
      let p00 := (filteredCopies R n a₀ a₀ b₀ b₀).trace.re
      let p01 := (filteredCopies R n a₀ a₀ b₁ b₁).trace.re
      let p10 := (filteredCopies R n a₁ a₁ b₀ b₀).trace.re
      let p11 := (filteredCopies R n a₁ a₁ b₁ b₁).trace.re
      rectangularTraceNorm (filteredCopies R n a₀ a₁ b₀ b₁) ≤
        Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10))
    (n : ℕ) (a₀ a₁ : Matrix (Fin n → A) (Fin n → A) ℂ)
    (b₀ b₁ : Matrix (Fin n → B) (Fin n → B) ℂ)
    (hdiag : rectangularTraceNorm (filteredCopies R n a₀ a₁ b₀ b₁) ≤
      Real.sqrt ((filteredCopies R n a₀ a₀ b₀ b₀).trace.re *
        (filteredCopies R n a₁ a₁ b₁ b₁).trace.re)) :
    rectangularTraceNorm (filteredCopies R n a₀ a₁ b₀ b₁) ^ 4 ≤
      (filteredCopies R n a₀ a₀ b₀ b₀).trace.re * (filteredCopies R n a₀ a₀ b₁ b₁).trace.re *
      (filteredCopies R n a₁ a₁ b₀ b₀).trace.re * (filteredCopies R n a₁ a₁ b₁ b₁).trace.re := by
  have hpos a b : (filteredCopies R n a a b b).PosSemidef :=
    (bipartiteCopies_posSemidef n hR).mul_mul_conjTranspose_same (a ⊗ₖ b)
  have hp a b : 0 ≤ (filteredCopies R n a a b b).trace.re :=
    (Complex.nonneg_iff.mp (hpos a b).trace_nonneg).1
  refine Real.pow_four_le_of_rescaled_four_term_bound (rectangularTraceNorm_nonneg _)
    (hp a₀ b₀) (hp a₀ b₁) (hp a₁ b₀) (hp a₁ b₁) hdiag fun t _ lam hlam ↦ ?_
  let s := Real.sqrt lam
  have hs : s * s = lam := Real.mul_self_sqrt hlam.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hlam
  have hsinv : s⁻¹ * s⁻¹ = lam⁻¹ := by rw [← mul_inv, hs]
  have hsinv_mul : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hspos)
  let α := localMatrixCopies (A := A) t n
  let β := localMatrixCopies (A := B) t n
  let e := (flattenCopiesEquiv t n A).prodCongr (flattenCopiesEquiv t n B)
  have ht a a' b b' : filteredCopies R (t * n) (α a) (α a') (β b) (β b') =
      (bipartiteCopies t (filteredCopies R n a a' b b')).submatrix e e :=
    sandwich_localMatrixCopies t n R a a' b b'
  have hre a b : ((filteredCopies R n a a b b).trace ^ t).re =
      (filteredCopies R n a a b b).trace.re ^ t := by
    have hz := (Complex.nonneg_iff.mp (hpos a b).trace_nonneg).2
    set z := (filteredCopies R n a a b b).trace
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz.symm)
    exact (congrArg Complex.re (congrArg (fun w : ℂ ↦ w ^ t) hz')).trans
      (by rw [← Complex.ofReal_pow, Complex.ofReal_re])
  have hpop a b (c : ℝ) : (filteredCopies R (t * n) ((c : ℂ) • α a) ((c : ℂ) • α a)
      (β b) (β b)).trace.re = (c * c) * (filteredCopies R n a a b b).trace.re ^ t := by
    rw [filteredCopies_smul, ht, Matrix.trace_smul, Matrix.trace_submatrix_equiv,
      trace_bipartiteCopies, smul_eq_mul, Complex.re_ofReal_mul, hre]
  have hk : rectangularTraceNorm
      (filteredCopies R (t * n) ((s : ℂ) • α a₀) (((s⁻¹ : ℝ) : ℂ) • α a₁) (β b₀) (β b₁)) =
      rectangularTraceNorm (filteredCopies R n a₀ a₁ b₀ b₁) ^ t := by
    rw [filteredCopies_smul, hsinv_mul, Complex.ofReal_one, one_smul, ht]
    change rectangularTraceNorm (Matrix.reindex e.symm e.symm _) = _
    rw [Matrix.rectangularTraceNorm_reindex, rectangularTraceNorm_bipartiteCopies]
  have hw := hweak (t * n) ((s : ℂ) • α a₀) (((s⁻¹ : ℝ) : ℂ) • α a₁) (β b₀) (β b₁)
  dsimp only at hw
  rw [hk, hpop, hpop, hpop, hpop, hs, hsinv] at hw
  let p00 := (filteredCopies R n a₀ a₀ b₀ b₀).trace.re
  let p01 := (filteredCopies R n a₀ a₀ b₁ b₁).trace.re
  let p10 := (filteredCopies R n a₁ a₁ b₀ b₀).trace.re
  let p11 := (filteredCopies R n a₁ a₁ b₁ b₁).trace.re
  have hsqrt (l x y : ℝ) (hl : 0 ≤ l) :
      Real.sqrt (l * x * (l * y)) = l * Real.sqrt (x * y) := by
    rw [show l * x * (l * y) = (l * l) * (x * y) by ring,
      Real.sqrt_mul (mul_nonneg hl hl), Real.sqrt_mul_self hl]
  have hmix : Real.sqrt (lam * p01 ^ t * (lam⁻¹ * p10 ^ t)) = Real.sqrt (p01 ^ t * p10 ^ t) := by
    congr 1
    field_simp [ne_of_gt hlam]
  rw [hsqrt _ _ _ hlam.le, hsqrt _ _ _ (inv_nonneg.mpr hlam.le), hmix] at hw
  exact hw

end
end QuantumInfo
