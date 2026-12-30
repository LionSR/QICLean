/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import QICLean.Analysis.FunctionalCalculus.Interpolation
import QICLean.Analysis.Isometry.PolarUnitaryCorrection

/-!
# An analytic strip through an arbitrary matrix

For the polar decomposition `A = U |A|`, use the entire function
`U |A|^(2z)` on the support of `|A|`, zero on its kernel. Its values
are contractions on the left boundary, and the two Gram matrices
on the right boundary are exactly the squares of those at the center.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

open ConditionalMovement SupportedCurve MatrixInterpolation

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem gram (U V : unitary (Matrix n n ℂ)) (lam : n → ℝ) (z : ℂ) :
    let A := (U : Matrix n n ℂ) * power V lam z
    let B := power V lam (2 * (z.re : ℂ))
    Aᴴ * A = B ∧ A * Aᴴ = U.val * B * U.valᴴ := by
  have he : 2 * (z.re : ℂ) = z + star z := by
    simpa only [starRingEnd_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
      using (Complex.add_conj z).symm
  have hu : U.valᴴ * U.val = 1 := U.property.1
  dsimp only
  rw [conjTranspose_mul, power_conjTranspose, he]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hu, Matrix.one_mul,
      add_comm, power_add]
  · rw [power_add]
    simp only [Matrix.mul_assoc]

/-- Every matrix is the center value of a bounded analytic strip
with contractive left edge and prescribed squared Grams on the right. -/
theorem exists_polar_strip (A : Matrix n n ℂ) :
    ∃ (f : ℂ → Matrix n n ℂ) (M : ℝ),
      Differentiable ℂ f ∧ f (1 / 2) = A ∧
      (∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ M) ∧
      (∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1) ∧
      (∀ z : ℂ, z.re = 1 → (f z)ᴴ * f z = (Aᴴ * A) ^ 2 ∧
        f z * (f z)ᴴ = (A * Aᴴ) ^ 2) := by
  obtain ⟨U, hu, -⟩ := exists_unitary_polar_correction A
  have h := posSemidef_conjTranspose_mul_self A
  let V := h.isHermitian.eigenvectorUnitary
  let lam := h.isHermitian.eigenvalues
  let f := fun z ↦ U.val * power V lam z
  have hu' : U.valᴴ * U.val = 1 := U.property.1
  have h1 : power V lam 1 = Aᴴ * A := by
    have he := power_real_eq_cfc h 1 one_ne_zero
    rw [Complex.ofReal_one] at he
    exact he.trans ((CFC.rpow_eq_cfc_real (y := 1) h.nonneg).symm.trans
      (CFC.rpow_one _ h.nonneg))
  have hc : f (1 / 2) = A := by
    have hs : power V lam (1 / 2) = CFC.sqrt (Aᴴ * A) := by
      rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real h.nonneg]
      simpa using power_real_eq_cfc h (1 / 2) (by norm_num)
    exact (congrArg (U.val * ·) hs).trans hu.symm
  refine ⟨f, ∑ i, Real.exp |Real.log (lam i)|, ?_, hc, ?_, ?_, ?_⟩
  · exact (differentiable_const U.val).mul (fun z ↦ (hasDerivAt_power V lam z).differentiableAt)
  · intro z hz₀ hz₁
    unfold f
    rw [CStarRing.norm_coe_unitary_mul]
    simpa using norm_power_strip V lam 1 z hz₀ hz₁
  · intro z hz
    unfold f
    rw [CStarRing.norm_coe_unitary_mul]
    exact norm_power_imaginary V lam z hz
  · intro z hz
    have hg := gram U V lam z
    have ha : A * Aᴴ = U.val * (Aᴴ * A) * U.valᴴ := by
      have ht : f (1 / 2) * (f (1 / 2))ᴴ =
          U.val * power V lam (2 * (((1 / 2 : ℂ).re : ℝ) : ℂ)) * U.valᴴ :=
        (gram U V lam (1 / 2)).2
      norm_num [hc, h1] at ht
      exact ht
    have he : 2 * (z.re : ℂ) = 1 + 1 := by rw [hz]; norm_num
    dsimp only at hg
    rw [he, power_add, h1] at hg
    refine ⟨hg.1.trans (sq _).symm, hg.2.trans ?_⟩
    rw [ha, sq]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, hu', Matrix.one_mul]

end Matrix.Grothendieck
