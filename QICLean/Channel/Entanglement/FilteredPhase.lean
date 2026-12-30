/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.LocalFiltering
public import QICLean.Channel.Entanglement.TransposeDepolarizingSeparable

/-!
# Swap with nonuniform diagonal populations

The fourth-phase average contains one copy of each equal-index
population. Removing the duplicate correction before filtering is
essential for the optimal bound in an anisotropic reset.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- The separable fourth-phase average, with its duplicated diagonal
population removed from the sum of the identity and the swap. -/
theorem isSeparable_swap_add_offDiagonal (d : ℕ) :
    IsSeparable (swapMatrix d +
      diagonal (fun x : Fin d × Fin d => if x.1 = x.2 then (0 : ℂ) else 1)) := by
  let P := Fin d → Fin 4
  have hsum : IsSeparable (∑ z : P, fourthPhaseGram z ⊗ₖ fourthPhaseGram z) := by
    apply isSeparable_sum Finset.univ
    intro z _
    have hz := posSemidef_vecMulVec_self_star (fun i : Fin d => fourthPhase (z i))
    exact isSeparable_kronecker hz hz
  have he : diagonal (fun x : Fin d × Fin d => if x.1 = x.2 then (0 : ℂ) else 1) +
      phaseDiagonalCorrection d = 1 := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Matrix.add_apply, diagonal_apply, phaseDiagonalCorrection, Matrix.sum_apply,
      Finset.sum_eq_single i, Matrix.one_apply]
    · simp only [kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq, true_and]
      by_cases h : i = k
      · subst k
        simp [mul_ite, ← ite_and, and_comm]
      · simp [h]
    · intro v _ hv
      simp [kroneckerMap_apply, Matrix.single_apply, hv]
    · simp
  have heq : swapMatrix d +
      diagonal (fun x : Fin d × Fin d => if x.1 = x.2 then (0 : ℂ) else 1) =
      (Fintype.card P : ℂ)⁻¹ • (∑ z : P, fourthPhaseGram z ⊗ₖ fourthPhaseGram z) := by
    apply add_right_cancel (b := phaseDiagonalCorrection d)
    rw [add_assoc, he, add_comm, one_add_swapMatrix_eq_fourthPhaseGram_average]
  rw [heq]
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
    hsum.smul (c := (Fintype.card P : ℝ)⁻¹) (by positivity)

/-- Local reciprocal filters fix the swap and rescale off-diagonal
populations by `s i / s j`. -/
theorem isSeparable_swap_add_ratios {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) :
    IsSeparable (swapMatrix d + diagonal fun x : Fin d × Fin d =>
      if x.1 = x.2 then (0 : ℂ) else (s x.1 : ℂ) / (s x.2 : ℂ)) := by
  let g : Fin d → ℂ := fun i => Real.sqrt (s i)
  let t : Fin d × Fin d → ℂ := fun x => g x.1 * (g x.2)⁻¹
  have hn (i) : g i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs i)).ne'
  have hg (i) : g i * g i = (s i : ℂ) := by
    rw [show g i = _ from rfl, ← Complex.ofReal_mul, Real.mul_self_sqrt (hs i).le]
  have h := (isSeparable_swap_add_offDiagonal d).localFilters
    (diagonal g) (diagonal (fun i => (g i)⁻¹))
  rw [diagonal_kronecker_diagonal] at h
  have hr : (diagonal t)ᴴ = diagonal t := by
    ext x y
    by_cases hx : x = y
    · subst x
      simp [t, g]
    · simp [conjTranspose_apply, hx, Ne.symm hx]
  have hswap : diagonal t * swapMatrix d * diagonal t = swapMatrix d := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [mul_diagonal, diagonal_mul, swapMatrix_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [t, mul_one]
      field_simp [hn]
    · simp
  change IsSeparable (diagonal t * _ * (diagonal t)ᴴ) at h
  rw [hr, Matrix.mul_add, Matrix.add_mul, hswap] at h
  convert h using 2
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [mul_diagonal, diagonal_mul, diagonal_apply, diagonal_apply]
  split_ifs with h₁ h₂
  · simp
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    simp only [t, mul_one, div_eq_mul_inv]
    rw [mul_mul_mul_comm, hg, ← mul_inv, hg]
  · simp

end Matrix
