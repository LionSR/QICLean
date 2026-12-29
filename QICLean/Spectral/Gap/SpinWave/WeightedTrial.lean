/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.NestedWindows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A variational estimate on a nested family of windows

On an eigenvector `x` put decreasing weights on the successive orthogonal differences
`(P_{i+1} - P_i)x`. The same vector is a positive combination of the projections `P_i x`.
The first expression gives its norm, the second bounds its energy by diagonal terms.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Finset

namespace ProjectionGeometry.SpinWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem sum_form_le_diagonal {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (v : ℕ → E) (b : ℕ → ℝ) (l : ℕ) (hb : ∀ i ≤ l, 0 ≤ b i)
    (h : ∀ i j, i < j → j ≤ l → (⟪T (v i), v j⟫_ℂ).re ≤ 0) :
    let y := ∑ i ∈ range (l + 1), (b i : ℂ) • v i
    (⟪T y, y⟫_ℂ).re ≤ ∑ i ∈ range (l + 1), b i ^ 2 * (⟪T (v i), v i⟫_ℂ).re := by
  intro y
  have h' {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) (hne : i ≠ j) :
      (⟪T (v i), v j⟫_ℂ).re ≤ 0 := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h i j hij hj
    rw [hT, show (⟪v i, T (v j)⟫_ℂ).re = (⟪T (v j), v i⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _]
    exact h j i hji hi
  simp only [y, map_sum, sum_inner, inner_sum, Complex.re_sum, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul]
  refine sum_le_sum fun i hi ↦ ?_
  calc
    _ ≤ ∑ j ∈ ({i} : Finset ℕ), b i * (b j * (⟪T (v j), v i⟫_ℂ).re) := by
      rw [mul_sum]
      apply sum_le_sum_of_subset_of_nonpos (singleton_subset_iff.mpr hi)
      intro j hj hji
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mul_nonpos_of_nonneg_of_nonpos (hb _ hi') (mul_nonpos_of_nonneg_of_nonpos (hb _ hj')
        (h' hj' hi' (mt mem_singleton.mpr hji)))
    _ = _ := by rw [sum_singleton, pow_two, mul_assoc]

private theorem sum_by_parts (P : ℕ → E) (hP : P 0 = 0) (a : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ range (l + 1), (a i : ℂ) • (P (i + 1) - P i) =
      ∑ i ∈ range (l + 1), ((if i = l then a i else a i - a (i + 1) : ℝ) : ℂ) • P (i + 1) := by
  rw [sum_congr rfl (fun i _ ↦ smul_sub (a i : ℂ) (P (i + 1)) (P i)), sum_sub_distrib,
    sum_range_succ, sum_range_succ' (fun i ↦ (a i : ℂ) • P i), hP, smul_zero, add_zero,
    sum_range_succ, ite_eq_left rfl]
  have h (i : ℕ) (hi : i ∈ range l) :
      ((if i = l then a i else a i - a (i + 1) : ℝ) : ℂ) • P (i + 1) =
      (a i : ℂ) • P (i + 1) - (a (i + 1) : ℂ) • P (i + 1) := by
    rw [ite_eq_right (mem_range.mp hi).ne, Complex.ofReal_sub, sub_smul]
  rw [sum_congr rfl h, sum_sub_distrib]
  abel

variable [FiniteDimensional ℂ E]

/-- Squared norm of the trial vector on the last window. -/
def mass (A : ℕ → E →ₗ[ℂ] E) (x : E) (a : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ range (l + 1), a i ^ 2 * ‖shell A x i‖ ^ 2

namespace NestedWindows

variable {A : ℕ → E →ₗ[ℂ] E} {H : E →ₗ[ℂ] E} {l : ℕ}
    (w : NestedWindows A H l) {x : E} {μ : ℝ}

include w

theorem norm_trial_sq (a : ℕ → ℝ) (x : E) :
    ‖∑ i ∈ range (l + 1), (a i : ℂ) • shell A x i‖ ^ 2 = mass A x a l := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, RCLike.re_to_complex, Complex.re_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, sum_eq_single_of_mem i hi, RCLike.re_to_complex.symm,
    inner_self_eq_norm_sq, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  intro j hj hji
  rw [inner_smul_left, inner_smul_right]
  have h : ⟪shell A x i, shell A x j⟫_ℂ = 0 := by
    rcases lt_or_gt_of_ne hji with h | h
    · exact inner_eq_zero_symm.mpr (w.shell_orthogonal h (mem_range.mp hi) x)
    exact w.shell_orthogonal h (mem_range.mp hj) x
  rw [h, mul_zero, mul_zero]

theorem mass_lower {i : ℕ} (hi : i ≤ l) (x : E)
    (a : ℕ → ℝ) (ha : ∀ j ≤ l, 0 ≤ a j) (ham : ∀ j < l, a (j + 1) ≤ a j) :
    a i ^ 2 * ‖excited (A (i + 1)) x‖ ^ 2 ≤ mass A x a l := by
  have hsum : ‖excited (A (i + 1)) x‖ ^ 2 = ∑ j ∈ range (i + 1), ‖shell A x j‖ ^ 2 := by
    have h (j : ℕ) (hj : j ∈ range (i + 1)) :
        ‖shell A x j‖ ^ 2 = ‖excited (A (j + 1)) x‖ ^ 2 - ‖excited (A j) x‖ ^ 2 := by
      rw [w.norm_shell ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hi), add_sub_cancel_left]
    rw [sum_congr rfl h, sum_range_sub (fun j ↦ ‖excited (A j) x‖ ^ 2), w.excited_zero]
    simp
  have hmono (j : ℕ) (hj : j ≤ i) : a i ≤ a j := by
    clear hsum
    induction i, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k hj ih => exact (ham k hi).trans (ih (by omega))
  rw [hsum, mul_sum]
  refine le_trans (b := ∑ j ∈ range (i + 1), a j ^ 2 * ‖shell A x j‖ ^ 2)
    (sum_le_sum fun j hj ↦ ?_) (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ hi)) (fun _ _ _ ↦ by positivity))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i hi)
    (hmono j (Nat.le_of_lt_succ (mem_range.mp hj))) _) (sq_nonneg _)


/-- **Trial vector on the largest window.** Nonnegative decreasing weights allow the
cross terms of the excitation projections to be discarded after subtracting the
global eigenvalue. Only the consecutive differences of the weights remain. -/
theorem trial_bound {γ : ℝ} (hx : H x = (μ : ℂ) • x)
    (gap : ∀ y ∈ (LinearMap.ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re)
    (hμ : 0 ≤ μ) (a : ℕ → ℝ) (ha : ∀ i ≤ l, 0 ≤ a i) (ham : ∀ i < l, a (i + 1) ≤ a i)
    (C : ℕ → ℝ) (hC : ∀ i < l,
      -(⟪(A (i + 2) - A (i + 1)) (shell A x i), shell A x (i + 1)⟫_ℂ).re ≤ C i) :
    (γ - μ) * mass A x a l ≤ a l ^ 2 * (⟪A (l + 1) x, x⟫_ℂ).re +
      ∑ i ∈ range l, (a i - a (i + 1)) ^ 2 * C i := by
  let T := A (l + 1) - (μ : ℂ) • (1 : E →ₗ[ℂ] E)
  let v (i : ℕ) := excited (A (i + 1)) x
  let b (i : ℕ) := if i = l then a i else a i - a (i + 1)
  let y := ∑ i ∈ range (l + 1), (b i : ℂ) • v i
  have hb (i : ℕ) (hi : i ≤ l) : 0 ≤ b i := by
    unfold b
    split
    · exact ha i hi
    · exact sub_nonneg.mpr (ham i (by omega))
  have hy : y ∈ (LinearMap.ker (A (l + 1)))ᗮ := by
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hi' := Nat.succ_le_of_lt (mem_range.mp hi)
    exact excited_mem (w.nonneg hi') (w.mono hi' le_rfl) x
  have hyn : ‖y‖ ^ 2 = mass A x a l := by
    rw [← w.norm_trial_sq]
    exact congrArg (fun z : E ↦ ‖z‖ ^ 2)
      (sum_by_parts (fun i ↦ excited (A i) x) (w.excited_zero x) a l).symm
  have hT (u z : E) : (⟪T u, z⟫_ℂ).re =
      (⟪A (l + 1) u, z⟫_ℂ).re - μ * (⟪u, z⟫_ℂ).re := by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul]
  have hs := (LinearMap.nonneg_iff_isPositive.mp (w.nonneg le_rfl)).isSymmetric
  have hsT : T.IsSymmetric := hs.sub (LinearMap.IsSymmetric.one.smul (Complex.conj_ofReal _))
  have hcross (i j : ℕ) (hij : i < j) (hj : j ≤ l) : (⟪T (v i), v j⟫_ℂ).re ≤ 0 := by
    rw [hT, sub_nonpos]
    exact w.cross_le (Nat.succ_lt_succ hij) (Nat.succ_le_succ hj) hx
  calc
    _ ≤ (⟪T y, y⟫_ℂ).re := by
      rw [hT, ← hyn, sub_mul, show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
      exact sub_le_sub (gap y hy) le_rfl
    _ ≤ _ := sum_form_le_diagonal hsT v b l hb hcross
    _ ≤ _ := by
      rw [sum_range_succ, add_comm]
      refine add_le_add ?_ (sum_le_sum fun i hi ↦ ?_)
      · rw [hT, show b l = a l by simp [b]]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        change (⟪A (l + 1) (excited (A (l + 1)) x), excited (A (l + 1)) x⟫_ℂ).re -
          μ * (⟪v l, v l⟫_ℂ).re ≤ _
        rw [excited_mul, hs x (excited _ x), excited_mul, ← hs]
        exact sub_le_self _ (mul_nonneg hμ (inner_self_nonneg (𝕜 := ℂ) (x := v l)))
      · have hi' := mem_range.mp hi
        rw [hT, show b i = a i - a (i + 1) by simp [b, hi'.ne],
          show (⟪v i, v i⟫_ℂ).re = ‖v i‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
        exact mul_le_mul_of_nonneg_left ((w.diagonal_le hi' hx).trans (hC i hi')) (sq_nonneg _)

end NestedWindows
end ProjectionGeometry.SpinWave
