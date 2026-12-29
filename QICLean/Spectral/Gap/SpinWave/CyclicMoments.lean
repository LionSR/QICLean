/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.FiniteRangeKnabe
public import QICLean.Analysis.Order.CommutingContractions
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Correlations on a cyclic chain

Keep the nonnegative correlation of a distant pair in the second moment of a
window. Summing two such inequalities, for nested windows of lengths `m` and
`m+2`, controls simultaneous occupation of the two new bonds.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Finset ZModCyclicSums LinearMap

namespace ProjectionGeometry

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [NeZero N] in
theorem cyclicWindowSum_eq_sum_range (h : ZMod N → E →ₗ[ℂ] E) (m : ℕ) (s : ZMod N) :
    cyclicWindowSum h m s = ∑ i ∈ range m, h (s + i) :=
  Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ h (s + (i : ZMod N))) m

theorem cyclicWindowSum_full (h : ZMod N → E →ₗ[ℂ] E) (s : ZMod N) :
    cyclicWindowSum h N s = ∑ i, h i := by
  rw [cyclicWindowSum_eq_sum_range, ← sum_comp_addRight h s]
  refine sum_nbij' (fun i ↦ (i : ZMod N)) ZMod.val (fun _ _ ↦ mem_univ _)
    (fun i _ ↦ mem_range.mpr (ZMod.val_lt i))
    (fun _ hi ↦ ZMod.val_natCast_of_lt (mem_range.mp hi)) (fun i _ ↦ ZMod.natCast_zmod_val i)
    (fun i _ ↦ ?_)
  rw [add_comm]

namespace SpinWave

/-- A ring of positive contractions commuting at cyclic distance at least two. -/
structure Chain (h : ZMod N → E →ₗ[ℂ] E) : Prop where
  nonneg : ∀ i, 0 ≤ h i
  le_one : ∀ i, h i ≤ 1
  far : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i, Commute (h i) (h (i + d))

/-- An eigenvector with constant bond energy and shift-invariant two-point function.
Taking the orthogonal sum of all translates always gives such a vector. -/
structure Moments (h : ZMod N → E →ₗ[ℂ] E) (x : E) (e μ : ℝ) (F : ZMod N → ℝ) : Prop
    extends Chain h where
  eigen : (∑ i, h i) x = (μ : ℂ) • x
  mean : ∀ i, (⟪h i x, x⟫_ℂ).re = e
  pair : ∀ i d, (⟪h i x, h (i + d) x⟫_ℂ).re = F d

namespace Moments

variable {h : ZMod N → E →ₗ[ℂ] E} {x : E} {e μ : ℝ} {F : ZMod N → ℝ}
    (w : Moments h x e μ F) {m k : ℕ}

include w

theorem window_mean (s : ZMod N) (m : ℕ) :
    (⟪cyclicWindowSum h m s x, x⟫_ℂ).re = m * e := by
  simp [cyclicWindowSum, LinearMap.sum_apply, sum_inner, Complex.re_sum, w.mean]

theorem pair_mul (s d : ZMod N) : (⟪(h s * h (s + d)) x, x⟫_ℂ).re = F d := by
  rw [mul_apply_eq_comp, (nonneg_iff_isPositive.mp (w.nonneg s)).isSymmetric,
    show (⟪h (s + d) x, h s x⟫_ℂ).re = (⟪h s x, h (s + d) x⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _, w.pair]

private theorem window_square (s : ZMod N) (hmk : m ≤ k) :
    ‖cyclicWindowSum h m s x‖ ^ 2 = m * F 0 +
      ∑ d ∈ Ico 1 k, ((m - d : ℕ) : ℝ) * (2 * F d) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, cyclicWindowSum_eq_sum_range,
    LinearMap.sum_apply, sum_inner]
  simp only [inner_sum, Complex.re_sum]
  rw [sum_range_range_eq]
  congr 1
  · have h0 (i : ZMod N) : (⟪h i x, h i x⟫_ℂ).re = F 0 := by simpa using w.pair i 0
    simp only [h0, sum_const, card_range, nsmul_eq_mul]
  rw [← sum_subset (show Ico 1 m ⊆ Ico 1 k from Ico_subset_Ico_right hmk)
    (f := fun d : ℕ ↦ ((m - d : ℕ) : ℝ) * (2 * F d)) (by
      intro d hd hdm
      simp only [mem_Ico] at hd hdm
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul])]
  refine sum_congr rfl fun d _ ↦ ?_
  have hpair (i : ℕ) :
      (⟪h (s + i) x, h (s + ((i + d : ℕ) : ZMod N)) x⟫_ℂ).re +
      (⟪h (s + ((i + d : ℕ) : ZMod N)) x, h (s + i) x⟫_ℂ).re = 2 * F d := by
    rw [Nat.cast_add, ← add_assoc, show
      (⟪h (s + i + d) x, h (s + i) x⟫_ℂ).re = (⟪h (s + i) x, h (s + i + d) x⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _, w.pair, two_mul]
  rw [sum_congr rfl (fun i _ ↦ hpair i), sum_const, card_range, nsmul_eq_mul]

private theorem pair_sum : ∑ d, F d = μ * e := by
  have h : ∀ d, F d = (⟪h 0 x, h d x⟫_ℂ).re := by
    intro d
    simpa using (w.pair 0 d).symm
  rw [sum_congr rfl (fun d _ ↦ h d), ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply,
    w.eigen, inner_smul_right, Complex.re_ofReal_mul, w.mean]

variable [FiniteDimensional ℂ E]

theorem pair_nonneg {d : ℕ} (hd : 2 ≤ d) (hdN : d + 2 ≤ N) : 0 ≤ F d := by
  rw [← w.pair_mul 0 d]
  exact (nonneg_iff_isPositive.mp (mul_nonneg_of_commute (w.nonneg _) (w.nonneg _)
    (w.far d hd hdN 0))).re_inner_nonneg_left _

private theorem pair_sum_le (hk : 2 ≤ k) (hN : 2 * k ≤ N) :
    F 0 + ∑ d ∈ Ico 1 k, 2 * F d ≤ μ * e := by
  have hsymm (d : ℕ) (hd : d ∈ Ico 1 k) : F d + F ((N - d : ℕ) : ZMod N) = 2 * F d := by
    have hn : d ≤ N := by have := mem_Ico.mp hd; omega
    have hp := w.pair d (-(d : ZMod N))
    rw [add_neg_cancel] at hp
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, ← hp,
      show (⟪h d x, h 0 x⟫_ℂ).re = (⟪h 0 x, h d x⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _,
      show (⟪h 0 x, h d x⟫_ℂ).re = F d by simpa using w.pair 0 d, two_mul]
  rw [← w.pair_sum, ← add_sum_erase _ F (mem_univ 0), sum_offset_partition F (by omega) hN,
    sum_congr rfl hsymm]
  apply add_le_add le_rfl
  apply le_add_of_nonneg_right
  refine sum_nonneg fun d hd ↦ w.pair_nonneg ?_ ?_ <;> have := mem_Ico.mp hd <;> omega

theorem diagonal_le : F 0 ≤ e := by
  have h := norm_sq_apply_le_re_inner_of_le_one (w.nonneg 0) (w.le_one 0) x
  rw [w.mean, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex] at h
  simpa only [← w.pair 0 0, add_zero] using h

theorem pair_slack (hm : 1 ≤ m) (hk : 2 ≤ k) (hmk : m ≤ k) (hN : 2 * k ≤ N)
    (s : ZMod N) {d : ℕ} (hd : d ∈ Ico 1 k) :
    ‖cyclicWindowSum h m s x‖ ^ 2 +
      ((m : ℝ) - 1 - ((m - d : ℕ) : ℝ)) * (2 * F d) + (e - F 0) ≤
      e + (m - 1) * μ * e := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hterm (j : ℕ) (hj : j ∈ Ico 1 k) :
      0 ≤ ((m : ℝ) - 1 - ((m - j : ℕ) : ℝ)) * (2 * F j) := by
    obtain ⟨hj1, hjk⟩ := mem_Ico.mp hj
    rcases hj1.eq_or_lt with h1 | h1
    · rw [← h1, Nat.cast_sub hm, Nat.cast_one, sub_self, zero_mul]
    refine mul_nonneg (sub_nonneg.mpr ?_)
      (mul_nonneg (by norm_num) (w.pair_nonneg h1 (by omega)))
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
    exact Nat.cast_le.mpr (by omega)
  have hslack := single_le_sum hterm hd
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hslack
  rw [w.window_square s hmk]
  have ht := w.pair_sum_le hk hN
  rw [← mul_sum] at ht
  linarith only [hslack, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hm')]

theorem window_second (s : ZMod N) (hm : 1 ≤ m) (hk : 2 ≤ k) (hmk : m ≤ k)
    (hN : 2 * k ≤ N) : ‖cyclicWindowSum h m s x‖ ^ 2 ≤ e + (m - 1) * μ * e := by
  have h := w.pair_slack hm hk hmk hN s (mem_Ico.mpr ⟨le_refl 1, hk⟩)
  rw [Nat.cast_sub hm, Nat.cast_one, sub_self, zero_mul, add_zero] at h
  linarith only [h, w.diagonal_le]

/-- The distance `m+1` pair is absent at length `m` and occurs exactly once
at length `m+2`. The two second moments retain `(4m-2) F(m+1)` between them. -/
theorem window_pair_second (s t : ZMod N) (hm : 1 ≤ m) (hmk : m + 2 ≤ k)
    (hN : 2 * k ≤ N) :
    ‖cyclicWindowSum h m s x‖ ^ 2 + ‖cyclicWindowSum h (m + 2) t x‖ ^ 2 +
      (4 * m - 2) * F ((m + 1 : ℕ) : ZMod N) ≤ 2 * e + 2 * m * μ * e := by
  have hd : m + 1 ∈ Ico 1 k := mem_Ico.mpr ⟨by omega, hmk⟩
  have h1 := w.pair_slack hm (by omega) (by omega) hN s hd
  have h2 := w.pair_slack (m := m + 2) (by omega) (by omega) hmk hN t hd
  rw [Nat.sub_eq_zero_of_le (by omega : m ≤ m + 1), Nat.cast_zero] at h1
  rw [show m + 2 - (m + 1) = 1 by omega, Nat.cast_one,
    Nat.cast_add (n := 2), Nat.cast_ofNat] at h2
  linarith only [h1, h2, w.diagonal_le]

end Moments
end SpinWave
end ProjectionGeometry
