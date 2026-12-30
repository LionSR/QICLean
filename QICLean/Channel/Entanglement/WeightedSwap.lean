/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.FilteredPhase

/-!
# When diagonal noise makes the swap separable

Pairwise two-by-two minors are necessary. A family of positive
coordinate weights gives a sufficient condition even for nonsymmetric
noise. For row-constant noise the tests agree.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- Swap plus arbitrary diagonal populations in the product basis. -/
noncomputable def weightedSwap (p : ℝ) (f : Fin d × Fin d → ℝ) : Joint :=
  (p : ℂ) • swapMatrix d + diagonal (fun x => (f x : ℂ))

/-- Every distinct pair of coordinates gives a necessary minor inequality. -/
theorem weightedSwap_pair_bound {p : ℝ} {f : Paired}
    (h : (weightedSwap p f).PosSemidef) {i j : Fin d} (hij : i ≠ j) :
    p ^ 2 ≤ f (i, j) * f (j, i) := by
  have hm := (h.submatrix ![(i, j), (j, i)]).det_nonneg
  rw [det_fin_two] at hm
  have hpair : (p : ℂ) * p ≤ (f (i, j) : ℂ) * f (j, i) := by
    simpa [weightedSwap, Matrix.submatrix_apply, swapMatrix_apply, hij, Ne.symm hij] using hm
  rw [sq]
  exact_mod_cast hpair

/-- A sufficient certificate in terms of positive ratios. The diagonal
populations at equal indices can be zero. -/
theorem isSeparable_weightedSwap_of_ratios {p : ℝ} {f : Paired} (hp : 0 ≤ p)
    (hf : ∀ i, 0 ≤ f (i, i)) {s : Fin d → ℝ} (hs : ∀ i, 0 < s i)
    (h : ∀ i j, i ≠ j → p * (s i / s j) ≤ f (i, j)) :
    IsSeparable (weightedSwap p f) := by
  let g : Fin d × Fin d → ℝ := fun x => if x.1 = x.2 then 0 else s x.1 / s x.2
  have hn : ∀ x, 0 ≤ f x - p * g x := by
    rintro ⟨i, j⟩
    by_cases he : i = j
    · subst j
      simpa [g] using hf i
    · simpa only [g, ite_eq_right he, sub_nonneg] using h i j he
  have ht := ((isSeparable_swap_add_ratios hs).smul hp).add (isSeparable_diagonal hn)
  convert ht using 1
  rw [weightedSwap, smul_add, add_assoc]
  congr 1
  ext x y
  by_cases he : x = y
  · subst y
    by_cases hxy : x.1 = x.2 <;> simp [g, hxy]
  · simp [he]

/-- The square-root weights meet the ratio test for two positive populations. -/
theorem reset_ratio_le {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : p ^ 2 ≤ x * y) :
    p * ((if x = 0 then 1 else Real.sqrt x) / (if y = 0 then 1 else Real.sqrt y)) ≤ x := by
  by_cases hp0 : p = 0
  · simpa [hp0] using hx
  have hx' : x ≠ 0 := by rintro rfl; simp [sq_pos_of_ne_zero hp0 |>.not_ge] at h
  have hy' : y ≠ 0 := by rintro rfl; simp [sq_pos_of_ne_zero hp0 |>.not_ge] at h
  rw [ite_eq_right hx', ite_eq_right hy', ← mul_div_assoc,
    div_le_iff₀ (Real.sqrt_pos.mpr (hy.lt_of_ne hy'.symm))]
  have he := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hp, Real.sqrt_mul hx] at he
  calc
    p * Real.sqrt x ≤ Real.sqrt x * Real.sqrt y * Real.sqrt x :=
      mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)
    _ = x * Real.sqrt y := by rw [mul_right_comm, Real.mul_self_sqrt hx]

/-- For row-constant nonnegative noise the swap is separable exactly
when it is positive, equivalently when all pairwise tests hold. -/
theorem isSeparable_weightedSwap_rows_iff {p : ℝ} {a : Fin d → ℝ}
    (hp : 0 ≤ p) (ha : ∀ i, 0 ≤ a i) :
    IsSeparable (weightedSwap p (fun x => a x.1)) ↔
      ∀ i j, i ≠ j → p ^ 2 ≤ a i * a j := by
  refine ⟨fun h _ _ hij => weightedSwap_pair_bound h.posSemidef hij, fun h => ?_⟩
  apply isSeparable_weightedSwap_of_ratios hp ha
    (s := fun i => if a i = 0 then 1 else Real.sqrt (a i))
  · intro i
    split
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr ((ha i).lt_of_ne (Ne.symm ‹_›))
  · exact fun i j hij => reset_ratio_le hp (ha i) (ha j) (h i j hij)

end Matrix
