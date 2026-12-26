/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import QICLean.Entropy.Classical.ProbabilityEntropy
import Mathlib.Analysis.Convex.Jensen

/-!
# Binary entropy with a cap at its maximum

For an upper bound on the smaller mass one needs a monotone bound on the entropy.
Stopping the binary entropy at its maximum preserves concavity. We use natural logarithms.
-/

@[expose] public section

open Real Set

namespace Entropy

/-- The nondecreasing envelope of binary entropy on the nonnegative half-line. -/
noncomputable def cappedBinaryEntropy (x : ℝ) : ℝ := binEntropy (min x 2⁻¹)

@[simp] theorem cappedBinaryEntropy_zero : cappedBinaryEntropy 0 = 0 := by
  simp [cappedBinaryEntropy]

/-- A bound on either probability controls the binary entropy. -/
theorem binEntropy_le_cappedBinaryEntropy {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    binEntropy x ≤ cappedBinaryEntropy y := by
  unfold cappedBinaryEntropy
  rcases le_total y 2⁻¹ with hy | hy
  · rw [min_eq_left hy]
    exact binEntropy_strictMonoOn.monotoneOn ⟨hx, h.trans hy⟩ ⟨hx.trans h, hy⟩ h
  · rw [min_eq_right hy, binEntropy_two_inv]
    exact binEntropy_le_log_two

theorem cappedBinaryEntropy_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    cappedBinaryEntropy x ≤ cappedBinaryEntropy y :=
  binEntropy_le_cappedBinaryEntropy (le_min hx (by norm_num)) ((min_le_left _ _).trans h)

theorem concaveOn_cappedBinaryEntropy : ConcaveOn ℝ (Ici 0) cappedBinaryEntropy := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ (u : ℝ) (hu : 0 ≤ u) : min u (2 : ℝ)⁻¹ ∈ Icc 0 1 :=
    ⟨le_min hu (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  refine (strictConcave_binEntropy.concaveOn.2 (h₁ x hx) (h₁ y hy) ha hb hab).trans ?_
  apply binEntropy_le_cappedBinaryEntropy
  · exact add_nonneg (mul_nonneg ha (h₁ x hx).1) (mul_nonneg hb (h₁ y hy).1)
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)

/-- Jensen's inequality for nonnegative errors bounded in mean. -/
theorem sum_cappedBinaryEntropy_le {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : ∑ i, w i * x i ≤ t) :
    ∑ i, w i * cappedBinaryEntropy (x i) ≤ cappedBinaryEntropy t := by
  refine le_trans ?_ (cappedBinaryEntropy_mono
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hx i)) ht)
  exact concaveOn_cappedBinaryEntropy.le_map_sum (fun i _ ↦ hw i) hw₁ (fun i _ ↦ hx i)

/-- A square-root estimate uniform up to and beyond the cap. -/
theorem cappedBinaryEntropy_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    cappedBinaryEntropy x ≤ 2 * √x := by
  let y := min x 2⁻¹
  have hy : 0 ≤ y := le_min hx (by norm_num)
  have hy' : y ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have he : negMulLog y = √y * negMulLog √y + √y * negMulLog √y := by
    simpa only [Real.mul_self_sqrt hy] using negMulLog_mul √y √y
  have H := mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self (sqrt_nonneg y))
    (sqrt_nonneg y)
  change binEntropy y ≤ _
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (min_le_left x 2⁻¹))
    (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ 2 * √y
  nlinarith [negMulLog_le_one_sub_self (sub_nonneg.mpr hy'), mul_self_sqrt hy]

/-- A sum of small errors is controlled by the sum of their square roots. -/
theorem cappedBinaryEntropy_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    cappedBinaryEntropy (2 * ∑ i ∈ s, x i) ≤ 2 * √2 * ∑ i ∈ s, √(x i) := by
  have he : √(∑ i ∈ s, x i) ≤ ∑ i ∈ s, √(x i) := by
    refine sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _, ?_⟩
    refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := s) (f := fun i ↦ √(x i)) fun _ _ ↦ sqrt_nonneg _)
    exact Finset.sum_congr rfl fun i hi ↦ (sq_sqrt (hx i hi)).symm
  refine (cappedBinaryEntropy_le_two_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (Finset.sum_nonneg hx))).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Entropy
