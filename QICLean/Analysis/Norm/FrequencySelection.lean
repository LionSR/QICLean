/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.CauchyTransform
public import QICLean.Analysis.Norm.TailMultiplier
import Mathlib.Tactic.Abel

/-!
# Dimension-free Gaussian frequency selection

A diagonal band projection singles out two opposite rectangular tails. Bound them in
operator norm before taking the commutator. The argument also works for a mask with no
selected entries or with no discarded entries.
-/

@[expose] public section

open GaussianFilter MeasureTheory
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Operator-norm Gaussian leakage on a separated block of frequencies. -/
theorem norm_cutoff_block_le {q η : ℝ} (hq : 0 < q) (hη : 0 < η)
    (R C : n → Prop) [DecidablePred R] [DecidablePred C] (a b : n → ℝ)
    (hsep : ∀ i j, R i → C j → η ≤ a i - b j) (A F : Matrix n n ℂ)
    (hF : ∀ i j, F i j = if R i ∧ C j then
      (gaussianNegativeFrequencyCutoff q η (a i - b j) : ℂ) * A i j else 0) :
    ‖F‖ ≤ Real.exp (-q / 2) / 2 * ‖A‖ := by
  let v := (η ^ 2 / q).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  have hanti : AntitoneOn (kernel v) (Set.Ici η) := by
    intro s hs t _ hst
    have hs' := hη.le.trans (Set.mem_Ici.mp hs)
    rw [kernel_eq, kernel_eq]
    gcongr
  calc
    _ ≤ (∫ s in Set.Ici η, kernel v s) * ‖A‖ := by
      refine norm_tail_schur_le (integrable_kernel _) (kernel_nonneg _) hanti R C a b
        hsep A F fun i j ↦ ?_
      rw [integral_kernel_eq_measureReal hv.ne']
      exact hF i j
    _ ≤ _ := by
      rw [integral_kernel_eq_measureReal hv.ne']
      exact mul_le_mul_of_nonneg_right
        (gaussianNegativeFrequencyCutoff_le_half_exp_of_gap hq hη le_rfl) (norm_nonneg A)

/-- Excursion out of a band, with a fraction `c` of the commutator inside the band.
At `c = 1/2` the subtracted product inside the band is symmetrized. -/
noncomputable def bandCorrelation (c : ℂ) (P A B : Matrix n n ℂ) : Matrix n n ℂ :=
  P * A * (1 - P) * B * P + c • (P * A * P * B * P - P * B * P * A * P)

@[simp]
theorem bandCorrelation_zero (P A B : Matrix n n ℂ) :
    bandCorrelation 0 P A B = P * A * (1 - P) * B * P := by simp [bandCorrelation]

/-- Select the transitions into a diagonal band. Both the whole incoming block and
the discarded part of the outgoing block are bounded by one Gaussian tail each. -/
theorem norm_frequency_selection_le {q η : ℝ} (hq : 0 < q) (hη : 0 < η)
    (a b p : n → ℝ) (hp : ∀ i, p i = 0 ∨ p i = 1)
    {c : ℂ} (hin : (c = 0 ∧ ∀ i j, p j = 1 → η ≤ a i - b j) ∨
      (c = 1 / 2 ∧ ∀ i j, p j = 1 → (p i = 1 → a i = b j) ∧ (p i = 0 → η ≤ a i - b j)))
    (hout : ∀ i j, p i = 1 → p j = 0 → η ≤ b j - a i)
    (A B F : Matrix n n ℂ)
    (hF : ∀ i j, F i j = (gaussianNegativeFrequencyCutoff q η (a i - b j) : ℂ) * A i j) :
    let P := diagonal fun i ↦ (p i : ℂ)
    ‖bandCorrelation c P A B‖ ≤
      3 / 2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) + ‖F * B - B * F‖ := by
  classical
  intro P
  have hP : ‖P‖ ≤ 1 := by
    rw [show P = diagonal (fun i ↦ (p i : ℂ)) from rfl, l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rcases hp i with h | h <;> simp [h]
  let E := Real.exp (-q / 2) / 2 * ‖A‖
  have hPP : P * P = P := by
    unfold P
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hp i with h | h <;> simp [h]
  let G := F * P - c • (P * A * P)
  have h₁ : ‖G‖ ≤ E := by
    rcases hin with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
    · refine norm_cutoff_block_le hq hη (fun _ ↦ True) (fun j ↦ p j = 1) a b
        (fun i j _ ↦ hin i j) A _ fun i j ↦ ?_
      rcases hp j with h | h <;> simp [G, P, mul_diagonal, h, hF]
    · refine norm_cutoff_block_le hq hη (fun i ↦ p i = 0) (fun j ↦ p j = 1) a b
        (fun i j hi hj ↦ (hin i j hj).2 hi) A _ fun i j ↦ ?_
      have hz : gaussianNegativeFrequencyCutoff q η 0 = 1 / 2 := by
        have h := one_sub_gaussianNegativeFrequencyCutoff hq hη 0
        rw [neg_zero] at h
        linarith
      rcases hp j with hj | hj
      · simp [G, P, hj, mul_diagonal]
      rcases hp i with hi | hi
      · simp [G, P, hj, hi, mul_diagonal, diagonal_mul, hF]
      simp [G, P, hj, hi, mul_diagonal, diagonal_mul, hF, (hin i j hj).1 hi, hz]
  have h₂ : ‖P * (A - F) * (1 - P)‖ ≤ E := by
    refine norm_cutoff_block_le hq hη (fun i ↦ p i = 1) (fun j ↦ p j = 0)
      (fun i ↦ -a i) (fun j ↦ -b j) (fun i j hi hj ↦ ?_) A _ fun i j ↦ ?_
    · simpa only [neg_sub_neg] using hout i j hi hj
    rw [show (1 : Matrix n n ℂ) - P = diagonal (fun j ↦ 1 - (p j : ℂ)) by
      rw [← diagonal_one, diagonal_sub], mul_diagonal, diagonal_mul, Matrix.sub_apply, hF]
    rcases hp i with hi | hi <;> rcases hp j with hj | hj <;> try solve | simp [hi, hj]
    simp only [hi, hj, sub_neg_eq_add, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      sub_zero, mul_one, and_self, ↓reduceIte]
    rw [show -a i + b j = -(a i - b j) by ring, ← one_sub_gaussianNegativeFrequencyCutoff hq hη]
    push_cast
    ring
  have hL (M : Matrix n n ℂ) : ‖P * M‖ ≤ ‖M‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hR (M : Matrix n n ℂ) : ‖M * P‖ ≤ ‖M‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
  have h₃ := (hR (P * (A - F) * (1 - P) * B)).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg B)))
  have h₄ := (hR (P * G * B)).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((hL _).trans h₁) (norm_nonneg B)))
  have h₅ := (norm_mul_le (P * B) G).trans
    (mul_le_mul (hL _) h₁ (norm_nonneg _) (norm_nonneg _))
  have h₆ := (hR (P * (F * B - B * F))).trans (hL _)
  calc
    _ = ‖(P * (A - F) * (1 - P) * B * P - P * G * B * P) +
        P * B * G + P * (F * B - B * F) * P‖ := by
      congr 1
      have hs : P * G = P * (F * P) - c • (P * A * P) := by
        unfold G
        rw [mul_sub, Matrix.mul_smul, ← mul_assoc P (P * A), ← mul_assoc P P, hPP]
      rw [hs]
      simp only [bandCorrelation, G, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, mul_one, mul_assoc]
      abel
    _ ≤ E * ‖B‖ + E * ‖B‖ + ‖B‖ * E + ‖F * B - B * F‖ := by
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ h₄)) h₅)) h₆)
    _ = _ := by dsimp only [E]; ring

end Matrix
