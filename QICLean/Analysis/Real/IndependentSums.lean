/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chebyshev's inequality for independent letters of a finite alphabet

Words `x : Fin n → α` over a finite alphabet carry the product weight `∏ j, w (x j)` of a weight
`w` of total mass one. For a function `d` of mean zero the sum `∑ j, d (x j)` has second moment
`n * ∑ a, w a * d a ^ 2`, by induction on the length of the word; Chebyshev's inequality follows.

## Main statements

* `Fintype.sum_prod_mul_sum_sq`: the second moment of a sum over independent letters.
* `Fintype.sum_prod_le_div_sq_of_le_abs`: Chebyshev's inequality for such a sum.
-/

public section

namespace Fintype

variable {α : Type*} [Fintype α] {w d : α → ℝ}

/-- The second moment of a sum of a centred function over `n` independent letters is `n` times
its second moment over one letter. -/
theorem sum_prod_mul_sum_sq (hw : ∑ a, w a = 1) (hd : ∑ a, w a * d a = 0) (n : ℕ) :
    ∑ x : Fin n → α, (∏ j, w (x j)) * (∑ j, d (x j)) ^ 2 = n * ∑ a, w a * d a ^ 2 := by
  have hcons (n : ℕ) (F : (Fin (n + 1) → α) → ℝ) :
      ∑ x, F x = ∑ a, ∑ x : Fin n → α, F (Fin.cons a x) := by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ α).sum_comp, Fintype.sum_prod_type]
    rfl
  have h (n : ℕ) : ∑ x : Fin n → α, ∏ j, w (x j) = 1 ∧
      ∑ x : Fin n → α, (∏ j, w (x j)) * ∑ j, d (x j) = 0 ∧
      ∑ x : Fin n → α, (∏ j, w (x j)) * (∑ j, d (x j)) ^ 2 = n * ∑ a, w a * d a ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h₀, h₁, h₂⟩ := ih
      simp only [hcons, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine ⟨by simp only [← Finset.mul_sum, h₀, mul_one, hw], ?_, ?_⟩
      · have e (a : α) : ∑ x : Fin n → α, w a * (∏ j, w (x j)) * (d a + ∑ j, d (x j)) =
            w a * d a := by
          simp only [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h₁]
          simp only [mul_comm _ (d a), ← Finset.mul_sum, h₀]
          ring
        simp only [e, hd]
      · have e (a : α) : ∑ x : Fin n → α, w a * (∏ j, w (x j)) * (d a + ∑ j, d (x j)) ^ 2 =
            w a * d a ^ 2 + w a * (n * ∑ b, w b * d b ^ 2) := by
          have hx (x : Fin n → α) : w a * (∏ j, w (x j)) * (d a + ∑ j, d (x j)) ^ 2 =
              w a * d a ^ 2 * ∏ j, w (x j) + 2 * w a * d a * ((∏ j, w (x j)) * ∑ j, d (x j)) +
                w a * ((∏ j, w (x j)) * (∑ j, d (x j)) ^ 2) := by ring
          simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₁, h₂]
          ring
        simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
        push_cast
        ring
  exact (h n).2.2

/-- **Chebyshev's inequality** for the sum of a centred function over `n` independent letters:
the words on which it is at least `t` in absolute value have weight at most
`n * ∑ a, w a * d a ^ 2 / t ^ 2`. -/
theorem sum_prod_le_div_sq_of_le_abs (hw₀ : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1)
    (hd : ∑ a, w a * d a = 0) {n : ℕ} {t : ℝ} (ht : 0 < t) (S : Finset (Fin n → α))
    (hS : ∀ x ∈ S, t ≤ |∑ j, d (x j)|) :
    ∑ x ∈ S, ∏ j, w (x j) ≤ n * (∑ a, w a * d a ^ 2) / t ^ 2 := by
  have hprod (x : Fin n → α) : 0 ≤ ∏ j, w (x j) := Finset.prod_nonneg fun j _ ↦ hw₀ _
  rw [le_div_iff₀ (by positivity), ← sum_prod_mul_sum_sq hw hd, Finset.sum_mul]
  refine (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hprod x)).trans
    (Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hprod x) (sq_nonneg _))
  rw [← sq_abs (∑ j, d (x j))]
  exact pow_le_pow_left₀ ht.le (hS x hx) 2

end Fintype
