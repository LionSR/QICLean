/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Drive
public import QICLean.ManyBody.ChargeTransport.Wire.Decay
public import QICLean.ManyBody.Dynamics.DiameterTail

/-!
# Strength estimates for the exchange drive

The instantaneous sum costs order `n log n`. Summing the time
suprema first costs order `n² log n`. Consequently dimension two
suffices for the volume-averaged condition, and three suffices
even after exchanging the time supremum and the sum.
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.Wire

variable {d L n r : ℕ} [NeZero L] {β : ℝ → Edge n → ℝ}

theorem norm_term_le_cap (hβ : IsWordSchedule (Operator d L) (word n) β (16 * n))
    (hhi : n ≤ 2 ^ (r + 1)) (s : ℝ) (i : Label n (2 * r)) :
    ‖(drive d L (2 * r) β s).term i‖ ≤ cap r := by
  have hβi := (single_le_sum (f := β s) (fun j _ ↦ hβ.nonneg s j)
    (mem_univ i.1)).trans (hβ.le s)
  refine (norm_drive_le hβ s i).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (2 * r)), mul_comm (cap r)]
  exact le_trans (by gcongr) (speed_cap_le hhi)

theorem sum_norm_le_cap (hβ : IsWordSchedule (Operator d L) (word n) β (16 * n))
    (hhi : n ≤ 2 ^ (r + 1)) (s : ℝ) :
    ∑ i, ‖(drive d L (2 * r) β s).term i‖ ≤ (2 : ℝ) ^ (2 * r) * cap r :=
  (sum_norm_drive_le hβ _ s).trans (speed_cap_le hhi)

private theorem bits_le (hlo : 2 ^ r ≤ n) : 2 * r ≤ 2 * n :=
  Nat.mul_le_mul_left 2 ((Nat.lt_two_pow_self (n := r)).le.trans hlo)

private theorem tail_le {a : Label n (2 * r) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hL : 8 * (2 * n + 1) ≤ L) (hlo : 2 ^ r ≤ n) {R : ℕ}
    (h : ∑ i, a i ≤ (L : ℝ) ^ (d + 2) * cap r) :
    diameterTail (torusGraph (d + 2) L) (sites d L) a R ≤ (L : ℝ) ^ (d + 2) * profile R := by
  rcases le_or_gt R (2 * r + 5) with hR | hR
  · exact (diameterTail_le_sum ha).trans (h.trans
      (mul_le_mul_of_nonneg_left (cap_le_profile hR) (by positivity)))
  rw [diameterTail_eq_zero (fun i ↦ ((sites_diameter d hL (bits_le hlo) i).2.trans_lt
    (Nat.cast_lt.mpr hR)))]
  exact mul_nonneg (by positivity) (cap_nonneg _)

omit [NeZero L] in
private theorem volume_le (d : ℕ) (h : 2 ^ r ≤ L) :
    (2 : ℝ) ^ (2 * r) ≤ (L : ℝ) ^ (d + 2) := by
  have hp := Nat.two_pow_pos r
  have h₁ : 0 < L := hp.trans_le h
  exact_mod_cast (show 2 ^ (2 * r) ≤ L ^ (d + 2) by
    rw [mul_comm 2 r, pow_mul]
    exact (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right h₁ (by omega)))

/-- Uniform in both time and size after dividing by volume. -/
theorem tail_drive_le (hβ : IsWordSchedule (Operator d L) (word n) β (16 * n))
    (hL : 8 * (2 * n + 1) ≤ L) (hlo : 2 ^ r ≤ n) (hhi : n ≤ 2 ^ (r + 1)) (s : ℝ) (R : ℕ) :
    diameterTail (torusGraph (d + 2) L) (sites d L)
      (fun i ↦ ‖(drive d L (2 * r) β s).term i‖) R ≤ (L : ℝ) ^ (d + 2) * profile R :=
  tail_le (fun _ ↦ norm_nonneg _) hL hlo ((sum_norm_le_cap hβ hhi s).trans
    (mul_le_mul_of_nonneg_right (volume_le d (hlo.trans (by omega))) (cap_nonneg _)))

/-- In dimension at least three even the sum of uniform bounds
on individual terms has an exponentially small diameter tail. -/
theorem tail_cap_le (hd : 1 ≤ d) (hL : 8 * (2 * n + 1) ≤ L) (hlo : 2 ^ r ≤ n) (R : ℕ) :
    diameterTail (torusGraph (d + 2) L) (sites d L)
      (fun _ : Label n (2 * r) ↦ cap r) R ≤ (L : ℝ) ^ (d + 2) * profile R := by
  apply tail_le (fun _ ↦ cap_nonneg r) hL hlo
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (cap_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show d + 2 = (d - 1 + 2) + 1 by omega,
    pow_succ, mul_comm]
  exact mul_le_mul (volume_le _ (hlo.trans (by omega))) (by exact_mod_cast
    (show 2 * n + 3 ≤ L by omega)) (by positivity) (by positivity)

/-- Even the truncated local strength is bounded for each fixed cutoff.
Its dependence on the cutoff here is exponential. -/
theorem truncated_drive_le (hβ : IsWordSchedule (Operator d L) (word n) β (16 * n))
    (hL : 8 * (2 * n + 1) ≤ L) (hlo : 2 ^ r ≤ n) (hhi : n ≤ 2 ^ (r + 1)) (s : ℝ) (R : ℕ)
    (x : Site d L) :
    truncatedStrength (torusGraph (d + 2) L) (sites d L)
      (fun i ↦ ‖(drive d L (2 * r) β s).term i‖) R x ≤
        (2 : ℝ) ^ R * cap 0 * (R + 4 : ℝ) := by
  have h₀ := cap_nonneg 0
  unfold truncatedStrength
  by_cases hR : 2 * r + 1 < R
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ by positivity)) ?_
    refine le_trans (b := (∑ i, ‖(drive d L (2 * r) β s).term i‖) * (R + 4 : ℝ)) ?_ ?_
    · rw [sum_mul]
      refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact_mod_cast (sites_card_le d L i).trans (by omega : 2 * r + 4 ≤ R + 4)
    refine mul_le_mul_of_nonneg_right ((sum_norm_le_cap hβ hhi s).trans ?_) (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ one_le_two (by omega)) (cap_antitone (Nat.zero_le _))
      (cap_nonneg _) (by positivity)
  · refine le_trans (le_of_eq (sum_eq_zero fun i hi ↦ ?_)) (by positivity)
    have ht := (mem_filter.mp hi).2.2
    have hr := (sites_diameter d hL (bits_le hlo) i).1.trans_lt ht
    exact (hR (Nat.cast_lt.mp hr)).elim

end ManyBody.Wire
