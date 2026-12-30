/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PowerIncrement
public import QICLean.Analysis.Real.TelescopingTail
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sharp stretched-exponential tails with any real prefactor

For `a(r) ~ A (r+1)^k` and arbitrary `p` the sum beyond `l` has
power `k + 1 - α - p` times the original exponential at `l+1`.
-/

@[expose] public section

open Filter Topology

namespace Real

variable {c α A k : ℝ} {a : ℕ → ℝ}

private theorem tendsto_stretchedPower_ratio
    (ha : Tendsto (fun n : ℕ ↦ a n / ((n : ℝ) + 1) ^ k) atTop (𝓝 A))
    (p c α : ℝ) :
    Tendsto (fun n : ℕ ↦ (a n * (exp (-(c * (n : ℝ) ^ α)) / ((n : ℝ) + 1) ^ p)) /
      stretchedPower c α (k - p) n) atTop (𝓝 A) := by
  have h := ha.mul ((tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
    (p := p - k) (.inl one_ne_zero))
  rw [one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < (n : ℝ) + 1 := by positivity
  rw [stretchedPower, div_rpow hn'.le hm.le, rpow_sub hn' p k, rpow_sub hm p k, rpow_sub hn' k p]
  field_simp

/-- Tail asymptotic for a real-power growth law and a real-power decay prefactor.
The leading coefficient `A` may vanish. -/
theorem summable_and_tendsto_stretched_tail (ha₀ : ∀ n, 0 ≤ a n)
    (ha : Tendsto (fun n : ℕ ↦ a n / ((n : ℝ) + 1) ^ k) atTop (𝓝 A))
    (hc : 0 < c) (hα : 0 < α) (hα' : α ≤ 1) (p : ℝ) :
    Summable (fun n : ℕ ↦ a n * (exp (-(c * (n : ℝ) ^ α)) / ((n : ℝ) + 1) ^ p)) ∧
    Tendsto (fun l : ℕ ↦ (∑' i : ℕ, a (i + (l + 1)) *
      (exp (-(c * ((i + (l + 1) : ℕ) : ℝ) ^ α)) / (((i + (l + 1) : ℕ) : ℝ) + 1) ^ p)) /
        stretchedPower c α (k - p + (1 - α)) (l + 1))
      atTop (𝓝 (A / stretchStep c α)) := by
  let f := fun n : ℕ ↦ a n * (exp (-(c * (n : ℝ) ^ α)) / ((n : ℝ) + 1) ^ p)
  let u := fun n : ℕ ↦ stretchedPower c α (k - p + (1 - α)) n
  let v := fun n : ℕ ↦ stretchedPower c α (k - p) n
  have hv : ∀ᶠ n in atTop, 0 < v n :=
    (eventually_gt_atTop 0).mono fun n hn ↦ stretchedPower_pos (by exact_mod_cast hn) _ _ _
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_stretchedPower_zero hc hα _).comp tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n in atTop, 0 < u n :=
    (eventually_gt_atTop 0).mono fun n hn ↦ stretchedPower_pos (by exact_mod_cast hn) _ _ _
  have h₁ : Tendsto (fun n ↦ (u n - u (n + 1)) / v n) atTop (𝓝 (stretchStep c α)) := by
    have h := tendsto_stretchedPower_difference c (k - p + (1 - α)) hα hα'
    rw [add_sub_cancel_right] at h
    simpa only [Function.comp_def, u, v, Nat.cast_add, Nat.cast_one] using
      (h.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₂ : ∀ᶠ n in atTop, u (n + 1) < u n := by
    filter_upwards [hv, h₁.eventually_const_lt (stretchStep_pos hc hα)] with n hn hd
    rw [lt_div_iff₀ hn, zero_mul] at hd
    exact sub_pos.mp hd
  have h₃ : Tendsto (fun n ↦ f n / (u n - u (n + 1))) atTop
      (𝓝 (A / stretchStep c α)) := by
    refine ((tendsto_stretchedPower_ratio ha p c α).div h₁ (stretchStep_pos hc hα).ne').congr' ?_
    filter_upwards [hv] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  have hf := summable_and_tendsto_tail_div_of_difference
    (fun n ↦ mul_nonneg (ha₀ n) (by positivity)) hu h₂ hp h₃
  refine ⟨hf.1, ?_⟩
  simpa only [u, f, Nat.cast_add, Nat.cast_one] using ((tendsto_add_atTop_iff_nat 1).mpr hf.2)

/-- Uniform finite bound at the same rate and optimal polynomial power. -/
theorem exists_stretched_tail_bound (hc : 0 < c) (hα : 0 < α) (hα' : α ≤ 1) (k p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l n : ℕ,
      ∑ r ∈ Finset.range n,
        (if l < r then ((r : ℝ) + 1) ^ k *
          (exp (-(c * (r : ℝ) ^ α)) / ((r : ℝ) + 1) ^ p) else 0) ≤
      C * stretchedPower c α (k - p + (1 - α)) (l + 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k / ((n : ℝ) + 1) ^ k) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun _ ↦ (div_self (by positivity)).symm
  obtain ⟨hs, ht⟩ := summable_and_tendsto_stretched_tail (fun n ↦ by positivity) hlim hc hα hα' p
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun l n ↦ ?_⟩
  let f := fun r : ℕ ↦ ((r : ℝ) + 1) ^ k *
    (exp (-(c * (r : ℝ) ^ α)) / ((r : ℝ) + 1) ^ p)
  have h : (∑' i, f (i + (l + 1))) / stretchedPower c α (k - p + (1 - α)) (l + 1) ≤ C :=
    hC (Set.mem_range_self l)
  apply le_trans _ ((div_le_iff₀ (stretchedPower_pos (by positivity : 0 < (l : ℝ) + 1)
    c α (k - p + (1 - α)))).mp (h.trans (le_max_left _ 1)))
  refine le_trans (b := ∑ i ∈ Finset.range (n - (l + 1)), f (i + (l + 1))) ?_
    (((summable_nat_add_iff (l + 1)).mpr hs).sum_le_tsum _ fun _ _ ↦ by positivity)
  rw [← Finset.sum_filter]
  apply le_of_eq
  refine Finset.sum_bij' (fun i _ ↦ i - (l + 1)) (fun i _ ↦ i + (l + 1)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · exact fun i hi ↦ Nat.sub_add_cancel (Finset.mem_filter.mp hi).2
  · exact fun i _ ↦ Nat.add_sub_cancel _ _
  · intro i hi
    rw [Nat.sub_add_cancel (Finset.mem_filter.mp hi).2]

end Real
