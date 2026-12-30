/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.PSeries

/-!
# Tail asymptotics from a discrete difference

Compare positive terms to the increments of any eventually decreasing
sequence with limit zero. The comparison proves summability as well.
-/

@[expose] public section

open Filter Topology Finset

namespace Real

variable {u f : ℕ → ℝ} {c : ℝ}

private theorem hasSum_difference (hu : Tendsto u atTop (𝓝 0)) {m : ℕ}
    (hd : ∀ n ≥ m, u (n + 1) < u n) :
    HasSum (fun i ↦ u (i + m) - u (i + m + 1)) (u m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun i ↦ sub_nonneg.mpr (hd (i + m) (by omega)).le)]
  have h := ((tendsto_add_atTop_iff_nat m).mpr hu).const_sub (u m)
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  simpa only [zero_add, Nat.succ_add] using (sum_range_sub' (fun i ↦ u (i + m)) n).symm

/-- A discrete tail comparison with an asymptotically exact coefficient.
Only eventual decrease of the comparison sequence is required. -/
theorem summable_and_tendsto_tail_div_of_difference
    (hf : ∀ n, 0 ≤ f n) (hu : Tendsto u atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, u (n + 1) < u n) (hp : ∀ᶠ n in atTop, 0 < u n)
    (h : Tendsto (fun n ↦ f n / (u n - u (n + 1))) atTop (𝓝 c)) :
    Summable f ∧ Tendsto (fun n ↦ (∑' i, f (i + n)) / u n) atTop (𝓝 c) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hd
  have hs (n : ℕ) (hn : m ≤ n) := hasSum_difference hu
    (m := n) fun i hi ↦ hm i (hn.trans hi)
  have ha : Summable f := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h.eventually_le_const (lt_add_one c) |>.and (eventually_ge_atTop m))
    apply (summable_nat_add_iff N).mp
    refine Summable.of_nonneg_of_le (fun i ↦ hf _) ?_
      ((hs N (hN N le_rfl).2).summable.mul_left (c + 1))
    intro i
    obtain ⟨h₁, h₂⟩ := hN (i + N) (by omega)
    exact (div_le_iff₀ (sub_pos.mpr (hm _ h₂))).mp h₁
  have ht (n : ℕ) := (summable_nat_add_iff n).mpr ha
  refine ⟨ha, tendsto_order.mpr ⟨fun a h₁ ↦ ?_, fun a h₁ ↦ ?_⟩⟩
  · obtain ⟨b, hab, hbc⟩ := exists_between h₁
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_const_le hbc)
    filter_upwards [hp, eventually_ge_atTop m, eventually_ge_atTop N] with n hn hn' hn''
    refine hab.trans_le ((le_div_iff₀ hn).mpr ?_)
    rw [← (hs n hn').tsum_eq, ← (hs n hn').summable.tsum_mul_left]
    refine ((hs n hn').summable.mul_left b).tsum_le_tsum (fun i ↦ ?_) (ht n)
    exact (le_div_iff₀ (sub_pos.mpr (hm _ (by omega)))).mp (hN (i + n) (by omega))
  · obtain ⟨b, hcb, hba⟩ := exists_between h₁
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_le_const hcb)
    filter_upwards [hp, eventually_ge_atTop m, eventually_ge_atTop N] with n hn hn' hn''
    refine lt_of_le_of_lt ((div_le_iff₀ hn).mpr ?_) hba
    rw [← (hs n hn').tsum_eq, ← (hs n hn').summable.tsum_mul_left]
    refine (ht n).tsum_le_tsum (fun i ↦ ?_) ((hs n hn').summable.mul_left b)
    exact (div_le_iff₀ (sub_pos.mpr (hm _ (by omega)))).mp (hN (i + n) (by omega))

end Real
