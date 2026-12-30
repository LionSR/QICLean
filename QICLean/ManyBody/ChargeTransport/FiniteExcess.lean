/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ThreeCycles

/-!
# Exact finite-size response gap

At most four sites have zero relative loss. Above that size the
capped three-ring test is sharp. After a linear threshold in the
derivative order the answer no longer changes with system size.
-/

@[expose] public section

open Matrix Finset Incidence Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {m n k N p : ℕ} {g : ℝ}

/-- All ratios available on at most `N` sites with any number of labels. -/
def finiteExcesses (N k : ℕ) : Set ℝ :=
  {g | ∃ (V ι : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype ι)
    (T : ι → Finset V) (f : V → ℝ), Fintype.card V ≤ N ∧
      (∀ i, (T i).card ≤ 2) ∧ HasResponseExcess T f k g}

theorem finiteExcesses_subset (N k : ℕ) : finiteExcesses N k ⊆ responseExcesses k := by
  rintro _ ⟨V, ι, hV, hd, hι, T, f, _, ht, he⟩
  exact ⟨V, ι, hV, hd, hι, T, f, ht, he⟩

theorem ringExcesses_subset (hp : 0 < p) (hs : p + 1 ≤ N) :
    ringExcesses p k ⊆ finiteExcesses N k := by
  rintro _ ⟨f, h⟩
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, CyclicPairs.edge p, f,
    by simpa only [Fintype.card_fin] using hs, fun i ↦ (CyclicPairs.edge_card hp i).le, h⟩

/-- With fewer than two sites no field has positive total response. -/
theorem finiteExcesses_trivial (hN : N ≤ 1) (hk : 0 < k) :
    finiteExcesses N k = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g hg ↦ ?_
  obtain ⟨V, ι, _, _, _, T, f, hv, ht, M, hM, hh, _⟩ := hg
  have h := hh.unique (isGreatest_pair_response ht zero_le_one f hk).1
  rw [h, one_mul] at hM
  refine hM.not_ge (matchingValue_le_iff.mpr fun I _ ↦ ?_)
  refine (sum_eq_zero fun i _ ↦ ?_).le
  have hz : (T i).medianCost f = 0 := by
    rw [medianCost_eq_zero_iff]
    rcases (T i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, by simp [h]⟩
    have hc := (card_le_univ (T i)).trans (hv.trans hN)
    exact ⟨f x, fun y hy ↦ congrArg f (card_le_one_iff.mp hc hy hx)⟩
  rw [hz, zero_pow hk.ne']

/-- The size cap is already enough to attain zero excess as soon
as there are two sites. -/
theorem zero_mem_finiteExcesses (hN : 2 ≤ N) (hk : 0 < k) : 0 ∈ finiteExcesses N k := by
  let T (_ : Unit) : Finset Bool := {true, false}
  let f (x : Bool) : ℝ := if x then 1 else 0
  have ht (i) : (T i).card ≤ 2 := by simp [T]
  have hn (p : ℕ) (hp : 2 ≤ p) (hh : HasPairCycle T p) : cycleLoss p k ≤ 0 := by
    have hs := hh.card_le
    rw [Fintype.card_bool] at hs
    omega
  obtain ⟨M, A, _, hma, ham, hh, _, hf, _⟩ :=
    exists_pair_response_comparison_of_cycles ht zero_le_one f hk le_rfl hn
  have he : A = (1 + 0) * M := le_antisymm ham (by simpa using hma)
  rw [he] at hf
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, T, f, by simpa using hN, ht,
    M, ?_, hh, hf⟩
  have h := hh.unique (isGreatest_pair_response ht zero_le_one f hk).1
  have hi : IsMatching T {()} := ⟨by simp [T], by simp⟩
  rw [h, one_mul]
  refine lt_of_lt_of_le ?_ (hi.sum_le _)
  simp [T, f, medianCost_pair]

theorem finiteExcesses_small (hN : 2 ≤ N) (hs : N ≤ 4) (hk : 0 < k) :
    finiteExcesses N k = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_finiteExcesses hN hk, ?_⟩
  rintro g ⟨V, ι, _, _, _, T, f, hv, ht, he⟩
  exact he.eq_zero_of_no_long_odd_cycles ht hk (fun p hp hh ↦ by
    have := hh.card_le
    omega)

/-- **Finite-size optimum**, determined by at most three allowed
ring lengths. -/
theorem isGreatest_finiteExcesses (hN : 5 ≤ N) (h : CycleBracket n m) :
    IsGreatest (finiteExcesses N (n + 1)) (cappedCycleValue ((N - 1) / 2) m (n + 1)) := by
  obtain ⟨p, hp, hs, _, _, he⟩ :=
    exists_cappedCycleValue (P := (N - 1) / 2) (by omega) h.pos (n + 1)
  refine ⟨ringExcesses_subset (p := 2 * p) (by omega) (by omega)
    (he ▸ cycleLoss_mem_ring hp (Nat.succ_pos _)), ?_⟩
  rintro g ⟨V, ι, _, _, _, T, f, hv, ht, hg⟩
  exact (hg.bounds_of_cycles ht (Nat.succ_pos _) (he ▸ cycleLoss_nonneg p _)
    (fun j hj hc ↦ h.cycleLoss_le_capped hj (by have := hc.card_le; omega))).2

/-- Once one maximizing ring fits, additional sites cannot help. -/
theorem finiteExcesses_saturated (hN : max 9 (2 * k + 1) ≤ N) (hk : 0 < k) :
    IsGreatest (finiteExcesses N k) (worstExcess k) := by
  obtain ⟨p, hp, hs, h⟩ := exists_worst_ring hk
  exact ⟨ringExcesses_subset (by omega) (hs.trans hN) h.1,
    fun _ hg ↦ (isGreatest_worstExcess hk).2 (finiteExcesses_subset _ _ hg)⟩

end ManyBody.Wire
