/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cyclic sums over `ZMod`

This file collects translation-invariance, triangular-counting, window-counting,
and offset-partition identities for sums over a finite cyclic group.

Moved from TNLean, `TNLean/MPS/CanonicalForm/Periodic/SectorNormalization.lean` at commit
`021ba0bd19` (Apache-2.0).
-/

@[expose] public section

namespace ZModCyclicSums

section CyclicSums

variable {M : Type*} [AddCommMonoid M] {N : ℕ}

/-- Cyclic translation invariance: summing over the cyclic group `ZMod N`
commutes with right translation of the index. -/
theorem sum_comp_addRight [NeZero N] (F : ZMod N → M) (d : ZMod N) :
    ∑ i, F (i + d) = ∑ i, F i := by
  simpa using Equiv.sum_comp (Equiv.addRight d) F

/-- Weighted triangular count, upper form.  Summing the offsets `e` with
`1 ≤ e < m - q` over all `q < m` counts each `e` with `1 ≤ e < m` exactly
`m - e` times. -/
theorem sum_range_Ico_triangular (F : ℕ → M) (m : ℕ) :
    (∑ q ∈ Finset.range m, ∑ e ∈ Finset.Ico 1 (m - q), F e) =
      ∑ e ∈ Finset.Ico 1 m, (m - e) • F e := by
  rw [Finset.sum_comm' (s' := fun e ↦ Finset.range (m - e)) (t' := Finset.Ico 1 m)
    fun q e ↦ by simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  simp

/-- Weighted triangular count, lower form.  Summing the offsets `e` with
`1 ≤ e ≤ q` over all `q < m` counts each `e` with `1 ≤ e < m` exactly
`m - e` times. -/
theorem sum_range_Ico_triangular_lower (F : ℕ → M) (m : ℕ) :
    (∑ q ∈ Finset.range m, ∑ e ∈ Finset.Ico 1 (q + 1), F e) =
      ∑ e ∈ Finset.Ico 1 m, (m - e) • F e := by
  rw [Finset.sum_comm' (s' := fun e ↦ Finset.Ico e m) (t' := Finset.Ico 1 m)
    fun q e ↦ by simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  simp

/-- A sum over a square of offsets, split into its diagonal and the pairs at distance `e`. -/
theorem sum_range_range_eq (f : ℕ → ℕ → M) (m : ℕ) :
    (∑ q ∈ Finset.range m, ∑ q' ∈ Finset.range m, f q q') =
      ∑ q ∈ Finset.range m, f q q +
        ∑ e ∈ Finset.Ico 1 m, ∑ q ∈ Finset.range (m - e), (f q (q + e) + f (q + e) q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∑ e ∈ Finset.Ico 1 (m + 1), ∑ q ∈ Finset.range (m + 1 - e),
          (f q (q + e) + f (q + e) q) =
        ∑ e ∈ Finset.Ico 1 m, ∑ q ∈ Finset.range (m - e), (f q (q + e) + f (q + e) q) +
          ∑ q ∈ Finset.range m, (f q m + f m q) := by
      have h : ∀ e ∈ Finset.Ico 1 (m + 1),
          ∑ q ∈ Finset.range (m + 1 - e), (f q (q + e) + f (q + e) q) =
            ∑ q ∈ Finset.range (m - e), (f q (q + e) + f (q + e) q) +
              (f (m - e) m + f m (m - e)) := fun e he ↦ by
        have he : e ≤ m := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 he).2
        rw [Nat.sub_add_comm he, Finset.sum_range_succ, Nat.sub_add_cancel he]
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
        Finset.sum_Ico_reflect (fun q ↦ f q m + f m q) 1 (by omega)]
      congr 1
      · rcases m.eq_zero_or_pos with rfl | hm
        · simp
        · simp [Finset.sum_Ico_succ_top hm]
      · rw [Nat.sub_self, Nat.add_sub_cancel, Finset.range_eq_Ico]
    simp only [Finset.sum_range_succ _ m, hstep]
    rw [Finset.sum_add_distrib, ih, Finset.sum_add_distrib]
    ac_rfl

/-- Cyclic double counting for a square window of offsets.  For any function
`T` on pairs of cyclic sites, summing `T (s + q) (s + q')` over all starting
points `s` and all pairs of offsets `q, q' < m` produces the diagonal `T i i`
with multiplicity `m`, and each ordered pair `(i, i + e)` and `(i, i - e)` with
`1 ≤ e < m` with multiplicity `m - e`. -/
theorem sum_cyclic_window_eq [NeZero N] (T : ZMod N → ZMod N → M) (m : ℕ) :
    (∑ s : ZMod N, ∑ q ∈ Finset.range m, ∑ q' ∈ Finset.range m,
        T (s + q) (s + q')) =
      m • ∑ i : ZMod N, T i i +
        ∑ e ∈ Finset.Ico 1 m, (m - e) •
          ∑ i : ZMod N, (T i (i + e) + T i (i - e)) := by
  have h (q q' : ℕ) :
      (∑ s : ZMod N, T (s + q) (s + q')) = ∑ i : ZMod N, T i (i + (q' - q)) := by
    rw [← sum_comp_addRight (fun i ↦ T i (i + (q' - q))) (q : ZMod N)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [add_assoc, add_sub_cancel]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm, sum_range_range_eq]
  simp only [Finset.sum_add_distrib, h]
  simp only [Nat.cast_add, sub_self, add_zero, add_sub_cancel_left, sub_add_cancel_left,
    ← sub_eq_add_neg, Finset.sum_const, Finset.card_range, smul_add,
    Finset.sum_add_distrib]

/-- Partition of the nonzero cyclic offsets into short offsets `1 ≤ e < m`,
the reflection `N - e` of each short offset, and middle offsets
`m ≤ k ≤ N - m`.  The partition requires `1 ≤ m ≤ N / 2`, so that the middle
interval is well placed and short offsets and their reflections are distinct. -/
theorem sum_offset_partition [NeZero N] (F : ZMod N → M) {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ N) :
    (∑ u ∈ (Finset.univ.erase 0 : Finset (ZMod N)), F u) =
      (∑ e ∈ Finset.Ico 1 m, (F e + F ((N - e : ℕ) : ZMod N))) +
        ∑ k ∈ Finset.Ico m (N - m + 1), F k := by
  have hBij : (∑ u ∈ Finset.univ.erase (0 : ZMod N), F u) = ∑ k ∈ Finset.Ico 1 N, F k := by
    have hval : ∀ k ∈ Finset.Ico 1 N, (k : ZMod N).val = k := fun k hk ↦
      ZMod.val_natCast_of_lt (Finset.mem_Ico.1 hk).2
    refine Finset.sum_nbij' ZMod.val (fun k ↦ (k : ZMod N)) (fun u hu ↦ ?_) (fun k hk ↦ ?_)
      (fun u _ ↦ ZMod.natCast_zmod_val u) hval fun u _ ↦ by rw [ZMod.natCast_zmod_val]
    · exact Finset.mem_Ico.2 ⟨ZMod.val_pos.2 (Finset.ne_of_mem_erase hu), ZMod.val_lt u⟩
    · refine Finset.mem_erase.2 ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have := hval k hk
      rw [h, ZMod.val_zero] at this
      exact absurd (Finset.mem_Ico.1 hk).1 (by omega)
  rw [hBij, Finset.sum_add_distrib,
    Finset.sum_Ico_reflect (fun k ↦ F (k : ZMod N)) 1 (by omega : m ≤ N + 1),
    show N + 1 - m = N - m + 1 by omega, Nat.add_sub_cancel, add_right_comm,
    Finset.sum_Ico_consecutive _ hm1 (by omega), Finset.sum_Ico_consecutive _ (by omega) (by omega)]

end CyclicSums

end ZModCyclicSums

section PeriodExistence

/-- The powers of a primitive `m`-th root of unity in `ℂ` are exactly the
solutions of `μ ^ m = 1`. -/
theorem IsPrimitiveRoot.powRange_eq_setOf_pow_eq_one {m : ℕ} [NeZero m] {γ : ℂ}
    (hγ : IsPrimitiveRoot γ m) :
    {z : ℂ | ∃ k : Fin m, z = γ ^ (k : ℕ)} = {μ : ℂ | μ ^ m = 1} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hγ.pow_eq_one, one_pow]
  · intro hz
    obtain ⟨i, hi, hip⟩ := hγ.eq_pow_of_pow_eq_one hz
    exact ⟨⟨i, hi⟩, hip.symm⟩

end PeriodExistence
