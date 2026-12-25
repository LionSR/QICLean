/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Moving-window double counting

This module records the finite-sum estimate used when Nachtergaele sums the
per-index martingale inequality. Each coefficient belongs to at most \(l+1\)
of the active windows.

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/Martingale/MovingWindowCount.lean` at
commit `414a18fb88`, with no change to the statements.
-/

@[expose] public section

open scoped BigOperators

namespace FrustrationFree

/-- **Moving windows over all indices.** For nonnegative coefficients, the sums of `a` over the
windows `[n - l, n]`, `0 ≤ n < N`, add up to at most `(l + 1) ∑_{m < N} a_m`: a coefficient `a_m`
lies in the windows of the indices `n` with `m ≤ n ≤ m + l` only. The windows at indices below `l`
are truncated. -/
theorem movingWindow_sum_range_le (a : ℕ → ℝ) (l N : ℕ) (ha : ∀ m, 0 ≤ a m) :
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.Icc (n - l) n, a m ≤
      (l + 1) * ∑ m ∈ Finset.range N, a m := by
  rw [Finset.sum_comm' (t' := Finset.range N)
    (s' := fun m ↦ (Finset.range N).filter fun n ↦ n - l ≤ m ∧ m ≤ n)
    (by intro n m; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_filter]; omega),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ha m)
  have h := Finset.card_le_card (show (Finset.range N).filter (fun n ↦ n - l ≤ m ∧ m ≤ n) ⊆
    Finset.Icc m (m + l) from fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega)
  rw [Nat.card_Icc] at h
  exact_mod_cast h.trans (by omega : m + l + 1 - m ≤ l + 1)

/--
For nonnegative coefficients \(a_m\), summing the windows
\([n-l,n]\) over \(n\in[l,N)\) counts each coefficient at most \(l+1\) times.
Thus
\[
  \sum_{n=l}^{N-1}\sum_{m=n-l}^{n}a_m
  \le (l+1)\sum_{m=0}^{N-1}a_m.
\]

This is the summation after equation \(\mathrm{Enpsi2}\) in Theorem 2.1(i)
of Nachtergaele, arXiv:cond-mat/9410110, lines 1220–1255. No relation
between \(l\) and \(N\) is required, so the empty outer sum when \(l\ge N\)
is included.
-/
theorem movingWindow_sum_le (a : ℕ → ℝ) (l N : ℕ) (ha : ∀ m, 0 ≤ a m) :
    ∑ n ∈ Finset.Ico l N, ∑ m ∈ Finset.Icc (n - l) n, a m ≤
      (l + 1) * ∑ m ∈ Finset.range N, a m :=
  (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ha _).trans (movingWindow_sum_range_le a l N ha)

/-- Moving-window count above a lower threshold. For nonnegative coefficients,
summing the windows \([n-l,n]\) over \(n\in[n_0,N)\) counts each coefficient at
most \(l+1\) times, and only the coefficients indexed by \(m\ge n_0-l\) occur.

The source's conditions C2 and C3 in Nachtergaele, arXiv:cond-mat/9410110,
lines 1043--1094, hold only above a threshold, so the summation after
equation \(\mathrm{Enpsi2}\), lines 1220--1255, runs over
\(n\in[n_0,N)\). This estimate is the corresponding double count. -/
theorem movingWindow_sum_Ico_le (a : ℕ → ℝ) (l n₀ N : ℕ) (ha : ∀ m, 0 ≤ a m) :
    ∑ n ∈ Finset.Ico n₀ N, ∑ m ∈ Finset.Icc (n - l) n, a m ≤
      (l + 1) * ∑ m ∈ Finset.Ico (n₀ - l) N, a m := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ m, b m = if n₀ - l ≤ m then a m else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hb_nonneg : ∀ m, 0 ≤ b m := by
    intro m
    rw [hb]
    split_ifs with hm
    · exact ha m
    · exact le_rfl
  have hb_eq : ∀ m, n₀ - l ≤ m → b m = a m := by
    intro m hm
    rw [hb]
    split_ifs
    rfl
  have hfilter :
      Finset.Ico (n₀ - l) N =
        (Finset.range N).filter (fun m ↦ n₀ - l ≤ m) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  have hb_sum :
      ∑ m ∈ Finset.range N, b m = ∑ m ∈ Finset.Ico (n₀ - l) N, a m := by
    rw [hfilter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ hb m
  calc
    ∑ n ∈ Finset.Ico n₀ N, ∑ m ∈ Finset.Icc (n - l) n, a m =
        ∑ n ∈ Finset.Ico n₀ N, ∑ m ∈ Finset.Icc (n - l) n, b m := by
          refine Finset.sum_congr rfl fun n hn ↦
            Finset.sum_congr rfl fun m hm ↦ ?_
          have hn' := Finset.mem_Ico.mp hn
          have hm' := Finset.mem_Icc.mp hm
          exact (hb_eq m (by omega)).symm
    _ ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.Icc (n - l) n, b m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · rw [Finset.range_eq_Ico]
            exact Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl
          · exact fun n _ _ ↦ Finset.sum_nonneg fun m _ ↦ hb_nonneg m
    _ ≤ (l + 1) * ∑ m ∈ Finset.range N, b m :=
          movingWindow_sum_range_le b l N hb_nonneg
    _ = (l + 1) * ∑ m ∈ Finset.Ico (n₀ - l) N, a m := by rw [hb_sum]

end FrustrationFree
