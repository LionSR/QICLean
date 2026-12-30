/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Bridge
public import QICLean.Kraus.Wielandt.ExactLength.Compression
public import QICLean.Kraus.Wielandt.ExactLength.TraceTest
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith

/-!
# Opposite compression of trace witnesses

A symmetry strictly past the midpoint with at least `n - 1` letters remaining
cannot compress trace witnesses between two small complementary images.
Away from the borderline case this follows from restriction. At the borderline,
one more rank drop leaves enough letters to reach any nonzero witness.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {A P Q T : End F V} {N j m : ℕ}

private theorem compression_margin {n a : ℕ} (hk : n ^ 2 - n + 1 ≤ j + m)
    (hj : m < j) (ha : 2 * a ≤ n) (ht : j + 1 < n * a) :
    n + 1 ≤ n * a ∧ n + (n - 1) + (n - a) ≤ m ∧ ∀ e : ℕ, e < a → n * e ≤ j + 1 := by
  have hsq : 2 * (n * a) ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_left n ha]
  have hn : 6 ≤ n := by omega
  have hlow : 8 * n ≤ n ^ 2 + 12 := by nlinarith
  have h3 : 3 ≤ a := by
    by_contra! h
    have hh := Nat.mul_le_mul_left n (show a ≤ 2 by omega)
    rw [Nat.mul_two] at hh
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro e he
  have h := Nat.mul_le_mul_left n he
  rw [Nat.mul_succ] at h
  omega

private theorem pos_rank (ht : T ≠ 0) : 0 < finrank F (range T) := by
  have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr (mt range_eq_bot.mp ht))
  rwa [finrank_bot] at h

private theorem witness_nonzero_on_range (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ j + m)
    (hT : T ∈ traceAnnihilator (S ^ (j + m))) (ht : T ≠ 0)
    (hq : Q ≠ 0) (hc : Commute Q A) : T * Q ≠ 0 := by
  intro he
  have hinv : ∀ x ∈ range Q, A x ∈ range Q := by
    rintro _ ⟨v, rfl⟩
    exact ⟨A v, LinearMap.congr_fun hc.eq v⟩
  apply ht
  apply eq_zero_of_traceAnnihilator_le_ker hA hu hN hfull hinv _ hT (range_le_ker_iff.mpr he)
  have hdim := (range Q).finrank_quotient_add_finrank
  have hpos := pos_rank hq
  have hmul := Nat.mul_le_mul_left (finrank F V)
    (show finrank F (V ⧸ range Q) + 1 ≤ finrank F V by omega)
  rw [Nat.mul_succ, ← sq] at hmul
  omega

private theorem exists_trace_witness (h : S ^ (j + m) ≠ ⊤) :
    ∃ T ∈ traceAnnihilator (S ^ (j + m)), T ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  have ht := Submodule.finrank_lt h
  rw [finrank_linearMap, ← sq] at ht
  have hd := finrank_add_traceAnnihilator (S ^ (j + m))
  rw [he, finrank_bot] at hd
  omega

/-- Opposite compression by maps commuting with an invertible letter cannot
preserve the trace annihilator while a matrix is still missing at the target. -/
theorem pow_eq_top_of_opposite_compression [IsAlgClosed F]
    (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ j + m) (hj : m < j)
    (hm : finrank F V - 1 ≤ m) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hc : Commute P A) (hd : Commute Q A)
    (ha : 2 * finrank F (range P) ≤ finrank F V)
    (hb : finrank F (range P) ≤ finrank F (range Q))
    (hs : ∀ T ∈ traceAnnihilator (S ^ j), P * T * Q ∈ traceAnnihilator (S ^ j)) :
    S ^ (j + m) = ⊤ := by
  by_contra h
  obtain ⟨T, hT, ht⟩ := exists_trace_witness h
  have htq := witness_nonzero_on_range hA hu hN hfull hk hT ht hq hd
  have hpos := pos_rank htq
  obtain ⟨X, hX, hx⟩ := exists_mul_ne_zero_of_commute hA hu hfull hp htq
    (Or.inl hc) (show finrank F V - finrank F (range (T * Q)) ≤ m by omega)
  have hinv : ∀ z ∈ range P, A z ∈ range P := by
    rintro _ ⟨w, rfl⟩
    exact ⟨A w, LinearMap.congr_fun hc.eq w⟩
  have hlarge : j + 1 < finrank F V * finrank F (range P) := by
    by_contra! hle
    have hmem := hs _ (mul_mem_traceAnnihilator hT hX
      (show (1 : End F V) ∈ S ^ 0 by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
      (by omega : m + 0 + j = j + m))
    rw [mul_one, ← mul_assoc P X T] at hmem
    apply hx
    rw [← mul_assoc]
    exact eq_zero_of_traceAnnihilator_range_le hA hu hN hfull hinv hle hmem
      ((range_comp_le_range _ _).trans ((range_comp_le_range _ _).trans (range_comp_le_range _ P)))
  obtain ⟨hl, hmargin, hbound⟩ := compression_margin hk hj ha hlarge
  obtain ⟨U, hU, hi, Y, hY, hy, hyu⟩ := exists_compressed_word hA hu hc hp hN hfull hl
  obtain ⟨r, hr, Z, hZ, hz⟩ := exists_short_mul_ne_zero hfull hy ht
  have hlen : finrank F V + r + (finrank F V - finrank F (range Q)) ≤ m := by
    have := pos_rank ht
    omega
  obtain ⟨s, hs'⟩ : ∃ s, finrank F V + r + s = m ∧ finrank F V - finrank F (range Q) ≤ s :=
    ⟨m - (finrank F V + r), by omega, by omega⟩
  obtain ⟨B, hB, hne⟩ := exists_mul_ne_zero_of_commute hA hu hfull hz hq (Or.inr hd) hs'.2
  have hyz : Y * Z ∈ S ^ (finrank F V + r) := by
    rw [pow_add]
    exact Submodule.mul_mem_mul hY hZ
  have hw := hs _ (mul_mem_traceAnnihilator hT hyz hB
    (by omega : finrank F V + r + s + j = j + m))
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc] at hw
  apply hne
  apply eq_zero_of_traceAnnihilator_range_le hA hu hN hfull hi
    (hbound _ (Submodule.finrank_lt_finrank_of_lt hU)) hw
  exact (range_comp_le_range _ _).trans ((range_comp_le_range _ _).trans
    ((range_comp_le_range _ _).trans ((range_comp_le_range _ _).trans hyu)))

end Wielandt
