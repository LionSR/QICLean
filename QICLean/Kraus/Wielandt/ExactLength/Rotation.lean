/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Support
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Algebra
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Rotating a single letter around a cycle

Suppose `P ∈ S` and `P ^ n = 1`. The spaces of words of length `n - 1` followed by `P`
and of words of length `n` contain all but one, respectively all, of the rotations
`P ^ i * A * P ^ (n - 1 - i)` for each `A ∈ S`.

If the former space preserves a proper nonzero subspace, a last rotation must
leave it because the full algebra is eventually spanned. The rotations of this letter
are linearly independent modulo every conjugation-invariant part of the former space.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {n N : ℕ}

private theorem finrank_of_first_exit {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (L : End F W) (D H U : Submodule F W)
    (hD : D ≤ H) (hU : D ≤ U) (hL : D ≤ D.comap L)
    (q : ℕ → W) {m : ℕ} (hs : ∀ i < m, L (q i) = q (i + 1))
    (hq : ∀ i ≤ m, q i ∈ U) (hh : ∀ i < m, q i ∈ H) (hx : q m ∉ H) :
    finrank F D + (m + 1) ≤ finrank F U := by
  let B (j : ℕ) := D ⊔ Submodule.span F (q '' Set.Iio j)
  have hd (j : ℕ) (hj : j ≤ m + 1) : finrank F D + j ≤ finrank F (B j) := by
    induction j with
    | zero => exact Submodule.finrank_mono le_sup_left
    | succ j ih =>
      have hu : B j ≤ H := sup_le hD (Submodule.span_le.mpr (by
        rintro _ ⟨i, hi, rfl⟩
        exact hh i (lt_of_lt_of_le hi (by omega : j ≤ m))))
      have hn : q j ∉ B j := by
        intro hmem
        have hq' (i : ℕ) (hi : i ≤ j) : q i ∈ B j := by
          rcases hi.lt_or_eq with hl | rfl
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hl, rfl⟩)
          · exact hmem
        have hv : B j ≤ (B j).comap L := by
          refine sup_le (hL.trans (Submodule.comap_mono le_sup_left)) (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, hi, rfl⟩
          change i < j at hi
          change L (q i) ∈ B j
          rw [hs i (by omega)]
          exact hq' _ hi
        apply hx
        apply hu
        suffices ∀ i ≤ m, q i ∈ B j from this m le_rfl
        intro i hi
        induction i with
        | zero => exact hq' 0 (Nat.zero_le _)
        | succ i hih =>
          rw [← hs i hi]
          exact hv (hih (by omega))
      have hlt : B j < B (j + 1) := by
        refine lt_of_le_not_ge (sup_le_sup le_rfl ?_) ?_
        · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))
        · exact fun h ↦ hn (h (Submodule.mem_sup_right
            (Submodule.subset_span ⟨j, by exact Nat.lt_succ_self j, rfl⟩)))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt hlt))
  refine (hd _ le_rfl).trans (Submodule.finrank_mono
    (sup_le hU (Submodule.span_le.mpr ?_)))
  rintro _ ⟨i, hi, rfl⟩
  exact hq i (Nat.le_of_lt_succ hi)

variable {S : Submodule F (End F V)} {P : End F V}

/-- Suppose a space of length-`n - 1` words followed by `P` contains a space `D`
stable under conjugation by `P`. If `P ^ n = 1`, either `S ^ n` gains `n` independent
directions modulo `D`, or the former space has no proper nonzero invariant subspace. -/
theorem finrank_or_growth_of_rotation (hn : 0 < n) (hP : P ∈ S) (hp : P ^ n = 1)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (D : Submodule F (End F V))
    (hD : D ≤ (S ^ (n - 1)).map (LinearMap.mulRight F P))
    (hrot : ∀ X ∈ D, P * X * P ^ (n - 1) ∈ D) :
    finrank F D + n ≤ finrank F ↥(S ^ n) ∨
    ∀ U : Submodule F V, U ≠ ⊥ → U ≠ ⊤ →
      ¬ (S ^ (n - 1)).map (LinearMap.mulRight F P) • U ≤ U := by
  let Y := (S ^ (n - 1)).map (LinearMap.mulRight F P)
  apply or_iff_not_imp_right.mpr
  intro hbad
  push Not at hbad
  obtain ⟨U, hu, ht, hY⟩ := hbad
  let H := U.compatibleMaps U
  have hy : Y ≤ H := by
    intro X hX u hu
    exact hY (Submodule.smul_mem_smul hX hu)
  have hy' : Y ≤ S ^ n := by
    rintro _ ⟨X, hX, rfl⟩
    have hm := Submodule.mul_mem_mul hX hP
    rwa [← pow_succ, Nat.sub_add_cancel hn] at hm
  have hp' : P * P ^ (n - 1) = 1 := by rwa [← pow_succ', Nat.sub_add_cancel hn]
  have he : ∃ C ∈ S, P ^ (n - 1) * C ∉ H := by
    by_contra! hall
    have hle : S ^ n ≤ H := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      refine Submodule.mul_le.mpr ?_
      intro X hX C hC
      have hm : X * P ∈ H := hy ⟨X, hX, rfl⟩
      rw [← show (X * P) * (P ^ (n - 1) * C) = X * C by
        rw [← mul_assoc, mul_assoc X, hp', mul_one]]
      exact Submodule.comp_mem_compatibleMaps (hall C hC) hm
    have hn' : (S ^ n) ^ N = ⊤ := by
      rw [← pow_mul]
      exact submodule_pow_eq_top_of_le hN hfull (Nat.le_mul_of_pos_left _ hn)
    exact not_smul_le_of_pow_eq_top hn' hu ht
      (Submodule.smul_le.mpr fun X hX _ hu' ↦ hle hX hu')
  obtain ⟨C, hC, hc⟩ := he
  let q (i : ℕ) := P ^ i * C * P ^ (n - 1 - i)
  let L := (LinearMap.mulRight F (P ^ (n - 1))).comp (LinearMap.mulLeft F P)
  have hq (i : ℕ) (hi : i ≤ n - 1) : q i ∈ S ^ n := by
    have hm := Submodule.mul_mem_mul (Submodule.mul_mem_mul (S.pow_mem_pow hP i) hC)
      (S.pow_mem_pow hP (n - 1 - i))
    rwa [← pow_succ, ← pow_add, show i + 1 + (n - 1 - i) = n by omega] at hm
  have hh (i : ℕ) (hi : i < n - 1) : q i ∈ H := by
    apply hy
    refine ⟨P ^ i * C * P ^ (n - 1 - (i + 1)), ?_, ?_⟩
    · have hm := Submodule.mul_mem_mul (Submodule.mul_mem_mul (S.pow_mem_pow hP i) hC)
        (S.pow_mem_pow hP (n - 1 - (i + 1)))
      rwa [← pow_succ, ← pow_add, show i + 1 + (n - 1 - (i + 1)) = n - 1 by omega] at hm
    · rw [LinearMap.mulRight_apply, mul_assoc _ (P ^ _), ← pow_succ,
        show n - 1 - (i + 1) + 1 = n - 1 - i by omega]
  have hs (i : ℕ) (hi : i < n - 1) : L (q i) = q (i + 1) := by
    change P * (P ^ i * C * P ^ (n - 1 - i)) * P ^ (n - 1) = _
    rw [← mul_assoc P, ← mul_assoc P, ← pow_succ' P i, mul_assoc _ (P ^ _), ← pow_add,
      show n - 1 - i + (n - 1) = n - 1 - (i + 1) + n by omega,
      pow_add P _ n, hp, mul_one]
  have hx : q (n - 1) ∉ H := by simpa only [q, Nat.sub_self, pow_zero, mul_one] using hc
  have hl := finrank_of_first_exit L D H (S ^ n) (hD.trans hy) (hD.trans hy')
    (fun X hX ↦ hrot X hX) q hs hq hh hx
  rwa [Nat.sub_add_cancel hn] at hl

end Wielandt

