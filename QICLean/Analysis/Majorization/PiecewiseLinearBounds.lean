/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar

/-!
# Finite piecewise-linear representations of convex and concave functions on `[0, ∞)`

This module provides four elementary real-analysis results on `[0, ∞)` used in the proof of
Wolf Theorem 8.2(4) (Bourin--Uchiyama and Kosem inequalities for unitarily invariant norms):

* `ConvexOn.monotoneOn_of_nonneg_zero`: a nonnegative convex function on `[0, ∞)` vanishing at `0`
  is monotone on `[0, ∞)`.
* `ConcaveOn.monotoneOn_of_nonneg`: a nonnegative concave function on `[0, ∞)` is monotone on
  `[0, ∞)`.
* `ConvexOn.exists_hinge_representation`: on any finite subset `S ⊆ [0, ∞)`, a nonnegative convex
  function `f` with `f 0 = 0` coincides with a finite nonnegative linear combination of hinges
  `x ↦ max (x - t) 0` (`t ≥ 0`).
* `ConcaveOn.exists_cap_representation`: on any finite subset `S ⊆ [0, ∞)`, a nonnegative concave
  function `f` coincides with `f 0` plus a finite nonnegative linear combination of caps
  `x ↦ min x t` (`t ≥ 0`).
-/

@[expose] public section

open Finset
open scoped BigOperators

/-- A nonnegative convex function on `[0, ∞)` vanishing at `0` is monotone on `[0, ∞)`. -/
theorem ConvexOn.monotoneOn_of_nonneg_zero {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf0 : f 0 = 0) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  by_cases hy0 : y = 0
  · subst hy0
    have hx0 : x = 0 := le_antisymm hxy hx
    rw [hx0]
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have h1 := hf_conv.2 (Set.mem_Ici.mpr le_rfl) hy
      (sub_nonneg.mpr ((div_le_one hy_pos).mpr hxy)) (div_nonneg hx hy_pos.le) (by ring)
    have hcomb : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
    rw [hcomb, smul_eq_mul, smul_eq_mul, hf0, mul_zero, zero_add] at h1
    exact h1.trans (mul_le_of_le_one_left (hf_nn y hy) ((div_le_one hy_pos).mpr hxy))

/-- A nonnegative concave function on `[0, ∞)` is monotone on `[0, ∞)`. -/
theorem ConcaveOn.monotoneOn_of_nonneg {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  have hxy_lt : x < y := lt_of_le_of_ne hxy fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hdiff_pos : 0 < f x - f y := sub_pos.mpr hlt
  -- Choose `z > y` large enough that concavity forces `f z < 0`.
  set t : ℝ := (f x + 1) / (f x - f y)
  have ht_pos : 0 < t := div_pos (by linarith [hf_nn x hx]) hdiff_pos
  set z : ℝ := x + (1 + t) * (y - x)
  have hz_gt : y < z := by nlinarith
  have hz_nn : 0 ≤ z := le_trans hy hz_gt.le
  set a : ℝ := (z - y) / (z - x)
  set b : ℝ := (y - x) / (z - x)
  have hzx_pos : 0 < z - x := by linarith
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) hzx_pos.le
  have hb_nn : 0 ≤ b := div_nonneg (by linarith) hzx_pos.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul, a, b]; field_simp; ring
  have hconc := hf_conc.2 hx hz_nn ha_nn hb_nn hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have hneg : b * f z < 0 := by
    have h3 : (z - y) * (f x - f y) = (y - x) * (f x + 1) := by
      have : z - y = t * (y - x) := by simp only [z]; ring
      rw [this, mul_right_comm]
      have ht' : t * (f x - f y) = f x + 1 := div_mul_cancel₀ _ hdiff_pos.ne'
      rw [ht']
      ring
    have h4 : f y - a * f x < 0 := by
      rw [show f y - a * f x = ((z - x) * f y - (z - y) * f x) / (z - x) by
        simp only [a]; field_simp]
      apply div_neg_of_neg_of_pos _ hzx_pos
      have : (z - x) * f y - (z - y) * f x = (y - x) * f y - (z - y) * (f x - f y) := by ring
      rw [this, h3]
      nlinarith [hf_nn y hy]
    linarith
  have hnn : 0 ≤ b * f z := mul_nonneg hb_nn (hf_nn z hz_nn)
  linarith

/-- A function on `Fin m` that does not decrease from each index to the next is monotone. -/
private theorem monotone_of_le_succ_val {m : ℕ} {α : Fin m → ℝ}
    (hstep : ∀ (r : ℕ) (hr : r + 1 < m), α ⟨r, by omega⟩ ≤ α ⟨r + 1, hr⟩) : Monotone α := by
  intro a b hab
  have hind : ∀ k (hk : a.val + k < m), α a ≤ α ⟨a.val + k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep (a.val + k) hk)
  have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
  simpa [hb_eq] using hind (b.val - a.val) (by omega)

/-- On any finite subset `S ⊆ [0, ∞)`, a nonnegative convex function `f` with `f 0 = 0` equals a
finite nonnegative linear combination of hinge functions `x ↦ max (x - t) 0` (`t ≥ 0`). -/
theorem ConvexOn.exists_hinge_representation {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf0 : f 0 = 0)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ (m : ℕ) (c t : Fin m → ℝ),
      (∀ r, 0 ≤ c r) ∧ (∀ r, 0 ≤ t r) ∧
      ∀ x ∈ S, f x = ∑ r : Fin m, c r * max (x - t r) 0 := by
  let T : Finset ℝ := insert 0 S
  have hT_nn : ∀ x ∈ T, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact hS x hxS
  have hT_ne : T.Nonempty := ⟨0, Finset.mem_insert_self 0 S⟩
  let N : ℕ := T.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hT_ne
  let m : ℕ := N - 1
  have hmN : m + 1 = N := Nat.sub_add_cancel hN_pos
  let e : Fin N ↪o ℝ := T.orderEmbOfFin rfl
  have he_mem (i : Fin N) : e i ∈ T := Finset.orderEmbOfFin_mem T rfl i
  have he0 : e ⟨0, hN_pos⟩ = 0 := by
    apply le_antisymm
    · have h0mem : (0 : ℝ) ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 S
      obtain ⟨j, hj⟩ := h0mem
      rw [← hj]
      exact e.monotone (Nat.zero_le j.val)
    · exact hT_nn _ (he_mem _)
  let α : Fin m → ℝ := fun r ↦
    (f (e ⟨r.val + 1, by omega⟩) - f (e ⟨r.val, by omega⟩)) /
      (e ⟨r.val + 1, by omega⟩ - e ⟨r.val, by omega⟩)
  have hstep_pos (r : Fin m) : 0 < e ⟨r.val + 1, by omega⟩ - e ⟨r.val, by omega⟩ :=
    sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val)))
  have hα_nn (r : Fin m) : 0 ≤ α r := by
    apply div_nonneg _ (hstep_pos r).le
    exact sub_nonneg.mpr (hf_conv.monotoneOn_of_nonneg_zero hf_nn hf0
      (hT_nn _ (he_mem _)) (hT_nn _ (he_mem _))
      (e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r.val))))
  have hα_mono : Monotone α := monotone_of_le_succ_val fun r hr ↦
    hf_conv.slope_mono_adjacent (hT_nn _ (he_mem ⟨r, by omega⟩))
      (hT_nn _ (he_mem ⟨r + 2, by omega⟩))
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (r + 1))))
  let c : Fin m → ℝ := fun r ↦
    if h : r.val = 0 then α r else α r - α ⟨r.val - 1, by omega⟩
  let t : Fin m → ℝ := fun r ↦ e ⟨r.val, by omega⟩
  refine ⟨m, c, t, ?_, fun r ↦ hT_nn _ (he_mem _), ?_⟩
  · intro r
    by_cases hr : r.val = 0
    · simp only [c, hr, ↓reduceDIte]; exact hα_nn r
    · simp only [c, hr, ↓reduceDIte]
      exact sub_nonneg.mpr (hα_mono (Fin.mk_le_mk.mpr (by omega)))
  · intro x hx
    have hxT : x ∈ T := Finset.mem_insert_of_mem hx
    have hxrange : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxT
    obtain ⟨j, rfl⟩ := hxrange
    have hsum_c : ∀ q : Fin m,
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val ≤ q.val), c r = α q := by
      intro q
      have hind : ∀ (n : ℕ) (hn : n < m),
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val ≤ n), c r = α ⟨n, hn⟩ := fun n ↦ by
        induction n with
        | zero =>
          intro hn
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ r.val ≤ 0) = {⟨0, hn⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Nat.le_zero]
          rw [hfilt, Finset.sum_singleton]
          simp [c]
        | succ n ih =>
          intro hn
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ r.val ≤ n + 1) =
              insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun r : Fin m ↦ r.val ≤ n)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : (⟨n + 1, hn⟩ : Fin m) ∉ Finset.univ.filter (fun r : Fin m ↦ r.val ≤ n) := by
            simp
          rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
          simp [c]
      exact hind q.val q.isLt
    have htele : ∀ (n : ℕ) (hn : n < N),
        f (e ⟨n, hn⟩) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < n),
            α q * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := fun n ↦ by
      induction n with
      | zero =>
        intro hn
        have h0 : (⟨0, hn⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext rfl
        rw [h0, he0, hf0]
        simp
      | succ n ih =>
        intro hn
        have hfilt : Finset.univ.filter (fun q : Fin m ↦ q.val < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun q : Fin m ↦ q.val < n)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun q : Fin m ↦ q.val < n) := by
          simp
        rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
        have hmul : α ⟨n, by omega⟩ * (e ⟨n + 1, hn⟩ - e ⟨n, by omega⟩) =
            f (e ⟨n + 1, hn⟩) - f (e ⟨n, by omega⟩) :=
          div_mul_cancel₀ _ (hstep_pos ⟨n, by omega⟩).ne'
        linarith
    have hdiff_sum : ∀ r : Fin m, r.val < j.val →
        e j - t r =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < j.val),
            (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := by
      intro r hr
      have hind : ∀ (n : ℕ) (hn : n < N), r.val ≤ n →
          e ⟨n, hn⟩ - e ⟨r.val, by omega⟩ =
            ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < n),
              (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := fun n ↦ by
        induction n with
        | zero =>
          intro hn hr0
          have hr_eq : r.val = 0 := by omega
          have heq : (⟨0, hn⟩ : Fin N) = ⟨r.val, by omega⟩ := Fin.ext hr_eq.symm
          rw [heq, sub_self]; simp
        | succ n ih =>
          intro hn hrle
          by_cases hreq : r.val = n + 1
          · have heq : (⟨n + 1, hn⟩ : Fin N) = ⟨r.val, by omega⟩ := Fin.ext hreq.symm
            rw [heq, sub_self]
            have hemp : Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < n + 1) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; omega
            rw [hemp, Finset.sum_empty]
          · have hfilt : Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < n + 1) =
                insert ⟨n, by omega⟩
                  (Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < n)) := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            have hnot : (⟨n, by omega⟩ : Fin m) ∉
                Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < n) := by simp
            rw [hfilt, Finset.sum_insert hnot, ← ih (by omega) (by omega)]
            ring
      simpa [t] using hind j.val j.isLt hr.le
    rw [htele j.val j.isLt]
    have hsplit_r : ∑ r : Fin m, c r * max (e j - t r) 0 =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < j.val), c r * (e j - t r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m ↦ r.val < j.val)]
      have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ ¬r.val < j.val),
          c r * max (e j - t r) 0 = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
        have hle : e j ≤ t r := e.monotone (Fin.mk_le_mk.mpr hr)
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [max_eq_left (sub_nonneg.mpr (e.monotone (Fin.mk_le_mk.mpr hr.le)))]
    rw [hsplit_r]
    have hswap :
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < j.val), c r * (e j - t r) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < j.val),
            (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val ≤ q.val), c r) *
              (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := by
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < j.val), c r * (e j - t r)
          = ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < j.val),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ r.val ≤ q.val ∧ q.val < j.val),
                c r * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              rw [hdiff_sum r hr, Finset.mul_sum]
        _ = ∑ r : Fin m, ∑ q : Fin m,
              if r.val ≤ q.val ∧ q.val < j.val then
                c r * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩)
              else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases hr : r.val < j.val
              · simp only [hr, ↓reduceIte, Finset.sum_filter]
              · simp only [hr, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun q _ ↦ ?_
                have hno : ¬(r.val ≤ q.val ∧ q.val < j.val) := by omega
                simp only [hno, ↓reduceIte]
        _ = ∑ q : Fin m, ∑ r : Fin m,
              if r.val ≤ q.val ∧ q.val < j.val then
                c r * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩)
              else 0 := Finset.sum_comm
        _ = ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < j.val),
              (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val ≤ q.val), c r) *
                (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hq : q.val < j.val
              · simp only [hq, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
                refine Finset.sum_congr rfl fun r _ ↦ by simp
              · simp only [hq, ↓reduceIte]
                refine Finset.sum_eq_zero fun r _ ↦ by simp
    rw [hswap]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [hsum_c q]

/-- On any finite subset `S ⊆ [0, ∞)`, a nonnegative concave function `f` equals `f 0` plus a
finite nonnegative linear combination of cap functions `x ↦ min x t` (`t ≥ 0`). -/
theorem ConcaveOn.exists_cap_representation {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ (m : ℕ) (c t : Fin m → ℝ),
      (∀ r, 0 ≤ c r) ∧ (∀ r, 0 ≤ t r) ∧
      ∀ x ∈ S, f x = f 0 + ∑ r : Fin m, c r * min x (t r) := by
  let T : Finset ℝ := insert 0 S
  have hT_nn : ∀ x ∈ T, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact hS x hxS
  have hT_ne : T.Nonempty := ⟨0, Finset.mem_insert_self 0 S⟩
  let N : ℕ := T.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hT_ne
  let m : ℕ := N - 1
  have hmN : m + 1 = N := Nat.sub_add_cancel hN_pos
  let e : Fin N ↪o ℝ := T.orderEmbOfFin rfl
  have he_mem (i : Fin N) : e i ∈ T := Finset.orderEmbOfFin_mem T rfl i
  have he0 : e ⟨0, hN_pos⟩ = 0 := by
    apply le_antisymm
    · have h0mem : (0 : ℝ) ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 S
      obtain ⟨j, hj⟩ := h0mem
      rw [← hj]
      exact e.monotone (Nat.zero_le j.val)
    · exact hT_nn _ (he_mem _)
  let α : Fin m → ℝ := fun r ↦
    (f (e ⟨r.val + 1, by omega⟩) - f (e ⟨r.val, by omega⟩)) /
      (e ⟨r.val + 1, by omega⟩ - e ⟨r.val, by omega⟩)
  have hstep_pos (r : Fin m) : 0 < e ⟨r.val + 1, by omega⟩ - e ⟨r.val, by omega⟩ :=
    sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val)))
  have hα_nn (r : Fin m) : 0 ≤ α r := by
    apply div_nonneg _ (hstep_pos r).le
    exact sub_nonneg.mpr (hf_conc.monotoneOn_of_nonneg hf_nn
      (hT_nn _ (he_mem _)) (hT_nn _ (he_mem _))
      (e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r.val))))
  have hα_anti : Antitone α := by
    intro a b hab
    suffices hstep : ∀ (r : ℕ) (hr : r + 1 < m), α ⟨r + 1, hr⟩ ≤ α ⟨r, by omega⟩ by
      have hind : ∀ k (hk : a.val + k < m), α ⟨a.val + k, hk⟩ ≤ α a := fun k ↦ by
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hk
          exact (hstep (a.val + k) hk).trans (ih (by omega))
      have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
      simpa [hb_eq] using hind (b.val - a.val) (by omega)
    intro r hr
    exact hf_conc.slope_anti_adjacent (hT_nn _ (he_mem ⟨r, by omega⟩))
      (hT_nn _ (he_mem ⟨r + 2, by omega⟩))
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (r + 1))))
  let c : Fin m → ℝ := fun r ↦
    if h : r.val + 1 < m then α r - α ⟨r.val + 1, h⟩ else α r
  let t : Fin m → ℝ := fun r ↦ e ⟨r.val + 1, by omega⟩
  refine ⟨m, c, t, ?_, fun r ↦ hT_nn _ (he_mem _), ?_⟩
  · intro r
    by_cases hr : r.val + 1 < m
    · simp only [c, hr, ↓reduceDIte]
      exact sub_nonneg.mpr (hα_anti (Fin.mk_le_mk.mpr (Nat.le_succ r.val)))
    · simp only [c, hr, ↓reduceDIte]; exact hα_nn r
  · intro x hx
    have hxrange : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hx
    obtain ⟨j, rfl⟩ := hxrange
    have hsum_c : ∀ q : Fin m,
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ q.val ≤ r.val), c r = α q := by
      intro q
      have hind : ∀ (k : ℕ) (hk : k < m),
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ m - 1 - k ≤ r.val), c r =
            α ⟨m - 1 - k, by omega⟩ := fun k ↦ by
        induction k with
        | zero =>
          intro hk
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ m - 1 - 0 ≤ r.val) =
              {⟨m - 1, by omega⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hfilt, Finset.sum_singleton]
          have hnot : ¬((m - 1 : ℕ) + 1 < m) := by omega
          simp [c, hnot]
        | succ k ih =>
          intro hk
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ m - 1 - (k + 1) ≤ r.val) =
              insert ⟨m - 1 - (k + 1), by omega⟩
                (Finset.univ.filter (fun r : Fin m ↦ m - 1 - k ≤ r.val)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨m - 1 - (k + 1), by omega⟩ : Fin m) ∉
              Finset.univ.filter (fun r : Fin m ↦ m - 1 - k ≤ r.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
          have hlt : (m - 1 - (k + 1)) + 1 < m := by omega
          have heq : (⟨m - 1 - (k + 1) + 1, hlt⟩ : Fin m) = ⟨m - 1 - k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [c, hlt, ↓reduceDIte, heq]
          ring
      have hq_eq : m - 1 - (m - 1 - q.val) = q.val := by omega
      have h := hind (m - 1 - q.val) (by omega)
      simpa [hq_eq] using h
    have htele : ∀ (n : ℕ) (hn : n < N),
        f (e ⟨n, hn⟩) = f 0 +
          ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < n),
            α q * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := fun n ↦ by
      induction n with
      | zero =>
        intro hn
        have h0 : (⟨0, hn⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext rfl
        rw [h0, he0]; simp
      | succ n ih =>
        intro hn
        have hfilt : Finset.univ.filter (fun q : Fin m ↦ q.val < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun q : Fin m ↦ q.val < n)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun q : Fin m ↦ q.val < n) := by
          simp
        rw [hfilt, Finset.sum_insert hnot]
        have hmul : α ⟨n, by omega⟩ * (e ⟨n + 1, hn⟩ - e ⟨n, by omega⟩) =
            f (e ⟨n + 1, hn⟩) - f (e ⟨n, by omega⟩) :=
          div_mul_cancel₀ _ (hstep_pos ⟨n, by omega⟩).ne'
        linarith [ih (by omega)]
    have hmin_sum : ∀ r : Fin m,
        min (e j) (t r) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < j.val ∧ q.val ≤ r.val),
            (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := by
      intro r
      have hpref : ∀ (n : ℕ) (hn : n < N),
          e ⟨n, hn⟩ = ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < n),
            (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) := fun n ↦ by
        induction n with
        | zero =>
          intro hn
          have h0 : (⟨0, hn⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext rfl
          rw [h0, he0]; simp
        | succ n ih =>
          intro hn
          have hfilt : Finset.univ.filter (fun q : Fin m ↦ q.val < n + 1) =
              insert ⟨n, by omega⟩ (Finset.univ.filter (fun q : Fin m ↦ q.val < n)) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨n, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun q : Fin m ↦ q.val < n) := by
            simp
          rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
          ring
      by_cases hjr : j.val ≤ r.val + 1
      · rw [min_eq_left (e.monotone (Fin.mk_le_mk.mpr hjr)), hpref j.val j.isLt]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [min_eq_right (e.monotone (Fin.mk_le_mk.mpr (by omega))), hpref (r.val + 1) (by omega)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [htele j.val j.isLt]
    congr 1
    calc ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < j.val),
            α q * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩)
        = ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val < j.val),
            (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ q.val ≤ r.val), c r) *
              (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩) :=
            Finset.sum_congr rfl fun q _ ↦ by rw [hsum_c q]
      _ = ∑ q : Fin m, ∑ r : Fin m,
            if q.val < j.val ∧ q.val ≤ r.val then
              c r * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩)
            else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hq : q.val < j.val
            · simp only [hq, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ ↦ by simp
            · simp only [hq, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun r _ ↦ by simp
      _ = ∑ r : Fin m, ∑ q : Fin m,
            if q.val < j.val ∧ q.val ≤ r.val then
              c r * (e ⟨q.val + 1, by omega⟩ - e ⟨q.val, by omega⟩)
            else 0 := Finset.sum_comm
      _ = ∑ r : Fin m, c r * min (e j) (t r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hmin_sum r, Finset.mul_sum, Finset.sum_filter]
