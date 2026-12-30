/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Incidence
import QICLean.Analysis.Optimization.MixedStrategyMinimax
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset

/-!
# Exact dual prices for a finite incidence problem

Normalize the incidence matrix by the demand of each term and the
capacity of each site. The reciprocal of its game value is the common
optimum. Zero demands and zero prices of capacity are treated separately,
so neither nonemptiness nor an interior assumption is needed.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b c : V → ℝ} {w d : ι → ℝ}

private theorem positive_duality (hb : ∀ x, 0 ≤ b x) (hd : ∀ i, 0 < d i)
    (hne : ∀ i, (T i).Nonempty) (hpos : ∀ i, ∀ x ∈ T i, 0 < b x) :
    ∃ w c, Packing T b w ∧ Cover T d c ∧ ∑ i, w i * d i = ∑ x, b x * c x := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, 0, ⟨by simp, by simpa using hb⟩, ⟨by simp, by simp⟩, by simp⟩
  have : Nonempty V := ⟨(hne (Classical.choice h)).choose⟩
  let A (i : ι) (x : V) := if x ∈ T i then 1 / d i / b x else 0
  obtain ⟨p, q, v, hp, hp₁, hq, hq₁, hcol, hrow⟩ := FiniteGame.exists_probability_saddle A
  have hv : 0 < v := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra! h
      exact one_pos.not_ge (hp₁ ▸ sum_nonpos fun j (_ : j ∈ univ) ↦ h j)
    obtain ⟨x, hx⟩ := hne i
    refine lt_of_lt_of_le (sum_pos' (fun j _ ↦ mul_nonneg (hp j) ?_)
      ⟨i, mem_univ i, mul_pos hi ?_⟩) (hcol x)
    · unfold A
      split
      · exact div_nonneg (one_div_pos.mpr (hd j)).le (hb x)
      exact le_rfl
    · simp only [A, ite_eq_left hx]
      exact div_pos (one_div_pos.mpr (hd i)) (hpos i x hx)
  let w (i : ι) := p i / d i / v
  let c (x : V) := q x / b x / v
  have hw : Packing T b w := by
    refine ⟨fun i ↦ div_nonneg (div_nonneg (hp i) (hd i).le) hv.le, fun x ↦ ?_⟩
    calc
      _ = (∑ i, p i * A i x) * b x / v := by
        simp only [sum_filter, sum_mul, sum_div]
        refine sum_congr rfl fun i _ ↦ ?_
        unfold A w
        split
        · next hx => have := hpos i x hx; field_simp
        · simp
      _ ≤ v * b x / v := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcol x) (hb x)) hv.le
      _ = _ := mul_div_cancel_left₀ _ hv.ne'
  have hc : Cover T d c := by
    refine ⟨fun x ↦ div_nonneg (div_nonneg (hq x) (hb x)) hv.le, fun i ↦ ?_⟩
    calc
      _ = v * d i / v := (mul_div_cancel_left₀ _ hv.ne').symm
      _ ≤ (∑ x, q x * A i x) * d i / v := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hrow i) (hd i).le) hv.le
      _ = ∑ x, if x ∈ T i then c x else 0 := by
        simp only [sum_mul, sum_div]
        refine sum_congr rfl fun x _ ↦ ?_
        unfold A c
        split
        · next hx => have := hpos i x hx; have := hd i; field_simp
        · simp
      _ = _ := by rw [sum_ite_mem, univ_inter]
  refine ⟨w, c, hw, hc, (hw.le hc).antisymm ?_⟩
  calc
    _ ≤ ∑ x, q x / v := by
      refine sum_le_sum fun x _ ↦ ?_
      rcases (hb x).eq_or_lt with he | h
      · rw [← he, zero_mul]; exact div_nonneg (hq x) hv.le
      apply le_of_eq
      unfold c
      field_simp
    _ = ∑ i, p i / v := by rw [← sum_div, ← sum_div, hp₁, hq₁]
    _ = _ := sum_congr rfl fun i _ ↦ by unfold w; have := hd i; field_simp

/-- **Strong duality with attainment**, including zero demands and
zero capacities. Only supports with positive demand need be nonempty. -/
theorem exists_optimal_pair (hb : ∀ x, 0 ≤ b x) (hd : ∀ i, 0 ≤ d i)
    (hne : ∀ i, 0 < d i → (T i).Nonempty) :
    ∃ w c, Packing T b w ∧ Cover T d c ∧ ∑ i, w i * d i = ∑ x, b x * c x := by
  classical
  let P (i : ι) := 0 < d i ∧ ∀ x ∈ T i, 0 < b x
  obtain ⟨p, q, hp, hq, he⟩ := positive_duality (T := fun i : Subtype P ↦ T i)
    (d := fun i ↦ d i.val) hb (fun i ↦ i.property.1) (fun i ↦ hne i i.property.1)
      (fun i ↦ i.property.2)
  let w (i : ι) := if hi : P i then p ⟨i, hi⟩ else 0
  let c (x : V) := if b x = 0 then ∑ i, d i else q x
  have hw (i : ι) : 0 ≤ w i := by
    unfold w
    split
    · exact hp.1 _
    exact le_rfl
  have hc (x : V) : 0 ≤ c x := by
    unfold c
    split
    · exact sum_nonneg fun i _ ↦ hd i
    exact hq.1 _
  have hw' (f : ι → ℝ) : ∑ i, w i * f i = ∑ i : Subtype P, p i * f i := by
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    have hz : ∑ i : {i // ¬P i}, w i * f i = 0 :=
      sum_eq_zero fun i _ ↦ by simp [w, i.property]
    rw [hz, add_zero]
    exact sum_congr rfl fun i _ ↦ by simp [w, i.property]
  refine ⟨w, c, ⟨hw, fun x ↦ ?_⟩, ⟨hc, fun i ↦ ?_⟩, ?_⟩
  · have hh := hw' (fun i ↦ if x ∈ T i then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at hh
    exact hh.trans_le (hp.2 x)
  · rcases (hd i).eq_or_lt with hi | hi
    · exact hi.ge.trans (sum_nonneg fun x _ ↦ hc x)
    by_cases h : ∀ x ∈ T i, 0 < b x
    · refine (hq.2 ⟨i, hi, h⟩).trans_eq (sum_congr rfl fun x hx ↦ ?_)
      simp [c, (h x hx).ne']
    push Not at h
    obtain ⟨x, hx, h₀⟩ := h
    refine le_trans ?_ (single_le_sum (fun y _ ↦ hc y) hx)
    rw [show c x = ∑ i, d i by simp [c, h₀.antisymm (hb x)]]
    exact single_le_sum (fun j _ ↦ hd j) (mem_univ i)
  · rw [hw', he]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : b x = 0 <;> simp [c, h]

/-- Every universal bound on feasible packing profits has a price
certificate of at most the same cost. -/
theorem packing_le_iff_exists_cover (hb : ∀ x, 0 ≤ b x) (hd : ∀ i, 0 ≤ d i)
    (hne : ∀ i, 0 < d i → (T i).Nonempty) (r : ℝ) :
    (∀ w, Packing T b w → ∑ i, w i * d i ≤ r) ↔
      ∃ c, Cover T d c ∧ ∑ x, b x * c x ≤ r := by
  constructor
  · intro h
    obtain ⟨w, c, hw, hc, he⟩ := exists_optimal_pair hb hd hne
    exact ⟨c, hc, he.ge.trans (h w hw)⟩
  · rintro ⟨c, hc, h⟩ w hw
    exact (hw.le hc).trans h

end Incidence
