/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.IncidentCount
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Local budgets by arity

Several labels may act on the same set. Only their total weight
on each support is needed. The bounds keep the individual budgets
for fields, pairs and higher interactions separate.
-/

@[expose] public section

open Finset

namespace ManyBody

/-- Total weight at a site when each `j`-site support has budget `J j`
and at most `v` sites, including the centre, are available. -/
noncomputable def incidentBudget (v k : ℕ) (J : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range k, ((v - 1).choose j : ℝ) * J (j + 1)

theorem incidentBudget_const (v k : ℕ) (J : ℝ) :
    incidentBudget v k (fun _ ↦ J) = v.incidentCount k * J := by
  simp [incidentBudget, Nat.incidentCount, sum_mul]

/-- Linear dependence on the number of neighbours for pair interactions. -/
theorem incidentBudget_two (v : ℕ) (J : ℕ → ℝ) :
    incidentBudget v 2 J = J 1 + ((v - 1 : ℕ) : ℝ) * J 2 := by
  simp [incidentBudget, sum_range_succ]

theorem incidentBudget_mono {v w k : ℕ} {J : ℕ → ℝ} (hv : v ≤ w)
    (hJ : ∀ j, 0 ≤ J j) : incidentBudget v k J ≤ incidentBudget w k J := by
  refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hJ _)
  exact Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le_sub_right hv _))

variable {V ι : Type*} [DecidableEq V] {B : Finset V} {x : V} {k v : ℕ}

/-- For the full family the arity-dependent estimate is an identity. -/
theorem incidentBudget_eq_sum (hx : x ∈ B) (k : ℕ) (J : ℕ → ℝ) :
    incidentBudget B.card k J = ∑ Z ∈ B.incidentSubsets x k, J Z.card := by
  simp only [incidentBudget, sum_incidentSubsets hx, nsmul_eq_mul]

omit [DecidableEq V] in
/-- Polynomial count for distinct supports through `x`. -/
theorem card_le_incidentCount {F : Finset ι} {T : ι → Finset V} (hx : x ∈ B)
    (hv : B.card ≤ v) (hT : Set.InjOn T F)
    (hF : ∀ i ∈ F, T i ⊆ B ∧ x ∈ T i ∧ (T i).card ≤ k) :
    F.card ≤ v.incidentCount k := by
  classical
  refine le_trans (b := (B.incidentSubsets x k).card)
    (card_le_card_of_injOn T (fun i hi ↦ mem_incidentSubsets.mpr (hF i hi)) hT) ?_
  rw [card_incidentSubsets hx]
  exact Nat.incidentCount_mono hv le_rfl

/-- Bound the total weight by summing over the supports once.
No sign condition on individual labels is required. -/
theorem sum_le_incidentBudget {F : Finset ι} {T : ι → Finset V} {w : ι → ℝ} {J : ℕ → ℝ}
    (hx : x ∈ B) (hv : B.card ≤ v)
    (hF : ∀ i ∈ F, T i ⊆ B ∧ x ∈ T i ∧ (T i).card ≤ k)
    (hJ : ∀ j, 0 ≤ J j)
    (hw : ∀ Z ∈ B.incidentSubsets x k, ∑ i ∈ F with T i = Z, w i ≤ J Z.card) :
    ∑ i ∈ F, w i ≤ incidentBudget v k J := by
  refine le_trans ?_ (incidentBudget_mono hv hJ)
  rw [incidentBudget_eq_sum hx, ← sum_fiberwise_of_maps_to (g := T)
    (t := B.incidentSubsets x k) (fun i h ↦ mem_incidentSubsets.mpr (hF i h))]
  exact sum_le_sum hw

end ManyBody
