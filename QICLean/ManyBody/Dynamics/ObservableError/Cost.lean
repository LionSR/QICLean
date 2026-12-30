/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QICLean.Analysis.Norm.Commutator

/-!
# Incidence of ordered local commutators

Keep the support with each operator, even after forming commutators. Charge a
list only for terms meeting the test region. If the incident norm per site is
at most `b` and each support has at most `v` sites, the ordered pair and triple
lists have incident norms at most `2 v b²` and `12 v² b³` per site. These bounds
do not depend on the length of the list. Repetitions are allowed and counted
with multiplicity, as needed by a forward and reverse sweep.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- An operator with a specified finite support. The operator need not be
Hermitian, so the same data type can be used for commutators. -/
structure LocalTerm {V n : Type*} [Fintype n] [DecidableEq n]
    (𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)) where
  /-- The designated support. -/
  support : Finset V
  /-- The local operator. -/
  op : Matrix n n ℂ
  /-- Localization of the operator. -/
  mem : op ∈ 𝓡 support

namespace LocalTerm

variable {V n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}

/-- Sum of the terms, counted with multiplicity. -/
def total (l : List (LocalTerm 𝓡)) : Matrix n n ℂ := (l.map op).sum

@[simp] theorem total_nil : total ([] : List (LocalTerm 𝓡)) = 0 := rfl

@[simp] theorem total_cons (p : LocalTerm 𝓡) (l : List (LocalTerm 𝓡)) :
    total (p :: l) = p.op + total l := by simp [total]

@[simp] theorem total_append (l r : List (LocalTerm 𝓡)) :
    total (l ++ r) = total l + total r := by simp [total]

@[simp] theorem total_reverse (l : List (LocalTerm 𝓡)) : total l.reverse = total l := by
  simp [total]

variable [DecidableEq V]

/-- Contribution of a single term to the norm budget at `S`. -/
noncomputable def incidence (S : Finset V) (p : LocalTerm 𝓡) : ℝ :=
  if Disjoint p.support S then 0 else ‖p.op‖

theorem incidence_nonneg (S : Finset V) (p : LocalTerm 𝓡) : 0 ≤ incidence S p := by
  unfold incidence
  split <;> simp

/-- The sum of the norms of all terms in the list meeting `S`. -/
noncomputable def cost (l : List (LocalTerm 𝓡)) (S : Finset V) : ℝ :=
  (l.map (incidence S)).sum

@[simp] theorem cost_nil (S : Finset V) : cost ([] : List (LocalTerm 𝓡)) S = 0 := rfl

@[simp] theorem cost_cons (p : LocalTerm 𝓡) (l : List (LocalTerm 𝓡)) (S : Finset V) :
    cost (p :: l) S = incidence S p + cost l S := by simp [cost]

@[simp] theorem cost_append (l r : List (LocalTerm 𝓡)) (S : Finset V) :
    cost (l ++ r) S = cost l S + cost r S := by simp [cost]

@[simp] theorem cost_reverse (l : List (LocalTerm 𝓡)) (S : Finset V) :
    cost l.reverse S = cost l S := by simp [cost]

theorem cost_nonneg (l : List (LocalTerm 𝓡)) (S : Finset V) : 0 ≤ cost l S := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => rw [cost_cons]; exact add_nonneg (incidence_nonneg S p) ih

variable [IsLocalNet 𝓡]

/-- The commutator, supported on the union of the two supports. -/
def bracket (p q : LocalTerm 𝓡) : LocalTerm 𝓡 where
  support := p.support ∪ q.support
  op := p.op * q.op - q.op * p.op
  mem := by
    have hp := IsLocalNet.mono (Finset.subset_union_left (s₂ := q.support)) p.mem
    have hq := IsLocalNet.mono (Finset.subset_union_right (s₁ := p.support)) q.mem
    exact sub_mem (mul_mem hp hq) (mul_mem hq hp)

theorem total_map_bracket (p : LocalTerm 𝓡) (l : List (LocalTerm 𝓡)) :
    total (l.map p.bracket) = p.op * total l - total l * p.op := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, total_cons, total_cons, ih]
    simp only [bracket, mul_add, add_mul]
    abel

/-- The ordered pairs `[pᵢ,pⱼ]` with `i < j`. -/
def pairs : List (LocalTerm 𝓡) → List (LocalTerm 𝓡)
  | [] => []
  | p :: l => l.map p.bracket ++ pairs l

/-- The triples `[pᵢ,[pⱼ,pₖ]]` with `i ≤ j < k`. The repeated first
index accounts for the second derivative of a single exponential. -/
def triples : List (LocalTerm 𝓡) → List (LocalTerm 𝓡)
  | [] => []
  | p :: l => (pairs (p :: l)).map p.bracket ++ triples l

/-- The first commutator correction changes sign under reversal. -/
theorem total_pairs_reverse (l : List (LocalTerm 𝓡)) :
    total (pairs l.reverse) = -total (pairs l) := by
  have hsnoc (p : LocalTerm 𝓡) (r : List (LocalTerm 𝓡)) :
      total (pairs (r ++ [p])) = total (pairs r) + total r * p.op - p.op * total r := by
    induction r with
    | nil => simp [pairs]
    | cons q r ih =>
      simp only [List.cons_append, pairs, total_append, total_map_bracket, total_cons,
        total_nil, add_zero, ih, mul_add, add_mul]
      abel
  induction l with
  | nil => simp [pairs]
  | cons p l ih =>
    rw [List.reverse_cons, hsnoc, total_reverse, ih, pairs, total_append, total_map_bracket]
    abel

/-- Symmetric lists have zero first commutator correction. -/
theorem total_pairs_eq_zero_of_reverse {l : List (LocalTerm 𝓡)} (hl : l.reverse = l) :
    total (pairs l) = 0 := by
  have h := total_pairs_reverse l
  rw [hl, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

private theorem sum_exchange {α β : Type*} (l : List α) (r : List β) (f : α → β → ℝ) :
    (l.map fun p ↦ (r.map (f p)).sum).sum =
      (r.map fun q ↦ (l.map fun p ↦ f p q).sum).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

private noncomputable def cross (l r : List (LocalTerm 𝓡)) (S : Finset V) : ℝ :=
  (l.map fun p ↦ cost (r.map p.bracket) S).sum

private theorem cross_nil (r : List (LocalTerm 𝓡)) (S : Finset V) : cross [] r S = 0 := rfl

private theorem cross_cons (p : LocalTerm 𝓡) (l r : List (LocalTerm 𝓡)) (S : Finset V) :
    cross (p :: l) r S = cost (r.map p.bracket) S + cross l r S := by simp [cross]

private theorem cross_comm (l r : List (LocalTerm 𝓡)) (S : Finset V) :
    cross l r S = cross r l S := by
  simp only [cross, cost, List.map_map, Function.comp_def]
  rw [sum_exchange]
  apply congrArg List.sum
  refine List.map_congr_left fun q _ ↦ congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  have hs : (p.bracket q).support = (q.bracket p).support := Finset.union_comm _ _
  have hn : ‖(p.bracket q).op‖ = ‖(q.bracket p).op‖ := norm_sub_rev _ _
  unfold incidence
  rw [hs, hn]

private theorem cross_self (l : List (LocalTerm 𝓡)) (S : Finset V) :
    cross l l S = 2 * cost (pairs l) S := by
  induction l with
  | nil => simp [cross, pairs]
  | cons p l ih =>
    rw [cross_cons, cross_comm l, cross_cons, List.map_cons, cost_cons, cross_comm l, ih,
      pairs, cost_append]
    have hz : incidence S (p.bracket p) = 0 := by simp [incidence, bracket]
    rw [hz]
    ring

private theorem incidence_bracket (S : Finset V) (p q : LocalTerm 𝓡) :
    incidence S (p.bracket q) ≤
      2 * incidence S p * incidence p.support q +
      2 * incidence S q * incidence q.support p := by
  have ha := mul_nonneg (mul_nonneg zero_le_two (incidence_nonneg S p))
    (incidence_nonneg p.support q)
  have hb := mul_nonneg (mul_nonneg zero_le_two (incidence_nonneg S q))
    (incidence_nonneg q.support p)
  by_cases hd : Disjoint p.support q.support
  · have h := (IsLocalNet.commute_of_disjoint hd p.mem q.mem).eq
    have hz : incidence S (p.bracket q) = 0 := by simp [incidence, bracket, h]
    exact hz.le.trans (add_nonneg ha hb)
  have hqp : ¬Disjoint q.support p.support := fun h ↦ hd h.symm
  by_cases hp : Disjoint p.support S
  · by_cases hq : Disjoint q.support S
    · have h := Finset.disjoint_union_left.mpr ⟨hp, hq⟩
      rw [incidence, ite_eq_left (show Disjoint (p.bracket q).support S from h)]
      exact add_nonneg ha hb
    refine le_trans ?_ (le_add_of_nonneg_left ha)
    have h : ¬Disjoint (p.bracket q).support S :=
      fun h ↦ hq (Finset.disjoint_union_left.mp h).2
    simp only [incidence, ite_eq_right h, ite_eq_right hq, ite_eq_right hd]
    exact norm_commutator_le p.op q.op
  refine le_trans ?_ (le_add_of_nonneg_right hb)
  have h : ¬Disjoint (p.bracket q).support S :=
    fun h ↦ hp (Finset.disjoint_union_left.mp h).1
  simp only [incidence, ite_eq_right h, ite_eq_right hp, ite_eq_right hqp]
  rw [mul_right_comm]
  exact norm_commutator_le p.op q.op

private theorem cross_le (l r : List (LocalTerm 𝓡)) (S : Finset V) :
    cross l r S ≤ (l.map fun p ↦ 2 * incidence S p * cost r p.support).sum +
      (r.map fun q ↦ 2 * incidence S q * cost l q.support).sum := by
  simp only [cross, cost, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
  rw [sum_exchange r l (fun q p ↦ 2 * incidence S q * incidence q.support p)]
  simp only [← List.sum_map_add]
  exact List.sum_le_sum fun p _ ↦ List.sum_le_sum fun q _ ↦ incidence_bracket S p q

omit [IsLocalNet 𝓡] in
private theorem charge_le {l r : List (LocalTerm 𝓡)} {v : ℕ} {a b : ℝ}
    (hv : ∀ p ∈ l, p.support.card ≤ v) (hb : 0 ≤ b)
    (hl : ∀ S, cost l S ≤ a * S.card) (hr : ∀ S, cost r S ≤ b * S.card)
    (S : Finset V) :
    (l.map fun p ↦ 2 * incidence S p * cost r p.support).sum ≤ 2 * v * a * b * S.card := by
  calc
    _ ≤ (l.map fun p ↦ 2 * incidence S p * (b * v)).sum := by
      refine List.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ((hr p.support).trans ?_)
        (mul_nonneg zero_le_two (incidence_nonneg _ _))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv p hp) hb
    _ = 2 * cost l S * (b * v) := by rw [List.sum_map_mul_right, List.sum_map_mul_left]; rfl
    _ ≤ 2 * (a * S.card) * (b * v) := by gcongr; exact hl S
    _ = _ := by ring

private theorem cross_le_card {l r : List (LocalTerm 𝓡)} {v w : ℕ} {a b : ℝ}
    (hv : ∀ p ∈ l, p.support.card ≤ v) (hw : ∀ p ∈ r, p.support.card ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : ∀ S, cost l S ≤ a * S.card)
    (hr : ∀ S, cost r S ≤ b * S.card) (S : Finset V) :
    cross l r S ≤ 2 * ((v : ℝ) + w) * a * b * S.card :=
  (cross_le l r S).trans ((add_le_add (charge_le hv hb hl hr S)
    (charge_le hw ha hr hl S)).trans_eq (by ring))

variable {l : List (LocalTerm 𝓡)} {v : ℕ} {b : ℝ}
  (hv : ∀ p ∈ l, p.support.card ≤ v)
  (hb : 0 ≤ b) (hl : ∀ S, cost l S ≤ b * S.card)

include hv in
private theorem size_pairs : ∀ p ∈ pairs l, p.support.card ≤ v + v := by
  induction l with
  | nil => simp [pairs]
  | cons q l ih =>
    intro p hp
    rw [pairs, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact (Finset.card_union_le q.support r.support).trans (Nat.add_le_add
        (hv q List.mem_cons_self) (hv r (List.mem_cons_of_mem _ hr)))
    exact ih (fun r hr ↦ hv r (List.mem_cons_of_mem _ hr)) p hp

include hv hb hl in
/-- The total norm of the ordered commutators meeting a fixed region has
no factor for the number of terms in the list. -/
theorem cost_pairs_le (S : Finset V) : cost (pairs l) S ≤ 2 * v * b ^ 2 * S.card := by
  have h := cross_le_card hv hv hb hb hl hl S
  rw [cross_self] at h
  linarith only [h]

private theorem cost_triples_le_cross (l : List (LocalTerm 𝓡)) (S : Finset V) :
    cost (triples l) S ≤ cross l (pairs l) S := by
  induction l with
  | nil => rw [triples, cost_nil, cross_nil]
  | cons p l ih =>
    rw [triples, cost_append, cross_cons]
    refine add_le_add le_rfl (ih.trans ?_)
    refine List.sum_le_sum fun q _ ↦ ?_
    rw [pairs, List.map_append, cost_append]
    exact le_add_of_nonneg_left (cost_nonneg _ _)

include hv hb hl in
/-- The corresponding bound on the ordered nested commutators, with only
two powers of the maximum interaction size. -/
theorem cost_triples_le (S : Finset V) :
    cost (triples l) S ≤ 12 * (v : ℝ) ^ 2 * b ^ 3 * S.card := by
  refine (cost_triples_le_cross l S).trans ((cross_le_card hv (size_pairs hv) hb
    (by positivity) hl (cost_pairs_le hv hb hl) S).trans_eq ?_)
  push_cast
  ring

end LocalTerm
end ManyBody
