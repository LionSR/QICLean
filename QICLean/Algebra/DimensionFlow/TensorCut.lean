/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Tensor

/-!
# Rank of a tensor contraction across a cut

Splitting the edge indices into crossing, inside and outside indices
factors the contraction through a space indexed by the crossing edges,
the outputs inside the cut and the inputs outside it. This also gives
necessity of every cut condition for a nonsingular contraction.
-/

@[expose] public section

noncomputable section

open Finset Matrix Filter

namespace DimensionFlow

variable {V E R : Type} [DecidableEq V] {A B : V → ℕ+} {d : E → ℕ+}
  {G : E → V × V} {S : Finset V}

namespace TensorCut

/-- Labels restricted to a set of vertices. -/
abbrev On (A : V → ℕ+) (S : Finset V) := Labels (fun v : S ↦ A v.val)

def restrict (x : Labels A) (S : Finset V) : On A S := fun v ↦ x v.val

/-- The indices that have to be shared by the two sides. -/
abbrev Cross (G : E → V × V) (S : Finset V) (i : E) :=
  ¬ ((G i).1 ∈ S ↔ (G i).2 ∈ S)

abbrev Crossing (G : E → V × V) (S : Finset V) (d : E → ℕ+) :=
  Labels (fun i : {i // Cross G S i} ↦ d i.val)

/-- Indices of edges wholly on one side. -/
abbrev Same (G : E → V × V) (S : Finset V) := {i // ¬ Cross G S i}

abbrev Inner (G : E → V × V) (S : Finset V) (d : E → ℕ+) :=
  Labels (fun i : {i : Same G S // (G i.val).1 ∈ S} ↦ d i.val.val)

abbrev Outer (G : E → V × V) (S : Finset V) (d : E → ℕ+) :=
  Labels (fun i : {i : Same G S // (G i.val).1 ∉ S} ↦ d i.val.val)

def divide (G : E → V × V) (S : Finset V) (d : E → ℕ+) :
    Labels d ≃ Crossing G S d × Inner G S d × Outer G S d :=
  (Equiv.piEquivPiSubtypeProd (Cross G S) (fun i ↦ Fin (d i))).trans
    ((Equiv.refl _).prodCongr (Equiv.piEquivPiSubtypeProd
      (fun i : Same G S ↦ (G i.val).1 ∈ S) (fun i ↦ Fin (d i.val))))

omit [DecidableEq V] in
/-- Both endpoints of a noncrossing edge lie on the same side of the cut. -/
private theorem agree {v : V} {i : E} (h : (G i).1 = v ∨ (G i).2 = v) (hi : ¬ Cross G S i) :
    (G i).1 ∈ S ↔ v ∈ S := by
  have ht := not_not.mp hi
  rcases h with rfl | rfl
  · rfl
  exact ht

private theorem agree_in {v : V} {i : E} (hv : v ∈ S)
    (hi : (G i).1 = v ∨ (G i).2 = v) (c : Crossing G S d)
    (l : Inner G S d) (r r' : Outer G S d) :
    (divide G S d).symm (c, l, r) i = (divide G S d).symm (c, l, r') i := by
  by_cases ht : Cross G S i
  · simp [divide, Equiv.piEquivPiSubtypeProd_symm_apply, ht]
  have hin := (agree hi ht).mpr hv
  simp [divide, Equiv.piEquivPiSubtypeProd_symm_apply, ht, hin]

private theorem agree_out {v : V} {i : E} (hv : v ∉ S)
    (hi : (G i).1 = v ∨ (G i).2 = v) (c : Crossing G S d)
    (l l' : Inner G S d) (r : Outer G S d) :
    (divide G S d).symm (c, l, r) i = (divide G S d).symm (c, l', r) i := by
  by_cases ht : Cross G S i
  · simp [divide, Equiv.piEquivPiSubtypeProd_symm_apply, ht]
  have hout := mt (agree hi ht).mp hv
  simp [divide, Equiv.piEquivPiSubtypeProd_symm_apply, ht, hout]

theorem card_on (A : V → ℕ+) (S : Finset V) : Fintype.card (On A S) = (∏ v ∈ S, A v).val := by
  unfold On
  rw [card_labels, prod_subtype S (fun _ ↦ Iff.rfl) A]

variable [Fintype E] [DecidableEq E]

theorem card_crossing (G : E → V × V) (S : Finset V) (d : E → ℕ+) :
    Fintype.card (Crossing G S d) = (cut G d S).val := by
  unfold Crossing
  rw [card_labels, ← prod_subtype (univ.filter (Cross G S)) (fun _ ↦ by simp) d,
    prod_filter, cut]
  simp [Cross]


variable [Field R]

/-- Pick a fixed label for indices that the entry cannot inspect. -/
def blank {I : Type} (A : I → ℕ+) : Labels A := fun i ↦ ⟨0, (A i).pos⟩

/-- Product of all factors inside a cut. -/
def inside (G : E → V × V) (S : Finset V) (F : Entries d A B R)
    (x : Labels A) (ys : On B S) (c : Crossing G S d) (l : Inner G S d) : R :=
  ∏ v : S, F v.val (x v.val) (ys v) ((divide G S d).symm (c, l, blank _))

/-- Product of all factors outside a cut. -/
def outside [Fintype V] (G : E → V × V) (S : Finset V) (F : Entries d A B R)
    (xt : On A Sᶜ) (y : Labels B) (c : Crossing G S d) (r : Outer G S d) : R :=
  ∏ v : (Sᶜ : Finset V), F v.val (xt v) (y v.val) ((divide G S d).symm (c, blank _, r))

variable [Fintype V] {F : Entries d A B R}

omit [Fintype E] [DecidableEq E] in
private theorem split_product (hf : Incident G F) (x : Labels A) (y : Labels B)
    (c : Crossing G S d) (l : Inner G S d) (r : Outer G S d) :
    (∏ v, F v (x v) (y v) ((divide G S d).symm (c, l, r))) =
      inside G S F x (restrict y S) c l * outside G S F (restrict x Sᶜ) y c r := by
  rw [← prod_mul_prod_compl S, ← prod_attach S, ← prod_attach Sᶜ]
  congr 1
  · apply prod_congr rfl
    exact fun v _ ↦ hf _ _ _ _ _ fun _ hi ↦ agree_in v.property hi c l r _
  apply prod_congr rfl
  exact fun v _ ↦ hf _ _ _ _ _ fun _ hi ↦ agree_out (mem_compl.mp v.property) hi c l _ r

private theorem split_sum (hf : Incident G F) (S : Finset V) (x : Labels A) (y : Labels B) :
    contract F y x = ∑ c, (∑ r, outside G S F (restrict x Sᶜ) y c r) *
      (∑ l, inside G S F x (restrict y S) c l) := by
  unfold contract
  rw [of_apply, ← (divide G S d).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type, mul_comm, Fintype.sum_mul_sum]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun r _ ↦ split_product hf x y c l r


/-- The common matrix index on the two sides of a cut. -/
abbrev Through (G : E → V × V) (S : Finset V) (d : E → ℕ+) (A B : V → ℕ+) :=
  Crossing G S d × On B S × On A Sᶜ

/-- The contribution of the vertices outside the cut. -/
def right (G : E → V × V) (S : Finset V) (F : Entries d A B R) :
    Matrix (Labels B) (Through G S d A B) R :=
  Matrix.of fun y j ↦
    if restrict y S = j.2.1 then ∑ r, outside G S F j.2.2 y j.1 r else 0

/-- The contribution of the vertices inside the cut. -/
def left (G : E → V × V) (S : Finset V) (F : Entries d A B R) :
    Matrix (Through G S d A B) (Labels A) R :=
  Matrix.of fun j x ↦
    if restrict x Sᶜ = j.2.2 then ∑ l, inside G S F x j.2.1 j.1 l else 0

theorem factor (hf : Incident G F) (S : Finset V) :
    contract F = right G S F * left G S F := by
  ext y x
  rw [split_sum hf S, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [left, right, of_apply, mul_ite, mul_zero, Fintype.sum_ite_eq,
    ite_mul, zero_mul]

theorem card_through (G : E → V × V) (S : Finset V) (d : E → ℕ+) (A B : V → ℕ+) :
    Fintype.card (Through G S d A B) =
      ((∏ v ∈ S, B v) * cut G d S * (∏ v ∈ Sᶜ, A v)).val := by
  unfold Through
  rw [Fintype.card_prod, Fintype.card_prod, card_on, card_on, card_crossing, PNat.mul_coe,
    PNat.mul_coe]
  ac_rfl

end TensorCut

variable [Fintype E] [DecidableEq E] [Fintype V] [Field R] {F : Entries d A B R}

/-- Cut bound for arbitrary independent tensors, including rectangular
maps and one input and one output leg at each vertex. -/
theorem Incident.rank_le (hf : Incident G F) (S : Finset V) :
    (contract F).rank ≤ ((∏ v ∈ S, B v) * cut G d S * (∏ v ∈ Sᶜ, A v)).val := by
  rw [TensorCut.factor hf S, ← TensorCut.card_through]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Each individual nonsingular contraction obeys all the inequalities. -/
theorem FullRank.feasible (hf : FullRank R G d A B) : Feasible G d A B := by
  obtain ⟨F, hi, ha, hb⟩ := hf
  refine ⟨PNat.eq (ha.symm.trans hb), fun S ↦ ?_⟩
  apply (mul_le_mul_iff_right (∏ v ∈ Sᶜ, A v)).mp
  rw [prod_mul_prod_compl]
  exact (PNat.coe_le_coe _ _).mp (ha.symm.le.trans (hi.rank_le S))

variable {a b : V → ℕ}

/-- Exact criterion for a full-rank tensor network under a common
multiplier on the internal edges and monomial dimensions on the open legs. -/
theorem eventually_fullRank_iff (R : Type) [Field R] [CharZero R] :
    (∀ᶠ k : ℕ+ in atTop, FullRank R G (scale d k) (profile A a k) (profile B b k)) ↔
    (∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k) (profile A a k) (profile B b k)) :=
  ⟨fun h ↦ h.mono fun _ hk ↦ hk.feasible, eventually_fullRank R⟩

end DimensionFlow
