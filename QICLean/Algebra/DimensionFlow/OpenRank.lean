/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Uniform
public import Mathlib.Basic.Complex.Basic

/-!
# Terminal rank of the unencoded tensor network

Leave all indices adjacent to the terminals open and contract only
the interior tensors. This is the rank formulation of the independent
tensor version of quantum max-flow. A bond directly connecting the
terminals is an identity wire. Neither endpoint tensor is counted.
-/

@[expose] public section

noncomputable section

open Finset Matrix Filter

namespace DimensionFlow

variable {V E R : Type} [DecidableEq V] {G : E → V × V} {d : E → ℕ+}
  {s t : V} {A B : V → ℕ+}

/-- Assignments to just the indices meeting a given vertex. -/
abbrev Legs (G : E → V × V) (d : E → ℕ+) (v : V) :=
  Labels (fun i : {i // (G i).1 = v ∨ (G i).2 = v} ↦ d i.val)

/-- A tensor at each site. The two values at terminals are ignored. -/
abbrev Tensors (G : E → V × V) (d : E → ℕ+) (R : Type) :=
  (v : V) → Legs G d v → R

/-- Read incident labels at a vertex. -/
def legs (G : E → V × V) (v : V) (l : Labels d) : Legs G d v := fun i ↦ l i.val

/-- Extend a local assignment by fixed labels on the other edges. -/
def fill (u : Legs G d s) : Labels d :=
  fun i ↦ if hi : (G i).1 = s ∨ (G i).2 = s then u ⟨i, hi⟩ else ⟨0, (d i).pos⟩

omit [DecidableEq V] in
theorem legs_eq {v : V} {l l' : Labels d}
    (h : ∀ i, (G i).1 = v ∨ (G i).2 = v → l i = l' i) : legs G v l = legs G v l' :=
  funext fun i ↦ h i.val i.property

private theorem fill_eq (G : E → V × V) (v : V) (l : Labels d) (i : E)
    (hi : (G i).1 = v ∨ (G i).2 = v) : fill (legs G v l) i = l i := by
  simp [fill, legs, hi]

variable [Fintype V] [Fintype E] [DecidableEq E] [Field R]

/-- Product of the interior entries at one assignment of all edge labels. -/
def weight (T : Tensors G d R) (s t : V) (l : Labels d) : R :=
  ∏ v ∈ (univ.erase s).erase t, T v (legs G v l)

/-- The open matrix of the two-terminal tensor network. Both terminal
indices are fixed, and all internal labels are contracted. -/
def openMatrix (T : Tensors G d R) (s t : V) : Matrix (Legs G d t) (Legs G d s) R :=
  Matrix.of fun y x ↦ ∑ l : Labels d,
    if legs G s l = x ∧ legs G t l = y then weight T s t l else 0

/-- Independent tensors, with arbitrary entries at the nonterminal
vertices. Rank is evaluated before any choice of encoding or decoding. -/
def ranks (R : Type) [Field R] (G : E → V × V) (d : E → ℕ+) (s t : V) : Set ℕ :=
  {r | ∃ T : Tensors G d R, (openMatrix T s t).rank = r}

namespace OpenMatrix

/-- Contract arbitrary terminal matrices against the open indices. -/
theorem sandwich (T : Tensors G d R) (s t : V)
    (L : Matrix (Legs G d s) (Labels A) R) (U : Matrix (Labels B) (Legs G d t) R)
    (x : Labels A) (y : Labels B) :
    (U * openMatrix T s t * L) y x =
      ∑ l : Labels d, L (legs G s l) x * (U y (legs G t l) * weight T s t l) := by
  simp only [Matrix.mul_apply, openMatrix, of_apply, mul_sum, sum_mul]
  rw [show (∑ a, ∑ b, ∑ l : Labels d,
      U y b * (if legs G s l = a ∧ legs G t l = b then weight T s t l else 0) * L a x) =
      ∑ l : Labels d, ∑ a, ∑ b,
        U y b * (if legs G s l = a ∧ legs G t l = b then weight T s t l else 0) * L a x from by
    rw [sum_comm (f := fun l a ↦ ∑ b,
      U y b * (if legs G s l = a ∧ legs G t l = b then weight T s t l else 0) * L a x)]
    apply sum_congr rfl
    intro a _
    exact sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  simp [ite_and, mul_ite, mul_comm]

/-- If the terminal and internal entries agree pointwise with a given
network, the contraction factors through its open matrix. -/
theorem factor {F : Entries d A B R} (hst : s ≠ t) (T : Tensors G d R)
    (L : Matrix (Legs G d s) (Labels A) R) (U : Matrix (Labels B) (Legs G d t) R)
    (hL : ∀ (x : Labels A) (y : Labels B) l, F s (x s) (y s) l = L (legs G s l) x)
    (hU : ∀ (x : Labels A) (y : Labels B) l, F t (x t) (y t) l = U y (legs G t l))
    (hT : ∀ (x : Labels A) (y : Labels B) l v, v ≠ s → v ≠ t →
      F v (x v) (y v) l = T v (legs G v l)) :
    contract F = U * openMatrix T s t * L := by
  ext y x
  rw [sandwich]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ s), ← mul_prod_erase _ _ (mem_erase.mpr
    ⟨hst.symm, mem_univ t⟩), hL x y l, hU x y l]
  congr 2
  apply prod_congr rfl
  intro v hv
  exact hT x y _ v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1


/-- The interior entries with all auxiliary legs fixed to a reference index. -/
def underlying (G : E → V × V) (F : Entries d A B R) : Tensors G d R :=
  fun v u ↦ F v (TensorCut.blank A v) (TensorCut.blank B v) (fill u)

variable {m n : ℕ+}

omit [Fintype E] [DecidableEq E] [Fintype V] in
private theorem other (x : Labels (Pi.mulSingle s m)) {v : V} (hv : v ≠ s) :
    x v = TensorCut.blank _ v := by
  apply Fin.ext
  have hd : (Pi.mulSingle s m : V → ℕ+) v = 1 := by simp [hv]
  have hi := (x v).isLt.trans_eq (congrArg PNat.val hd)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)

/-- Discarding the two endpoint matrices cannot decrease rank. -/
theorem rank_ge (hst : s ≠ t) {F : Entries d (Pi.mulSingle s m) (Pi.mulSingle t n) R}
    (hf : Incident G F) :
    (contract F).rank ≤ (openMatrix (underlying G F) s t).rank := by
  let L : Matrix (Legs G d s) (Labels (Pi.mulSingle s m)) R :=
    Matrix.of fun u x ↦ F s (x s) (TensorCut.blank _ s) (fill u)
  let U : Matrix (Labels (Pi.mulSingle t n)) (Legs G d t) R :=
    Matrix.of fun y u ↦ F t (TensorCut.blank _ t) (y t) (fill u)
  have he : contract F = U * openMatrix (underlying G F) s t * L := by
    refine factor hst _ _ _ ?_ ?_ ?_
    · intro x y l
      rw [other y hst]
      exact (hf s _ _ _ _ (fill_eq G s l)).symm
    · intro x y l
      rw [other x hst.symm]
      exact (hf t _ _ _ _ (fill_eq G t l)).symm
    intro x y l v hs ht
    rw [other x hs, other y ht]
    exact (hf v _ _ _ _ (fill_eq G v l)).symm
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- Any auxiliary terminal alphabet supported at a single vertex can be
recovered just from its index at that vertex. -/
private theorem rebuild (x : Labels (Pi.mulSingle s m)) :
    Function.update (TensorCut.blank _) s (x s) = x := by
  funext v
  by_cases hv : v = s
  · subst v; exact Function.update_self _ _ _
  rw [Function.update_of_ne hv]
  exact (other x hv).symm

/-- Add an arbitrary pair of terminal matrices. The other factors depend
only on their own incident labels. -/
def attach (T : Tensors G d R) (s t : V) (L : Matrix (Legs G d s) (Labels A) R)
    (U : Matrix (Labels B) (Legs G d t) R) : Entries d A B R :=
  fun v x y l ↦
    if v = s then L (legs G s l) (Function.update (TensorCut.blank _) v x)
    else if v = t then U (Function.update (TensorCut.blank _) v y) (legs G t l)
    else T v (legs G v l)

omit [Fintype V] [Fintype E] [DecidableEq E] [Field R] in
theorem attach_incident (T : Tensors G d R) (s t : V) (L : Matrix (Legs G d s) (Labels A) R)
    (U : Matrix (Labels B) (Legs G d t) R) : Incident G (attach T s t L U) := by
  intro v x y l l' h
  have he := legs_eq h
  by_cases hs : v = s
  · subst v; simp [attach, he]
  by_cases ht : v = t
  · subst v; simp [attach, he, hs]
  simp [attach, hs, ht, he]

theorem contract_attach (T : Tensors G d R) (hst : s ≠ t)
    (L : Matrix (Legs G d s) (Labels (Pi.mulSingle s m)) R)
    (U : Matrix (Labels (Pi.mulSingle t n)) (Legs G d t) R) :
    contract (attach T s t L U) = U * openMatrix T s t * L := by
  refine factor hst _ _ _ ?_ ?_ ?_
  · intro x y l
    simp [attach, rebuild]
  · intro x y l
    simp [attach, hst.symm, rebuild]
  intro x y l v hs ht
  simp [attach, hs, ht]


/-- Full dimension of the joint leg at a terminal. -/
def dim (G : E → V × V) (d : E → ℕ+) (s : V) : ℕ+ :=
  ∏ i : {i // (G i).1 = s ∨ (G i).2 = s}, d i.val

/-- Reindex all legs at one terminal by a single register. -/
def alphabet (G : E → V × V) (d : E → ℕ+) (s : V) :
    Labels (Pi.mulSingle s (dim G d s)) ≃ Legs G d s :=
  Fintype.equivOfCardEq (by
    unfold Legs
    rw [card_labels, card_labels]
    simp [dim])

/-- Simply regrouping terminal indices into two large registers is
also an instance of attaching terminal matrices. -/
theorem as_contract (T : Tensors G d R) (hst : s ≠ t) :
    ∃ F : Entries d (Pi.mulSingle s (dim G d s)) (Pi.mulSingle t (dim G d t)) R,
      Incident G F ∧ (contract F).rank = (openMatrix T s t).rank := by
  classical
  let L : Matrix (Legs G d s) (Labels (Pi.mulSingle s (dim G d s))) R :=
    Matrix.of fun u x ↦ if alphabet G d s x = u then 1 else 0
  let U : Matrix (Labels (Pi.mulSingle t (dim G d t))) (Legs G d t) R :=
    Matrix.of fun y u ↦ if alphabet G d t y = u then 1 else 0
  refine ⟨_, attach_incident T s t L U, ?_⟩
  have h : U * openMatrix T s t * L =
      (openMatrix T s t).submatrix (alphabet G d t) (alphabet G d s) := by
    ext y x
    simp [U, L, Matrix.mul_apply, mul_ite, ite_mul]
  rw [contract_attach T hst, h, rank_submatrix]

/-- Cut bound for the open matrix, before any terminal processing. -/
theorem rank_le (T : Tensors G d R) (hst : s ≠ t) :
    (openMatrix T s t).rank ≤ (minCut G d hst).val := by
  obtain ⟨F, hi, he⟩ := as_contract T hst
  obtain ⟨S, hs, ht, hS⟩ := (minCut_spec G d hst).1
  simpa [he, hS, hs, ht] using hi.rank_le S

end OpenMatrix

/-- A permutation support with auxiliary terminal legs certifies
an open matrix of rank at least the transmitted dimension. -/
theorem Permutes.openRank {m : ℕ+} (R : Type) [Field R] [CharZero R] (hst : s ≠ t)
    (hp : Permutes G d (Pi.mulSingle s m) (Pi.mulSingle t m)) :
    ∃ T : Tensors G d R, (∀ v u, T v u = 0 ∨ T v u = 1) ∧
      m.val ≤ (openMatrix T s t).rank := by
  obtain ⟨P, hi, f, hf⟩ := hp
  have hr := rank_of_support (contract (indicator R P)) f fun x y ↦
    (contract_ne_zero R P x y).trans (hf x y)
  refine ⟨_, ?_, le_trans ?_ (OpenMatrix.rank_ge hst (hi.indicator R))⟩
  · intro v u
    unfold OpenMatrix.underlying indicator
    split <;> simp
  rw [hr, card_labels]
  simp

/-- The entire minimum cut is attained by independent zero-one tensors
for every sufficiently large common multiplier, over any field of
characteristic zero. The matrix has all the original terminal legs open. -/
theorem eventually_openRank (R : Type) [Field R] [CharZero R]
    (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, ∃ T : Tensors G (scale d k) R,
      (∀ v u, T v u = 0 ∨ T v u = 1) ∧
      (openMatrix T s t).rank = (minCut G (scale d k) hst).val := by
  filter_upwards [eventually_permutes_minCut G d hst] with k hk
  obtain ⟨T, hT, hr⟩ := hk.openRank R hst
  exact ⟨T, hT, le_antisymm (OpenMatrix.rank_le T hst) hr⟩

/-- **Uniform multiplier max-flow/min-cut.** For a finite undirected
network with independent complex tensors the greatest rank of the open
matrix equals the minimum product of crossing capacities at every large
multiplier. Compare Cui, Ji, Yu and Zeng, arXiv:1602.00401, Conjecture 11. -/
theorem eventually_maxFlow_minCut (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, IsGreatest (ranks ℂ G (scale d k) s t)
      (minCut G (scale d k) hst).val := by
  filter_upwards [eventually_openRank ℂ G d hst] with k hk
  obtain ⟨T, _, hr⟩ := hk
  refine ⟨⟨T, hr⟩, ?_⟩
  rintro _ ⟨U, rfl⟩
  exact OpenMatrix.rank_le U hst

end DimensionFlow
