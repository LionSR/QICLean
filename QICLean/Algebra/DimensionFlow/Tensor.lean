/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Support
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor contractions at a uniform multiplier

Allow an independent scalar-valued tensor at each vertex, with a
single index of the prescribed dimension on every edge. Over any
field of characteristic zero a permutation support gives a full-rank
contraction, with zero-one entries in every local tensor.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix

namespace DimensionFlow

variable {V E R : Type} {G : E → V × V} {d : E → ℕ+}
  {A B : V → ℕ+} {a b : V → ℕ}

/-- Total number of basis indices in a profile. -/
theorem card_labels {I : Type} [Fintype I] [DecidableEq I] (A : I → ℕ+) :
    Fintype.card (Labels A) = (∏ v, A v).val := by
  let e := (Register.pi A).toEquiv.trans (Equiv.piCongrRight fun v ↦ Register.equivFin (A v))
  exact (Fintype.card_congr e).symm.trans (Register.card _)

variable [Fintype E] [DecidableEq E] [Fintype V]

/-- Contract all internal indices, leaving one group of input indices
and one group of output indices free. -/
def contract [CommSemiring R] (F : Entries d A B R) : Matrix (Labels B) (Labels A) R :=
  Matrix.of fun y x ↦ ∑ l, ∏ v, F v (x v) (y v) l

/-- Exact realization of a square nonsingular matrix. -/
def FullRank (R : Type) [Field R] (G : E → V × V) (d : E → ℕ+) (A B : V → ℕ+) : Prop :=
  ∃ F : Entries d A B R, Incident G F ∧
    (contract F).rank = (∏ v, A v).val ∧ (contract F).rank = (∏ v, B v).val

open Classical in
/-- Interpret a local predicate by its zero-one indicator. -/
def indicator (R : Type) [Zero R] [One R] (P : Entries d A B Prop) : Entries d A B R :=
  fun v x y l ↦ if P v x y l then 1 else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Incident.indicator (R : Type) [Zero R] [One R] {P : Entries d A B Prop}
    (hp : Incident G P) : Incident G (DimensionFlow.indicator R P) := by
  intro v x y l l' he
  classical
  exact congrArg (fun p : Prop ↦ if p then (1 : R) else 0) (hp v x y l l' he)

open Classical in
/-- Integer multiplicities arise from all compatible edge labellings. -/
theorem contract_indicator (R : Type) [CommSemiring R] (P : Entries d A B Prop)
    (x : Labels A) (y : Labels B) :
    contract (indicator R P) y x =
      ((univ.filter fun l ↦ ∀ v, P v (x v) (y v) l).card : R) := by
  simp only [contract, of_apply, indicator, prod_boole, mem_univ, forall_const, sum_boole]

/-- There is no destructive interference over a field of characteristic zero. -/
theorem contract_ne_zero (R : Type) [Field R] [CharZero R] (P : Entries d A B Prop)
    (x : Labels A) (y : Labels B) :
    contract (indicator R P) y x ≠ 0 ↔ ∃ l, ∀ v, P v (x v) (y v) l := by
  classical
  rw [contract_indicator, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos, filter_nonempty_iff]
  simp only [mem_univ, true_and]

omit [Fintype E] [DecidableEq E] [Fintype V] in
theorem rank_of_support {X Y : Type} [Fintype X] [Field R] (M : Matrix Y X R)
    (f : X ≃ Y) (h : ∀ x y, M y x ≠ 0 ↔ f x = y) :
    M.rank = Fintype.card X := by
  classical
  let w := fun x ↦ M (f x) x
  have he : M.submatrix f (Equiv.refl X) = diagonal w := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [w]
    have hn : M (f i) j = 0 := by
      by_contra hne
      exact hij (f.injective ((h _ _).mp hne).symm)
    simp [hij, hn]
  rw [← M.rank_submatrix f (Equiv.refl X), he]
  apply rank_of_det_ne_zero
  rw [det_diagonal]
  exact prod_ne_zero_iff.mpr fun x _ ↦ (h x _).mpr rfl

/-- An independent choice of zero-one tensors realizes the full
square rank over every field of characteristic zero. -/
theorem Permutes.fullRank (R : Type) [Field R] [CharZero R] (hp : Permutes G d A B) :
    FullRank R G d A B := by
  classical
  obtain ⟨P, hi, f, hf⟩ := hp
  have hr := rank_of_support (contract (indicator R P)) f fun x y ↦
    (contract_ne_zero R P x y).trans (hf x y)
  exact ⟨_, hi.indicator R, hr.trans (card_labels A),
    hr.trans ((Fintype.card_congr f).trans (card_labels B))⟩

theorem eventually_fullRank (R : Type) [Field R] [CharZero R] [DecidableEq V]
    (hf : ∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k) (profile A a k) (profile B b k)) :
    ∀ᶠ k : ℕ+ in atTop, FullRank R G (scale d k) (profile A a k) (profile B b k) :=
  (eventually_permutes hf).mono fun _ h ↦ h.fullRank R

end DimensionFlow
