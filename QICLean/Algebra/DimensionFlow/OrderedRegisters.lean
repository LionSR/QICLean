/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ordered alphabets for reversible wires

Give each register a product order, with one chain of size `p` for
each prime factor `p` counted with multiplicity. Then every regrouping
of a finite family of factors of the same total dimension can be made
by an order isomorphism. This ensures that feeding some of the wires
back into the input leaves a reversible relation on the other wires.
-/

@[expose] public section

noncomputable section

namespace DimensionFlow

open Finset

/-- An ordered alphabet for a positive integer dimension. The factor
at `p = 0` has empty domain. Using `p - 1 + 1` gives every chain a bottom. -/
abbrev Register (n : ℕ+) := (p : ℕ) → Fin (n.val.factorization p) → Fin (p - 1 + 1)

namespace Register

variable (n m : ℕ+)

/-- Separate coordinates according to the prime multiplicities of the factors. -/
def splitIndex (p : ℕ) :
    Fin (n.val.factorization p) ⊕ Fin (m.val.factorization p) ≃
      Fin ((n * m).val.factorization p) :=
  Fintype.equivOfCardEq (by simp [Nat.factorization_mul n.ne_zero m.ne_zero])

/-- Splitting a register into two factors preserves the order. -/
def mul : Register (n * m) ≃o Register n × Register m where
  toFun x := (fun p i ↦ x p (splitIndex n m p (.inl i)),
    fun p j ↦ x p (splitIndex n m p (.inr j)))
  invFun y p k := Sum.elim (y.1 p) (y.2 p) ((splitIndex n m p).symm k)
  left_inv x := by
    funext p k
    obtain ⟨i, rfl⟩ := (splitIndex n m p).surjective k
    dsimp only
    erw [(splitIndex n m p).symm_apply_apply]
    cases i <;> rfl
  right_inv y := by
    apply Prod.ext <;> funext p i <;> dsimp only <;>
      erw [(splitIndex n m p).symm_apply_apply] <;> rfl
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨h₁, h₂⟩ p k
      obtain ⟨i, rfl⟩ := (splitIndex n m p).surjective k
      cases i with
      | inl i => exact h₁ p i
      | inr i => exact h₂ p i
    · intro h
      exact ⟨fun p i ↦ h p _, fun p i ↦ h p _⟩

private theorem one_unique : Subsingleton (Register 1) := by
  apply Subsingleton.intro
  intro x y
  funext p i
  have hi := i.isLt
  simp at hi

private def primeValue (hp : n.val.Prime) (x : Register n) : Fin n :=
  Fin.cast (Nat.sub_add_cancel hp.pos) (x n ⟨0, hp.factorization_self.symm ▸ Nat.zero_lt_one⟩)

private theorem primeEquiv (hp : n.val.Prime) : Nonempty (Register n ≃ Fin n) := by
  refine ⟨Equiv.ofBijective (primeValue n hp) ⟨?_, ?_⟩⟩
  · intro x y hxy
    funext p i
    by_cases he : n.val = p
    · subst p
      have hi : i = ⟨0, by simp [hp]⟩ := Fin.ext (by
        have h := i.isLt.trans_le hp.factorization_self.le
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
      rw [hi]
      exact Fin.ext (congrArg (@Fin.val n.val) hxy)
    have hi := i.isLt
    simp [hp.factorization, he] at hi
  intro y
  refine ⟨fun p _ ↦ if h : n.val = p then Fin.cast (by rw [← h, Nat.sub_add_cancel hp.pos]) y
    else 0, ?_⟩
  simp [primeValue]

theorem existsEquivNat (k : ℕ) (hk : 0 < k) :
    Nonempty (Register ⟨k, hk⟩ ≃ Fin k) := by
  induction k using Nat.recOnMul with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | one =>
    let _ : Unique (Register ⟨1, hk⟩) := ⟨⟨fun _ _ ↦ 0⟩, fun _ ↦ one_unique.allEq _ _⟩
    exact ⟨Equiv.ofUnique _ _⟩
  | prime p hp => exact primeEquiv ⟨p, hk⟩ hp
  | mul a b ha hb =>
    have ha' := Nat.pos_of_mul_pos_right hk
    have hb' := Nat.pos_of_mul_pos_left hk
    obtain ⟨x⟩ := ha ha'
    obtain ⟨y⟩ := hb hb'
    exact ⟨(mul ⟨a, ha'⟩ ⟨b, hb'⟩).toEquiv.trans ((x.prodCongr y).trans finProdFinEquiv)⟩

/-- Forget the order to identify the basis labels. -/
def equivFin : Register n ≃ Fin n := (existsEquivNat n n.pos).some

instance : Fintype (Register n) := Fintype.ofEquiv _ (equivFin n).symm

@[simp] theorem card : Fintype.card (Register n) = n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem prod_val (d : ι → ℕ+) (s : Finset ι) :
    (∏ i ∈ s, d i).val = ∏ i ∈ s, (d i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, PNat.mul_coe, ih]

/-- Prime coordinates of a product are the disjoint union of the
coordinates of all its factors. -/
def piIndex (d : ι → ℕ+) (p : ℕ) :
    (Σ i, Fin ((d i).val.factorization p)) ≃ Fin ((∏ i, d i).val.factorization p) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma, Fintype.card_fin, prod_val, Nat.factorization_prod_apply]
    · simp
    exact fun i _ ↦ (d i).ne_zero)

/-- Regroup a family of registers by a single finite order isomorphism. -/
def pi (d : ι → ℕ+) : Register (∏ i, d i) ≃o ((i : ι) → Register (d i)) where
  toFun x i p j := x p (piIndex d p ⟨i, j⟩)
  invFun y p k := y ((piIndex d p).symm k).1 p ((piIndex d p).symm k).2
  left_inv x := by
    funext p k
    dsimp only
    erw [(piIndex d p).apply_symm_apply]
  right_inv y := by
    funext i p j
    dsimp only
    erw [(piIndex d p).symm_apply_apply]
  map_rel_iff' := by
    intro x y
    constructor
    · intro h p k
      obtain ⟨⟨i, j⟩, rfl⟩ := (piIndex d p).surjective k
      exact h i p j
    exact fun h _ p _ ↦ h p _

end Register

end DimensionFlow
