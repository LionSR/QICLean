/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.ZModTwo
public import QICLean.Algebra.Kronecker.PiKronecker
import Mathlib.Tactic.LinearCombination

/-!
# Pauli strings

The basis vectors of a finite family of qubits are the functions `σ : V → ZMod 2`. For
`a, b : V → ZMod 2` the Pauli string `X^a Z^b` is the matrix that multiplies the basis vector `τ`
by the sign `(-1)^{b·τ}` and then adds `a`. The product of two Pauli strings is a Pauli string up to
the sign that records whether they commute, every Pauli string other than the identity has trace
zero, and the Pauli strings span all matrices.

## Main definitions

* `Matrix.bitSign` — the sign `(-1)^x` of a bit.
* `Matrix.pauliString` — the Pauli string `X^a Z^b`.

## Main results

* `Matrix.pauliString_eq_piKronecker` — a Pauli string is a product over the qubits.
* `Matrix.pauliString_mul`, `Matrix.pauliString_mul_comm` — products and commutation signs.
* `Matrix.trace_pauliString` — traces.
* `Matrix.sum_trace_mul_pauliString` — the expansion of a matrix in Pauli strings.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:stabilizer`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- The sign `(-1)^x` of a bit `x`. -/
def bitSign (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

@[simp] theorem bitSign_zero : bitSign 0 = 1 := rfl

@[simp] theorem bitSign_one : bitSign 1 = -1 := by simp [bitSign]

theorem bitSign_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;> rcases ZMod.eq_zero_or_one y with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

@[simp] theorem bitSign_mul_self (x : ZMod 2) : bitSign x * bitSign x = 1 := by
  rw [← bitSign_add, CharTwo.add_self_eq_zero, bitSign_zero]

@[simp] theorem star_bitSign (x : ZMod 2) : star (bitSign x) = bitSign x := by
  unfold bitSign; split_ifs <;> simp

theorem bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]

end Matrix

namespace QuantumInfo

/-- The sign `(-1)^b` of a bit given as a Boolean. -/
def zSign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem zSign_false : zSign false = 1 := rfl
@[simp] theorem zSign_true : zSign true = -1 := rfl

theorem zSign_xor (a b : Bool) : zSign (xor a b) = zSign a * zSign b := by
  cases a <;> cases b <;> simp [zSign]

theorem zSign_mul_self (a : Bool) : zSign a * zSign a = 1 := by
  cases a <;> simp [zSign]

@[simp] theorem star_zSign (a : Bool) : star (zSign a) = zSign a := by
  cases a <;> simp [zSign]

end QuantumInfo

namespace Matrix

variable {V : Type*} [Fintype V]

/-- **The Pauli string** `X^a Z^b` on the qubits `V`, the matrix with
`X^a Z^b |τ⟩ = (-1)^{b·τ} |τ + a⟩`. -/
def pauliString (a b : V → ZMod 2) : Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  of fun σ τ ↦ if σ = τ + a then bitSign (b ⬝ᵥ τ) else 0

theorem pauliString_apply (a b σ τ : V → ZMod 2) :
    pauliString a b σ τ = if σ = τ + a then bitSign (b ⬝ᵥ τ) else 0 := rfl

/-- **A Pauli string is a product over the qubits**: the factor at `v` is `X^{a v} Z^{b v}` with
`X` the flip and `Z` the diagonal matrix of signs. -/
theorem pauliString_eq_piKronecker (a b : V → ZMod 2) :
    pauliString a b = piKronecker fun v ↦
      (of fun s t : ZMod 2 ↦ if s = t + a v then bitSign (b v * t) else 0) := by
  ext σ τ
  rw [pauliString_apply, piKronecker_apply]
  simp only [of_apply, dotProduct, bitSign_sum]
  split_ifs with h
  · exact Finset.prod_congr rfl fun v _ ↦ by simp [h]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)).symm

@[simp] theorem pauliString_zero : pauliString (0 : V → ZMod 2) 0 = 1 := by
  ext σ τ
  simp [pauliString_apply, Matrix.one_apply]

/-- The product of two Pauli strings is a Pauli string up to a sign. -/
theorem pauliString_mul [DecidableEq V] (a b a' b' : V → ZMod 2) :
    pauliString a b * pauliString a' b' =
      bitSign (b ⬝ᵥ a') • pauliString (a + a') (b + b') := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ + a')]
  · simp only [pauliString_apply, Matrix.smul_apply, smul_eq_mul, ite_true, dotProduct_add,
      add_dotProduct, bitSign_add, add_assoc, add_comm a' a]
    split_ifs <;> ring
  · intro ρ _ hρ
    rw [pauliString_apply a', ite_eq_right hρ, mul_zero]
  · simp

/-- Two Pauli strings commute up to a sign. -/
theorem pauliString_mul_comm [DecidableEq V] (a b a' b' : V → ZMod 2) :
    pauliString a b * pauliString a' b' =
      bitSign (a ⬝ᵥ b' + b ⬝ᵥ a') • (pauliString a' b' * pauliString a b) := by
  rw [pauliString_mul, pauliString_mul, smul_smul, add_comm a', add_comm b', bitSign_add,
    dotProduct_comm b' a, mul_right_comm, bitSign_mul_self, one_mul]

/-- Two Pauli strings commute when the symplectic product of their labels vanishes. -/
theorem commute_pauliString [DecidableEq V] {a b a' b' : V → ZMod 2} (h : a ⬝ᵥ b' + b ⬝ᵥ a' = 0) :
    Commute (pauliString a b) (pauliString a' b') := by
  rw [Commute, SemiconjBy, pauliString_mul_comm, h, bitSign_zero, one_smul]

theorem conjTranspose_pauliString (a b : V → ZMod 2) :
    (pauliString a b)ᴴ = bitSign (a ⬝ᵥ b) • pauliString a b := by
  ext σ τ
  have h : τ = σ + a ↔ σ = τ + a := by
    constructor <;> rintro rfl <;> rw [add_assoc, ZModModule.add_self, add_zero]
  simp only [conjTranspose_apply, pauliString_apply, Matrix.smul_apply, smul_eq_mul, h,
    apply_ite star, star_bitSign, star_zero]
  split_ifs with h1
  · rw [h1, dotProduct_add, bitSign_add, dotProduct_comm a b, mul_comm]
  · simp

/-- The signs `(-1)^{b·τ}` sum to zero unless `b = 0`. -/
theorem sum_bitSign_dotProduct (b : V → ZMod 2) [Fintype (V → ZMod 2)] [Decidable (b = 0)] :
    ∑ τ : V → ZMod 2, bitSign (b ⬝ᵥ τ) = if b = 0 then 2 ^ Fintype.card V else 0 := by
  classical
  obtain rfl : ‹Fintype (V → ZMod 2)› = Pi.instFintype := Subsingleton.elim _ _
  split_ifs with h
  · simp [h, ZMod.card]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    have hv1 : b v = 1 := by
      generalize b v = x at hv; fin_cases x
      · exact absurd rfl hv
      · rfl
    have h1 := Equiv.sum_comp (Equiv.addRight (Pi.single v (1 : ZMod 2)))
      fun τ : V → ZMod 2 ↦ bitSign (b ⬝ᵥ τ)
    simp only [Equiv.coe_addRight, dotProduct_add, bitSign_add, dotProduct_single, hv1, mul_one,
      bitSign_one, mul_neg, Finset.sum_neg_distrib] at h1
    linear_combination (-1 / 2 : ℂ) * h1

variable [DecidableEq V]

/-- **The trace of a Pauli string** vanishes unless the string is the identity. -/
theorem trace_pauliString (a b : V → ZMod 2) :
    (pauliString a b).trace = if a = 0 ∧ b = 0 then 2 ^ Fintype.card V else 0 := by
  simp only [trace, diag_apply, pauliString_apply, left_eq_add]
  by_cases ha : a = 0 <;> simp [ha, sum_bitSign_dotProduct]

/-- **The expansion of a matrix in Pauli strings.** -/
theorem sum_trace_mul_pauliString (A : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) :
    ∑ a, ∑ b, ((pauliString a b)ᴴ * A).trace • pauliString a b = (2 : ℂ) ^ Fintype.card V • A := by
  ext σ τ
  have h (a b : V → ZMod 2) : ((pauliString a b)ᴴ * A).trace =
      ∑ ρ, bitSign (b ⬝ᵥ ρ) * A (ρ + a) ρ := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, pauliString_apply,
      apply_ite star, star_bitSign, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h, pauliString_apply]
  rw [Finset.sum_eq_single (τ + σ)]
  · have h1 : σ = τ + (τ + σ) := by rw [← add_assoc, ZModModule.add_self, zero_add]
    simp only [← h1, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single τ]
    · simp only [← h1, mul_right_comm _ (A σ τ), bitSign_mul_self, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · intro ρ _ hρ
      have h2 : ρ + τ ≠ 0 := fun h ↦ hρ (by
        rw [← add_zero ρ, ← ZModModule.add_self τ, ← add_assoc, h, zero_add])
      have h3 := sum_bitSign_dotProduct (ρ + τ)
      rw [ite_eq_right h2] at h3
      calc _ = A (ρ + (τ + σ)) ρ * ∑ b : V → ZMod 2, bitSign ((ρ + τ) ⬝ᵥ b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [add_dotProduct, bitSign_add, dotProduct_comm ρ, dotProduct_comm τ]; ring
        _ = 0 := by rw [h3, mul_zero]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact ha (by rw [← add_assoc, ZModModule.add_self, zero_add])
  · simp

end Matrix
