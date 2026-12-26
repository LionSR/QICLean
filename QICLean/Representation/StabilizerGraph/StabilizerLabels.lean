/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.SymplecticNormalForm
public import QICLean.Representation.StabilizerPolytope.StabilizerState

/-!
# The stabilizer labels of a stabilizer state

The Pauli strings `X^a Z^b` having a nonzero vector `ψ` as an eigenvector form a group up to signs:
their labels `(a, b)` form a subgroup, on which the symplectic product vanishes since two Pauli
strings with a common eigenvector commute. For a stabilizer state (`IsStabilizerState`: a unit
vector that is an eigenvector of `2^{|V|}` Pauli strings) this subgroup has `2^{|V|}` elements.

## Main definitions

* `StabilizerGraph.eigenLabels` — the subgroup of labels of the Pauli strings with `ψ` as an
  eigenvector.

## Main results

* `StabilizerGraph.symp_eq_zero_of_mem` — the symplectic product vanishes on it.
* `StabilizerGraph.natCard_eigenLabels` — a stabilizer state has `2^{|V|}` labels.
-/

@[expose] public section

open Finset Matrix StabilizerPolytope
open scoped BigOperators

namespace StabilizerGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `X^a Z^b` has `ψ` as an eigenvector. -/
def IsEigen (ψ : (V → ZMod 2) → ℂ) (x : (V → ZMod 2) × (V → ZMod 2)) : Prop :=
  ∃ z : ℂ, pauliString x.fst x.snd *ᵥ ψ = z • ψ

theorem bitSign_mul_bitSign (x : ZMod 2) : bitSign x * bitSign x = 1 := bitSign_mul_self x

theorem isEigen_add {ψ : (V → ZMod 2) → ℂ} {x y : (V → ZMod 2) × (V → ZMod 2)}
    (hx : IsEigen ψ x) (hy : IsEigen ψ y) : IsEigen ψ (x + y) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hy
  refine ⟨bitSign (x.snd ⬝ᵥ y.fst) * (z * w), ?_⟩
  have h := pauliString_mul x.fst x.snd y.fst y.snd
  have h' : pauliString (x + y).fst (x + y).snd =
      bitSign (x.snd ⬝ᵥ y.fst) • (pauliString x.fst x.snd * pauliString y.fst y.snd) := by
    rw [h, smul_smul, bitSign_mul_bitSign, one_smul]; rfl
  rw [h', smul_mulVec, ← mulVec_mulVec, hw, mulVec_smul, hz, smul_smul, smul_smul]
  congr 1; ring

/-- The labels of the Pauli strings with `ψ` as an eigenvector. -/
def eigenLabels (ψ : (V → ZMod 2) → ℂ) : AddSubgroup ((V → ZMod 2) × (V → ZMod 2)) where
  carrier := {x | IsEigen ψ x}
  add_mem' hx hy := isEigen_add hx hy
  zero_mem' := ⟨1, by simp [pauliString_zero]⟩
  neg_mem' {x} hx := by
    have : -x = x := by ext v <;> simp [ZMod.neg_eq_self_mod_two]
    change IsEigen ψ (-x); rw [this]; exact hx

theorem mem_eigenLabels {ψ : (V → ZMod 2) → ℂ} {x : (V → ZMod 2) × (V → ZMod 2)} :
    x ∈ eigenLabels ψ ↔ IsEigen ψ x := Iff.rfl

/-- **Pauli strings with a common eigenvector commute:** the symplectic product of two labels of
`ψ ≠ 0` vanishes. -/
theorem symp_eq_zero_of_mem {ψ : (V → ZMod 2) → ℂ} (hψ : ψ ≠ 0)
    {x y : (V → ZMod 2) × (V → ZMod 2)} (hx : x ∈ eigenLabels ψ) (hy : y ∈ eigenLabels ψ) :
    symp x y = 0 := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hy
  -- the eigenvalues do not vanish, since a Pauli string squares to `±1`
  have hne (a b : V → ZMod 2) (u : ℂ) (hu : pauliString a b *ᵥ ψ = u • ψ) : u ≠ 0 := by
    rintro rfl
    have h2 := congrArg (pauliString a b *ᵥ ·) hu
    simp only [zero_smul, mulVec_zero, mulVec_mulVec, pauliString_mul, smul_mulVec] at h2
    rw [show a + a = 0 from funext fun v ↦ CharTwo.add_self_eq_zero (a v),
      show b + b = 0 from funext fun v ↦ CharTwo.add_self_eq_zero (b v), pauliString_zero,
      one_mulVec] at h2
    exact hψ ((smul_eq_zero.mp h2).resolve_left (by unfold bitSign; split_ifs <;> norm_num))
  have hc := pauliString_mul_comm x.fst x.snd y.fst y.snd
  have h := congrArg (· *ᵥ ψ) hc
  simp only [← mulVec_mulVec, hw, hz, mulVec_smul, smul_mulVec, smul_smul] at h
  -- `z w ψ = ±(w z) ψ`
  obtain ⟨σ, hσ⟩ : ∃ σ, ψ σ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  have hσ' := congrFun h σ
  simp only [Pi.smul_apply, smul_eq_mul] at hσ'
  have hzw : z * w ≠ 0 := mul_ne_zero (hne _ _ _ hz) (hne _ _ _ hw)
  have hs : bitSign (x.fst ⬝ᵥ y.snd + x.snd ⬝ᵥ y.fst) = 1 := by
    have : (w * z) * ψ σ = bitSign (x.fst ⬝ᵥ y.snd + x.snd ⬝ᵥ y.fst) * (z * w) * ψ σ := by
      rw [hσ']
    rw [mul_comm w z] at this
    have := mul_right_cancel₀ hσ this
    have := mul_right_cancel₀ hzw (this.symm.trans (one_mul _).symm)
    exact this
  have h2 (t : ZMod 2) : bitSign t = 1 → t = 0 := by
    unfold bitSign
    split_ifs with ht
    · exact fun _ ↦ ht
    · intro h; norm_num at h
  exact h2 _ hs

/-- The labels of a stabilizer state number `2^{|V|}`. -/
theorem natCard_eigenLabels {ψ : (V → ZMod 2) → ℂ} (hψ : IsStabilizerState ψ) :
    Nat.card (eigenLabels ψ) = 2 ^ Fintype.card V := by
  rw [← hψ.2]
  exact Nat.card_coe_set_eq _

theorem ne_zero_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ} (hψ : IsStabilizerState ψ) :
    ψ ≠ 0 := by
  rintro rfl
  simpa using hψ.1

end StabilizerGraph
