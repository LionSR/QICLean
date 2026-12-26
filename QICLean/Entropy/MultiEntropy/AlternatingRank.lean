/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.BinaryGaussSum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Symmetric binary matrices with zero diagonal have even rank

The proof is by a Gauss sum: the quadratic function `Σ_{i<j} A_{ij} x_i x_j`, corrected by a linear
function so that it vanishes on the kernel of `A`, has the Gauss sum `G` with
`G² = 2^n · 2^{n - rank A}`. A square of an integer that is a power of two is an even power.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace AlternatingRank

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An integer whose square is a power of two is an even power of two. -/
theorem even_of_sq_eq_two_pow {z : ℤ} {e : ℕ} (h : z ^ 2 = 2 ^ e) : Even e := by
  have h1 : z.natAbs ^ 2 = 2 ^ e := by
    have : ((z.natAbs ^ 2 : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, h]; push_cast; rfl
    exact_mod_cast this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Dvd.intro _ (by rw [← sq]; exact h1) : z.natAbs ∣ 2 ^ e)
  rw [hk, ← pow_mul] at h1
  exact ⟨k, by rw [← Nat.pow_right_injective le_rfl h1]; ring⟩

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The quadratic function `Σ_{i<j} A_{ij} x_i x_j`. -/
def upperForm (A : Matrix V V (ZMod 2)) (x : V → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j then A i j * x i * x j else 0

theorem upperForm_add (A : Matrix V V (ZMod 2)) (hA : Aᵀ = A) (hd : ∀ i, A i i = 0)
    (x y : V → ZMod 2) :
    upperForm A (x + y) = upperForm A x + upperForm A y + x ⬝ᵥ (A *ᵥ y) := by
  have hsplit : x ⬝ᵥ (A *ᵥ y) = (∑ i, ∑ j, if i < j then A i j * x i * y j else 0) +
      ∑ i, ∑ j, if i < j then A i j * y i * x j else 0 := by
    have e2 : (∑ i, ∑ j, if i < j then A i j * y i * x j else 0) =
        ∑ i, ∑ j, if j < i then A i j * x i * y j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have : A j i = A i j := by rw [← transpose_apply A i j, hA]
      split_ifs <;> simp [this]; ring
    rw [e2, ← Finset.sum_add_distrib]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]; ring
    · simp [hd]
    · simp [h, h.not_gt]; ring
  rw [hsplit, upperForm, upperForm, upperForm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [Pi.add_apply]; ring
  · simp

set_option linter.unusedFintypeInType false in
private theorem even_rank_aux (A : Matrix V V (ZMod 2)) (hA : Aᵀ = A) (hd : ∀ i, A i i = 0) :
    Even A.rank := by
  classical
  set K := LinearMap.ker A.mulVecLin
  have hadd (y z : V → ZMod 2) (hz : A *ᵥ z = 0) :
      upperForm A (y + z) = upperForm A y + upperForm A z := by
    rw [upperForm_add A hA hd, hz, dotProduct_zero, add_zero]
  have hsmul (c : ZMod 2) (y : V → ZMod 2) : upperForm A (c • y) = c * upperForm A y := by
    have h2 : c = 0 ∨ c = 1 := by revert c; decide
    rcases h2 with rfl | rfl
    · simp [upperForm]
    · simp
  let φ : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ upperForm A y.val
      map_add' := fun y z ↦ hadd _ _ (LinearMap.mem_ker.mp z.property)
      map_smul' := fun c y ↦ hsmul c y.val }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend φ
  set Q : (V → ZMod 2) → ZMod 2 := fun x ↦ upperForm A x + ℓ x
  have hpolar (x y : V → ZMod 2) : BinaryGaussSum.polar Q x y = x ⬝ᵥ (A *ᵥ y) := by
    simp only [BinaryGaussSum.polar, Q, upperForm_add A hA hd, map_add]
    ring
  have hQ (x y z : V → ZMod 2) : BinaryGaussSum.polar Q x (y + z) =
      BinaryGaussSum.polar Q x y + BinaryGaussSum.polar Q x z := by
    simp only [hpolar, mulVec_add, dotProduct_add]
  have hrad (y : V → ZMod 2) : y ∈ BinaryGaussSum.radical Q ↔ A *ᵥ y = 0 := by
    rw [BinaryGaussSum.mem_radical_iff]
    simp only [hpolar]
    constructor
    · intro h
      funext i
      simpa using h (Pi.single i 1)
    · intro h x
      rw [h, dotProduct_zero]
  have hQrad : ∀ z ∈ BinaryGaussSum.radical Q, Q z = 0 := by
    intro z hz
    have hzK : z ∈ K := LinearMap.mem_ker.mpr ((hrad z).mp hz)
    have := congrArg (fun f : K →ₗ[ZMod 2] ZMod 2 ↦ f ⟨z, hzK⟩) hℓ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    change upperForm A z + ℓ z = 0
    rw [this]
    exact CharTwo.add_self_eq_zero _
  have hsq := BinaryGaussSum.sq_sum_sgn hQ
  rw [BinaryGaussSum.sum_radical_sgn hQ, ite_eq_left_iff.mpr (fun h ↦ absurd hQrad h)] at hsq
  have hcard : (BinaryGaussSum.radical Q).card = 2 ^ (Fintype.card V - A.rank) := by
    have e : {y // y ∈ BinaryGaussSum.radical Q} ≃ K :=
      { toFun := fun y ↦ ⟨y.val, LinearMap.mem_ker.mpr ((hrad y.val).mp y.property)⟩
        invFun := fun w ↦ ⟨w.val, (hrad w.val).mpr (LinearMap.mem_ker.mp w.property)⟩
        left_inv := fun y ↦ rfl
        right_inv := fun w ↦ rfl }
    rw [← Nat.card_eq_finsetCard, Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
    congr 1
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h
    change A.rank + Module.finrank (ZMod 2) K = Fintype.card V at h
    omega
  have hle : A.rank ≤ Fintype.card V := Matrix.rank_le_card_width A
  rw [hcard, Fintype.card_fun, ZMod.card] at hsq
  have h2 : (∑ x, BinaryGaussSum.sgn (Q x)) ^ 2 = 2 ^ (2 * Fintype.card V - A.rank) := by
    rw [hsq]; push_cast; rw [← pow_add]; congr 1; omega
  obtain ⟨t, ht⟩ := even_of_sq_eq_two_pow h2
  exact ⟨Fintype.card V - t, by omega⟩

omit [Fintype V] [LinearOrder V] in
/-- **A symmetric binary matrix with zero diagonal has even rank.** -/
theorem even_rank {W : Type*} [Finite W] [LinearOrder W] (A : Matrix W W (ZMod 2))
    (hA : Aᵀ = A) (hd : ∀ i, A i i = 0) : Even A.rank := by
  have := Fintype.ofFinite W
  exact even_rank_aux A hA hd

end AlternatingRank
