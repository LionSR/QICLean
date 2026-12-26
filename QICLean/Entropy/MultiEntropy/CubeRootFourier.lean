/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixRankBaseChange
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two

/-!
# Fourier analysis on `(ZMod 3)^m` in characteristic two

Let `K` be a field of characteristic two with a primitive cube root of unity `ω`. The characters
`χ_k(ρ) = ω^{k·ρ}` of `Γ = (ZMod 3)^m` are orthogonal, because `|Γ| = 3^m` is odd. A block matrix
on `V × Γ` whose blocks depend only on the difference of the copies is conjugated by the character
table to a block diagonal matrix, so its rank is the sum of the ranks of its Fourier blocks.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace CubeRootFourier

variable {K : Type*} [Field K] [CharP K 2] {ω : K}

/-- The power `ω^{a}` for `a : ZMod 3`. -/
def cpow (ω : K) (a : ZMod 3) : K := ω ^ a.val

omit [CharP K 2] in
theorem cpow_add (hω : ω ^ 3 = 1) (a b : ZMod 3) : cpow ω (a + b) = cpow ω a * cpow ω b := by
  unfold cpow
  rw [← pow_add, ← Nat.mod_add_div (a.val + b.val) 3, pow_add, pow_mul, hω, one_pow, mul_one,
    ZMod.val_add]

omit [CharP K 2] in
theorem cpow_zero : cpow ω 0 = 1 := by simp [cpow]

/-- The sum of `ω^{c t}` over `t : ZMod 3` is `1` if `c = 0` and `0` otherwise. -/
theorem sum_cpow_mul (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1) (c : ZMod 3) :
    ∑ t : ZMod 3, cpow ω (c * t) = if c = 0 then 1 else 0 := by
  have h2 : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
  have h3 : (3 : K) = 1 := by
    have : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination this
  have hs (f : ZMod 3 → K) : ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  rw [hs]
  have e (a : ZMod 3) (n : ℕ) (h : a.val = n) : cpow ω a = ω ^ n := by rw [cpow, h]
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases hc with rfl | rfl | rfl
  · rw [e _ 0 rfl, e _ 0 rfl, e _ 0 rfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    linear_combination h3
  · rw [e _ 0 rfl, e _ 1 rfl, e _ 2 rfl, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    linear_combination h2
  · rw [e _ 0 rfl, e _ 2 rfl, e _ 1 rfl, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    linear_combination h2

omit [CharP K 2] in
theorem cpow_sum {ι : Type*} (s : Finset ι) (hω : ω ^ 3 = 1) (a : ι → ZMod 3) :
    cpow ω (∑ i ∈ s, a i) = ∏ i ∈ s, cpow ω (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cpow_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, cpow_add hω, ih]

omit [CharP K 2] in
theorem cpow_neg_mul_cpow (hω : ω ^ 3 = 1) (a : ZMod 3) : cpow ω (-a) * cpow ω a = 1 := by
  rw [← cpow_add hω, neg_add_cancel, cpow_zero]

section Characters

variable {m : ℕ}

/-- The pairing `k·ρ` on `(ZMod 3)^m`. -/
def dot (k ρ : Fin m → ZMod 3) : ZMod 3 := ∑ i, k i * ρ i

/-- The character `χ_k(ρ) = ω^{k·ρ}`. -/
def chr (ω : K) (k ρ : Fin m → ZMod 3) : K := cpow ω (dot k ρ)

omit [CharP K 2] in
theorem chr_add (hω : ω ^ 3 = 1) (k ρ δ : Fin m → ZMod 3) :
    chr ω k (ρ + δ) = chr ω k ρ * chr ω k δ := by
  rw [chr, chr, chr, ← cpow_add hω]
  congr 1
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [CharP K 2] in
theorem chr_neg_mul_chr (hω : ω ^ 3 = 1) (k ρ : Fin m → ZMod 3) :
    chr ω (-k) ρ * chr ω k ρ = 1 := by
  rw [chr, chr, ← cpow_neg_mul_cpow hω (dot k ρ)]
  congr 2
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

omit [CharP K 2] in
theorem chr_comm (k ρ : Fin m → ZMod 3) : chr ω k ρ = chr ω ρ k := by
  simp only [chr, dot, mul_comm]

/-- **Orthogonality of the characters.** -/
theorem sum_chr (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1) (k : Fin m → ZMod 3) :
    ∑ ρ, chr ω k ρ = if k = 0 then 1 else 0 := by
  have h1 (ρ : Fin m → ZMod 3) : chr ω k ρ = ∏ i, cpow ω (k i * ρ i) := cpow_sum _ hω _
  simp only [h1]
  rw [← Fintype.prod_sum (fun i t ↦ cpow ω (k i * t))]
  simp only [sum_cpow_mul hω hω1]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

omit [CharP K 2] in
theorem chr_add_left (hω : ω ^ 3 = 1) (k k' ρ : Fin m → ZMod 3) :
    chr ω (k + k') ρ = chr ω k ρ * chr ω k' ρ := by
  rw [chr_comm, chr_add hω, chr_comm, chr_comm (k := k')]

omit [CharP K 2] in
theorem chr_neg_left (k ρ : Fin m → ZMod 3) : chr ω (-k) ρ = chr ω k (-ρ) := by
  simp only [chr, dot, Pi.neg_apply, neg_mul, mul_neg]

end Characters

omit [CharP K 2] in
private theorem rank_add_finrank_ker' {n : Type*} [Fintype n]
    (A : Matrix n n K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

omit [CharP K 2] in
/-- **The rank of a block diagonal matrix** is the sum of the ranks of the blocks. -/
theorem rank_blockDiagonal {V o : Type*} [Finite V] [Fintype o] [DecidableEq o]
    (M : o → Matrix V V K) : (blockDiagonal M).rank = ∑ k, (M k).rank := by
  have := Fintype.ofFinite V
  have hmul (x : V × o → K) (u : V) (k : o) :
      (blockDiagonal M *ᵥ x) (u, k) = (M k *ᵥ fun v ↦ x (v, k)) u := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk; simp [Ne.symm hk]
    · simp
  let e : LinearMap.ker (blockDiagonal M).mulVecLin ≃ₗ[K]
      ((k : o) → LinearMap.ker (M k).mulVecLin) :=
    { toFun := fun x k ↦ ⟨fun v ↦ x.val (v, k), by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        funext u
        rw [← hmul]
        exact congrFun ((LinearMap.mem_ker.mp x.property)) (u, k)⟩
      invFun := fun y ↦ ⟨fun p ↦ (y p.2).val p.1, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        funext ⟨u, k⟩
        rw [hmul]
        exact congrFun (LinearMap.mem_ker.mp (y k).property) u⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl
      left_inv := fun x ↦ rfl
      right_inv := fun y ↦ rfl }
  have hker := e.finrank_eq
  rw [Module.finrank_pi_fintype] at hker
  have h1 := rank_add_finrank_ker' (blockDiagonal M)
  have h2 (k : o) := rank_add_finrank_ker' (M k)
  rw [hker, Fintype.card_prod] at h1
  have h3 : ∑ k, ((M k).rank + Module.finrank K (LinearMap.ker (M k).mulVecLin)) =
      Fintype.card V * Fintype.card o := by
    simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib] at h3
  omega

section Circulant

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A block matrix on `V × (ZMod 3)^m` whose blocks depend on the difference of the copies. -/
def circ (c : V → V → (Fin m → ZMod 3) → K) :
    Matrix (V × (Fin m → ZMod 3)) (V × (Fin m → ZMod 3)) K :=
  fun p q ↦ c p.1 q.1 (q.2 - p.2)

/-- The Fourier block `Σ_δ c(δ) χ_{-k}(δ)`. -/
def fourierBlock (ω : K) (c : V → V → (Fin m → ZMod 3) → K) (k : Fin m → ZMod 3) :
    Matrix V V K :=
  fun u v ↦ ∑ δ, c u v δ * chr ω (-k) δ

/-- The character table, tensored with the identity on `V`. -/
def charTable (ω : K) : Matrix (V × (Fin m → ZMod 3)) (V × (Fin m → ZMod 3)) K :=
  fun p q ↦ if p.1 = q.1 then chr ω p.2 q.2 else 0

/-- Its inverse. -/
def charTableInv (ω : K) : Matrix (V × (Fin m → ZMod 3)) (V × (Fin m → ZMod 3)) K :=
  fun p q ↦ if p.1 = q.1 then chr ω (-q.2) p.2 else 0

theorem charTableInv_mul (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1) :
    charTableInv (V := V) (m := m) ω * charTable ω = 1 := by
  refine Matrix.ext fun p q ↦ ?_
  obtain ⟨u, ρ⟩ := p
  obtain ⟨v, ρ'⟩ := q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [charTableInv, charTable, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single u (fun w _ hw ↦ by simp [Ne.symm hw]) (by simp)]
  simp only [ite_true]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, Matrix.one_apply, Prod.mk.injEq, true_and]
    have h (k : Fin m → ZMod 3) : chr ω (-k) ρ * chr ω k ρ' = chr ω (ρ' - ρ) k := by
      rw [chr_neg_left, chr_comm, chr_comm (k := k), ← chr_add_left hω, chr_comm,
        neg_add_eq_sub, chr_comm]
    simp only [h, sum_chr hω hω1, sub_eq_zero, eq_comm]
  · simp [huv]

omit [CharP K 2] in
theorem charTable_mul_circ_apply (c : V → V → (Fin m → ZMod 3) → K) (u v : V)
    (k ρ' : Fin m → ZMod 3) :
    (charTable ω * circ c : Matrix (V × (Fin m → ZMod 3)) (V × (Fin m → ZMod 3)) K)
      (u, k) (v, ρ') =
      ∑ ρ, chr ω k ρ * c u v (ρ' - ρ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp [charTable, circ]
  · intro w _ hw
    exact Finset.sum_eq_zero fun ρ _ ↦ by simp [charTable, Ne.symm hw]
  · simp

omit [CharP K 2] in
theorem mul_charTableInv_apply (X : Matrix (V × (Fin m → ZMod 3)) (V × (Fin m → ZMod 3)) K)
    (u v : V) (k k' : Fin m → ZMod 3) :
    (X * charTableInv ω : Matrix (V × (Fin m → ZMod 3)) (V × (Fin m → ZMod 3)) K)
      (u, k) (v, k') =
      ∑ ρ', X (u, k) (v, ρ') * chr ω (-k') ρ' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp [charTableInv]
  · intro w _ hw
    exact Finset.sum_eq_zero fun ρ _ ↦ by simp [charTableInv, hw]
  · simp

theorem charTable_mul_circ_mul (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (c : V → V → (Fin m → ZMod 3) → K) :
    charTable ω * circ c * charTableInv ω = blockDiagonal (fourierBlock ω c) := by
  refine Matrix.ext fun p q ↦ ?_
  obtain ⟨u, k⟩ := p
  obtain ⟨v, k'⟩ := q
  rw [mul_charTableInv_apply, blockDiagonal_apply]
  simp only [charTable_mul_circ_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (ρ ρ' : Fin m → ZMod 3) : chr ω k ρ * c u v (ρ' - ρ) * chr ω (-k') ρ' =
      c u v (ρ' - ρ) * chr ω (-k') (ρ' - ρ) * chr ω (k + -k') ρ := by
    have e : ρ' = ρ + (ρ' - ρ) := by abel
    conv_lhs => rw [e, chr_add hω]
    rw [chr_add_left hω, add_sub_cancel_left]
    ring
  simp only [h]
  have h2 (ρ : Fin m → ZMod 3) :
      ∑ ρ', c u v (ρ' - ρ) * chr ω (-k') (ρ' - ρ) * chr ω (k + -k') ρ =
        fourierBlock ω c k' u v * chr ω (k + -k') ρ := by
    rw [fourierBlock, Finset.sum_mul]
    exact Equiv.sum_comp (Equiv.subRight ρ)
      (fun δ ↦ c u v δ * chr ω (-k') δ * chr ω (k + -k') ρ)
  simp only [h2, ← Finset.mul_sum, sum_chr hω hω1, add_neg_eq_zero]
  split_ifs with hk <;> simp [hk]

omit [Fintype V] [DecidableEq V] in
/-- **The rank of a circulant block matrix** is the sum of the ranks of its Fourier blocks. -/
theorem rank_circ [Finite V] (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1) (c : V → V → (Fin m → ZMod 3) → K) :
    (circ c).rank = ∑ k, (fourierBlock ω c k).rank := by
  classical
  have := Fintype.ofFinite V
  rw [← rank_blockDiagonal, ← charTable_mul_circ_mul hω hω1,
    Matrix.rank_mul_mul_eq_of_mul_eq_one (charTableInv_mul hω hω1) (charTableInv_mul hω hω1)]

end Circulant

end CubeRootFourier
