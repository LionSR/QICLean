/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Lattice fermions by the Jordan–Wigner transformation

A finite, linearly ordered set `α` of fermionic modes acts on the Fock space with basis the
occupation configurations `α → Fin 2` (`0` empty, `1` occupied). The annihilation operator of
the mode `a` is the Jordan–Wigner string
`c_a = Z ⊗ ⋯ ⊗ Z ⊗ σ ⊗ 1 ⊗ ⋯ ⊗ 1`, with the sign `Z = diag(1, -1)` on the modes before `a`, the
lowering matrix `σ = |0⟩⟨1|` at `a` and the identity after `a`. These operators satisfy the
canonical anticommutation relations, and the parity `P = Z ⊗ ⋯ ⊗ Z` anticommutes with each of
them.

Every identity reduces, through `Matrix.piKronecker_mul`, to identities of `2 × 2` matrices at one
mode: `Matrix.piKronecker_mul_anticomm` turns a sign at one mode and commutation at the others into
anticommutation of the products.

## Main definitions

* `Matrix.fermionSign`, `Matrix.fermionLower` — the matrices `Z` and `σ` of one mode.
* `Matrix.annihilation a` — the annihilation operator `c_a`.
* `Matrix.fermionParity` — the parity `P`.

## Main results

* `Matrix.annihilation_mul_annihilation_add`, `Matrix.annihilation_mul_creation_add` — the
  canonical anticommutation relations `{c_a, c_b} = 0` and `{c_a, c_b†} = δ_ab`.
* `Matrix.fermionParity_mul_annihilation` — `P c_a = -c_a P`.

## References

* P. Jordan, E. Wigner, Über das Paulische Äquivalenzverbot, Z. Phys. 47 (1928).
* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:setup` (lattice fermions).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section PiKronecker

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {ι : ν → Type*} [∀ k, Fintype (ι k)]

/-- **Anticommuting Kronecker products.** If the factors of two Kronecker products commute at
every site but one, where they anticommute, the products anticommute. -/
theorem piKronecker_mul_anticomm {K L : (k : ν) → Matrix (ι k) (ι k) ℂ} (i : ν)
    (hi : K i * L i = -(L i * K i)) (hk : ∀ k, k ≠ i → K k * L k = L k * K k) :
    piKronecker K * piKronecker L = -(piKronecker L * piKronecker K) := by
  have h : (fun k ↦ K k * L k) =
      Function.update (fun k ↦ L k * K k) i ((-1 : ℂ) • (L i * K i)) := by
    funext k
    rcases eq_or_ne k i with rfl | hki
    · simp [hi]
    · simp [Function.update_of_ne hki, hk k hki]
  rw [piKronecker_mul, piKronecker_mul, h, piKronecker_update_smul, neg_one_smul]

omit [∀ k, Fintype (ι k)] in
/-- A Kronecker product is additive in the factor at one site. -/
theorem piKronecker_update_add (K : (k : ν) → Matrix (ι k) (ι k) ℂ) (i : ν)
    (A B : Matrix (ι i) (ι i) ℂ) :
    piKronecker (Function.update K i A) + piKronecker (Function.update K i B) =
      piKronecker (Function.update K i (A + B)) := by
  ext x y
  have hpt (C : Matrix (ι i) (ι i) ℂ) : ∀ k, (Function.update K i C) k (x k) (y k) =
      Function.update (fun k ↦ K k (x k) (y k)) i (C (x i) (y i)) k := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk]
  rw [Matrix.add_apply]
  simp only [piKronecker_apply, Finset.prod_congr rfl (fun k _ ↦ hpt _ k),
    Finset.prod_update_of_mem (Finset.mem_univ i), Matrix.add_apply, add_mul]

end PiKronecker

/-! ### One mode -/

/-- The sign `Z = diag(1, -1)` of one fermionic mode, `0` empty and `1` occupied. -/
def fermionSign : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The lowering matrix `σ = |0⟩⟨1|` of one fermionic mode. -/
def fermionLower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem conjTranspose_fermionLower : fermionLowerᴴ = !![0, 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionLower, conjTranspose_apply]

theorem fermionSign_mul_self : fermionSign * fermionSign = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionSign]

theorem conjTranspose_fermionSign : fermionSignᴴ = fermionSign := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionSign]

theorem fermionSign_mul_fermionLower :
    fermionSign * fermionLower = -(fermionLower * fermionSign) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionSign, fermionLower]

theorem fermionSign_mul_conjTranspose_fermionLower :
    fermionSign * fermionLowerᴴ = -(fermionLowerᴴ * fermionSign) := by
  rw [conjTranspose_fermionLower]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionSign]

theorem fermionLower_mul_self : fermionLower * fermionLower = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionLower]

theorem fermionLower_mul_conjTranspose_add :
    fermionLower * fermionLowerᴴ + fermionLowerᴴ * fermionLower = 1 := by
  rw [conjTranspose_fermionLower]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fermionLower]

/-! ### The Jordan–Wigner operators -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The fermion parity** `P = Z ⊗ ⋯ ⊗ Z`. -/
def fermionParity : Matrix (α → Fin 2) (α → Fin 2) ℂ :=
  piKronecker fun _ : α ↦ fermionSign

theorem fermionParity_mul_self : (fermionParity : Matrix (α → Fin 2) (α → Fin 2) ℂ) *
    fermionParity = 1 := by
  rw [fermionParity, piKronecker_mul]
  simp only [fermionSign_mul_self, piKronecker_one]

omit [DecidableEq α] in
theorem conjTranspose_fermionParity :
    (fermionParity : Matrix (α → Fin 2) (α → Fin 2) ℂ)ᴴ = fermionParity := by
  rw [fermionParity, conjTranspose_piKronecker]
  simp only [conjTranspose_fermionSign]

variable [LinearOrder α]

/-- The factor of the Jordan–Wigner string of `a` at the mode `b`: `Z` before `a`, `σ` at `a`,
the identity after `a`. -/
def jordanWignerFactor (a b : α) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b < a then fermionSign else if b = a then fermionLower else 1

/-- **The annihilation operator** `c_a = Z ⊗ ⋯ ⊗ Z ⊗ σ ⊗ 1 ⊗ ⋯ ⊗ 1` of the mode `a`. -/
def annihilation (a : α) : Matrix (α → Fin 2) (α → Fin 2) ℂ :=
  piKronecker (jordanWignerFactor a)

theorem conjTranspose_annihilation (a : α) :
    (annihilation a)ᴴ = piKronecker fun b ↦ (jordanWignerFactor a b)ᴴ :=
  conjTranspose_piKronecker _

/-- **The parity anticommutes with the annihilation operators**: `P c_a = -c_a P`. -/
theorem fermionParity_mul_annihilation (a : α) :
    fermionParity * annihilation a = -(annihilation a * fermionParity) := by
  refine piKronecker_mul_anticomm a ?_ fun k hk ↦ ?_
  · simp [jordanWignerFactor, fermionSign_mul_fermionLower]
  · unfold jordanWignerFactor
    split_ifs <;> simp_all

/-- The parity anticommutes with the creation operators: `P c_a† = -c_a† P`. -/
theorem fermionParity_mul_creation (a : α) :
    fermionParity * (annihilation a)ᴴ = -((annihilation a)ᴴ * fermionParity) := by
  have h := congrArg conjTranspose (fermionParity_mul_annihilation a)
  simp only [conjTranspose_mul, conjTranspose_neg, conjTranspose_fermionParity] at h
  rw [h, neg_neg]

/-- `c_a c_a = 0`. -/
theorem annihilation_mul_self (a : α) : annihilation a * annihilation a = 0 := by
  rw [annihilation, piKronecker_mul]
  ext x y
  simp only [piKronecker_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (by simp [jordanWignerFactor, fermionLower_mul_self])

theorem annihilation_mul_annihilation_of_lt {a b : α} (h : a < b) :
    annihilation a * annihilation b = -(annihilation b * annihilation a) := by
  refine piKronecker_mul_anticomm a ?_ fun k hk ↦ ?_
  · simp [jordanWignerFactor, h, fermionSign_mul_fermionLower]
  · unfold jordanWignerFactor
    split_ifs <;> first | order | simp_all

/-- **The canonical anticommutation relation** `{c_a, c_b} = 0`. -/
theorem annihilation_mul_annihilation_add (a b : α) :
    annihilation a * annihilation b + annihilation b * annihilation a = 0 := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [annihilation_mul_annihilation_of_lt h, neg_add_cancel]
  · rw [annihilation_mul_self, add_zero]
  · rw [annihilation_mul_annihilation_of_lt h, add_neg_cancel]

theorem annihilation_mul_creation_of_ne {a b : α} (h : a ≠ b) :
    annihilation a * (annihilation b)ᴴ = -((annihilation b)ᴴ * annihilation a) := by
  rw [conjTranspose_annihilation, annihilation]
  rcases h.lt_or_gt with h | h
  · refine piKronecker_mul_anticomm a ?_ fun k hk ↦ ?_
    · simp [jordanWignerFactor, h, fermionSign_mul_fermionLower, conjTranspose_fermionSign]
    · unfold jordanWignerFactor
      split_ifs <;> first | order | simp_all [conjTranspose_fermionSign]
  · refine piKronecker_mul_anticomm b ?_ fun k hk ↦ ?_
    · simp [jordanWignerFactor, h, fermionSign_mul_conjTranspose_fermionLower]
    · unfold jordanWignerFactor
      split_ifs <;> first | order | simp_all [conjTranspose_fermionSign]

/-- `c_a c_a† + c_a† c_a = 1`. -/
theorem annihilation_mul_creation_add_self (a : α) :
    annihilation a * (annihilation a)ᴴ + (annihilation a)ᴴ * annihilation a = 1 := by
  have h (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (hf : f fermionSign fermionSignᴴ = 1) (hf1 : f 1 1ᴴ = 1) :
      (fun k ↦ f (jordanWignerFactor a k) (jordanWignerFactor a k)ᴴ) =
        Function.update (1 : α → Matrix (Fin 2) (Fin 2) ℂ) a (f fermionLower fermionLowerᴴ) := by
    funext k
    rcases eq_or_ne k a with rfl | hk
    · simp [jordanWignerFactor]
    · rw [Function.update_of_ne hk]
      unfold jordanWignerFactor
      split_ifs <;> simp_all
  rw [conjTranspose_annihilation, annihilation, piKronecker_mul, piKronecker_mul,
    h (· * ·) (by rw [conjTranspose_fermionSign, fermionSign_mul_self]) (by simp),
    h (fun A B ↦ B * A) (by rw [conjTranspose_fermionSign, fermionSign_mul_self]) (by simp),
    piKronecker_update_add, fermionLower_mul_conjTranspose_add]
  exact (congrArg piKronecker (Function.update_eq_self a (1 : α → Matrix (Fin 2) (Fin 2) ℂ))).trans
    piKronecker_one

/-- **The canonical anticommutation relation** `{c_a, c_b†} = δ_ab`. -/
theorem annihilation_mul_creation_add (a b : α) :
    annihilation a * (annihilation b)ᴴ + (annihilation b)ᴴ * annihilation a =
      if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; exact annihilation_mul_creation_add_self a
  · rw [annihilation_mul_creation_of_ne h, neg_add_cancel]

end Matrix
