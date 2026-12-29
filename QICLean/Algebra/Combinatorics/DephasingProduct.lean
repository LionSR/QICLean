/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.Dephasing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A normal form for products of dephasing kernels

The product is a mixture of simultaneous permutations of a matrix
with completely diagonal first letters, one residual dephased
letter and an all-ones matrix on the remaining letters. The residual
parameter records the exact row sum. This bounds the largest
clique needed in a nonnegative decomposition of the product.
-/

@[expose] public section

noncomputable section

namespace Matrix.Dephasing

open Finset
open scoped Matrix Kronecker

variable {d n g l : ℕ} {p q t : ℝ}

/-- A block index, a partially coherent symbol and an index
within an all-ones block. -/
abbrev Address (d g l : ℕ) := Fin (d ^ g) × Fin d × Fin (d ^ l)

/-- Canonical kernel with at most one partially coherent letter. -/
def canonical (d g l : ℕ) (t : ℝ) : Matrix (Address d g l) (Address d g l) ℝ :=
  of fun x y ↦ if x.1 = y.1 then letter d t x.2.1 y.2.1 else 0

/-- The product kernel. The parameters may vary independently. -/
def product (d : ℕ) (a : Fin n → ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℝ :=
  of fun x y ↦ ∏ i, letter d (a i) (x i) (y i)

/-- The product of the one-letter row sums. -/
def budget (d : ℕ) (a : Fin n → ℝ) : ℝ := ∏ i, weight d (a i)

private def fuse (d l : ℕ) : Fin (d ^ l) × Fin d ≃ Fin (d ^ (l + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ d l).symm)

private abbrev Two (d : ℕ) := Fin d × Fin d

private def shuffle (e : Equiv.Perm (Two d)) :
    Address d g l × Fin d ≃ Fin (d ^ g) × Two d × Fin (d ^ l) where
  toFun x := (x.1.1, e (x.1.2.1, x.2), x.1.2.2)
  invFun y := ((y.1, (e.symm y.2.1).1, y.2.2), (e.symm y.2.1).2)
  left_inv x := by simp
  right_inv x := by simp

private def fresh (d g l : ℕ) :
    Fin (d ^ g) × Two d × Fin (d ^ l) ≃ Address d (g + 1) l where
  toFun x := (fuse d g (x.1, x.2.1.1), x.2.1.2, x.2.2)
  invFun y := (((fuse d g).symm y.1).1, (((fuse d g).symm y.1).2, y.2.1), y.2.2)
  left_inv x := by simp
  right_inv y := by simp

private def full (d g l : ℕ) :
    Fin (d ^ g) × Two d × Fin (d ^ l) ≃ Address d g (l + 1) where
  toFun x := (x.1, x.2.1.1, fuse d l (x.2.2, x.2.1.2))
  invFun y := (y.1, (y.2.1, ((fuse d l).symm y.2.2).2), ((fuse d l).symm y.2.2).1)
  left_inv x := by simp
  right_inv y := by simp

private def surround (g l : ℕ) (K : Matrix (Two d) (Two d) ℝ) :
    Matrix (Fin (d ^ g) × Two d × Fin (d ^ l)) (Fin (d ^ g) × Two d × Fin (d ^ l)) ℝ :=
  of fun x y ↦ if x.1 = y.1 then K x.2.1 y.2.1 else 0

private theorem append_mix {K : Matrix (Two d) (Two d) ℝ}
    (h : Mix (letter d p ⊗ₖ letter d q) K) :
    Mix (canonical d g l p ⊗ₖ letter d q) (surround g l K) := by
  obtain ⟨I, _, w, e, hw, hs, he⟩ := h
  refine ⟨I, inferInstance, w, fun i ↦ shuffle (e i), hw, hs, ?_⟩
  intro x y
  have hxy := he (x.1.2.1, x.2) (y.1.2.1, y.2)
  by_cases hk : x.1.1 = y.1.1
  · simpa only [kroneckerMap_apply, canonical, surround, of_apply, shuffle, Equiv.coe_fn_mk,
      hk, ite_true] using hxy
  simp only [kroneckerMap_apply, canonical, surround, of_apply, shuffle, Equiv.coe_fn_mk,
    ite_eq_right hk, mul_zero, sum_const_zero, zero_mul]

private theorem fresh_mix (g l : ℕ)
    (h : Mix (letter d p ⊗ₖ letter d q) (letter d 0 ⊗ₖ letter d t)) :
    Mix (canonical d g l p ⊗ₖ letter d q) (canonical d (g + 1) l t) := by
  refine (append_mix h).trans (Mix.of_equiv (fresh d g l) ?_)
  intro x y
  simp only [surround, canonical, fresh, Equiv.coe_fn_mk, of_apply, kroneckerMap_apply, letter,
    (fuse d g).injective.eq_iff, Prod.mk.injEq]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.1.1 = y.2.1.1 <;> simp [h1, h2]

private theorem full_mix (g l : ℕ)
    (h : Mix (letter d p ⊗ₖ letter d q) (letter d t ⊗ₖ letter d 1)) :
    Mix (canonical d g l p ⊗ₖ letter d q) (canonical d g (l + 1) t) := by
  refine (append_mix h).trans (Mix.of_equiv (full d g l) ?_)
  intro x y
  simp only [surround, canonical, full, Equiv.coe_fn_mk, of_apply, kroneckerMap_apply, letter,
    ite_self, mul_one]

private theorem split_product (a : Fin (n + 1) → ℝ) :
    Mix (product d a) (product d (fun i ↦ a (Fin.succ i)) ⊗ₖ letter d (a 0)) := by
  let e : (Fin (n + 1) → Fin d) ≃ (Fin n → Fin d) × Fin d :=
    (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin d).symm.trans (Equiv.prodComm _ _)
  refine Mix.of_equiv e fun x y ↦ ?_
  rw [kroneckerMap_apply, mul_comm]
  unfold product
  rw [of_apply, Fin.prod_univ_succ]
  rfl

private theorem single (a : Fin 1 → ℝ) :
    Mix (product d a) (canonical d 0 0 (a 0)) := by
  let _ : Subsingleton (Fin (d ^ 0)) := by rw [pow_zero]; infer_instance
  let e : (Fin 1 → Fin d) ≃ Address d 0 0 :=
    { toFun := fun x ↦ (⟨0, by simp⟩, x 0, ⟨0, by simp⟩)
      invFun := fun y _ ↦ y.2.1
      left_inv := fun x ↦ funext fun i ↦ congrArg x (Subsingleton.elim _ i)
      right_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)) }
  refine Mix.of_equiv e fun x y ↦ ?_
  simp only [product, of_apply, Fin.prod_univ_one, canonical, e, Equiv.coe_fn_mk, ite_true]


/-- All partial coherence in any nonempty, inhomogeneous product
can be supplied by a single noisy letter. No row sum is lost. -/
theorem normal_form (hd : 1 < d) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g l : ℕ, g + l = n ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      budget d a = d ^ l * weight d t ∧ Mix (product d a) (canonical d g l t) := by
  induction n with
  | zero =>
    exact ⟨0, 0, rfl, a 0, ha 0, by simp [budget], single a⟩
  | succ n ih =>
    let b (i : Fin (n + 1)) := a i.succ
    obtain ⟨g, l, hgl, p, hp, hw, hm⟩ := ih (a := b) (fun i ↦ ha i.succ)
    have hl := (split_product (d := d) a).trans (hm.tensorRight _)
    have hb : budget d a = d ^ l * (weight d p * weight d (a 0)) := by
      rw [← mul_assoc, ← hw, budget, Fin.prod_univ_succ, mul_comm]
      rfl
    obtain ⟨t, ht, h | h⟩ := combine hd hp (ha 0)
    · exact ⟨g + 1, l, by omega, t, ht, by rw [hb, h.1], hl.trans (fresh_mix g l h.2)⟩
    exact ⟨g, l + 1, by omega, t, ht, by rw [hb, h.1, pow_succ, mul_assoc],
      hl.trans (full_mix g l h.2)⟩

theorem weight_ge_one (hd : 1 < d) (hp : 0 ≤ p) : 1 ≤ weight d p := by
  have h : 1 < (d : ℝ) := by exact_mod_cast hd
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) hp)

theorem weight_gt_one (hd : 1 < d) (hp : 0 < p) : 1 < weight d p := by
  have h : 1 < (d : ℝ) := by exact_mod_cast hd
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h) hp)

theorem letter_sum (x : Fin d) (p : ℝ) : ∑ y, letter d p x y = weight d p := by
  have he (y : Fin d) : letter d p x y = p + if x = y then 1 - p else 0 := by
    simp only [letter, of_apply]
    split <;> ring
  simp only [he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fin, sum_ite_eq, mem_univ, ite_true, weight]
  ring

theorem row_sum (a : Fin n → ℝ) (x : Fin n → Fin d) :
    ∑ y, product d a x y = budget d a := by
  simpa only [product, of_apply, budget, letter_sum] using
    (Fintype.prod_sum (fun i y ↦ letter d (a i) (x i) y)).symm


section Cliques

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}

/-- A weighted sum of all-ones matrices supported on cliques
of size at most k. This is a nonnegative sparse decomposition. -/
def Cliques (k : ℕ) (A : Matrix X X ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (S : J → Finset X),
    (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≠ 0 → (S j).card ≤ k) ∧
    ∀ x y, A x y = ∑ j, if x ∈ S j ∧ y ∈ S j then w j else 0

theorem Mix.cliques {A : Matrix X X ℝ} {B : Matrix Y Y ℝ}
    (h : Mix A B) (hb : Cliques k B) : Cliques k A := by
  obtain ⟨I, _, p, e, hp, _, he⟩ := h
  obtain ⟨J, _, w, S, hw, hk, hs⟩ := hb
  refine ⟨I × J, inferInstance, fun i ↦ p i.1 * w i.2,
    fun i ↦ (S i.2).map (e i.1).symm.toEmbedding, fun i ↦ mul_nonneg (hp _) (hw _),
    fun i hi ↦ ?_, ?_⟩
  · rw [Finset.card_map]
    exact hk _ (right_ne_zero_of_mul hi)
  intro x y
  rw [he, Fintype.sum_prod_type]
  simp only [hs, Finset.mul_sum, mul_ite, mul_zero, Finset.mem_map_equiv, Equiv.symm_symm]

theorem Cliques.row_le [Fintype X] {A : Matrix X X ℝ} (h : Cliques k A) (x : X) :
    ∑ y, A x y ≤ k * A x x := by
  obtain ⟨J, _, w, S, hw, hk, hs⟩ := h
  simp only [hs, Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hx : x ∈ S j
  · by_cases hj : w j = 0
    · simp [hj]
    simp only [hx, true_and, ite_true, ← sum_filter, filter_mem_eq_inter,
      univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j hj)) (hw j)
  simp [hx]

end Cliques

private theorem canonical_cliques (g l : ℕ) {k : ℕ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hl : d ^ l ≤ k) (hw : t ≠ 0 → d * d ^ l ≤ k) : Cliques k (canonical d g l t) := by
  let S (i : Fin (d ^ g)) : Finset (Address d g l) := univ.image (Prod.mk i)
  let T (i : Fin (d ^ g) × Fin d) : Finset (Address d g l) :=
    univ.image (fun j ↦ (i.1, i.2, j))
  refine ⟨Fin (d ^ g) ⊕ (Fin (d ^ g) × Fin d), inferInstance,
    Sum.elim (fun _ ↦ t) (fun _ ↦ 1 - t), Sum.elim S T, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact ht.1
    exact sub_nonneg.mpr ht.2
  · rintro (i | i) hi
    · refine Finset.card_image_le.trans ?_
      simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using hw hi
    refine Finset.card_image_le.trans ?_
    simpa only [card_univ, Fintype.card_fin] using hl
  intro x y
  have hS (i : Fin (d ^ g)) (x : Address d g l) : x ∈ S i ↔ i = x.1 := by
    obtain ⟨a, b⟩ := x
    simp [S]
  have hT (i : Fin (d ^ g) × Fin d) (x : Address d g l) :
      x ∈ T i ↔ i = (x.1, x.2.1) := by
    obtain ⟨a, b, c⟩ := x
    simp [T, Prod.ext_iff]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hS, hT, ite_and, sum_ite_eq', mem_univ,
    ite_true, Prod.mk.injEq, canonical, of_apply, letter]
  by_cases h : x.1 = y.1 <;> by_cases j : x.2.1 = y.2.1 <;> simp [h, j]

/-- A power-of-d width suffices exactly at the row-sum threshold.
The decomposition uses nonnegative, constant-amplitude cliques. -/
theorem cliques_iff (hd : 1 < d) {a : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) :
    Cliques (d ^ r) (product d a) ↔ budget d a ≤ (d : ℝ) ^ r := by
  have dd : 1 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro h
    let x : Fin n → Fin d := fun _ ↦ ⟨0, by omega⟩
    have hr := h.row_le x
    rw [row_sum] at hr
    simpa only [product, of_apply, letter, ite_true, prod_const_one, Nat.cast_pow, mul_one] using hr
  intro h
  cases n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ univ, fun _ ↦ zero_le_one,
      fun _ _ ↦ ?_, ?_⟩
    · simpa using Nat.one_le_pow r d (by omega : 0 < d)
    intro x y
    simp only [product, of_apply, Finset.univ_eq_empty (α := Fin 0), prod_empty,
      Fintype.sum_unique, mem_univ, and_self, ite_true]
  | succ n =>
    obtain ⟨g, l, _, t, ht, he, hm⟩ := normal_form hd ha
    rw [he] at h
    have hk : l ≤ r := by
      apply (pow_le_pow_iff_right₀ dd).mp
      exact (le_mul_of_one_le_right (by positivity) (weight_ge_one hd ht.1)).trans h
    apply hm.cliques
    apply canonical_cliques g l ht (Nat.pow_le_pow_right (by omega) hk)
    intro hn
    have hlt : l < r := by
      apply (pow_lt_pow_iff_right₀ dd).mp
      exact (lt_mul_of_one_lt_right (by positivity)
        (weight_gt_one hd (lt_of_le_of_ne ht.1 (Ne.symm hn)))).trans_le h
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hlt

end Matrix.Dephasing
