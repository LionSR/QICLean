/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Concentrating independent dephasing by random permutations

For entries one on the diagonal and p elsewhere, write A(p).
Every product of two such kernels is a random simultaneous
permutation of either I ⊗ A(t) or A(t) ⊗ J, with J all ones.
The row sum determines the regime and the remaining parameter t.
The key averaging identity is that uniformly relabelling a
partition of d² letters into d equal blocks makes distinct letters
agree with probability 1/(d+1).
-/

@[expose] public section

noncomputable section

namespace Matrix.Dephasing

open Finset
open scoped Matrix Kronecker

variable {X Y Z I : Type} {d : ℕ}

/-- A convex combination of simultaneous row and column relabellings. -/
def Mix (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (e : I → X ≃ Y),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ x y, A x y = ∑ i, w i * B (e i x) (e i y)

namespace Mix

variable {A : Matrix X X ℝ} {B : Matrix Y Y ℝ} {C : Matrix Z Z ℝ}

theorem of_equiv (e : X ≃ Y) (h : ∀ x y, A x y = B (e x) (e y)) : Mix A B :=
  ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ e, fun _ ↦ zero_le_one,
    Fintype.sum_unique _, fun x y ↦ by rw [Fintype.sum_unique, one_mul, h]⟩

theorem trans (h : Mix A B) (g : Mix B C) : Mix A C := by
  obtain ⟨I, _, p, e, hp, hs, he⟩ := h
  obtain ⟨J, _, q, f, hq, ht, hf⟩ := g
  refine ⟨I × J, inferInstance, fun i ↦ p i.1 * q i.2, fun i ↦ (e i.1).trans (f i.2),
    fun i ↦ mul_nonneg (hp _) (hq _), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ht, mul_one, hs]
  intro x y
  rw [he, Fintype.sum_prod_type]
  simp only [hf, Finset.mul_sum, mul_assoc, Equiv.trans_apply]

theorem tensorRight (h : Mix A B) (C : Matrix Z Z ℝ) : Mix (A ⊗ₖ C) (B ⊗ₖ C) := by
  obtain ⟨I, _, p, e, hp, hs, he⟩ := h
  refine ⟨I, inferInstance, p, fun i ↦ (e i).prodCongr (Equiv.refl _), hp, hs, ?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩
  simp only [kroneckerMap_apply, he, Finset.sum_mul, mul_assoc, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]

/-- Normalize the common mass of the nonconstant part, allowing
the degenerate case where that part has zero mass. -/
private theorem interpolate [Fintype I] {A B : Matrix X X ℝ}
    (e : I → Equiv.Perm X) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F K : Matrix X X ℝ) {s : ℝ} (hs : ∑ i, w i = s)
    (ha : ∀ x y, A x y = F x y + ∑ i, w i * K (e i x) (e i y))
    (hb : ∀ (π : Equiv.Perm X) x y, B (π x) (π y) = F x y + s * K (π x) (π y)) :
    Mix A B := by
  by_cases h : s = 0
  · have hz (i) := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hw j)).mp
      (hs.trans h) i (mem_univ _)
    refine of_equiv (Equiv.refl _) fun x y ↦ ?_
    rw [ha, hb]
    simp only [h, hz, zero_mul, sum_const_zero]
  have hpos : 0 < s := lt_of_le_of_ne (hs ▸ sum_nonneg (fun j _ ↦ hw j)) (Ne.symm h)
  have ht : ∑ i, w i / s = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hs, mul_inv_cancel₀ h]
  refine ⟨I, inferInstance, fun i ↦ w i / s, e, fun i ↦ div_nonneg (hw i) hpos.le, ht, ?_⟩
  intro x y
  rw [ha]
  simp only [hb, mul_add, sum_add_distrib, ← mul_assoc, div_mul_cancel₀ _ h,
    ← Finset.sum_mul, ht, one_mul]

end Mix

/-- The correlation matrix of a uniformly dephased letter. -/
def letter (d : ℕ) (p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  of fun x y ↦ if x = y then 1 else p

/-- Row sum per letter. -/
def weight (d : ℕ) (p : ℝ) : ℝ := 1 + (d - 1 : ℝ) * p

/-- Two letters labelled by the same first symbol belong to the
same block of a partition into d blocks of size d. -/
def blocks (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  of fun x y ↦ if x.1 = y.1 then 1 else 0

/-- The two-site alphabet: pairs of letters of a `d`-letter alphabet. -/
abbrev Square (d : ℕ) := Fin d × Fin d

private def mean (x y : Square d) : ℝ :=
  (Fintype.card (Equiv.Perm (Square d)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Square d), blocks d (π x) (π y)

private theorem mean_swap {x y z : Square d} (hy : y ≠ x) (hz : z ≠ x) :
    mean x y = mean x z := by
  unfold mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap z y)) _ _ fun π ↦ ?_
  change _ = blocks d (π (Equiv.swap z y x)) (π (Equiv.swap z y z))
  rw [Equiv.swap_apply_of_ne_of_ne hz.symm hy.symm, Equiv.swap_apply_left]

private theorem mean_diag (x : Square d) : mean x x = 1 := by
  have h : (Fintype.card (Equiv.Perm (Square d)) : ℝ) ≠ 0 := by positivity
  simp only [mean, blocks, of_apply, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ h]

private theorem mean_sum (x : Square d) : ∑ y, mean x y = d := by
  have h (π : Equiv.Perm (Square d)) : ∑ y, blocks d (π x) (π y) = d := by
    rw [Equiv.sum_comp π (blocks d (π x)), Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [blocks, of_apply, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_fin]
  have hn : (Fintype.card (Equiv.Perm (Square d)) : ℝ) ≠ 0 := by positivity
  simp only [mean, ← Finset.mul_sum]
  rw [sum_comm]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

private theorem mean_ne (hd : 1 < d) {x y : Square d} (hy : y ≠ x) :
    (d + 1 : ℝ) * mean x y = 1 := by
  have he (z : Square d) : mean x z = mean x y + if x = z then 1 - mean x y else 0 := by
    by_cases h : x = z
    · subst z; rw [ite_eq_left rfl, mean_diag]; ring
    rw [ite_eq_right h, add_zero, mean_swap (Ne.symm h) hy]
  have hs := mean_sum x
  conv_lhs at hs => arg 2; ext z; rw [he]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Square,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sum_ite_eq, mem_univ, ite_true] at hs
  have hh : 1 < (d : ℝ) := by exact_mod_cast hd
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh.ne')
  linarith


/-- The average co-membership matrix of d blocks on d² symbols
is the identity with off-diagonal entries 1/(d+1). -/
theorem block_average (hd : 1 < d) (x y : Fin d × Fin d) :
    (d + 1 : ℝ) * ((Fintype.card (Equiv.Perm (Fin d × Fin d)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin d × Fin d), blocks d (π x) (π y)) =
      1 + if x = y then (d : ℝ) else 0 := by
  change (d + 1 : ℝ) * mean x y = _
  by_cases h : x = y
  · subst y
    rw [mean_diag, ite_eq_left rfl, mul_one, add_comm]
  rw [mean_ne hd (Ne.symm h), ite_eq_right h, add_zero]

private theorem partition_mix (hd : 1 < d) {A B F : Matrix (Square d) (Square d) ℝ}
    {u v c s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hs : u + v + (d + 1) * c = s)
    (ha : ∀ x y, A x y = F x y + (u * blocks d x y + v * blocks d x.swap y.swap +
      c * (1 + if x = y then (d : ℝ) else 0)))
    (hb : ∀ (π : Equiv.Perm (Square d)) x y,
      B (π x) (π y) = F x y + s * blocks d (π x) (π y)) : Mix A B := by
  let P := Equiv.Perm (Square d)
  let e : Unit ⊕ Unit ⊕ P → Equiv.Perm (Square d) :=
    Sum.elim (fun _ ↦ Equiv.refl _) (Sum.elim (fun _ ↦ Equiv.prodComm _ _) id)
  let n : ℝ := Fintype.card P
  have hn : 0 < n := by unfold n P; positivity
  let w : Unit ⊕ Unit ⊕ P → ℝ :=
    Sum.elim (fun _ ↦ u) (Sum.elim (fun _ ↦ v) (fun _ ↦ c * (d + 1) * n⁻¹))
  have hw (i) : 0 ≤ w i := by
    rcases i with _ | _ | _
    · exact hu
    · exact hv
    change 0 ≤ c * (d + 1) * n⁻¹
    positivity
  refine Mix.interpolate e w hw F (blocks d) ?_ ?_ hb
  · simp only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      nsmul_eq_mul, Fintype.card_unit, Nat.cast_one, one_mul]
    change u + (v + n * (c * (d + 1) * n⁻¹)) = s
    rw [← hs]
    field_simp
    ring
  intro x y
  rw [ha, ← block_average hd]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, w, e, Sum.elim_inl, Sum.elim_inr,
    id_eq, Equiv.prodComm_apply, Equiv.refl_apply, ← Finset.mul_sum, n, P]
  ring

private theorem lower (hd : 1 < d) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (t : ℝ)
    (ht : t = 1 - (1 - p) * (1 - q) + d * (p * q)) :
    Mix (letter d p ⊗ₖ letter d q) (letter d 0 ⊗ₖ letter d t) := by
  let F : Matrix (Square d) (Square d) ℝ := of fun x y ↦ if x = y then 1 - t else 0
  refine partition_mix hd (F := F) (mul_nonneg (sub_nonneg.mpr hp.2) hq.1)
    (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)) (mul_nonneg hp.1 hq.1)
    (s := t) (by rw [ht]; ring) ?_ ?_
  · intro x y
    simp only [kroneckerMap_apply, F, letter, blocks, of_apply, Prod.ext_iff,
      Prod.fst_swap, ht]
    by_cases h : x.1 = y.1 <;> by_cases k : x.2 = y.2 <;> simp [h, k] <;> ring
  intro π x y
  rw [kroneckerMap_apply]
  have he : x = y ↔ (π x).1 = (π y).1 ∧ (π x).2 = (π y).2 :=
    π.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [F, blocks, letter, of_apply, he]
  by_cases h : (π x).1 = (π y).1 <;> by_cases k : (π x).2 = (π y).2 <;>
    simp [h, k]

private theorem upper (hd : 1 < d) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (t c : ℝ) (hc : 0 ≤ c)
    (he : d * c = (1 - p) * (1 - q)) (ht : t = p * q - c) :
    Mix (letter d p ⊗ₖ letter d q) (letter d t ⊗ₖ letter d 1) := by
  refine partition_mix hd (F := of fun _ _ ↦ t)
    (mul_nonneg (sub_nonneg.mpr hp.2) hq.1)
    (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)) hc
    (s := 1 - t) (by rw [ht]; linarith) ?_ ?_
  · intro x y
    simp only [kroneckerMap_apply, letter, blocks, of_apply, Prod.ext_iff,
      Prod.fst_swap, ht]
    by_cases h : x.1 = y.1 <;> by_cases k : x.2 = y.2 <;> simp [h, k] <;> linarith
  intro π x y
  simp only [kroneckerMap_apply, letter, blocks, of_apply, ite_self, mul_one]
  by_cases h : (π x).1 = (π y).1 <;> simp [h]


/-- Combining two partly coherent letters leaves a single partly
coherent one. The other letter is completely dephased or completely
coherent, and the row sum is preserved exactly. -/
theorem combine (hd : 1 < d) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (weight d p * weight d q = weight d t ∧
        Mix (letter d p ⊗ₖ letter d q) (letter d 0 ⊗ₖ letter d t)) ∨
      (weight d p * weight d q = d * weight d t ∧
        Mix (letter d p ⊗ₖ letter d q) (letter d t ⊗ₖ letter d 1)) := by
  have ha : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  have hb := mul_nonneg hp.1 hq.1
  have dd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  by_cases h : d * (p * q) ≤ (1 - p) * (1 - q)
  · have he : (1 - p) * (1 - q) ≤ 1 :=
      (mul_le_of_le_one_left (sub_nonneg.mpr hq.2) (sub_le_self _ hp.1)).trans
        (sub_le_self _ hq.1)
    refine ⟨1 - (1 - p) * (1 - q) + d * (p * q),
      ⟨add_nonneg (sub_nonneg.mpr he) (mul_nonneg dd.le hb), by linarith⟩,
      .inl ⟨?_, lower hd hp hq _ rfl⟩⟩
    unfold weight
    ring
  let c := (1 - p) * (1 - q) / d
  have hc : 0 ≤ c := div_nonneg ha dd.le
  have he : d * c = (1 - p) * (1 - q) := mul_div_cancel₀ _ dd.ne'
  have hk : c ≤ p * q := (mul_le_mul_iff_right₀ dd).mp (by rw [he]; exact (lt_of_not_ge h).le)
  have hpq : p * q ≤ 1 := (mul_le_of_le_one_left hq.1 hp.2).trans hq.2
  refine ⟨p * q - c, ⟨sub_nonneg.mpr hk, by linarith⟩,
    .inr ⟨?_, upper hd hp hq _ c hc he rfl⟩⟩
  unfold weight
  linear_combination (d - 1 : ℝ) * he

end Matrix.Dephasing
