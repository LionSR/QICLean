/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.CoherenceNumber
public import QICLean.Channel.Twirl.WeylTwirl
public import QICLean.Algebra.Kronecker.PiKronecker
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A sparse square root from a flat eigenbasis

Choosing phases on the square roots of the eigenvalues can give
a factor with zero diagonal. Compare the polygon criterion for
circulant Gram matrices in Johnston, Russo and Sikora, Theorem 5.2,
and the Pusey, Barrett and Rudolph exclusion measurement. Here we
use arbitrary flat eigenbases and allow different alphabets.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset
open scoped Matrix

variable {X : Type}

private theorem signs (s : Finset X) (a : X → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) m) :
    ∃ b : X → Bool, |∑ i ∈ s, if b i then a i else -a i| ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ true, by simpa only [sum_empty, abs_zero] using hm⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb⟩ := ih
    let t := ∑ j ∈ s, if b j then a j else -a j
    refine ⟨Function.update b i (decide (t ≤ 0)), ?_⟩
    rw [sum_insert hi, Function.update_self]
    simp only [decide_eq_true_eq]
    have he (j : X) (hj : j ∈ s) : Function.update b i (decide (t ≤ 0)) j = b j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    rw [sum_congr (s₂ := s) (g := fun j ↦ if b j then a j else -a j)
      rfl (fun j hj ↦ by rw [he j hj])]
    change |(if t ≤ 0 then a i else -a i) + t| ≤ m
    have th : |t| ≤ m := hb
    rw [abs_le] at th ⊢
    obtain ⟨h0, h1⟩ := ha i
    split <;> constructor <;> linarith

variable [Fintype X]

/-- Lengths closing to a polygon. Split the shorter sides into
two groups by signs, then rotate one group continuously. -/
theorem close_polygon {a : X → ℝ} (x : X) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) (a x))
    (hs : 2 * a x ≤ ∑ i, a i) : ∃ z : X → ℂ, (∀ i, ‖z i‖ = a i) ∧ ∑ i, z i = 0 := by
  classical
  let s := univ.erase x
  obtain ⟨b, hb⟩ := signs s a (ha x).1 ha
  let u (t : ℝ) (i : X) : ℂ :=
    if b i then a i else Complex.exp (t * Complex.I) * a i
  let g (t : ℝ) := ∑ i ∈ s, u t i
  have hg : Continuous (fun t ↦ ‖g t‖) := by
    refine Continuous.norm (continuous_finsetSum _ fun i _ ↦ ?_)
    unfold u
    split <;> fun_prop
  have h0 : a x ≤ ‖g 0‖ := by
    simp only [g, u, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      ite_self, ← Complex.ofReal_sum, Complex.norm_real]
    refine le_trans ?_ (le_abs_self _)
    have he : (∑ i ∈ s, a i) + a x = ∑ i, a i := sum_erase_add univ _ (mem_univ x)
    linarith
  have hπ : ‖g Real.pi‖ ≤ a x := by
    simp only [g, u, Complex.exp_pi_mul_I, neg_one_mul, ← Complex.ofReal_neg,
      ← apply_ite Complex.ofReal, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact hb
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn
    (show a x ∈ Set.Icc _ _ from ⟨hπ, h0⟩)
  refine ⟨Function.update (u t) x (-g t), fun i ↦ ?_, ?_⟩
  · by_cases h : i = x
    · rw [h, Function.update_self, norm_neg]
      exact ht
    rw [Function.update_of_ne h]
    unfold u
    split <;> simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (ha i).1]
  rw [← sum_erase_add _ _ (mem_univ x), Function.update_self]
  rw [← sub_eq_add_neg, sub_eq_zero]
  exact sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_erase.mp hi).1 _ _

variable [DecidableEq X]

/-- Flatness is expressed as an identity of entries, to make
tensor products and projections independent of square roots. -/
structure Flat (U : Matrix X X ℂ) : Prop where
  unit : Uᴴ * U = 1
  flat : ∀ i j, U i j * star (U i j) = (Fintype.card X : ℂ)⁻¹

omit [DecidableEq X] in
private theorem phases {a : X → ℝ} (x : X) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) (a x)) :
    ∃ z : X → ℂ, (∀ i, ‖z i‖ = a i) ∧
      ∑ i, z i = ((max 0 (2 * a x - ∑ j, a j) : ℝ) : ℂ) := by
  classical
  by_cases h : 2 * a x ≤ ∑ j, a j
  · rw [max_eq_left (sub_nonpos.mpr h), Complex.ofReal_zero]
    exact close_polygon x ha h
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  refine ⟨fun i ↦ if i = x then a i else -(a i : ℂ), fun i ↦ ?_, ?_⟩
  · dsimp only
    split <;> simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg (ha i).1]
  have hh (i : X) : (if i = x then (a i : ℂ) else -(a i : ℂ)) =
      (if i = x then 2 * (a i : ℂ) else 0) - a i := by
    split <;> ring
  simp only [hh, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]

/-- A square factor whose diagonal size is given by the gap
in the polygon inequality. -/
theorem Flat.factor {U : Matrix X X ℂ} (h : Flat U) {a : X → ℝ} (x : X)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) (a x)) :
    ∃ B : Matrix X X ℂ, B * Bᴴ = U * diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * Uᴴ ∧
      ∀ i, ‖B i i‖ = max 0 (2 * a x - ∑ j, a j) / Fintype.card X := by
  classical
  obtain ⟨z, hz, he⟩ := phases x ha
  let B := U * diagonal z * Uᴴ
  have hB (i : X) : ‖B i i‖ = max 0 (2 * a x - ∑ j, a j) / Fintype.card X := by
    unfold B
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply]
    have hs (j : X) : U i j * z j * star (U i j) = (Fintype.card X : ℂ)⁻¹ * z j := by
      rw [mul_right_comm, h.flat]
    simp_rw [hs]
    rw [← Finset.mul_sum, he, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _), div_eq_inv_mul]
  have hf : B * Bᴴ = U * diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    have hc : diagonal z * (diagonal z)ᴴ = diagonal fun i ↦ ((a i ^ 2 : ℝ) : ℂ) := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal]
      congr 1
      funext i
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    unfold B
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc (U * diagonal z), h.unit, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc U, hc]
  exact ⟨B, hf, hB⟩

/-- A positive matrix in a flat eigenbasis admits a decomposition
whose vectors each omit a coordinate if the square-root lengths
form a polygon. The factor needs only one column per word. -/
theorem Flat.omit_one {U : Matrix X X ℂ} (h : Flat U) {a : X → ℝ} (x : X)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) (a x)) (hs : 2 * a x ≤ ∑ i, a i) :
    HasCoherenceNumberLE (Fintype.card X - 1)
      (U * diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * Uᴴ) := by
  classical
  obtain ⟨B, hf, hh⟩ := h.factor x ha
  have hB (i : X) : B i i = 0 := by
    rw [← norm_eq_zero, hh, max_eq_left (sub_nonpos.mpr hs), zero_div]
  refine ⟨X, inferInstance, fun j i ↦ B i j, fun i ↦ ?_, ?_⟩
  · let f : {j // B j i ≠ 0} → X := Subtype.val
    have hl := Fintype.card_lt_of_injective_not_surjective f Subtype.val_injective
      (fun hsurj ↦ by
        obtain ⟨⟨j, hj⟩, hji⟩ := hsurj i
        change j = i at hji
        exact hj (hji ▸ hB i))
    rw [Nat.card_eq_fintype_card]
    exact Nat.le_sub_one_of_lt hl
  rw [← hf]
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    conjTranspose_apply]


theorem Flat.rows {U : Matrix X X ℂ} (h : Flat U) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp h.unit

/-- A Fourier basis with a distinguished constant column on any nonempty alphabet. -/
theorem exists_flat {d : ℕ} (hd : 0 < d) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin d), Flat U ∧ ∀ i j, U i x = U j x := by
  let : NeZero d := ⟨hd.ne'⟩
  let e := (ZMod.finEquiv d).toEquiv
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hz : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  let A := weylFourier (d := d) ζ
  refine ⟨A.submatrix e e, e.symm 0, ⟨?_, ?_⟩, ?_⟩
  · have ha : Aᴴ * A = 1 := mem_unitaryGroup_iff'.mp (weylFourier_mem_unitaryGroup hz)
    rw [conjTranspose_submatrix, submatrix_mul_equiv, ha, submatrix_one_equiv]
  · intro i j
    rw [Fintype.card_fin, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [submatrix_apply, A, weylFourier, of_apply, norm_div, norm_pow,
      hz.norm'_eq_one hd.ne', one_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv,
      Complex.ofReal_natCast]
  intro i j
  simp only [submatrix_apply, A, weylFourier, of_apply, Equiv.apply_symm_apply, ZMod.val_zero,
    mul_zero]

theorem Flat.product {I : Type} [Fintype I] [DecidableEq I] {D : I → ℕ}
    {U : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ}
    (h : ∀ i, Flat (U i)) : Flat (piKronecker U) := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [conjTranspose_piKronecker, piKronecker_mul]
    simp only [(h _).unit, piKronecker_one]
  simp only [piKronecker_apply, star_prod, ← prod_mul_distrib, (h _).flat,
    Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, prod_inv_distrib]

/-- Product version of the factor with controlled diagonal. -/
theorem Flat.factor_product {I : Type} [Fintype I] [DecidableEq I] {D : I → ℕ}
    (U : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (h : ∀ i, Flat (U i)) {a : ∀ i, Fin (D i) → ℝ} (x : ∀ i, Fin (D i))
    (ha : ∀ i j, a i j ∈ Set.Icc (0 : ℝ) (a i (x i))) :
    ∃ B : Matrix ((i : I) → Fin (D i)) ((i : I) → Fin (D i)) ℂ,
      B * Bᴴ = (piKronecker fun i ↦ U i * diagonal (fun j ↦ ((a i j ^ 2 : ℝ) : ℂ)) * (U i)ᴴ) ∧
      ∀ j, ‖B j j‖ = max 0 (2 * (∏ i, a i (x i)) - ∏ i, ∑ l, a i l) /
        (∏ i, (D i : ℝ)) := by
  have hB := (Flat.product h).factor (a := fun y ↦ ∏ i, a i (y i)) x
    (fun y ↦ ⟨prod_nonneg fun i _ ↦ (ha i (y i)).1,
      prod_le_prod₀ (fun i _ ↦ (ha i (y i)).1) fun i _ ↦ (ha i (y i)).2⟩)
  simp only [Fintype.card_pi, Fintype.card_fin, conjTranspose_piKronecker,
    ← prod_pow, Complex.ofReal_prod, Nat.cast_prod] at hB
  rw [← piKronecker_mul, ← piKronecker_mul, piKronecker_diagonal,
    Fintype.prod_sum (fun i k ↦ a i k)]
  exact hB

/-- The flat spectral criterion applies to products of unrelated
letters, with a single comparison of products. -/
theorem Flat.omit_product {I : Type} [Fintype I] {D : I → ℕ}
    (U : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (h : ∀ i, Flat (U i)) {a : ∀ i, Fin (D i) → ℝ} (x : ∀ i, Fin (D i))
    (ha : ∀ i j, a i j ∈ Set.Icc (0 : ℝ) (a i (x i)))
    (hs : 2 * ∏ i, a i (x i) ≤ ∏ i, ∑ j, a i j) :
    HasCoherenceNumberLE ((∏ i, D i) - 1)
      (piKronecker fun i ↦ U i * diagonal (fun j ↦ ((a i j ^ 2 : ℝ) : ℂ)) * (U i)ᴴ) := by
  classical
  have h' : 2 * ∏ i, a i (x i) ≤ ∑ y : (i : I) → Fin (D i), ∏ i, a i (y i) := by
    rw [← Fintype.prod_sum]
    exact hs
  have hB := (Flat.product h).omit_one (a := fun y ↦ ∏ i, a i (y i)) x
    (fun y ↦ ⟨prod_nonneg fun i _ ↦ (ha i (y i)).1,
      prod_le_prod₀ (fun i _ ↦ (ha i (y i)).1) fun i _ ↦ (ha i (y i)).2⟩) h'
  simp only [Fintype.card_pi, Fintype.card_fin, conjTranspose_piKronecker, ← prod_pow,
    Complex.ofReal_prod] at hB
  rw [← piKronecker_mul, ← piKronecker_mul, piKronecker_diagonal]
  exact hB

end Matrix.FullDimension
