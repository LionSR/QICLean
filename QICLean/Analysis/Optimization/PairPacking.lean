/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Incidence
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity.Finset

/-!
# Rounding a pair packing to a permutation

Place each edge weight in both orientations, then put unused site
budget on the diagonal. Birkhoff decomposition preserves the available
edges, including when there are isolated vertices or parallel terms.
-/

@[expose] public section

open Finset Equiv Matrix

namespace Incidence

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {Γ : Finset V} {I : Finset ι} {w : ι → ℝ} {B : ℝ}

private theorem exists_permutation {M : Matrix V V ℝ} (hM : M ∈ doublyStochastic ℝ V)
    (p : V → V → ℝ) :
    ∃ σ : Perm V, (∀ x, 0 < M x (σ x)) ∧ ∑ x, ∑ y, M x y * p x y ≤ ∑ x, p x (σ x) := by
  classical
  obtain ⟨a, ha, ha₁, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let J := univ.filter fun σ ↦ 0 < a σ
  have hJ : ∑ σ ∈ J, a σ = 1 :=
    (sum_filter_of_ne fun σ _ hn ↦ (ha σ).lt_of_ne hn.symm).trans ha₁
  have hj : J.Nonempty := nonempty_of_sum_ne_zero (hJ ▸ one_ne_zero : ∑ σ ∈ J, a σ ≠ 0)
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image J (fun τ ↦ ∑ x, p x (τ x)) hj
  refine ⟨σ, fun x ↦ ?_, ?_⟩
  · rw [Matrix.sum_apply]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun τ ↦ (a τ • τ.permMatrix ℝ) x (σ x))
      ?_ (mem_univ σ))
    · simpa [Perm.permMatrix, PEquiv.toMatrix_apply] using (mem_filter.mp hσ).2
    intro τ _
    simp only [Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply]
    split <;> simp [ha]
  calc
    _ = ∑ τ, a τ * ∑ x, p x (τ x) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
      simp_rw [sum_comm (γ := V) (α := Perm V)]
      refine sum_congr rfl fun τ _ ↦ ?_
      simp [Perm.permMatrix, PEquiv.toMatrix_apply, ite_mul, Finset.mul_sum]
    _ = ∑ τ ∈ J, a τ * ∑ x, p x (τ x) :=
      (sum_filter_of_ne fun τ _ hn ↦ (ha τ).lt_of_ne (left_ne_zero_of_mul hn).symm).symm
    _ ≤ ∑ τ ∈ J, a τ * ∑ x, p x (σ x) :=
      sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left (hmax τ hτ) (ha τ)
    _ = _ := by rw [← sum_mul, hJ, one_mul]

private noncomputable def mass (T : ι → Finset V) (I : Finset ι) (w : ι → ℝ)
    (x y : V) : ℝ := ∑ i ∈ I with x ∈ T i ∧ y ∈ T i ∧ x ≠ y, w i

private theorem mass_row (hw : Packing T (fun _ ↦ B) w)
    (ht : ∀ i ∈ I, (T i).card = 2) (x : V) : ∑ y, mass T I w x y ≤ B := by
  calc
    _ = ∑ i ∈ I with x ∈ T i, w i := by
      simp only [mass, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i hi ↦ ?_
      by_cases hx : x ∈ T i
      · simp only [hx, true_and, ite_true]
        rw [← sum_filter, sum_const, show univ.filter (fun y ↦ y ∈ T i ∧ x ≠ y) =
          (T i).erase x by ext y; simp [ne_comm, and_comm], card_erase_of_mem hx, ht i hi]
        simp
      simp [hx]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (subset_univ I)) fun i _ _ ↦ hw.1 i).trans (hw.2 x)

omit [Fintype ι] in
private theorem mass_sum (T : ι → Finset V) (I : Finset ι) (w : ι → ℝ)
    {p : V → V → ℝ} (hp : ∀ x, p x x = 0) :
    ∑ x, ∑ y, mass T I w x y * p x y = ∑ i ∈ I, w i * ∑ x ∈ T i, ∑ y ∈ T i, p x y := by
  simp only [mass, sum_filter, sum_mul, ite_mul, zero_mul]
  have hm (x y : V) (i : ι) :
      (if x ∈ T i ∧ y ∈ T i ∧ x ≠ y then w i * p x y else 0) =
      if x ∈ T i then (if y ∈ T i then w i * p x y else 0) else 0 := by
    by_cases h : x = y
    · subst y
      simp [hp]
    simp [h, ite_and]
  simp_rw [hm, sum_comm (γ := V) (α := ι)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [sum_ite_irrel, sum_ite_mem, Finset.mul_sum]

/-- A single permutation of the sites, staying on allowed pairs, pays
at least the total directed reward of the fractional packing. -/
theorem Packing.exists_perm (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i ∈ I, (T i).card = 2) {p : V → V → ℝ} (hp : ∀ x, p x x = 0) :
    ∃ σ : Perm V, (∀ x, σ x ≠ x → ∃ i ∈ I, T i = {x, σ x}) ∧
      ∑ i ∈ I, w i * ∑ x ∈ T i, ∑ y ∈ T i, p x y ≤ B * ∑ x, p x (σ x) := by
  classical
  rcases hb.eq_or_lt with hz | hb
  · refine ⟨1, by simp, ?_⟩
    rw [← hz, zero_mul]
    refine sum_nonpos fun i hi ↦ ?_
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [ht i hi]; decide : 0 < (T i).card)
    have he := single_le_sum (f := w) (fun j _ ↦ hw.1 j)
      (show i ∈ univ.filter (fun j ↦ x ∈ T j) from mem_filter.mpr ⟨mem_univ _, hx⟩)
    rw [le_antisymm (he.trans ((hw.2 x).trans_eq hz.symm)) (hw.1 i), zero_mul]
  let m := mass T I w
  let r (x : V) := B - ∑ y, m x y
  let M : Matrix V V ℝ := .of fun x y ↦ (m x y + (diagonal r) x y) / B
  have hs (x y : V) : m x y = m y x := by
    unfold m mass
    congr 1
    ext i
    simp [ne_comm, and_left_comm]
  have hr (x : V) : ∑ y, M x y = 1 := by
    simp only [M, of_apply, ← sum_div, sum_add_distrib, diagonal_apply, sum_ite_eq,
      mem_univ, ite_true, r]
    rw [add_sub_cancel, div_self hb.ne']
  have hM : M ∈ doublyStochastic ℝ V := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun x y ↦ ?_, hr, fun y ↦ ?_⟩
    · refine div_nonneg (add_nonneg (sum_nonneg fun i _ ↦ hw.1 i) ?_) hb.le
      rw [diagonal_apply]
      split
      · exact sub_nonneg.mpr (mass_row hw ht _)
      exact le_rfl
    refine (sum_congr rfl (g := fun x ↦ M y x) fun x _ ↦ ?_).trans (hr y)
    by_cases he : x = y
    · rw [he]
    simp [M, diagonal_apply_ne _ he, diagonal_apply_ne _ (Ne.symm he), hs x y]
  obtain ⟨σ, hσ, hb'⟩ := exists_permutation hM p
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    have hm := hσ x
    simp only [M, of_apply, diagonal_apply_ne _ hx.symm, add_zero,
      div_pos_iff_of_pos_right hb] at hm
    obtain ⟨i, hi⟩ := nonempty_of_sum_ne_zero hm.ne'
    obtain ⟨hi, h₁, h₂, -⟩ := mem_filter.mp hi
    exact ⟨i, hi, (eq_of_subset_of_card_le
      (insert_subset h₁ (singleton_subset_iff.mpr h₂))
      (by rw [ht i hi, card_pair hx.symm])).symm⟩
  rw [← mass_sum T I w hp]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb' hb.le)
  simp only [Finset.mul_sum, M, of_apply, ← mul_assoc, mul_div_cancel₀ _ hb.ne']
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : x = y
  · subst y
    simp [hp]
  simp [diagonal_apply_ne _ h, m]

end Incidence
