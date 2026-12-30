/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.OrderedNorm

/-!
# Cost certificates for products of on-site unitaries

`HasOnsiteCost Z M w` certifies an expansion of `M` into products of
on-site unitaries on `Z` with ℓ¹ cost at most `w`. The inductive form
keeps sparse expansions sparse and avoids reindexing finite sums.
Conjugating by a support-preserving unitary preserves the cost, as
does inserting a unitary on a site already present in `Z`.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Finite linear combinations of products of on-site unitaries, with an
upper bound on the sum of absolute coefficients. -/
inductive HasOnsiteCost (Z : Finset Ω) : Op → ℝ → Prop where
  /-- The empty sum. -/
  | zero : HasOnsiteCost Z 0 0
  /-- A single tensor product, represented by commuting on-site factors. -/
  | atom (u : Ω → Op) (hs : ∀ x, u x ∈ supportedOperators X {x})
      (hu : ∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ) :
      HasOnsiteCost Z (Z.toList.map u).prod 1
  /-- Concatenating expansions adds costs. -/
  | add {M N : Op} {c d : ℝ} :
      HasOnsiteCost Z M c → HasOnsiteCost Z N d → HasOnsiteCost Z (M + N) (c + d)
  /-- Multiply all coefficients by the same scalar. -/
  | smul (a : ℂ) {M : Op} {c : ℝ} :
      HasOnsiteCost Z M c → HasOnsiteCost Z (a • M) (‖a‖ * c)
  /-- Allow slack in the cost estimate. -/
  | mono {M : Op} {c d : ℝ} : HasOnsiteCost Z M c → c ≤ d → HasOnsiteCost Z M d

namespace HasOnsiteCost

variable {Z : Finset Ω} {M N : Matrix (Config X) (Config X) ℂ} {w : ℝ}

theorem nonneg (h : HasOnsiteCost Z M w) : 0 ≤ w := by
  induction h with
  | zero => exact le_rfl
  | atom => exact zero_le_one
  | add _ _ ih ih' => exact add_nonneg ih ih'
  | smul a _ ih => exact mul_nonneg (norm_nonneg a) ih
  | mono _ hle ih => exact ih.trans hle

theorem neg (h : HasOnsiteCost Z M w) : HasOnsiteCost Z (-M) w := by
  simpa using h.smul (-1)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Op} {c : ι → ℝ}
    (h : ∀ i ∈ s, HasOnsiteCost Z (f i) (c i)) :
    HasOnsiteCost Z (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Every supported operator admits a certificate of cost at most its
norm times the Hilbert-space dimension of its support. -/
theorem of_supported [∀ v, Nonempty (X v)] (h : M ∈ supportedOperators X Z) :
    HasOnsiteCost Z M ((∏ v ∈ Z, (Fintype.card (X v) : ℝ)) * ‖M‖) := by
  obtain ⟨n, c, u, hs, hu, he, hw⟩ := exists_onsite_unitary_expansion_le_prod Z h
  refine mono ?_ hw
  rw [he]
  exact sum Finset.univ fun i _ ↦ by simpa using (atom (Z := Z) (u i) (hs i) (hu i)).smul (c i)

/-- A linear map taking atoms to cost-one operators is contractive on
every certificate. -/
theorem map (h : HasOnsiteCost Z M w) (T : Op →ₗ[ℂ] Op)
    (hT : ∀ u : Ω → Op, (∀ x, u x ∈ supportedOperators X {x}) →
      (∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ) →
      HasOnsiteCost Z (T (Z.toList.map u).prod) 1) :
    HasOnsiteCost Z (T M) w := by
  induction h with
  | zero => rw [map_zero]; exact zero
  | atom u hs hu => exact hT u hs hu
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | smul a _ ih => rw [map_smul]; exact ih.smul a
  | mono _ hle ih => exact ih.mono hle

/-- It suffices to estimate a linear map on single products. -/
theorem orderedProductNorm_map_le (h : HasOnsiteCost Z M w) {R S : Finset Ω}
    (hcover : R ∪ S = Finset.univ) (T : Op →ₗ[ℂ] Op) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ u : Ω → Op, (∀ x, u x ∈ supportedOperators X {x}) →
      (∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ) →
      orderedProductNorm R S (T (Z.toList.map u).prod) ≤ b) :
    orderedProductNorm R S (T M) ≤ w * b := by
  induction h with
  | zero => simp
  | atom u hs hu => rw [one_mul]; exact hT u hs hu
  | add _ _ ih ih' =>
    rw [map_add, add_mul]
    exact (orderedProductNorm_add_le hcover _ _).trans (add_le_add ih ih')
  | smul a _ ih =>
    rw [map_smul, orderedProductNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  | mono _ hle ih => exact ih.trans (mul_le_mul_of_nonneg_right hle hb)

theorem orderedProductNorm_le (h : HasOnsiteCost Z M w) {R S : Finset Ω}
    (hcover : R ∪ S = Finset.univ) : orderedProductNorm R S M ≤ w := by
  refine le_trans (h.orderedProductNorm_map_le hcover LinearMap.id zero_le_one ?_) (mul_one _).le
  intro u hs hu
  rw [LinearMap.id_apply, ← Matrix.mul_one (Z.toList.map u).prod,
    orderedProductNorm_mul_onsite_left hcover _ _ (fun x _ ↦ hs x) (fun x _ ↦ hu x)]
  exact orderedProductNorm_one_le _ _

theorem norm_le (h : HasOnsiteCost Z M w) : ‖M‖ ≤ w :=
  (norm_le_orderedProductNorm (Finset.union_compl Z) M).trans
    (h.orderedProductNorm_le (Finset.union_compl Z))

private theorem conj_prod (U : Op) (hU : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (u : Ω → Op) (l : List Ω) :
    Uᴴ * (l.map u).prod * U = (l.map fun x ↦ Uᴴ * u x * U).prod := by
  have h₁ : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h₂ : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  induction l with
  | nil => simp [h₂]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, h₁, Matrix.one_mul]

/-- Support-preserving unitary changes of basis do not increase
the coefficient cost. -/
theorem conj (h : HasOnsiteCost Z M w) (U : Op) (hU : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hs : ∀ Y A, A ∈ supportedOperators X Y → Uᴴ * A * U ∈ supportedOperators X Y) :
    HasOnsiteCost Z (Uᴴ * M * U) w := by
  let T : Op →ₗ[ℂ] Op :=
    { toFun A := Uᴴ * A * U
      map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  refine h.map T fun u huv hu ↦ ?_
  change HasOnsiteCost Z (Uᴴ * (Z.toList.map u).prod * U) 1
  rw [conj_prod U hU]
  exact atom _ (fun x ↦ hs _ _ (huv x)) fun x ↦
    mul_mem (mul_mem (Unitary.star_mem hU) (hu x)) hU

private theorem insert_prod {x : Ω} (L R : Op)
    (hL : L ∈ supportedOperators X {x}) (hR : R ∈ supportedOperators X {x})
    (u : Ω → Op) (hu : ∀ y, u y ∈ supportedOperators X {y})
    (l : List Ω) (hl : l.Nodup) (hx : x ∈ l) :
    L * (l.map u).prod * R =
      (l.map (Function.update u x (L * u x * R))).prod := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have hm : l.map (Function.update u x (L * u x * R)) = l.map u :=
        List.map_congr_left fun z hz ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _
      have hc : Commute R (l.map u).prod := by
        apply Commute.list_prod_right
        intro A hA
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hA
        exact commute_of_mem_supportedOperators_of_disjoint hR (hu z)
          (Finset.disjoint_singleton_left.mpr fun he ↦
            hy ((Finset.mem_singleton.mp he).symm ▸ hz))
      rw [hm, Function.update_self, Matrix.mul_assoc _ R, hc.eq]
      simp only [Matrix.mul_assoc]
    · have hne : y ≠ x := by rintro rfl; contradiction
      have hc := commute_of_mem_supportedOperators_of_disjoint hL (hu y)
        (Finset.disjoint_singleton_left.mpr (by simp [Ne.symm hne]))
      rw [Function.update_of_ne hne, ← ih hl hx, ← Matrix.mul_assoc L, hc.eq]
      simp only [Matrix.mul_assoc]

/-- Inserting unitaries at one of the sites of the support leaves
the cost unchanged. In particular a one-site commutator costs at most
twice the original cost, with no extra factor of the local dimension. -/
theorem insert_unitaries (h : HasOnsiteCost Z M w) {x : Ω} (hx : x ∈ Z) {L R : Op}
    (hL : L ∈ supportedOperators X {x}) (hR : R ∈ supportedOperators X {x})
    (hl : L ∈ Matrix.unitaryGroup (Config X) ℂ) (hr : R ∈ Matrix.unitaryGroup (Config X) ℂ) :
    HasOnsiteCost Z (L * M * R) w := by
  let T : Op →ₗ[ℂ] Op :=
    { toFun A := L * A * R
      map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  refine h.map T fun u hs hu ↦ ?_
  change HasOnsiteCost Z (L * (Z.toList.map u).prod * R) 1
  rw [insert_prod L R hL hR u hs _ Z.nodup_toList (Finset.mem_toList.mpr hx)]
  refine atom _ (fun y ↦ ?_) (fun y ↦ ?_)
  · by_cases he : y = x
    · subst y
      rw [Function.update_self]
      exact mul_mem (mul_mem hL (hs x)) hR
    rw [Function.update_of_ne he]
    exact hs y
  · by_cases he : y = x
    · subst y
      rw [Function.update_self]
      exact mul_mem (mul_mem hl (hu x)) hr
    rw [Function.update_of_ne he]
    exact hu y

theorem commutator (h : HasOnsiteCost Z M w) {x : Ω} (hx : x ∈ Z)
    (hs : N ∈ supportedOperators X {x}) (hu : N ∈ Matrix.unitaryGroup (Config X) ℂ) :
    HasOnsiteCost Z (N * M - M * N) (2 * w) := by
  have hl := h.insert_unitaries hx hs (one_mem _) hu (one_mem _)
  have hr := h.insert_unitaries hx (one_mem _) hs (one_mem _) hu
  rw [Matrix.mul_one] at hl
  rw [Matrix.one_mul] at hr
  rw [sub_eq_add_neg, two_mul]
  exact hl.add hr.neg

end HasOnsiteCost

end ManyBody
