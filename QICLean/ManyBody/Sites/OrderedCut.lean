/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.OrderedNorm
public import QICLean.ManyBody.Sites.RegionProducts
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Ordered multiplication bounds from a single cut

To multiply on the left, split the support between the left region
and its complement. The cost depends on the smaller dimension across
this cut even when the two regions in the ordered product overlap.
Thus a `k`-body multiplier costs at most `2 d^⌊k/2⌋`, and there is no
dimension loss at all when the support does not cross the cut.
-/

@[expose] public section

open Matrix Matrix.Grothendieck Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {R S Z : Finset Ω} {M : Matrix (Config X) (Config X) ℂ}

/-- Overhead for splitting the support `Z` at the cut `R : Rᶜ`. -/
noncomputable def cutExpansion (X : Ω → Type*) [∀ x, Fintype (X x)]
    (R Z : Finset Ω) : ℝ :=
  testCost (min (Fintype.card (RegionConfig X (Z ∩ R))) (Fintype.card (RegionConfig X (Z \ R))))

section
omit [Fintype Ω] [∀ x, DecidableEq (X x)]

theorem cutExpansion_nonneg (R Z : Finset Ω) : 0 ≤ cutExpansion X R Z :=
  testCost_nonneg _

theorem cutExpansion_le_one (h : Z ⊆ R ∨ Disjoint Z R) : cutExpansion X R Z ≤ 1 := by
  unfold cutExpansion
  suffices min (Fintype.card (RegionConfig X (Z ∩ R))) (Fintype.card (RegionConfig X (Z \ R))) ≤ 1
      by simpa using testCost_le_sq this
  rcases h with h | h
  · apply min_le_of_right_le
    simp [sdiff_eq_empty_iff_subset.mpr h]
  · apply min_le_of_left_le
    simp [disjoint_iff_inter_eq_empty.mp h]

/-- The power counts sites on the smaller side of the support. -/
theorem cutExpansion_le_half_pow {k d : ℕ} (R : Finset Ω) (hk : Z.card ≤ k)
    (hd : ∀ x ∈ Z, Fintype.card (X x) ≤ d) :
    cutExpansion X R Z ≤ 2 * ((max 1 d : ℕ) : ℝ) ^ (k / 2) := by
  have h : ∀ P ⊆ Z, P.card ≤ k / 2 →
      Fintype.card (RegionConfig X P) ≤ (max 1 d) ^ (k / 2) := by
    intro P hp hc
    rw [card_regionConfig]
    refine le_trans (b := ∏ _x ∈ P, max 1 d)
      (prod_le_prod fun x hx ↦ (hd x (hp hx)).trans (le_max_right _ _)) ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) hc
  rw [← Nat.cast_pow]
  apply testCost_le_two_mul
  have hs := card_inter_add_card_sdiff Z R
  by_cases hle : (Z ∩ R).card ≤ k / 2
  · exact min_le_of_left_le (h _ inter_subset_left hle)
  exact min_le_of_right_le (h _ sdiff_subset (by omega))

end

/-- Multiplication on the left only pays for the split across `R : Rᶜ`. -/
theorem orderedProductNorm_mul_left_le_cut (hcover : R ∪ S = univ)
    (hM : M ∈ supportedOperators X Z) (N : Op) :
    orderedProductNorm R S (M * N) ≤
      cutExpansion X R Z * ‖M‖ * orderedProductNorm R S N := by
  have hU : Z ∩ R ∪ Z \ R = Z := by ext x; simp
  have hs : Z \ R ⊆ S := fun x hx ↦
    (mem_union.mp (show x ∈ R ∪ S by rw [hcover]; exact mem_univ _)).resolve_left
      (mem_sdiff.mp hx).2
  let T : Set Op := {K | orderedProductNorm R S (K * N) ≤ orderedProductNorm R S N}
  have ht : Convex ℝ T := by
    intro A ha B hb a b ha' hb' hab
    change orderedProductNorm R S ((a • A + b • B) * N) ≤ _
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    refine (orderedProductNorm_add_le hcover _ _).trans ?_
    rw [orderedProductNorm_real_smul, orderedProductNorm_real_smul, abs_of_nonneg ha',
      abs_of_nonneg hb']
    refine (add_le_add (mul_le_mul_of_nonneg_left ha ha')
      (mul_le_mul_of_nonneg_left hb hb')).trans_eq ?_
    rw [← add_mul, hab, one_mul]
  have hm : M ∈ supportedOperators X (Z ∩ R ∪ Z \ R) := by rwa [hU]
  obtain ⟨W, hw, he⟩ := exists_scaled_of_convex_unitary_products
    (disjoint_sdiff_inter Z R).symm hm ht (fun A hA hu B hB hv ↦ by
      change orderedProductNorm R S (A * B * N) ≤ _
      rw [Matrix.mul_assoc, orderedProductNorm_mul_unitary_left
        (supportedOperators_mono inter_subset_right hA) hu,
        orderedProductNorm_mul_commuting_unitary_left
          (supportedOperators_mono (show Z \ R ⊆ Rᶜ from
            fun _ hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2) hB)
          (supportedOperators_mono hs hB) hv])
  change M = (cutExpansion X R Z * ‖M‖) • W at he
  have hp := mul_nonneg (cutExpansion_nonneg (X := X) R Z) (norm_nonneg M)
  conv_lhs => rw [he, Matrix.smul_mul, orderedProductNorm_real_smul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hw hp

/-- The right multiplier uses the cut at the second region instead. -/
theorem orderedProductNorm_mul_right_le_cut (hcover : R ∪ S = univ)
    (hM : M ∈ supportedOperators X Z) (N : Op) :
    orderedProductNorm R S (N * M) ≤
      cutExpansion X S Z * ‖M‖ * orderedProductNorm R S N := by
  rw [← orderedProductNorm_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose M]
  have h := orderedProductNorm_mul_left_le_cut (R := S) (S := R)
    (by rwa [union_comm]) (star_mem hM) Nᴴ
  rwa [norm_star, orderedProductNorm_conjTranspose] at h

/-- Choose the better of the cuts, even for overlapping regions. -/
theorem orderedProductNorm_le_cut (hcover : R ∪ S = univ) (hM : M ∈ supportedOperators X Z) :
    orderedProductNorm R S M ≤ min (cutExpansion X R Z) (cutExpansion X S Z) * ‖M‖ := by
  rw [min_mul_of_nonneg _ _ (norm_nonneg M)]
  have hl := orderedProductNorm_mul_left_le_cut hcover hM 1
  have hr := orderedProductNorm_mul_right_le_cut hcover hM 1
  rw [Matrix.mul_one] at hl
  rw [Matrix.one_mul] at hr
  exact le_min (hl.trans (mul_le_of_le_one_right (mul_nonneg (cutExpansion_nonneg _ _)
    (norm_nonneg _)) (orderedProductNorm_one_le _ _))) (hr.trans (mul_le_of_le_one_right
      (mul_nonneg (cutExpansion_nonneg _ _) (norm_nonneg _)) (orderedProductNorm_one_le _ _)))

end ManyBody
