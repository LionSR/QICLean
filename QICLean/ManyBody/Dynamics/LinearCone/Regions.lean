/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DrivenMidpoint
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Dynamics.SiteWeights
import QICLean.ManyBody.Sites.Twirl

/-!
# From single sites to two arbitrary regions

Use duality once at each end. The resulting double sum has no dimension
factors and can be bounded by either row or column summation.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.DrivenInteraction

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable (P : DrivenInteraction G X T F) {A B : Matrix (Config X) (Config X) ℂ}
  {S D : Finset V}

/-- Reverse the drive, preserving its integrated cost. -/
noncomputable def reverse : DrivenInteraction G X T F :=
  P.segment ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

theorem length_reverse : P.reverse.length = P.length := by
  rw [reverse, length_segment, intervalIntegral.integral_symm, abs_neg]
  exact abs_of_nonneg P.length_nonneg

/-- The commutator norm agrees with the reversed expression. -/
theorem norm_commutator_reverse (A B : Op) :
    ‖P.evolve A * B - B * P.evolve A‖ =
      ‖P.reverse.evolve B * A - A * P.reverse.evolve B‖ := by
  have h : P.path 1 * (P.path 1)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (P.unitary ⟨zero_le_one, le_rfl⟩)
  rw [P.norm_commutator_segment ⟨zero_le_one, le_rfl⟩, norm_sub_rev]
  simp only [reverse, evolve, path_segment_one, h, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- A collection of one-site estimates suffices for an arbitrary initial region. -/
theorem norm_commutator_le_sum_sites (hA : A ∈ supportedOperators X S) (B : Op)
    {g : V → ℝ} (h : ∀ x ∈ S, ∀ U ∈ supportedOperators X {x}, ‖U‖ ≤ 1 →
      ‖P.evolve U * B - B * P.evolve U‖ ≤ g x) :
    ‖P.evolve A * B - B * P.evolve A‖ ≤ 2 * ‖A‖ * ∑ x ∈ S, g x := by
  rw [P.norm_commutator_reverse]
  refine (norm_commutator_le_norm_sub_regionExpectation_compl hA _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (norm_sub_regionExpectation_le Sᶜ _ g fun x hx U hU hu ↦ ?_).trans_eq
    (by rw [compl_compl])
  rw [← P.norm_commutator_reverse]
  exact h x (by simpa using hx) U hU (CStarRing.norm_le_one_of_mem_unitary hu)

/-- Localization from site bounds on arbitrary pairs across a cut. -/
theorem norm_sub_regionExpectation_le_sum_sites (D : Finset V)
    (hA : A ∈ supportedOperators X S) {g : V → V → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ Dᶜ, ∀ U ∈ supportedOperators X {x}, ∀ W ∈ supportedOperators X {y},
      ‖U‖ ≤ 1 → ‖W‖ ≤ 1 → ‖P.evolve U * W - W * P.evolve U‖ ≤ g x y) :
    ‖P.evolve A - regionExpectation D (P.evolve A)‖ ≤
      2 * ‖A‖ * ∑ x ∈ S, ∑ y ∈ Dᶜ, g x y := by
  rw [sum_comm, mul_sum]
  refine norm_sub_regionExpectation_le _ _ _ fun y hy W hW hw ↦ ?_
  exact P.norm_commutator_le_sum_sites hA W fun x hx U hU hu ↦
    h x hx y (mem_compl.mpr hy) U hU W hW hu (CStarRing.norm_le_one_of_mem_unitary hw)

/-- Commutator bound for a pair of regions from contraction tests. -/
theorem norm_commutator_le_sum_pairs (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X D) {g : V → V → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ D, ∀ U ∈ supportedOperators X {x}, ∀ W ∈ supportedOperators X {y},
      ‖U‖ ≤ 1 → ‖W‖ ≤ 1 → ‖P.evolve U * W - W * P.evolve U‖ ≤ g x y) :
    ‖P.evolve A * B - B * P.evolve A‖ ≤
      4 * ‖A‖ * ‖B‖ * ∑ x ∈ S, ∑ y ∈ D, g x y := by
  have h₁ := P.norm_sub_regionExpectation_le_sum_sites Dᶜ hA
    (g := g) (by rwa [compl_compl])
  rw [compl_compl] at h₁
  exact (norm_commutator_le_norm_sub_regionExpectation_compl hB _).trans
    ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq (by ring))

end ManyBody.DrivenInteraction
