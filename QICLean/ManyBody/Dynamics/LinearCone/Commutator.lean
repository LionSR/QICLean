/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionProjection
import QICLean.ManyBody.Dynamics.SiteWeights
import QICLean.ManyBody.Sites.Twirl

/-!
# Commutators from ordered one-site bounds

Expose one site at a time in any prescribed order. At the step that
adds `z` only the earlier sites can contribute to the commutator with
the other operator. No local-dimension factor enters.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {A B H : Matrix (Config X) (Config X) ℂ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A bound on the commutator with every on-site unitary. -/
def HasSiteCommutators (A : Op) (a : V → ℝ) : Prop :=
  ∀ z : V, ∀ U ∈ supportedOperators X {z}, U ∈ unitary Op → ‖A * U - U * A‖ ≤ a z

variable {a b : V → ℝ}

theorem HasSiteCommutators.nonneg (h : HasSiteCommutators A a) (z : V) : 0 ≤ a z := by
  simpa using h z 1 (one_mem _) (one_mem _)

theorem HasSiteCommutators.norm_sub_compl_le (h : HasSiteCommutators A a) (D : Finset V) :
    ‖A - regionExpectation Dᶜ A‖ ≤ ∑ z ∈ D, a z :=
  (norm_sub_regionExpectation_le Dᶜ _ a fun z _ ↦ h z).trans_eq (by rw [compl_compl])

/-- Adding a site to any region costs at most the original one-site bound. -/
theorem HasSiteCommutators.norm_sub_erase_le (h : HasSiteCommutators A a)
    (D : Finset V) (z : V) :
    ‖regionExpectation D A - regionExpectation (D.erase z) A‖ ≤ a z := by
  have he : D.erase z = D ∩ {z}ᶜ := by ext; simp [and_comm]
  rw [he, ← regionExpectation_inter, ← regionExpectation_sub]
  exact (norm_regionExpectation_le _).trans
    ((h.norm_sub_compl_le {z}).trans_eq (sum_singleton _ _))

variable {ι : Type*} [LinearOrder ι]

private theorem norm_commutator_ordered (ha : HasSiteCommutators A a)
    (hb : HasSiteCommutators B b) (r : V → ι) (D : Finset V) :
    ‖regionExpectation D A * B - B * regionExpectation D A‖ ≤
      ∑ z ∈ D, 2 * a z * ∑ w with r w ≤ r z, b w := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
  rcases D.eq_empty_or_nonempty with rfl | hD
  · have hB : B ∈ supportedOperators X univ := by rw [supportedOperators_univ]; trivial
    have h := commute_of_mem_supportedOperators_of_disjoint
      (regionExpectation_mem_supportedOperators ∅ A) hB (disjoint_empty_left _)
    rw [h.eq, sub_self, norm_zero, sum_empty]
  obtain ⟨z, hz, hmax⟩ := exists_max_image D r hD
  let Δ := regionExpectation D A - regionExpectation (D.erase z) A
  have hΔ : Δ ∈ supportedOperators X D := sub_mem
    (regionExpectation_mem_supportedOperators D A)
    (supportedOperators_mono (erase_subset z D)
      (regionExpectation_mem_supportedOperators (D.erase z) A))
  have h₁ : ‖Δ * B - B * Δ‖ ≤ 2 * a z * ∑ w with r w ≤ r z, b w := by
    rw [norm_sub_rev]
    refine (norm_commutator_le_norm_sub_regionExpectation_compl hΔ B).trans ?_
    have h₂ := ha.norm_sub_erase_le D z
    have h₃ : ‖B - regionExpectation Dᶜ B‖ ≤ ∑ w with r w ≤ r z, b w :=
      (hb.norm_sub_compl_le D).trans (sum_le_sum_of_subset_of_nonneg
        (fun w hw ↦ mem_filter.mpr ⟨mem_univ _, hmax w hw⟩) fun w _ _ ↦ hb.nonneg w)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ zero_le_two) h₃ (norm_nonneg _)
      (mul_nonneg zero_le_two (ha.nonneg z))
  rw [← add_sum_erase _ _ hz]
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add h₁
    (ih _ (erase_ssubset hz))))
  simp only [Δ, Matrix.sub_mul, Matrix.mul_sub]
  congr 1
  abel

/-- Ordered double sum bound. A site `z` from the first operator can be paired
only with sites `w` of no greater rank from the second. Ties are allowed. -/
theorem HasSiteCommutators.norm_commutator_le (ha : HasSiteCommutators A a)
    (hb : HasSiteCommutators B b) (r : V → ι) :
    ‖A * B - B * A‖ ≤ ∑ z, 2 * a z * ∑ w with r w ≤ r z, b w := by
  have hA : A ∈ supportedOperators X univ := by rw [supportedOperators_univ]; trivial
  simpa only [regionExpectation_of_mem_supportedOperators hA] using
    norm_commutator_ordered ha hb r univ

end ManyBody
