/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LocalizationModulus
public import QICLean.ManyBody.Dynamics.ChordStability
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.Dynamics.DecayFunction.InteractionBounds
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Local approximation when distant terms commute with incident terms

Consider an observable supported on `S ⊆ D`. If the terms touching `S`
commute with the rest, the only relevant discarded strength comes
from terms meeting both `S` and the exterior of `D`. No growth factor
in time or summability condition on the graph is required.
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {A H K : Matrix (Config X) (Config X) ℂ} {S D : Finset V}
  {G : SimpleGraph V} {F : ℕ∞ → ℝ} {b : ℝ}

/-- Local approximation by the flow of `K` scaled by an optimal cosine,
or by zero if the angular budget reaches a quarter turn. -/
theorem exists_local_of_norm_sub_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hKD : K ∈ supportedOperators X D) (hA : A ∈ supportedOperators X D)
    (h : ‖H - K‖ ≤ b) (t : ℝ) :
    ∃ B ∈ supportedOperators X D,
      ‖heisenbergEvolution H t A - B‖ ≤ localizationModulus t b * ‖A‖ := by
  by_cases ht : 2 * (b * |t|) ≤ π / 2
  · have hB : heisenbergEvolution K t A ∈ supportedOperators X D :=
      mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators hKD t) hA)
        (hermitianUnitaryPath_mem_supportedOperators hKD (-t))
    let c := cos (2 * (b * |t|))
    refine ⟨c • heisenbergEvolution K t A, ?_, ?_⟩
    · rw [← Complex.coe_smul]
      exact (supportedOperators X D).smul_mem hB _
    rw [localizationModulus, min_eq_left ht]
    exact norm_heisenbergEvolution_sub_cos_smul_le hH hK t (r := 0)
      (by rw [zero_smul, sub_zero]; exact mul_le_mul_of_nonneg_right h (abs_nonneg t)) ht A
  refine ⟨0, zero_mem _, ?_⟩
  rw [sub_zero, norm_heisenbergEvolution hH, localizationModulus_eq_one (not_le.mp ht).le,
    one_mul]

/-- The interaction strength directly joining `S` to the complement of `D`. -/
noncomputable def Interaction.exteriorStrength (Φ : Interaction X T) (S D : Finset V) : ℝ :=
  ∑ i with ¬ Disjoint S (T i) ∧ ¬ Disjoint Dᶜ (T i), ‖Φ.term i‖

theorem Interaction.exteriorStrength_nonneg (Φ : Interaction X T) (S D : Finset V) :
    0 ≤ Φ.exteriorStrength S D := sum_nonneg fun _ _ ↦ norm_nonneg _

theorem Interaction.exteriorStrength_le
    (hb : HasDecayBound G T (fun i ↦ ‖Φ.term i‖) F b) (S D : Finset V) :
    Φ.exteriorStrength S D ≤ b * ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) :=
  hb.sum_meeting_le (fun _ ↦ norm_nonneg _) S Dᶜ

/-- The diagonal decay constraint caps the whole incident row. -/
theorem Interaction.exteriorStrength_singleton_le
    (hb : HasDecayBound G T (fun i ↦ ‖Φ.term i‖) F b) (x : V) (D : Finset V) :
    Φ.exteriorStrength {x} D ≤ min (b * F 0) (b * ∑ y ∈ Dᶜ, F (G.edist x y)) := by
  refine le_min ?_ (by simpa using Interaction.exteriorStrength_le hb {x} D)
  rw [← show G.edist x x = 0 by simp]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _) (hb x x)
  intro i hi
  have hx : x ∈ T i := by simpa using (mem_filter.mp hi).2.1
  exact mem_filter.mpr ⟨mem_univ _, hx, hx⟩

/-- **One-step localization.** Mutual commutation within the incident
terms and within the discarded distant terms is unnecessary. -/
theorem Interaction.exists_local_of_commute
    (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hc : ∀ i j, ¬ Disjoint S (T i) → Disjoint S (T j) → Commute (Φ.term i) (Φ.term j))
    (hSD : S ⊆ D) (hA : A ∈ supportedOperators X S) (t : ℝ) :
    ∃ B ∈ supportedOperators X D, ‖heisenbergEvolution Φ.hamiltonian t A - B‖ ≤
      localizationModulus t (Φ.exteriorStrength S D) * ‖A‖ := by
  let I := univ.filter fun i ↦ ¬ Disjoint S (T i)
  let O := univ.filter fun i ↦ Disjoint S (T i)
  let L := I.filter fun i ↦ Disjoint Dᶜ (T i)
  have he : Φ.hamiltonian = ∑ i ∈ I, Φ.term i + ∑ j ∈ O, Φ.term j :=
    (sum_filter_add_sum_filter_not univ (fun i ↦ Disjoint S (T i)) Φ.term).symm.trans
      (add_comm _ _)
  have hio : Commute (∑ i ∈ I, Φ.term i) (∑ j ∈ O, Φ.term j) :=
    Commute.sum_left _ _ _ fun i hi ↦ Commute.sum_right _ _ _ fun j hj ↦
      hc i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have ho : Commute (∑ j ∈ O, Φ.term j) A := Commute.sum_left _ _ _ fun j hj ↦
    (commute_of_mem_supportedOperators_of_disjoint hA (Φ.mem j) (mem_filter.mp hj).2).symm
  have hh (W : Finset ι) : (∑ i ∈ W, Φ.term i).IsHermitian :=
    (isSelfAdjoint_sum W fun i _ ↦ (hΦ i).isSelfAdjoint).isHermitian
  rw [he, heisenbergEvolution_add_of_commute hio ho]
  refine exists_local_of_norm_sub_le (hh I) (hh L) ?_ (supportedOperators_mono hSD hA) ?_ t
  · refine (supportedOperators X D).sum_mem fun i hi ↦ supportedOperators_mono ?_ (Φ.mem i)
    intro x hx
    by_contra hn
    exact disjoint_left.mp (mem_filter.mp hi).2 (mem_compl.mpr hn) hx
  rw [← sum_filter_add_sum_filter_not I (fun i ↦ Disjoint Dᶜ (T i)) Φ.term,
    add_sub_cancel_left]
  simpa only [I, filter_filter, Interaction.exteriorStrength] using
    norm_sum_le (I.filter fun i ↦ ¬Disjoint Dᶜ (T i)) Φ.term

end ManyBody
