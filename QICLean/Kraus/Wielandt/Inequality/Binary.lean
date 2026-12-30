/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Inequality.Shitov

/-!
# Choosing a basis of a two-dimensional Kraus span

The first basis element may be prescribed. We use this with an
invertible element in the quadratic growth calculation.
-/

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {ι : Type*} {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
variable {K : ι → Matrix (Fin D) (Fin D) ℂ} {P : Matrix (Fin D) (Fin D) ℂ}

/-- A nonzero element and an independent element form a basis in rank two. -/
theorem wordSpan_one_eq_span_pair (hd : krausRank K = 2)
    (hP : P ∈ wordSpan K 1) (hne : P ≠ 0)
    {A : Mat} (hA : A ∈ wordSpan K 1) (ha : A ∉ ℂ ∙ P) :
    wordSpan K 1 = Submodule.span ℂ {A, P} := by
  change finrank ℂ (wordSpan K 1) = 2 at hd
  refine Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)
  · exact Submodule.span_le.mpr (Set.insert_subset hA (Set.singleton_subset_iff.mpr hP))
  · rw [Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton ha,
      finrank_span_singleton hne, hd]

/-- Complete a specified nonzero matrix to a basis of a two-dimensional
Kraus span. -/
theorem exists_wordSpan_one_eq_span_pair (hd : krausRank K = 2)
    (hP : P ∈ wordSpan K 1) (hne : P ≠ 0) :
    ∃ A ∈ wordSpan K 1, A ∉ ℂ ∙ P ∧ wordSpan K 1 = Submodule.span ℂ {A, P} := by
  change finrank ℂ (wordSpan K 1) = 2 at hd
  have h : ¬wordSpan K 1 ≤ ℂ ∙ P := by
    intro h
    have he := Submodule.finrank_mono h
    rw [hd, finrank_span_singleton hne] at he
    omega
  obtain ⟨A, hA, ha⟩ := Set.not_subset.mp h
  exact ⟨A, hA, ha, wordSpan_one_eq_span_pair hd hP hne hA ha⟩

end Kraus
