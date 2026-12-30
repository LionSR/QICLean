/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.RankOne
public import QICLean.Kraus.Wielandt.ExactLength.Commutator
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basic
import QICLean.Kraus.Wielandt.Shitov.Quadratic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Algebra.Order.Algebra
import Mathlib.RingTheory.LocalRing.Basic

/-!
# A bound of `n² - 1` for exact matrix products

Over any field, a set of square matrices of size `n` whose products of some fixed
positive length span the full algebra has the same property at every length at least
`n² - 1`. In dimensions zero and one the empty product already spans the algebra.
-/

@[expose] public section

namespace Wielandt

open Module
open scoped Pointwise

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype I] [DecidableEq I] {N k : ℕ}

/-- A bound of `n² - 1` for powers of a space of endomorphisms. -/
theorem endSubmodule_pow_eq_top_of_sq_sub_one (S : Submodule F (End F V))
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hk : finrank F V ^ 2 - 1 ≤ k) :
    S ^ k = ⊤ := by
  by_cases hn : 2 ≤ finrank F V
  · let b := finBasis F S
    let A := S.subtype ∘ b
    have hs : Submodule.span F (Set.range A) = S := by
      rw [show A = S.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
        b.span_eq, Submodule.map_top, Submodule.range_subtype]
    simpa only [hs] using wordSpan_eq_top_of_sq_sub_one A hn hN (by rwa [hs]) hk
  · apply endSubmodule_pow_eq_top_of_shitov_bound S hN hfull
    rcases (show finrank F V = 0 ∨ finrank F V = 1 by omega) with h | h <;> simp [h]

private theorem map_toLin_pow_eq_top_iff (S : Submodule F (Matrix I I F)) (n : ℕ) :
    S.map Matrix.toLinAlgEquiv'.toAlgHom.toLinearMap ^ n = ⊤ ↔ S ^ n = ⊤ := by
  let e : Matrix I I F ≃ₐ[F] End F (I → F) := Matrix.toLinAlgEquiv'
  rw [← Submodule.map_pow S e.toAlgHom n]
  exact Submodule.map_eq_top_iff (e := e.toLinearEquiv)

/-- A bound of `n² - 1` for powers of a matrix subspace over an arbitrary field. -/
theorem matrixSubmodule_pow_eq_top_of_sq_sub_one (S : Submodule F (Matrix I I F))
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hk : Fintype.card I ^ 2 - 1 ≤ k) :
    S ^ k = ⊤ := by
  exact (map_toLin_pow_eq_top_iff S k).mp (endSubmodule_pow_eq_top_of_sq_sub_one _ hN
    ((map_toLin_pow_eq_top_iff S N).mpr hfull)
    (by simpa only [finrank_fintype_fun_eq_card] using hk))

/-- A single singular nonnilpotent linear combination suffices over any field. -/
theorem matrixSubmodule_pow_eq_top_of_singular_nonnilpotent (S : Submodule F (Matrix I I F))
    (hN : 0 < N) (hfull : S ^ N = ⊤) {B : Matrix I I F}
    (hB : B ∈ S) (hs : ¬IsUnit B) (hnil : ¬IsNilpotent B)
    (hk : Fintype.card I ^ 2 - Fintype.card I + 1 ≤ k) : S ^ k = ⊤ := by
  by_cases hn : 2 ≤ Fintype.card I
  · let e : Matrix I I F ≃ₐ[F] End F (I → F) := Matrix.toLinAlgEquiv'
    refine (map_toLin_pow_eq_top_iff S k).mp (endSubmodule_pow_eq_top_of_singular_letter _
      (by simpa only [finrank_fintype_fun_eq_card] using hn) hN
      ((map_toLin_pow_eq_top_iff S N).mpr hfull) (B := e B) ⟨B, hB, rfl⟩
      (fun hu ↦ hs (Matrix.isUnit_mulVecLin_iff.mp hu)) (Or.inl ?_)
      (by simpa only [finrank_fintype_fun_eq_card] using hk))
    rintro ⟨m, hm⟩
    exact hnil ⟨m, e.injective (by rw [map_pow, map_zero]; exact hm)⟩
  · apply matrixSubmodule_pow_eq_top_of_sq_sub_one S hN hfull
    omega

/-- A space of singular matrices over an infinite field has full span from
`n² - n + 1` onwards if it has full span at some positive length. -/
theorem matrixSubmodule_pow_eq_top_of_singular [Infinite F] (S : Submodule F (Matrix I I F))
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hsing : ∀ B ∈ S, ¬IsUnit B)
    (hk : Fintype.card I ^ 2 - Fintype.card I + 1 ≤ k) : S ^ k = ⊤ := by
  by_cases hn : 2 ≤ Fintype.card I
  · refine (map_toLin_pow_eq_top_iff S k).mp (endSubmodule_pow_eq_top_of_singular _
      (by simpa only [finrank_fintype_fun_eq_card] using hn) hN
      ((map_toLin_pow_eq_top_iff S N).mpr hfull) ?_
      (by simpa only [finrank_fintype_fun_eq_card] using hk))
    rintro _ ⟨B, hB, rfl⟩ hu
    exact hsing B hB (Matrix.isUnit_mulVecLin_iff.mp hu)
  · apply matrixSubmodule_pow_eq_top_of_sq_sub_one S hN hfull
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with h | h <;> simp [h]

/-- If a matrix space over an infinite field contains an operator of rank one, a
full power gives full span from `n² - n + 1` onwards. -/
theorem matrixSubmodule_pow_eq_top_of_rank_one [Infinite F] (S : Submodule F (Matrix I I F))
    (hN : 0 < N) (hfull : S ^ N = ⊤) {B : Matrix I I F} (hB : B ∈ S) (hr : B.rank = 1)
    (hk : Fintype.card I ^ 2 - Fintype.card I + 1 ≤ k) : S ^ k = ⊤ := by
  by_cases hn : 2 ≤ Fintype.card I
  · refine (map_toLin_pow_eq_top_iff S k).mp (endSubmodule_pow_eq_top_of_rank_one
      (B := B.mulVecLin) (by simpa only [finrank_fintype_fun_eq_card] using hn) hN
      ((map_toLin_pow_eq_top_iff S N).mpr hfull) ⟨B, hB, rfl⟩
      (by rwa [Matrix.finrank_range_mulVecLin])
      (by simpa only [finrank_fintype_fun_eq_card] using hk))
  · apply matrixSubmodule_pow_eq_top_of_sq_sub_one S hN hfull
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with h | h <;> simp [h]

/-- If the matrix space is a right translate of a unital algebra,
a full power gives the sharp bound `n² - n + 1` over any field. -/
theorem matrixSubmodule_pow_eq_top_of_algebra_translate (S : Submodule F (Matrix I I F))
    (hN : 0 < N) (hfull : S ^ N = ⊤) {A : (Matrix I I F)ˣ} (hA : A.val ∈ S)
    (hclosed : ∀ B ∈ S, ∀ C ∈ S, B * (↑A⁻¹ : Matrix I I F) * C ∈ S)
    (hk : Fintype.card I ^ 2 - Fintype.card I + 1 ≤ k) : S ^ k = ⊤ := by
  let e : Matrix I I F ≃ₐ[F] End F (I → F) := Matrix.toLinAlgEquiv'
  refine (map_toLin_pow_eq_top_iff S k).mp (pow_eq_top_of_algebra_translate
    (A := Units.map e.toMonoidHom A) ⟨A.val, hA, rfl⟩ ?_ hN
    ((map_toLin_pow_eq_top_iff S N).mpr hfull)
    (by simpa only [finrank_fintype_fun_eq_card] using hk))
  rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩
  refine ⟨_, hclosed B hB C hC, ?_⟩
  change e (B * (↑A⁻¹ : Matrix I I F) * C) = e B * e (↑A⁻¹ : Matrix I I F) * e C
  rw [map_mul, map_mul]

/-- If all products of some positive length span the full `n × n` matrix algebra, so
do the products of each length at least `n² - 1`. The alphabet may be infinite. -/
theorem matrixSpan_pow_eq_top_of_sq_sub_one (S : Set (Matrix I I F))
    (hN : 0 < N) (hfull : Submodule.span F (S ^ N) = ⊤) (hk : Fintype.card I ^ 2 - 1 ≤ k) :
    Submodule.span F (S ^ k) = ⊤ := by
  rw [← Submodule.span_pow] at hfull ⊢
  exact matrixSubmodule_pow_eq_top_of_sq_sub_one _ hN hfull hk

end Wielandt
