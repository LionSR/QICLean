/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.Finset.Max

/-!
# Linear combinations with independently prescribed leading maps

Let `A` be an ordered family of linear operators. For each of finitely
many tests `Pᵢ` choose the first letter `aᵢ` seen by that test. If the maps
`Pᵢ A_{aᵢ}` separate points, then the span of the letters contains a unit
over any infinite field. The coefficients can be chosen in descending
order, avoiding only a finite spectrum at each stage.
-/

@[expose] public section

namespace LinearMap

open Module

variable {F V U : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
  [Module.Finite F V] [AddCommGroup U] [Module F U]

/-- A nonzero scalar can be chosen so `g - c • f` is injective whenever
`f` is injective. No dimension assumption is required on the codomain. -/
theorem exists_ne_zero_injective_sub_smul (f g : V →ₗ[F] U) (hf : Function.Injective f) :
    ∃ c : F, c ≠ 0 ∧ Function.Injective (g - c • f) := by
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  obtain ⟨c, hc⟩ := ((End.finite_spectrum (l.comp g)).insert 0).exists_notMem
  refine ⟨c, ?_, ?_⟩
  · intro h
    subst c
    exact False.elim (hc (Set.mem_insert _ _))
  rw [← ker_eq_bot, ker_eq_bot']
  intro x hx
  by_contra hne
  apply hc
  apply Set.mem_insert_of_mem
  apply End.hasEigenvalue_iff_mem_spectrum.mp
  apply End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨End.mem_eigenspace_iff.mpr ?_, hne⟩
  change g x - c • f x = 0 at hx
  rw [comp_apply, sub_eq_zero.mp hx, map_smul, ← comp_apply, hl, id_apply]

variable {ι J : Type*} [LinearOrder ι] {W : J → Type*}
  [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)]

/-- If the first visible letter in each component gives a jointly
injective family, some combination of all the letters is invertible. -/
theorem exists_isUnit_mem_span_of_first [Finite J] (A : ι → End F V)
    (P : (j : J) → V →ₗ[F] W j) (a : J → ι)
    (hfirst : ∀ j i, i < a j → (P j).comp (A i) = 0)
    (hinj : ∀ x, (∀ j, P j (A (a j) x) = 0) → x = 0) :
    ∃ X ∈ Submodule.span F (Set.range A), IsUnit X := by
  classical
  let : Fintype J := Fintype.ofFinite _
  let S := Submodule.span F (Set.range A)
  let R (s : Finset J) (X : End F V) : V →ₗ[F] ((j : J) → W j) :=
    pi fun j ↦ (P j).comp (if j ∈ s then A (a j) else X)
  suffices ∀ (s : Finset J) (X : End F V), X ∈ S →
      (∀ j ∈ s, ∀ k ∉ s, a j < a k) → Function.Injective (R s X) →
      ∃ Y ∈ S, IsUnit Y by
    apply this Finset.univ 0 (Submodule.zero_mem _) (by simp)
    rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    exact hinj x fun j ↦ by simpa [R] using congrFun hx j
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro X hX hord hR
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨X, hX, (End.isUnit_iff _).mpr ?_⟩
      have hi : Function.Injective X := by
        intro x y he
        apply hR
        ext j
        simp [R, he]
      exact ⟨hi, injective_iff_surjective.mp hi⟩
    obtain ⟨u, hu, hmax⟩ := s.exists_max_image a hne
    let t := s.filter fun j ↦ a j < a u
    have ht : t ⊂ s := Finset.filter_ssubset.mpr ⟨u, hu, lt_irrefl _⟩
    let G : V →ₗ[F] ((j : J) → W j) :=
      pi fun j ↦ if a j = a u then (P j).comp X else 0
    obtain ⟨c, -, hgood⟩ := exists_ne_zero_injective_sub_smul _ G hR
    have hA : A (a u) ∈ S := Submodule.subset_span (Set.mem_range_self _)
    refine ih t ht (X - c • A (a u)) (S.sub_mem hX (S.smul_mem _ hA)) ?_ ?_
    · intro j hj k hk
      obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
      by_cases hks : k ∈ s
      · exact hj'.trans_le (le_of_not_gt fun h ↦ hk (Finset.mem_filter.mpr ⟨hks, h⟩))
      · exact hord j hjs k hks
    rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    apply hgood
    rw [map_zero]
    funext j
    have hj := congrFun hx j
    by_cases hs : j ∈ s
    · rcases (hmax j hs).lt_or_eq with hlt | heq
      · have htj : j ∈ t := Finset.mem_filter.mpr ⟨hs, hlt⟩
        have hz : P j (A (a j) x) = 0 := by simpa [R, htj] using hj
        simp [G, R, hlt.ne, hs, hz]
      · have htj : j ∉ t := by simp [t, heq]
        simpa [R, G, hs, htj, heq] using hj
    · have hgt := hord u hu j hs
      have hz : P j (A (a u) x) = 0 := LinearMap.congr_fun (hfirst _ _ hgt) x
      have htj : j ∉ t := fun h ↦ hs (Finset.mem_filter.mp h).1
      have hxj : P j (X x) = 0 := by simpa [R, htj, hz] using hj
      simp [G, R, hgt.ne', hs, hxj]

omit [Infinite F] [Module.Finite F V] in
/-- A triangular criterion for joint surjectivity. Each component can
be assigned arbitrarily while keeping all higher components at zero. -/
theorem surjective_pi_of_triangular [Finite J] (P : (j : J) → V →ₗ[F] W j)
    (a : J → ι) (ha : Function.Injective a)
    (h : ∀ j, ∀ y : W j, ∃ x, P j x = y ∧ ∀ k, a j < a k → P k x = 0) :
    Function.Surjective (pi P) := by
  classical
  let : Fintype J := Fintype.ofFinite _
  intro y
  suffices ∀ s : Finset J, ∃ x, ∀ i ∈ s, P i x = y i by
    obtain ⟨x, hx⟩ := this Finset.univ
    exact ⟨x, funext fun i ↦ hx i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on_min_value a with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj hmin ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨x, hx, hz⟩ := h j (y j - P j u)
    refine ⟨x + u, ?_⟩
    intro i hi
    rw [map_add]
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · rw [hx, sub_add_cancel]
    · have hlt := lt_of_le_of_ne (hmin i hmem) fun he ↦ hj ((ha he).symm ▸ hmem)
      rw [hz i hlt, zero_add, hu _ hmem]

end LinearMap
