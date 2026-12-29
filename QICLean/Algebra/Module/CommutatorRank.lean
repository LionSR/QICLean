/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection

/-!
# The rank of a commutator map

For any endomorphism `A` of an `n`-dimensional space over an arbitrary field,
the space of commutators `A X - X A` has dimension at most `n² - n`.
The proof evaluates the centralizer on one vector, then passes to a quotient.
It does not require a splitting field or a canonical form.
-/

@[expose] public section

namespace LinearMap

open Module

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Module.Finite F V] [Module.Finite F W]

/-- A surjective intertwiner cannot increase the nullity of an endomorphism. -/
theorem finrank_ker_le_of_surjective_intertwiner
    (A : End F V) (B : End F W) (P : V →ₗ[F] W) (hp : Function.Surjective P)
    (he : P.comp A = B.comp P) :
    finrank F (ker B) ≤ finrank F (ker A) := by
  have h : range A ≤ (range B).comap P := by
    rintro _ ⟨x, rfl⟩
    exact ⟨P x, (LinearMap.congr_fun he x).symm⟩
  have hs : Function.Surjective ((range A).mapQ (range B) P h) := by
    intro x
    obtain ⟨y, rfl⟩ := (range B).mkQ_surjective x
    obtain ⟨z, rfl⟩ := hp y
    exact ⟨(range A).mkQ z, rfl⟩
  have := finrank_le_finrank_of_surjective hs
  have := (range A).finrank_quotient_add_finrank
  have := (range B).finrank_quotient_add_finrank
  have := A.finrank_range_add_finrank_ker
  have := B.finrank_range_add_finrank_ker
  omega

private theorem finrank_ker_commutator_le_intertwiners
    (A : End F V) (B : End F W) (P : V →ₗ[F] W) (hp : Function.Surjective P)
    (he : P.comp A = B.comp P) :
    finrank F (ker (mulLeft F B - mulRight F B)) ≤
      finrank F (ker (compRight F (M := W) A - lcomp F V B)) := by
  apply finrank_ker_le_of_surjective_intertwiner _ _ (compRight F (M := W) P)
  · obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
    intro X
    exact ⟨s.comp X, show P.comp (s.comp X) = X by rw [← comp_assoc, hs, id_comp]⟩
  · ext X x
    change P (A (X x) - X (B x)) = B (P (X x)) - P (X (B x))
    rw [map_sub, show P (A (X x)) = B (P (X x)) from LinearMap.congr_fun he (X x)]

/-- On an `n`-dimensional space, every endomorphism commutes with at least `n`
linearly independent endomorphisms. -/
theorem finrank_le_ker_commutator (A : End F V) :
    finrank F V ≤ finrank F (ker (mulLeft F A - mulRight F A)) := by
  induction hn : finrank F V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hv : n = 0
    · omega
    let : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank F V)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    let Z := ker (mulLeft F A - mulRight F A)
    let E : Z →ₗ[F] V := (applyₗ (R := F) x).comp Z.subtype
    let C := range E
    have hxC : x ∈ C :=
      ⟨⟨1, by simp [Z]⟩, rfl⟩
    have hinv : C ≤ C.comap A := by
      rintro _ ⟨X, rfl⟩
      have hc : A * X.val = X.val * A := sub_eq_zero.mp X.property
      exact ⟨⟨A * X.val, sub_eq_zero.mpr (by
        change A * (A * X.val) = A * X.val * A
        rw [mul_assoc, hc])⟩, rfl⟩
    let B := C.mapQ C A hinv
    have hQ : C.mkQ.comp A = B.comp C.mkQ := rfl
    have hdim := C.finrank_quotient_add_finrank
    have hne : 0 < finrank F C := finrank_pos_iff.mpr
      ⟨⟨⟨x, hxC⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
    have hle := (ih (finrank F (V ⧸ C)) (by omega) B rfl).trans
      (finrank_ker_commutator_le_intertwiners A B C.mkQ C.mkQ_surjective hQ)
    let H := ker (compRight F (M := V ⧸ C) A - lcomp F V B)
    let L : H →ₗ[F] End F V := (lcomp F V C.mkQ).comp H.subtype
    have hi : Function.Injective L := by
      intro f g h
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := C.mkQ_surjective y
      exact LinearMap.congr_fun h v
    have hL : ∀ f, L f ∈ Z := by
      intro f
      have hc : A.comp f.val = f.val.comp B := sub_eq_zero.mp f.property
      change A.comp (f.val.comp C.mkQ) - (f.val.comp C.mkQ).comp A = 0
      rw [← comp_assoc, hc, comp_assoc, ← hQ, comp_assoc]
      simp
    let J := L.codRestrict Z hL
    have hJ : range J ≤ ker E := by
      rintro _ ⟨f, rfl⟩
      change f.val (C.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hxC, map_zero]
    have hdim' : finrank F H ≤ finrank F (ker E) := by
      rw [← finrank_range_of_inj (show Function.Injective J from
        fun _ _ h ↦ hi (congrArg Subtype.val h))]
      exact Submodule.finrank_mono hJ
    have hr : finrank F C + finrank F (ker E) = finrank F Z := E.finrank_range_add_finrank_ker
    change finrank F (V ⧸ C) ≤ finrank F H at hle
    change n ≤ finrank F Z
    omega

/-- The rank of the commutator map of an endomorphism is at most `n² - n`. -/
theorem finrank_range_commutator_le (A : End F V) :
    finrank F (range (mulLeft F A - mulRight F A)) ≤ finrank F V ^ 2 - finrank F V := by
  have h := (mulLeft F A - mulRight F A).finrank_range_add_finrank_ker
  rw [finrank_linearMap, ← pow_two] at h
  have := finrank_le_ker_commutator A
  omega

end LinearMap
