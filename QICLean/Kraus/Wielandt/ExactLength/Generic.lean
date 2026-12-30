/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Commutator
public import Mathlib.Order.Filter.Cofinite
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Generic letters for finitely many test spaces

Failure of `A W ⊆ W A` at an invertible letter is an injectivity test. On a pencil
it persists away from a finite set. This permits a single letter to witness all
failures among finitely many powers.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap Filter

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S W : Submodule F (End F V)} {A B X : End F V}

private theorem injective_pencil {U Y : Type*} [AddCommGroup U] [Module F U]
    [Module.Finite F U] [AddCommGroup Y] [Module F Y] {f : U →ₗ[F] Y}
    (hf : Function.Injective f) (g : U →ₗ[F] Y) :
    ∀ᶠ t : F in cofinite, Function.Injective (f + t • g) := by
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  have hfin := (End.finite_hasEigenvalue (L.comp g)).preimage
    (show Set.InjOn (fun t : F ↦ -t⁻¹) _ from (neg_injective.comp inv_injective).injOn)
  have hh : ∀ᶠ t : F in cofinite, ¬End.HasEigenvalue (L.comp g) (-t⁻¹) :=
    eventually_cofinite.mpr (by simpa using hfin)
  filter_upwards [hh, eventually_cofinite_ne (0 : F)] with t ht ht'
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro u hu
  by_contra hn
  apply ht
  apply End.hasEigenvalue_of_hasEigenvector
  refine ⟨End.mem_eigenspace_iff.mpr ?_, hn⟩
  have he : u + t • L (g u) = 0 := by
    have he' := congrArg L hu
    change L (f u + t • g u) = L 0 at he'
    rw [map_add, map_smul, map_zero, ← comp_apply, hL, id_apply] at he'
    exact he'
  rw [comp_apply, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right he,
    inv_smul_smul₀ ht']

/-- Except for finitely many scalars, adding a multiple of any letter to
an invertible one preserves invertibility. -/
theorem eventually_isUnit_add_smul (hu : IsUnit A) (B : End F V) :
    ∀ᶠ t : F in cofinite, IsUnit (A + t • B) := by
  filter_upwards [injective_pencil ((End.isUnit_iff A).mp hu).1 B] with t ht
  exact (End.isUnit_iff _).mpr ⟨ht, LinearMap.injective_iff_surjective.mp ht⟩

/-- Non-membership of a moving vector in a moving translate is generic
on a pencil if it holds at an invertible base point. -/
theorem eventually_notMem_map_mulRight (hu : IsUnit A)
    (hx : X ∉ W.map (mulRight F A)) (B Y : End F V) :
    ∀ᶠ t : F in cofinite, X + t • Y ∉ W.map (mulRight F (A + t • B)) := by
  let L (C Z : End F V) := ((mulRight F C).domRestrict W).coprod (toSpanSingleton F _ Z)
  have hi : Function.Injective (L A X) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    rintro ⟨⟨U, hU⟩, c⟩ he
    change U * A + c • X = 0 at he
    have hc : c = 0 := by
      by_contra hn
      exact hx ((Submodule.smul_mem_iff _ hn).mp
        ⟨-U, W.neg_mem hU, by rw [mulRight_apply, neg_mul, eq_neg_of_add_eq_zero_right he]⟩)
    subst c
    rw [zero_smul, add_zero] at he
    have hz : U = 0 :=
      (IsUnit.isUnit_iff_mulRight_bijective.mp hu).1 (he.trans (zero_mul _).symm)
    exact Prod.ext (Subtype.ext hz) rfl
  filter_upwards [injective_pencil hi (L B Y)] with t ht
  rintro ⟨Z, hZ, he⟩
  have h : (L A X + t • L B Y) (⟨Z, hZ⟩, -1) = (L A X + t • L B Y) 0 := by
    rw [map_zero]
    change Z * A + (-1 : F) • X + t • (Z * B + (-1 : F) • Y) = 0
    rw [mulRight_apply, mul_add, mul_smul_comm] at he
    rw [neg_one_smul, neg_one_smul, smul_add, smul_neg, add_add_add_comm, he, add_add_add_comm]
    simp
  exact neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0) (congrArg Prod.snd (ht h))

private theorem eventually_moving (hu : IsUnit A)
    (hn : ¬ ∀ X ∈ W, A * X ∈ W.map (mulRight F A)) (B : End F V) :
    ∀ᶠ t : F in cofinite, ¬ ∀ X ∈ W, (A + t • B) * X ∈ W.map (mulRight F (A + t • B)) := by
  push Not at hn
  obtain ⟨X, hX, hn⟩ := hn
  filter_upwards [eventually_notMem_map_mulRight hu hn B (B * X)] with t ht
  exact fun h ↦ ht (by simpa only [add_mul, smul_mul_assoc] using h X hX)

private theorem eventually_moving' (hu : IsUnit B)
    (hn : ¬ ∀ X ∈ W, B * X ∈ W.map (mulRight F B)) (A : End F V) :
    ∀ᶠ t : F in cofinite, ¬ ∀ X ∈ W, (A + t • B) * X ∈ W.map (mulRight F (A + t • B)) := by
  have h := (eventually_cofinite.mp (eventually_moving hu hn A)).preimage
    (Function.Injective.injOn inv_injective)
  have he : ∀ᶠ t : F in cofinite, ¬ ∀ X ∈ W,
      (B + t⁻¹ • A) * X ∈ W.map (mulRight F (B + t⁻¹ • A)) := eventually_cofinite.mpr h
  filter_upwards [he, eventually_cofinite_ne (0 : F)] with t ht ht'
  intro hm
  apply ht
  intro X hX
  obtain ⟨Y, hY, hy⟩ := hm X hX
  refine ⟨Y, hY, ?_⟩
  rw [mulRight_apply] at hy ⊢
  rw [show B + t⁻¹ • A = t⁻¹ • (A + t • B) by rw [smul_add, inv_smul_smul₀ ht', add_comm],
    mul_smul_comm, hy, smul_mul_assoc]

/-- One unit letter can simultaneously move any finite list of spaces, provided
that each individual space is moved by some unit letter. -/
theorem exists_moving_letter [Infinite F] {ι : Type*}
    {W : ι → Submodule F (End F V)} (hA : A ∈ S) (hu : IsUnit A) (I : Finset ι)
    (hm : ∀ i ∈ I, ∃ B ∈ S, IsUnit B ∧
      ¬ ∀ X ∈ W i, B * X ∈ (W i).map (mulRight F B)) :
    ∃ B ∈ S, IsUnit B ∧ ∀ i ∈ I, ¬ ∀ X ∈ W i, B * X ∈ (W i).map (mulRight F B) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨A, hA, hu, by simp⟩
  | @insert i J _ ih =>
    obtain ⟨B, hB, hb, hbm⟩ := hm i (Finset.mem_insert_self i J)
    obtain ⟨C, hC, hc, hcm⟩ := ih (fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))
    have h := (eventually_all_finset J).mpr (fun j hj ↦ eventually_moving hc (hcm j hj) B)
    obtain ⟨t, ht, hi, hg⟩ := ((eventually_isUnit_add_smul hc B).and
      ((eventually_moving' hb hbm C).and h)).exists
    exact ⟨_, S.add_mem hC (S.smul_mem t hB), ht,
      fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun e ↦ e.symm ▸ hi) (hg j)⟩

/-- Differentiating conjugation along a pencil by a linear injectivity test.
If the normalized letters preserve a subspace, so does their commutator action. -/
theorem commutator_mem_of_pencil [Infinite F]
    (hn : ∀ t : F, IsUnit (1 + t • A) →
      ∀ Y ∈ W, (1 + t • A) * Y ∈ W.map (mulRight F (1 + t • A)))
    (hX : X ∈ W) : A * X - X * A ∈ W := by
  by_contra hbad
  have hne : A * X - X * A ∉ W.map (mulRight F 1) := by
    rintro ⟨Y, hY, he⟩
    rw [mulRight_apply, mul_one] at he
    exact hbad (he ▸ hY)
  obtain ⟨t, ht, hu, hg⟩ := ((eventually_cofinite_ne (0 : F)).and
    ((eventually_isUnit_add_smul isUnit_one A).and
      (eventually_notMem_map_mulRight isUnit_one hne A 0))).exists
  apply hg
  rw [smul_zero, add_zero]
  apply (Submodule.smul_mem_iff _ ht).mp
  have hm := Submodule.sub_mem _ (hn t hu X hX)
    (show X * (1 + t • A) ∈ W.map (mulRight F (1 + t • A)) from ⟨X, hX, rfl⟩)
  rwa [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    add_sub_add_left_eq_sub, ← smul_sub] at hm

end Wielandt
