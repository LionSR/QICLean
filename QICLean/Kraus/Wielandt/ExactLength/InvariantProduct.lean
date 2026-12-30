/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Conjugation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Invariant subspaces cannot be killed by a symmetry

Suppose the invertible letters normalize a space `R` of operators, and some
word span is the full algebra. A nonzero member of `R` cannot kill a nonzero
`R`-invariant subspace. Choose a minimal such subspace. A maximal sum of
its conjugates has finitely many kernel tests for further conjugates.
Simultaneous avoidance of the tests contradicts maximality.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {S R : Submodule F (End F V)} {A : (End F V)ˣ} {N : ℕ}

private def StableUnder (R : Submodule F (End F V)) (L : Submodule F V) : Prop :=
  ∀ T ∈ R, ∀ x ∈ L, T x ∈ L

private theorem stable_map_conj {U : Submodule F V} (hU : StableUnder R U)
    {B : (End F V)ˣ} (hB : ConjInvariant R B) : StableUnder R (U.map B.val) := by
  rintro T hT _ ⟨x, hx, rfl⟩
  have hm := (hB.inv T).mpr hT
  rw [inv_inv] at hm
  refine ⟨_, hU _ hm x hx, ?_⟩
  rw [← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_apply_eq_comp]

private theorem stable_comap_conj {L : Submodule F V} (hL : StableUnder R L)
    {B : (End F V)ˣ} (hB : ConjInvariant R B) : StableUnder R (L.comap B.val) := by
  intro T hT x hx
  have hm := hL _ ((hB T).mpr hT) (B.val x) hx
  rw [← mul_apply_eq_comp, mul_assoc, Units.inv_mul, mul_one, mul_apply_eq_comp] at hm
  exact hm

private theorem stable_sup {U L : Submodule F V} (hU : StableUnder R U)
    (hL : StableUnder R L) : StableUnder R (U ⊔ L) := by
  intro T hT x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_, hU T hT y hy, _, hL T hT z hz, (map_add _ _ _).symm⟩

variable [Module.Finite F V]

private theorem no_killed_subspace [Infinite F]
    (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant R B)
    {Y : End F V} (hY : Y ∈ R) (hy : Y ≠ 0)
    {D : Submodule F V} (hd : D ≠ ⊥) (hD : StableUnder R D) (hk : D ≤ ker Y) :
    False := by
  classical
  let small := {U : Submodule F V | U ≠ ⊥ ∧ StableUnder R U ∧ U ≤ ker Y}
  obtain ⟨U, ⟨hu, hU, hyu⟩, hmin⟩ := wellFounded_lt.has_min small ⟨D, hd, hD, hk⟩
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  let large := {L : Submodule F V | StableUnder R L ∧
    ∃ H : Set (End F V), H.Finite ∧ (∀ T ∈ H, T ≠ 0) ∧
      ∀ B : (End F V)ˣ, ConjInvariant R B → U.map B.val ≤ L → ∃ T ∈ H, T (B.val x) = 0}
  have hbot : (⊥ : Submodule F V) ∈ large := by
    refine ⟨fun T _ y h ↦ by rw [Submodule.mem_bot] at h; simp [h],
      ∅, Set.finite_empty, by simp, ?_⟩
    intro B _ hb
    have he : B.val x = 0 := by
      have hh := hb (Submodule.mem_map_of_mem hx)
      rwa [Submodule.mem_bot] at hh
    exact (hx' (((End.isUnit_iff _).mp B.isUnit).1 (he.trans (map_zero _).symm))).elim
  obtain ⟨L, ⟨hL, H, hf, hh, htest⟩, hmax⟩ := wellFounded_gt.has_min large ⟨⊥, hbot⟩
  let : Finite H := hf.to_subtype
  obtain ⟨B, hB, hb⟩ := exists_conjugation_avoiding hA hfull hn hx' Subtype.val
    (fun T : H ↦ hh _ T.property)
  have hne : ¬ U.map B.val ≤ L := by
    intro he
    obtain ⟨T, ht, hz⟩ := htest _ hB he
    exact hb ⟨T, ht⟩ hz
  let P := B.val * Y * (B⁻¹).val
  have hp : P ≠ 0 := by
    intro he
    apply hy
    have h := congrArg (fun Z : End F V ↦ (B⁻¹).val * (Z * B.val)) he
    change (B⁻¹).val * (B.val * Y * (B⁻¹).val * B.val) = (B⁻¹).val * (0 * B.val) at h
    rwa [mul_assoc (B.val * Y), Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul,
      one_mul, zero_mul, mul_zero] at h
  have hm : P ∈ R := (hB _).mpr hY
  apply hmax (L ⊔ U.map B.val) _ (lt_of_le_not_ge le_sup_left fun h ↦ hne (le_sup_right.trans h))
  refine ⟨stable_sup hL (stable_map_conj hU hB), insert P H, hf.insert P, ?_, ?_⟩
  · intro T ht
    rcases Set.mem_insert_iff.mp ht with rfl | h
    · exact hp
    exact hh _ h
  intro C hC hc
  by_cases hcl : U.map C.val ≤ L
  · obtain ⟨T, ht, hz⟩ := htest _ hC hcl
    exact ⟨T, Set.mem_insert_of_mem _ ht, hz⟩
  refine ⟨P, Set.mem_insert _ _, ?_⟩
  have hb0 : U ⊓ L.comap C.val = ⊥ := by
    by_contra h
    apply hmin _ ⟨h, ?_, inf_le_left.trans hyu⟩
      (inf_lt_left.mpr (mt Submodule.map_le_iff_le_comap.mpr hcl))
    exact fun Z hz y h ↦ ⟨hU _ hz y h.1, stable_comap_conj hL hC _ hz y h.2⟩
  have hv : P (C.val x) ∈ L := by
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, he⟩ := Submodule.mem_sup.mp
      (hc (Submodule.mem_map_of_mem hx))
    rw [← he, map_add]
    have h0 : P (B.val v) = 0 := by
      unfold P
      rw [← mul_apply_eq_comp, mul_assoc, Units.inv_mul, mul_one,
        mul_apply_eq_comp, mem_ker.mp (hyu hv), map_zero]
    rw [h0, add_zero]
    exact hL _ hm _ hu
  obtain ⟨w, hw, he⟩ := stable_map_conj hU hC _ hm _ (Submodule.mem_map_of_mem hx)
  have hw' : w ∈ U ⊓ L.comap C.val := ⟨hw, by change C.val w ∈ L; rwa [he]⟩
  rw [hb0, Submodule.mem_bot] at hw'
  rw [← he, hw', map_zero]

/-- A nonzero element of a normalized space cannot multiply a nonzero
element of its commutant to zero. -/
theorem mul_ne_zero_of_conjInvariant [Infinite F]
    (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant R B)
    {Y Z : End F V} (hY : Y ∈ R) (hy : Y ≠ 0)
    (hc : ∀ T ∈ R, Commute Z T) (hz : Z ≠ 0) :
    Y * Z ≠ 0 := by
  intro he
  apply no_killed_subspace hA hfull hn hY hy (mt range_eq_bot.mp hz) _
    (range_le_ker_iff.mpr he)
  rintro T hT _ ⟨x, rfl⟩
  exact ⟨T x, LinearMap.congr_fun (hc T hT).eq x⟩

end Wielandt
