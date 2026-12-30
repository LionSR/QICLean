/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Closing wires of an order isomorphism

Closing a collection of wires of a permutation can create a relation
with several outputs for one input. For finite ordered alphabets, a
least fixed point on the closed wires rules out this ambiguity: an
order isomorphism preserves the size of every principal lower set,
and the factors coming from the closed wires cancel.
-/

@[expose] public section

open Finset

namespace DimensionFlow.Feedback

variable {X Y Z : Type} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]

private noncomputable def volume (x : X) := Nat.card {u // u ≤ x}

private theorem volume_pos [Finite X] (x : X) : 0 < volume x := by
  have : Nonempty {u // u ≤ x} := ⟨x, le_rfl⟩
  exact Nat.card_pos

private theorem volume_strict [Finite X] : StrictMono (volume (X := X)) := by
  classical
  intro x y h
  let := Fintype.ofFinite X
  unfold volume
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : {u // u ≤ x} → {u // u ≤ y} := fun u ↦ ⟨u.val, u.property.trans h.le⟩
  apply Fintype.card_lt_of_injective_of_notMem f _ (b := ⟨y, le_rfl⟩)
  · rintro ⟨u, hu⟩
    have he : u.val = y := congrArg (@Subtype.val _ (fun t ↦ t ≤ y)) hu
    exact h.not_ge (he.ge.trans u.property)
  exact fun _ _ he ↦ Subtype.ext (congrArg (@Subtype.val _ (fun t ↦ t ≤ y)) he)

private theorem volume_prod (x : X) (y : Y) :
    volume (x, y) = volume x * volume y := by
  unfold volume
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun v ↦ (⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩),
      fun p ↦ ⟨(p.1, p.2), p.1.property, p.2.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem volume_map (e : X ≃o Y) (x : X) : volume (e x) = volume x :=
  Nat.card_congr
    ⟨fun y ↦ ⟨e.symm y.val, e.symm_apply_le.mpr y.property⟩,
      fun u ↦ ⟨e u.val, e.monotone u.property⟩,
      fun _ ↦ Subtype.ext (e.apply_symm_apply _),
      fun _ ↦ Subtype.ext (e.symm_apply_apply _)⟩

/-- A lower starting point for monotone iteration on a finite ordered
set yields a least fixed point provided it lies below every fixed point. -/
theorem least_fixed [Finite Z] (f : Z → Z) (hf : Monotone f) (a : Z)
    (ha : a ≤ f a) (hb : ∀ z, f z = z → a ≤ z) :
    ∃ z, f z = z ∧ ∀ w, f w = w → z ≤ w := by
  classical
  let := Fintype.ofFinite Z
  let s := univ.filter fun z ↦ z ≤ f z ∧ ∀ w, f w = w → z ≤ w
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image volume
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hb⟩⟩
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hz).2
  refine ⟨z, ?_, h₂⟩
  by_contra hne
  exact (volume_strict (h₁.lt_of_ne (Ne.symm hne))).not_ge
    (hmax (f z) (mem_filter.mpr ⟨mem_univ _, hf h₁, fun w hw ↦
      (hf (h₂ w hw)).trans hw.le⟩))

/-- Initial values for the internal wires. Each input has a starting
point below its own update and below all compatible internal values. -/
def Anchored (e : X × Z ≃o Y × Z) : Prop :=
  ∀ x, ∃ a, a ≤ (e (x, a)).2 ∧ ∀ z, (e (x, z)).2 = z → a ≤ z

private theorem external_volume [Finite Z] (e : X × Z ≃o Y × Z)
    {x : X} {y : Y} {z : Z} (h : e (x, z) = (y, z)) : volume y = volume x := by
  apply Nat.eq_of_mul_eq_mul_right (volume_pos z)
  rw [← volume_prod, ← volume_prod, ← h, volume_map]

/-- Internal solutions may be nonunique, but they all induce the same
output on the open wires. -/
theorem unique_output [Finite Z] [Finite Y] {e : X × Z ≃o Y × Z} (he : Anchored e) (x : X) :
    ∃! y, ∃ z, e (x, z) = (y, z) := by
  obtain ⟨a, ha, hb⟩ := he x
  obtain ⟨u, hu, hmin⟩ := least_fixed (fun z ↦ (e (x, z)).2)
    (fun _ _ h ↦ (e.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)).2) a ha hb
  have heq : e (x, u) = ((e (x, u)).1, u) := Prod.ext rfl hu
  refine ⟨_, ⟨u, heq⟩, ?_⟩
  rintro y ⟨z, hz⟩
  have hle : e (x, u) ≤ e (x, z) := e.monotone ⟨le_rfl, hmin z (congrArg Prod.snd hz)⟩
  rw [hz] at hle
  by_contra hne
  exact (volume_strict (hle.1.lt_of_ne (Ne.symm hne))).ne
    ((external_volume e heq).trans (external_volume e hz).symm)

/-- Closing any collection of internal wires of a finite order
isomorphism yields a permutation if iteration can start on either side. -/
theorem permutation [Finite X] [Finite Y] [Finite Z] (e : X × Z ≃o Y × Z)
    (hf : Anchored e) (hr : Anchored e.symm) :
    ∃ f : X ≃ Y, ∀ x y, (∃ z, e (x, z) = (y, z)) ↔ f x = y := by
  choose f h using fun x ↦ (unique_output hf x).exists
  choose g k using fun y ↦ (unique_output hr y).exists
  have inv (x : X) (y : Y) : (∃ z, e (x, z) = (y, z)) ↔
      ∃ z, e.symm (y, z) = (x, z) := by
    exact exists_congr fun _ ↦ eq_comm.trans e.symm_apply_eq.symm
  have hf' (x : X) (y : Y) (hy : ∃ z, e (x, z) = (y, z)) : f x = y :=
    (unique_output hf x).unique (h x) hy
  exact ⟨⟨f, g, fun x ↦ (unique_output hr (f x)).unique (k _) ((inv _ _).mp (h x)),
    fun y ↦ hf' _ _ ((inv _ _).mpr (k y))⟩, fun x y ↦
      ⟨hf' x y, fun he ↦ (show f x = y from he) ▸ h x⟩⟩

end DimensionFlow.Feedback
