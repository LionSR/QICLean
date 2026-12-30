/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Generic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Products of invertible letters preserving a subspace

A full word span lets one choose a single product of unit letters which moves
a fixed nonzero vector outside finitely many proper kernels. Every symmetry
shared by the letters is retained by the product.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap Filter

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {S W D : Submodule F (End F V)} {A B : (End F V)ˣ} {N : ℕ}

/-- The subspace `W` is invariant under conjugation by `A`. -/
def ConjInvariant (W : Submodule F (End F V)) (A : (End F V)ˣ) : Prop :=
  ∀ T : End F V, A.val * T * (A⁻¹).val ∈ W ↔ T ∈ W

/-- Invariance under conjugation is equality of the two translates. -/
theorem conjInvariant_iff : ConjInvariant W A ↔
    W.map (mulLeft F A.val) = W.map (mulRight F A.val) := by
  constructor
  · intro h
    apply le_antisymm
    · rintro _ ⟨T, hT, rfl⟩
      exact ⟨_, (h T).mpr hT, by
        rw [mulLeft_apply, mulRight_apply, mul_assoc, Units.inv_mul, mul_one]⟩
    rintro _ ⟨T, hT, rfl⟩
    refine ⟨(A⁻¹).val * T * A.val, (h _).mp ?_, ?_⟩
    · rwa [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc T, Units.mul_inv, mul_one]
    rw [mulLeft_apply, mulRight_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  intro h T
  constructor
  · intro hT
    have hm := h.ge (show A.val * T ∈ W.map (mulRight F A.val) from
      ⟨_, hT, by rw [mulRight_apply, mul_assoc, Units.inv_mul, mul_one]⟩)
    obtain ⟨Y, hY, he⟩ := hm
    rwa [← (IsUnit.isUnit_iff_mulLeft_bijective.mp A.isUnit).1 he]
  · intro hT
    obtain ⟨Y, hY, he⟩ := h.le (show A.val * T ∈ W.map (mulLeft F A.val) from ⟨T, hT, rfl⟩)
    rw [mulRight_apply] at he
    rwa [← he, mul_assoc, Units.mul_inv, mul_one]

/-- Composition of conjugation symmetries. -/
theorem ConjInvariant.mul (ha : ConjInvariant W A) (hb : ConjInvariant W B) :
    ConjInvariant W (A * B) := by
  intro T
  simpa only [Units.val_mul, mul_inv_rev, mul_assoc] using (ha _).trans (hb T)

/-- A conjugation symmetry acts in both directions. -/
theorem ConjInvariant.inv (ha : ConjInvariant W A) : ConjInvariant W A⁻¹ := by
  intro T
  rw [inv_inv]
  have h := (ha ((A⁻¹).val * T * A.val)).symm
  rwa [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc T, Units.mul_inv, mul_one] at h

variable [Module.Finite F V]

/-- One-sided preservation already implies invariance in finite dimension. -/
theorem conjInvariant_of_mem
    (h : ∀ T ∈ W, A.val * T * (A⁻¹).val ∈ W) : ConjInvariant W A := by
  rw [conjInvariant_iff]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨_, h T hT, by rw [mulLeft_apply, mulRight_apply, mul_assoc, Units.inv_mul, mul_one]⟩
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [← range_domRestrict, finrank_range_of_inj]
  exact fun _ _ he ↦ Subtype.ext ((IsUnit.isUnit_iff_mulLeft_bijective.mp A.isUnit).1 he)

private theorem exists_unit_avoiding [Infinite F] {ι : Type*} [Finite ι]
    (hA : A.val ∈ S) (L : ι → Submodule F S) (hL : ∀ i, L i ≠ ⊤) :
    ∃ B : (End F V)ˣ, ∃ hB : B.val ∈ S, ∀ i, (⟨B.val, hB⟩ : S) ∉ L i := by
  obtain ⟨C, hC⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L hL
  let U : S := ⟨A.val, hA⟩
  have h (i : ι) : ∀ᶠ t : F in cofinite, U + t • C ∉ L i := by
    by_cases h : ∃ s : F, U + s • C ∈ L i
    · obtain ⟨s, hs⟩ := h
      filter_upwards [eventually_cofinite_ne s] with t ht
      intro hm
      have hz := (L i).sub_mem hm hs
      rw [add_sub_add_left_eq_sub, ← sub_smul] at hz
      exact hC i (((L i).smul_mem_iff (sub_ne_zero.mpr ht)).mp hz)
    exact Eventually.of_forall fun t ht ↦ h ⟨t, ht⟩
  obtain ⟨t, ht, hh⟩ := ((eventually_isUnit_add_smul A.isUnit C.val).and
    (eventually_all.mpr h)).exists
  exact ⟨ht.unit, S.add_mem hA (S.smul_mem _ C.property), hh⟩

private theorem exists_unit_product [Infinite F] {ι : Type*} [Finite ι]
    (hA : A.val ∈ S) (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    (z : V) (Y : ι → End F V) (hy : ∀ i, ∃ X ∈ S ^ N, Y i (X z) ≠ 0) :
    ∃ B : (End F V)ˣ, ConjInvariant W B ∧ ∀ i, Y i (B.val z) ≠ 0 := by
  induction N generalizing Y with
  | zero =>
    refine ⟨1, fun T ↦ by simp, ?_⟩
    intro i h
    obtain ⟨X, hx, he⟩ := hy i
    rw [pow_zero, Submodule.one_eq_span] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply he
    change Y i (c • z) = 0
    rw [map_smul, show Y i z = 0 from h, smul_zero]
  | succ n ih =>
    let L (i : ι) := ⨅ X : ↥(S ^ n),
      ker ((Y i).comp ((applyₗ (R := F) (X.val z)).comp S.subtype))
    have hne (i : ι) : L i ≠ ⊤ := by
      intro he
      obtain ⟨Z, hz, hZ⟩ := hy i
      apply hZ
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro B hB X hX
        have hm : (⟨B, hB⟩ : S) ∈ L i := he.ge Submodule.mem_top
        exact ((Submodule.mem_iInf _).mp hm) ⟨X, hX⟩
      · intro X Z hx hz
        rw [LinearMap.add_apply, map_add, hx, hz, add_zero]
    obtain ⟨B, hB, hm⟩ := exists_unit_avoiding hA L hne
    have he (i : ι) : ∃ X ∈ S ^ n, (Y i * B.val) (X z) ≠ 0 := by
      by_contra! hh
      exact hm i ((Submodule.mem_iInf _).mpr fun X ↦ hh X.val X.property)
    obtain ⟨C, hc, hY⟩ := ih _ he
    exact ⟨B * C, (hn _ hB).mul hc, hY⟩

/-- A simultaneous avoidance test with products of unit letters. A full word
span allows any nonzero vector to avoid a finite family of proper kernels. -/
theorem exists_conjugation_avoiding [Infinite F] {ι : Type*} [Finite ι]
    (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    {z : V} (hz : z ≠ 0) (Y : ι → End F V) (hy : ∀ i, Y i ≠ 0) :
    ∃ B : (End F V)ˣ, ConjInvariant W B ∧ ∀ i, Y i (B.val z) ≠ 0 := by
  apply exists_unit_product (N := N) hA hn
  intro i
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one F hz
  by_contra! h
  apply hy i
  ext x
  change Y i x = 0
  simpa only [smulRight_apply, hf, one_smul] using
    h (f.smulRight x) (by rw [hfull]; exact Submodule.mem_top)

end Wielandt
