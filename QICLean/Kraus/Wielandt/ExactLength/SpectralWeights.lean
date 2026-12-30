/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Commutant
public import Mathlib.Analysis.Complex.Basic
public import QICLean.Algebra.Module.GeneralizedEigenproduct
import QICLean.Spectral.Jordan.JordanBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Weights of conjugation on an invariant subspace

If conjugation by a unit letter has only eigenvalues of modulus one on a
space of operators, those operators preserve the spectral decomposition of
the letter by eigenvalue modulus. A nontrivial such decomposition would give
a nonscalar element in the commutant.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S W : Submodule ℂ (End ℂ V)} {A : (End ℂ V)ˣ} {N : ℕ}

private noncomputable def conjAction (hn : ConjInvariant W A) : End ℂ W :=
  ((mulRight ℂ (A⁻¹).val).comp (mulLeft ℂ A.val)).restrict
    (fun T hT ↦ (hn T).mpr hT)

private def spectralPart (A : End ℂ V) (s : Set ℂ) : Submodule ℂ V :=
  ⨆ μ ∈ s, A.maxGenEigenspace μ

private theorem spectralPart_invariant (hn : ConjInvariant W A)
    (hw : ∀ b, (conjAction hn).HasEigenvalue b → ‖b‖ = 1)
    {s : Set ℂ} (hs : ∀ a ∈ s, ∀ b : ℂ, ‖b‖ = 1 → b * a ∈ s)
    {T : End ℂ V} (hT : T ∈ W) :
    spectralPart A.val s ≤ (spectralPart A.val s).comap T := by
  let D := conjAction hn
  have he (Y : W) (x : V) : A.val (Y.val x) = (D Y).val (A.val x) := by
    change _ = (A.val * Y.val * (A⁻¹).val) (A.val x)
    rw [← mul_apply_eq_comp (A.val * Y.val * (A⁻¹).val), mul_assoc, Units.inv_mul, mul_one,
      mul_apply_eq_comp]
  refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  intro x hx
  have hle : (⊤ : Submodule ℂ W) ≤
      (spectralPart A.val s).comap ((applyₗ (R := ℂ) x).comp W.subtype) := by
    rw [← D.iSup_maxGenEigenspace_hasEigenvalue_eq_top]
    refine iSup_le fun b ↦ iSup_le fun hb ↦ ?_
    intro Y hY
    have hy := End.mem_maxGenEigenspace_of_bilinear W.subtype he hY hx
    exact (le_iSup₂_of_le (b * a) (hs _ ha b (hw _ hb)) le_rfl :
      A.val.maxGenEigenspace (b * a) ≤ spectralPart A.val s) hy
  exact hle (Submodule.mem_top (x := (⟨T, hT⟩ : W)))

private theorem spectralPart_compl (A : End ℂ V) (s : Set ℂ) :
    IsCompl (spectralPart A s) (spectralPart A sᶜ) := by
  refine ⟨A.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right,
    codisjoint_iff_le_sup.mpr ?_⟩
  rw [← A.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun a ↦ ?_
  by_cases ha : a ∈ s
  · exact le_sup_of_le_left (le_iSup₂_of_le a ha le_rfl)
  exact le_sup_of_le_right (le_iSup₂_of_le a (show a ∈ sᶜ from ha) le_rfl)

omit [FiniteDimensional ℂ V] in
private theorem projector_commutes {U L : Submodule ℂ V} (hc : IsCompl U L) {T : End ℂ V}
    (hu : U ≤ U.comap T) (hl : L ≤ L.comap T) : Commute (U.projection L hc) T := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
    (hc.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, map_add, map_add, map_add,
    Submodule.projection_apply_of_mem_left hc (show T x ∈ U from hu hx),
    Submodule.projection_apply_of_mem_right hc (show T y ∈ L from hl hy),
    Submodule.projection_apply_of_mem_left hc hx, Submodule.projection_apply_of_mem_right hc hy,
    add_zero, add_zero]

/-- For any nonscalar space normalized by all unit letters of a primitive
family, each letter with two distinct spectral moduli has a conjugation
eigenoperator of non-unit modulus in the space. -/
theorem exists_conjugation_weight (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hw : ∀ B : (End ℂ V)ˣ, B.val ∈ S → ConjInvariant W B)
    (hne : ¬ W ≤ 1) {a b : ℂ}
    (ha : End.HasEigenvalue A.val a) (hb : End.HasEigenvalue A.val b) (hab : ‖a‖ ≠ ‖b‖) :
    ∃ β : ℂ, ‖β‖ ≠ 1 ∧ ∃ T ∈ W, T ≠ 0 ∧ A.val * T = β • (T * A.val) := by
  have hn := hw A hA
  by_cases h : ∀ c, (conjAction hn).HasEigenvalue c → ‖c‖ = 1
  · let s := {c : ℂ | ‖c‖ = ‖a‖}
    have hc := spectralPart_compl A.val s
    have h₁ : ∀ u ∈ s, ∀ v : ℂ, ‖v‖ = 1 → v * u ∈ s := by
      intro u hu v hv
      change ‖v * u‖ = ‖a‖
      rwa [norm_mul, hv, one_mul]
    have h₂ : ∀ u ∈ sᶜ, ∀ v : ℂ, ‖v‖ = 1 → v * u ∈ sᶜ := by
      intro u hu v hv
      change ‖v * u‖ ≠ ‖a‖
      rwa [norm_mul, hv, one_mul]
    obtain ⟨c, he⟩ := scalar_of_commute_of_conjInvariant hA hfull hw hne
      (fun T hT ↦ projector_commutes hc (spectralPart_invariant hn h h₁ hT)
        (spectralPart_invariant hn h h₂ hT))
    obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
    obtain ⟨y, hy⟩ := hb.exists_hasEigenvector
    have hxa : x ∈ spectralPart A.val s := Submodule.mem_iSup_of_mem a
      (Submodule.mem_iSup_of_mem (show a ∈ s from rfl) (End.eigenspace_le_maxGenEigenspace hx.1))
    have hyb : y ∈ spectralPart A.val sᶜ := Submodule.mem_iSup_of_mem b
      (Submodule.mem_iSup_of_mem (show b ∈ sᶜ from Ne.symm hab)
        (End.eigenspace_le_maxGenEigenspace hy.1))
    have hz := (Submodule.projection_apply_of_mem_right hc hyb)
    rw [he, LinearMap.smul_apply, one_apply_eq_self] at hz
    have hh := Submodule.projection_apply_of_mem_left hc hxa
    rw [he, (smul_eq_zero.mp hz).resolve_right hy.2, zero_smul, LinearMap.zero_apply] at hh
    exact (hx.2 hh.symm).elim
  push Not at h
  obtain ⟨β, hβ, hb⟩ := h
  obtain ⟨T, ht⟩ := hβ.exists_hasEigenvector
  refine ⟨β, hb, T.val, T.property, fun h ↦ ht.2 (Subtype.ext h), ?_⟩
  have he : A.val * T.val * (A⁻¹).val = β • T.val := congrArg Subtype.val ht.apply_eq_smul
  rw [← smul_mul_assoc, ← he, mul_assoc, Units.inv_mul, mul_one]

end Wielandt
