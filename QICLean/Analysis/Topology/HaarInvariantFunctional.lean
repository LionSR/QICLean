/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Translation-invariant functionals on finite-dimensional spaces of functions

Let `V` be a finite-dimensional space of continuous complex functions on a compact group `G`
that contains the constants and is stable under right translations `f ↦ f (· * g)`. A linear
functional on `V` that is invariant under these translations is a multiple of the Haar integral:
`φ f = φ 1 · ∫ f dμ`.

The proof needs no integral of `V`-valued functions. The evaluations at points span the dual of
`V`, and for an evaluation the claim is the left invariance of `μ`.

This is the averaging step of the convergence proof for the lattice bootstrap on a finite
lattice (`docs/conjectures/lattice_bootstrap.md`).
-/

@[expose] public section

open MeasureTheory

namespace HaarInvariant

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- A space of continuous functions with constants, stable under right translations. -/
structure IsTranslationStable (V : Submodule ℂ (G → ℂ)) : Prop where
  one_mem : (fun _ ↦ (1 : ℂ)) ∈ V
  continuous : ∀ f ∈ V, Continuous f
  translate_mem : ∀ f ∈ V, ∀ g : G, (fun x ↦ f (x * g)) ∈ V

variable {V : Submodule ℂ (G → ℂ)}

/-- The right translate of an element of `V`. -/
def translate (hV : IsTranslationStable V) (g : G) (f : V) : V :=
  ⟨fun x ↦ (f : G → ℂ) (x * g), hV.translate_mem f f.property g⟩

/-- The evaluation at a point, as a functional on `V`. -/
def eval (x : G) : V →ₗ[ℂ] ℂ where
  toFun f := (f : G → ℂ) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **A translation-invariant functional is a multiple of the Haar integral.** -/
theorem eq_smul_integral [FiniteDimensional ℂ V] (hV : IsTranslationStable V) (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∀ g f, φ (translate hV g f) = φ f) (f : V) :
    φ f = φ ⟨_, hV.one_mem⟩ * ∫ x, (f : G → ℂ) x ∂μ := by
  -- every functional `ψ` satisfies `∫ ψ (f ∘ R_g) dμ(g) = ψ 1 · ∫ f dμ`
  have hint {h : G → ℂ} (hc : Continuous h) : Integrable h μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  -- every functional `ψ` satisfies `∫ ψ (f ∘ R_g) dμ(g) = ψ 1 · ∫ f dμ`
  have key : ∀ ψ : V →ₗ[ℂ] ℂ, ∀ f : V, Continuous (fun g ↦ ψ (translate hV g f)) ∧
      ∫ g, ψ (translate hV g f) ∂μ = ψ ⟨_, hV.one_mem⟩ * ∫ x, (f : G → ℂ) x ∂μ := by
    have hspan : Submodule.span ℂ (Set.range (eval (V := V))) = ⊤ := by
      refine Submodule.span_eq_top_of_ne_zero fun z hz ↦ ?_
      obtain ⟨x, hx⟩ : ∃ x, (z : G → ℂ) x ≠ 0 := by
        by_contra h; push Not at h
        exact hz (Subtype.ext (funext h))
      exact ⟨eval x, ⟨x, rfl⟩, hx⟩
    intro ψ f
    have hψ : ψ ∈ Submodule.span ℂ (Set.range (eval (V := V))) := hspan ▸ Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨x, rfl⟩ := hψ
      simp only [eval, translate, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact ⟨(hV.continuous f f.property).comp (continuous_const.mul continuous_id),
        integral_mul_left_eq_self (fun y ↦ (f : G → ℂ) y) x⟩
    | zero => simp [continuous_const]
    | add ψ₁ ψ₂ _ _ h₁ h₂ =>
      simp only [LinearMap.add_apply]
      refine ⟨h₁.1.add h₂.1, ?_⟩
      rw [integral_add (hint h₁.1) (hint h₂.1), h₁.2, h₂.2]
      ring
    | smul c ψ _ h =>
      simp only [LinearMap.smul_apply, smul_eq_mul]
      refine ⟨continuous_const.mul h.1, ?_⟩
      rw [integral_const_mul, h.2]
      ring
  have h1 : ∫ g, φ (translate hV g f) ∂μ = φ f := by
    simp only [hφ, integral_const, probReal_univ, one_smul]
  rw [← h1, (key φ f).2]

end HaarInvariant
