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
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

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

/-! ### Invariance from derivatives along one-parameter subgroups -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A functional on `V` is a finite combination of evaluations. -/
theorem exists_finsupp_eval [FiniteDimensional ℂ V] (φ : V →ₗ[ℂ] ℂ) :
    ∃ c : G →₀ ℂ, ∀ f : V, φ f = c.sum fun x a ↦ a * (f : G → ℂ) x := by
  have hspan : Submodule.span ℂ (Set.range (eval (V := V))) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz ↦ ?_
    obtain ⟨x, hx⟩ : ∃ x, (z : G → ℂ) x ≠ 0 := by
      by_contra h; push Not at h
      exact hz (Subtype.ext (funext h))
    exact ⟨eval x, ⟨x, rfl⟩, hx⟩
  have hφ : φ ∈ Submodule.span ℂ (Set.range (eval (V := V))) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hφ
  refine ⟨c, fun f ↦ ?_⟩
  rw [← hc]
  simp [Finsupp.sum, eval]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- **A functional that annihilates the derivative along a one-parameter subgroup is invariant
under its translations.** Here `γ` is a one-parameter subgroup and `D` maps `f ∈ V` to its
derivative along `γ`: `d/dt f (x γ(t)) = (D f) (x γ(t))`. -/
theorem translate_oneParameter_invariant [FiniteDimensional ℂ V] (hV : IsTranslationStable V)
    (γ : ℝ → G) (hγ : ∀ s t, γ (s + t) = γ s * γ t) (D : V →ₗ[ℂ] V)
    (hD : ∀ f : V, ∀ x t, HasDerivAt (fun t ↦ (f : G → ℂ) (x * γ t)) ((D f : G → ℂ) (x * γ t)) t)
    (φ : V →ₗ[ℂ] ℂ) (hφ : ∀ f, φ (D f) = 0) (f : V) (t : ℝ) :
    φ (translate hV (γ t) f) = φ f := by
  obtain ⟨c, hc⟩ := exists_finsupp_eval φ
  have hcomm (s t : ℝ) : γ s * γ t = γ t * γ s := by rw [← hγ, ← hγ, add_comm]
  have hγ0 : γ 0 = 1 := by
    have := hγ 0 0; rw [add_zero] at this
    exact mul_eq_left.mp this.symm
  -- the derivative of `D` commutes with the translations along `γ`
  have hDt (t : ℝ) : D (translate hV (γ t) f) = translate hV (γ t) (D f) := by
    apply Subtype.ext; funext y
    have h1 := hD (translate hV (γ t) f) y 0
    have h2 := hD f (y * γ t) 0
    have heq : (fun s ↦ ((translate hV (γ t) f : V) : G → ℂ) (y * γ s)) =
        fun s ↦ (f : G → ℂ) (y * γ t * γ s) := by
      funext s; simp only [translate]; rw [mul_assoc, mul_assoc, hcomm]
    rw [heq] at h1
    have := h1.unique h2
    simpa [translate, hγ0] using this
  have hderiv (t : ℝ) : HasDerivAt (fun t ↦ φ (translate hV (γ t) f))
      (φ (translate hV (γ t) (D f))) t := by
    simp only [hc, translate]
    have := HasDerivAt.sum (u := c.support) (A := fun x t ↦ c x * (f : G → ℂ) (x * γ t))
      (A' := fun x ↦ c x * (D f : G → ℂ) (x * γ t)) fun x _ ↦ (hD f x t).const_mul (c x)
    simpa [Finsupp.sum, Finset.sum_fn] using this
  have hzero (t : ℝ) : φ (translate hV (γ t) (D f)) = 0 := by rw [← hDt, hφ]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by rw [(hderiv t).deriv, hzero])
  have h0 : φ (translate hV (γ 0) f) = φ f := by
    congr 1; apply Subtype.ext; funext y; simp [translate, hγ0]
  rw [← h0]; exact hconst t 0

/-- **A functional annihilating the derivatives along one-parameter subgroups that generate the
group is a multiple of the Haar integral.** For `U(N)` and `SU(N)` every element lies on a
one-parameter subgroup `t ↦ e^{tX}`; for a product of such groups the subgroups of the factors
generate it. -/
theorem eq_smul_integral_of_derivations [FiniteDimensional ℂ V] (hV : IsTranslationStable V)
    {ι : Type*} (γ : ι → ℝ → G) (hγ : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hgen : Subgroup.closure (⋃ i, Set.range (γ i)) = ⊤) (D : ι → V →ₗ[ℂ] V)
    (hD : ∀ i, ∀ f : V, ∀ x t,
      HasDerivAt (fun t ↦ (f : G → ℂ) (x * γ i t)) ((D i f : G → ℂ) (x * γ i t)) t)
    (φ : V →ₗ[ℂ] ℂ) (hφ : ∀ i f, φ (D i f) = 0) (f : V) :
    φ f = φ ⟨_, hV.one_mem⟩ * ∫ x, (f : G → ℂ) x ∂μ := by
  have hmul (g h : G) (f : V) : translate hV (g * h) f = translate hV g (translate hV h f) := by
    apply Subtype.ext; funext x; simp [translate, mul_assoc]
  have hone (f : V) : translate hV 1 f = f := by
    apply Subtype.ext; funext x; simp [translate]
  let H : Subgroup G :=
    { carrier := {g | ∀ f, φ (translate hV g f) = φ f}
      one_mem' := fun f ↦ by rw [hone]
      mul_mem' := fun {g h} hg hh f ↦ by rw [hmul, hg, hh]
      inv_mem' := fun {g} hg f ↦ by
        rw [← hg, ← hmul, mul_inv_cancel, hone] }
  have hle : Subgroup.closure (⋃ i, Set.range (γ i)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
    exact fun f ↦ translate_oneParameter_invariant hV (γ i) (hγ i) (D i) (hD i) φ (hφ i) f t
  refine eq_smul_integral μ hV φ (fun g f ↦ ?_) f
  have hg : g ∈ H := hle (hgen ▸ Subgroup.mem_top g)
  exact hg f

end HaarInvariant
