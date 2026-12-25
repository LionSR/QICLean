/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Polynomial functions of the matrix coefficients and their derivatives

Let `ρ : G →* Matrix n n ℂ` be a representation of a group. The *polynomial functions* of `ρ`
are the polynomials in the matrix coefficients `x ↦ ρ(x)ᵢⱼ` and their complex conjugates. Those of
degree at most `d` form the finite-dimensional space `degreeLE ρ d`; all of them form the
algebra `polynomialFunctions ρ`.

Let `γ : ℝ → G` be a curve with `d/dt ρ(γ t) = ρ(γ t) X`, as for `γ t = exp (t X)` in a matrix
group. The derivative `derivAlong γ f x = d/dt f (x γ(t))|_{t=0}` maps polynomial functions of
degree at most `d` to polynomial functions of degree at most `d`, and
`d/dt f (x γ(t)) = (derivAlong γ f) (x γ(t))` for every `t`. On the algebra of polynomial
functions it is a derivation, `derivation ρ γ X`.

For the lattice gauge fields of arXiv:2404.16925 (eqs. 2.4–2.6) this is the derivation of the
Schwinger–Dyson equations: the variation `U ↦ U e^{εX}` of one link variable.

## Main results

* `MatrixCoefficient.degreeLE`, `MatrixCoefficient.polynomialFunctions`: the polynomial
  functions of degree at most `d`, and all of them.
* `MatrixCoefficient.derivAlong_mem_degreeLE`, `MatrixCoefficient.hasDerivAt_derivAlong`: the
  derivative along `γ` keeps the degree and is the derivative along every translate of `γ`.
* `MatrixCoefficient.derivation`: the derivative along `γ` as a derivation of the algebra of
  polynomial functions.
-/

@[expose] public section

open Submodule
open scoped Pointwise

namespace MatrixCoefficient

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ)

/-- The constant `1`, the matrix coefficients `x ↦ ρ(x)ᵢⱼ` and their complex conjugates. -/
def generators : Set (G → ℂ) :=
  insert 1 (Set.range (fun p : n × n ↦ fun x ↦ ρ x p.1 p.2) ∪
    Set.range (fun p : n × n ↦ fun x ↦ star (ρ x p.1 p.2)))

theorem generators_finite : (generators ρ).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).insert 1

/-- The polynomial functions of degree at most `d` in the matrix coefficients of `ρ` and their
complex conjugates. -/
def degreeLE (d : ℕ) : Submodule ℂ (G → ℂ) := span ℂ (generators ρ) ^ d

instance (d : ℕ) : FiniteDimensional ℂ (degreeLE ρ d) :=
  Module.Finite.iff_fg.mpr ((Submodule.fg_span (generators_finite ρ)).pow d)

theorem one_mem_degreeLE (d : ℕ) : (1 : G → ℂ) ∈ degreeLE ρ d := by
  have h1 : (1 : Submodule ℂ (G → ℂ)) ≤ span ℂ (generators ρ) :=
    Submodule.one_le.mpr (subset_span (Set.mem_insert _ _))
  exact pow_le_pow_right' h1 (Nat.zero_le d) (by simp)

theorem degreeLE_mono {d e : ℕ} (h : d ≤ e) : degreeLE ρ d ≤ degreeLE ρ e :=
  pow_le_pow_right' (Submodule.one_le.mpr (subset_span (Set.mem_insert _ _))) h

theorem mul_mem_degreeLE {d e : ℕ} {f g : G → ℂ} (hf : f ∈ degreeLE ρ d)
    (hg : g ∈ degreeLE ρ e) : f * g ∈ degreeLE ρ (d + e) := by
  rw [degreeLE, pow_add]; exact mul_mem_mul hf hg

/-- The algebra of polynomial functions in the matrix coefficients of `ρ` and their complex
conjugates. -/
def polynomialFunctions : Subalgebra ℂ (G → ℂ) where
  carrier := {f | ∃ d, f ∈ degreeLE ρ d}
  mul_mem' := by
    rintro f g ⟨d, hf⟩ ⟨e, hg⟩; exact ⟨d + e, mul_mem_degreeLE ρ hf hg⟩
  add_mem' := by
    rintro f g ⟨d, hf⟩ ⟨e, hg⟩
    exact ⟨max d e, add_mem (degreeLE_mono ρ (le_max_left d e) hf)
      (degreeLE_mono ρ (le_max_right d e) hg)⟩
  algebraMap_mem' c := ⟨0, by
    have : algebraMap ℂ (G → ℂ) c = c • (1 : G → ℂ) := Algebra.algebraMap_eq_smul_one c
    rw [this]; exact smul_mem _ c (one_mem_degreeLE ρ 0)⟩

theorem degreeLE_le_polynomialFunctions (d : ℕ) :
    degreeLE ρ d ≤ Subalgebra.toSubmodule (polynomialFunctions ρ) := fun _ hf ↦ ⟨d, hf⟩

/-- **Polynomial functions keep their degree under a substitution `x ↦ Φ x` with
`ρ (Φ x) = M₁ ρ(x) M₂`**: translations, and gauge transformations of the links. -/
theorem comp_mem_degreeLE {Φ : G → G} (M₁ M₂ : Matrix n n ℂ) (hΦ : ∀ x, ρ (Φ x) = M₁ * ρ x * M₂)
    {d : ℕ} {f : G → ℂ} (hf : f ∈ degreeLE ρ d) : (fun x ↦ f (Φ x)) ∈ degreeLE ρ d := by
  let T : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun f x := f (Φ x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hM : span ℂ (generators ρ) ≤ (span ℂ (generators ρ)).comap T := by
    rw [span_le]
    rintro b (rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) <;> rw [SetLike.mem_coe, mem_comap]
    · exact subset_span (Set.mem_insert _ _)
    · have : T (fun x ↦ ρ x i j) = ∑ p : n × n, (M₁ i p.1 * M₂ p.2 j) • fun x ↦ ρ x p.1 p.2 := by
        funext x
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hΦ, Matrix.mul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [this]
      exact sum_mem fun p _ ↦ smul_mem _ _ (subset_span (Or.inr (Or.inl ⟨p, rfl⟩)))
    · have : T (fun x ↦ star (ρ x i j)) =
          ∑ p : n × n, (star (M₁ i p.1) * star (M₂ p.2 j)) • fun x ↦ star (ρ x p.1 p.2) := by
        funext x
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hΦ, Matrix.mul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul, star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [this]
      exact sum_mem fun p _ ↦ smul_mem _ _ (subset_span (Or.inr (Or.inr ⟨p, rfl⟩)))
  have : ∀ d, degreeLE ρ d ≤ (degreeLE ρ d).comap T := by
    intro d
    induction d with
    | zero => exact one_le.mpr (mem_comap.mpr (one_mem_degreeLE ρ 0))
    | succ d ih =>
      rw [degreeLE, pow_succ]
      refine mul_le.mpr fun a ha b hb ↦ mem_comap.mpr ?_
      exact mul_mem_mul (mem_comap.mp (ih ha)) (mem_comap.mp (hM hb))
  exact this d hf

variable {ρ}

/-! ### The derivative along a curve -/

variable (γ : ℝ → G) (X : Matrix n n ℂ)

/-- The derivative of `f` along the right translates of the curve `γ` at `t = 0`. -/
noncomputable def derivAlong (f : G → ℂ) : G → ℂ := fun x ↦ deriv (fun t ↦ f (x * γ t)) 0

variable {γ X}

/-- The derivative along every right translate of `γ` of a polynomial function of degree at
most `d` exists and is a polynomial function of degree at most `d`. -/
theorem exists_hasDerivAt_of_mem_degreeLE
    (hX : ∀ i j t, HasDerivAt (fun s ↦ ρ (γ s) i j) ((ρ (γ t) * X) i j) t)
    {d : ℕ} {f : G → ℂ} (hf : f ∈ degreeLE ρ d) :
    ∃ g ∈ degreeLE ρ d, ∀ x t, HasDerivAt (fun t ↦ f (x * γ t)) (g (x * γ t)) t := by
  -- the derivative of one entry `(ρ x ρ(γ t))ᵢⱼ`
  have hent (x : G) (i j : n) (t : ℝ) : HasDerivAt (fun t ↦ ρ (x * γ t) i j)
      (∑ k, X k j * ρ (x * γ t) i k) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) ↦
      (hX l j t).const_mul (ρ x i l)
    convert hsum using 1
    · funext s; simp [map_mul, Matrix.mul_apply]
    · simp only [map_mul, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  -- generators
  have hgen : ∀ b ∈ generators ρ, ∃ g ∈ span ℂ (generators ρ),
      ∀ x t, HasDerivAt (fun t ↦ b (x * γ t)) (g (x * γ t)) t := by
    rintro b (rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact ⟨0, zero_mem _, fun x t ↦ by simpa using hasDerivAt_const t (1 : ℂ)⟩
    · refine ⟨∑ k, X k j • fun x ↦ ρ x i k, sum_mem fun k _ ↦ smul_mem _ _
        (subset_span (Or.inr (Or.inl ⟨(i, k), rfl⟩))), fun x t ↦ ?_⟩
      simpa [Finset.sum_apply] using hent x i j t
    · refine ⟨∑ k, star (X k j) • fun x ↦ star (ρ x i k), sum_mem fun k _ ↦ smul_mem _ _
        (subset_span (Or.inr (Or.inr ⟨(i, k), rfl⟩))), fun x t ↦ ?_⟩
      simpa [Finset.sum_apply, mul_comm] using (hent x i j t).star
  rw [degreeLE, span_pow] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction d generalizing f with
    | zero =>
      rw [pow_zero, Set.mem_one] at hf; subst hf
      exact ⟨0, zero_mem _, fun x t ↦ by simpa using hasDerivAt_const t (1 : ℂ)⟩
    | succ d ih =>
      rw [pow_succ] at hf
      obtain ⟨a, ha, b, hb, rfl⟩ := hf
      obtain ⟨ga, hga, hda⟩ := ih a ha
      obtain ⟨gb, hgb, hdb⟩ := hgen b hb
      have ha' : a ∈ degreeLE ρ d := by
        rw [degreeLE, span_pow]; exact subset_span ha
      have hb' : b ∈ span ℂ (generators ρ) := subset_span hb
      refine ⟨ga * b + a * gb, add_mem ?_ ?_, fun x t ↦ ?_⟩
      · rw [degreeLE, pow_succ]; exact mul_mem_mul hga hb'
      · rw [degreeLE, pow_succ]; exact mul_mem_mul ha' hgb
      · simpa using (hda x t).fun_mul (hdb x t)
  | zero => exact ⟨0, zero_mem _, fun x t ↦ hasDerivAt_const t (0 : ℂ)⟩
  | add f g _ _ hf hg =>
    obtain ⟨gf, hgf, hdf⟩ := hf
    obtain ⟨gg, hgg, hdg⟩ := hg
    exact ⟨gf + gg, add_mem hgf hgg, fun x t ↦ by simpa using (hdf x t).fun_add (hdg x t)⟩
  | smul c f _ hf =>
    obtain ⟨gf, hgf, hdf⟩ := hf
    exact ⟨c • gf, smul_mem _ c hgf, fun x t ↦ by simpa using (hdf x t).const_mul c⟩

theorem derivAlong_eq_of_hasDerivAt (hγ0 : γ 0 = 1) {f g : G → ℂ}
    (h : ∀ x t, HasDerivAt (fun t ↦ f (x * γ t)) (g (x * γ t)) t) : derivAlong γ f = g := by
  funext x; simpa [derivAlong, hγ0] using (h x 0).deriv

variable (hX : ∀ i j t, HasDerivAt (fun s ↦ ρ (γ s) i j) ((ρ (γ t) * X) i j) t) (hγ0 : γ 0 = 1)
include hX hγ0

/-- The derivative along `γ` keeps the degree of a polynomial function. -/
theorem derivAlong_mem_degreeLE {d : ℕ} {f : G → ℂ} (hf : f ∈ degreeLE ρ d) :
    derivAlong γ f ∈ degreeLE ρ d := by
  obtain ⟨g, hg, hd⟩ := exists_hasDerivAt_of_mem_degreeLE hX hf
  rwa [derivAlong_eq_of_hasDerivAt hγ0 hd]

/-- `d/dt f (x γ(t)) = (derivAlong γ f) (x γ(t))` for a polynomial function `f`. -/
theorem hasDerivAt_derivAlong {d : ℕ} {f : G → ℂ} (hf : f ∈ degreeLE ρ d) (x : G) (t : ℝ) :
    HasDerivAt (fun t ↦ f (x * γ t)) (derivAlong γ f (x * γ t)) t := by
  obtain ⟨g, hg, hd⟩ := exists_hasDerivAt_of_mem_degreeLE hX hf
  rw [derivAlong_eq_of_hasDerivAt hγ0 hd]; exact hd x t

/-- The derivative along `γ` as a linear endomorphism of the polynomial functions of degree at
most `d`. -/
noncomputable def derivAlongLE (d : ℕ) : degreeLE ρ d →ₗ[ℂ] degreeLE ρ d where
  toFun f := ⟨derivAlong γ f, derivAlong_mem_degreeLE hX hγ0 f.property⟩
  map_add' f g := Subtype.ext <| derivAlong_eq_of_hasDerivAt hγ0 fun x t ↦ by
    simpa using (hasDerivAt_derivAlong hX hγ0 f.property x t).fun_add
      (hasDerivAt_derivAlong hX hγ0 g.property x t)
  map_smul' c f := Subtype.ext <| derivAlong_eq_of_hasDerivAt hγ0 fun x t ↦ by
    simpa using (hasDerivAt_derivAlong hX hγ0 f.property x t).const_mul c

/-- The derivative along `γ` as a derivation of the algebra of polynomial functions
(arXiv:2404.16925, eq. 2.6: the variation `U ↦ U e^{εX}`). -/
noncomputable def derivation : Derivation ℂ (polynomialFunctions ρ) (polynomialFunctions ρ) :=
  Derivation.mk'
    { toFun f := ⟨derivAlong γ f, by
        obtain ⟨d, hf⟩ := f.property; exact ⟨d, derivAlong_mem_degreeLE hX hγ0 hf⟩⟩
      map_add' f g := by
        obtain ⟨d, hf⟩ := f.property; obtain ⟨e, hg⟩ := g.property
        refine Subtype.ext <| derivAlong_eq_of_hasDerivAt hγ0 fun x t ↦ ?_
        simpa using (hasDerivAt_derivAlong hX hγ0 hf x t).fun_add
          (hasDerivAt_derivAlong hX hγ0 hg x t)
      map_smul' c f := by
        obtain ⟨d, hf⟩ := f.property
        refine Subtype.ext <| derivAlong_eq_of_hasDerivAt hγ0 fun x t ↦ ?_
        simpa using (hasDerivAt_derivAlong hX hγ0 hf x t).const_mul c }
    fun f g ↦ by
      obtain ⟨d, hf⟩ := f.property; obtain ⟨e, hg⟩ := g.property
      refine Subtype.ext <| derivAlong_eq_of_hasDerivAt hγ0 fun x t ↦ ?_
      have := (hasDerivAt_derivAlong hX hγ0 hf x t).fun_mul (hasDerivAt_derivAlong hX hγ0 hg x t)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Pi.mul_apply,
        Pi.add_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
      convert this using 1; ring

theorem derivation_apply (f : polynomialFunctions ρ) :
    ((derivation hX hγ0 f : polynomialFunctions ρ) : G → ℂ) = derivAlong γ f := rfl

end MatrixCoefficient
