/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Pi

/-!
# Flip equations on a finite configuration space

On a finite configuration space `Ω` with a positive weight `ρ`, every bijection `T : Ω ≃ Ω` gives
an identity of the Gibbs expectation, `⟨F⟩ = ⟨(F ∘ T) · ρ ∘ T / ρ⟩`, obtained by substituting
`σ ↦ T σ` in the sum. For a lattice gauge theory with a finite gauge group these are the
link-flip equations: `T` multiplies one link variable by a group element (arXiv:2404.17071,
eq. `flipeq`, tex line 381, for `ℤ₂`).

`FlipEquations.eq_smul_gibbs`: if the moves `T i` connect any two configurations, a linear
functional `ω` that satisfies every flip equation is `ω 1` times the Gibbs expectation. Positivity
is not used.
`FlipEquations.reflTransGen_mulUpdate`: on `Ω = E → G` for a group `G`, the moves that multiply one
coordinate by a group element connect any two configurations.

This is the finite-group counterpart of `SchwingerDyson.eq_gibbs_unitaryLattice`, where the moves
are one-parameter subgroups and the equations are their derivatives.
-/

@[expose] public section

open Finset

namespace FlipEquations

/-- A sign `±1` as a real number, the value of a `ℤ₂` link or plaquette variable. -/
def signReal (x : ℤˣ) : ℝ := ((x : ℤ) : ℝ)

@[simp] theorem signReal_one : signReal 1 = 1 := by simp [signReal]

@[simp] theorem signReal_neg_one : signReal (-1) = -1 := by simp [signReal]

theorem signReal_mul_self (x : ℤˣ) : signReal x * signReal x = 1 := by
  rcases Int.units_eq_one_or x with h | h <;> simp [signReal, h]

theorem signReal_mul (x y : ℤˣ) : signReal (x * y) = signReal x * signReal y := by simp [signReal]

theorem signReal_neg (x : ℤˣ) : signReal (-x) = -signReal x := by simp [signReal]

theorem signReal_eq_one_or (x : ℤˣ) : signReal x = 1 ∨ signReal x = -1 := by
  rcases Int.units_eq_one_or x with h | h <;> simp [h]

variable {Ω : Type*} [Fintype Ω]

/-- The Gibbs expectation `∑ ρ F / ∑ ρ` for the weight `ρ`, as a linear functional. -/
noncomputable def gibbs (ρ : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun F := (∑ σ, ρ σ * F σ) / ∑ σ, ρ σ
  map_add' F G := by simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' c F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, ← mul_sum,
      mul_div_assoc]

theorem gibbs_apply (ρ : Ω → ℝ) (F : Ω → ℝ) : gibbs ρ F = (∑ σ, ρ σ * F σ) / ∑ σ, ρ σ := rfl

/-- The flip equation of the move `T`: `ω F = ω ((F ∘ T) · ρ ∘ T / ρ)` for every function `F`
(arXiv:2404.17071, eq. `flipeq`, tex line 381, with `T` the flip of one link). -/
def SatisfiesFlip (ρ : Ω → ℝ) (T : Ω ≃ Ω) (ω : (Ω → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ F : Ω → ℝ, ω F = ω fun σ ↦ F (T σ) * (ρ (T σ) / ρ σ)

/-- The Gibbs expectation satisfies the flip equation of every move. -/
theorem gibbs_satisfiesFlip {ρ : Ω → ℝ} (hρ : ∀ σ, 0 < ρ σ) (T : Ω ≃ Ω) :
    SatisfiesFlip ρ T (gibbs ρ) := by
  intro F
  rw [gibbs_apply, gibbs_apply]
  congr 1
  rw [← T.sum_comp (fun σ ↦ ρ σ * F σ)]
  refine sum_congr rfl fun σ _ ↦ ?_
  have := (hρ σ).ne'
  field_simp

theorem apply_eq_sum [DecidableEq Ω] (ω : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : Ω → ℝ) :
    ω F = ∑ σ, F σ * ω (Pi.single σ 1) := by
  have hF : F = ∑ σ, F σ • (Pi.single σ (1 : ℝ) : Ω → ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hF]
  simp [map_sum, map_smul]

omit [Fintype Ω] in
/-- Under the flip equation of a move `T`, the density `ω(δ_σ)/ρ(σ)` takes the same value at
`σ` and `T σ`. -/
theorem single_div_eq_of_satisfiesFlip [DecidableEq Ω] {ρ : Ω → ℝ} (hρ : ∀ σ, 0 < ρ σ)
    {T : Ω ≃ Ω} {ω : (Ω → ℝ) →ₗ[ℝ] ℝ} (hω : SatisfiesFlip ρ T ω) (σ : Ω) :
    ω (Pi.single (T σ) 1) / ρ (T σ) = ω (Pi.single σ 1) / ρ σ := by
  have h := hω (Pi.single (T σ) 1)
  have hfun : (fun τ ↦ (Pi.single (T σ) (1 : ℝ) : Ω → ℝ) (T τ) * (ρ (T τ) / ρ τ)) =
      (ρ (T σ) / ρ σ) • (Pi.single σ (1 : ℝ) : Ω → ℝ) := by
    ext τ
    by_cases hτ : τ = σ
    · subst hτ; simp
    · have : T τ ≠ T σ := fun h ↦ hτ (T.injective h)
      simp [hτ, this]
  rw [hfun, map_smul, smul_eq_mul] at h
  rw [h]
  have := (hρ σ).ne'; have := (hρ (T σ)).ne'
  field_simp

omit [Fintype Ω] in
/-- The density `ω(δ_σ)/ρ(σ)` is constant along any chain of moves whose flip equations hold. -/
theorem single_div_eq_of_reflTransGen [DecidableEq Ω] {ρ : Ω → ℝ} (hρ : ∀ σ, 0 < ρ σ)
    {ω : (Ω → ℝ) →ₗ[ℝ] ℝ} {R : Ω → Ω → Prop}
    (hR : ∀ a b, R a b → ∃ T : Ω ≃ Ω, SatisfiesFlip ρ T ω ∧ T a = b) {σ τ : Ω}
    (h : Relation.ReflTransGen R σ τ) :
    ω (Pi.single τ 1) / ρ τ = ω (Pi.single σ 1) / ρ σ := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨T, hT, rfl⟩ := hR _ _ hbc
    rw [single_div_eq_of_satisfiesFlip hρ hT, ih]

/-- **Uniqueness from the flip equations.** If the moves `T i` connect any two configurations, a
linear functional satisfying all their flip equations is `ω 1` times the Gibbs expectation. -/
theorem eq_smul_gibbs {ι : Type*} {ρ : Ω → ℝ} (hρ : ∀ σ, 0 < ρ σ) (T : ι → Ω ≃ Ω)
    (hconn : ∀ σ τ, Relation.ReflTransGen (fun a b ↦ ∃ i, T i a = b) σ τ)
    (ω : (Ω → ℝ) →ₗ[ℝ] ℝ) (hω : ∀ i, SatisfiesFlip ρ (T i) ω) (F : Ω → ℝ) :
    ω F = ω 1 * gibbs ρ F := by
  classical
  set m : Ω → ℝ := fun σ ↦ ω (Pi.single σ 1)
  -- the density `m / ρ` is invariant under every move
  have hstep : ∀ i σ, m (T i σ) / ρ (T i σ) = m σ / ρ σ := by
    intro i σ
    have h := hω i (Pi.single (T i σ) 1)
    have hfun : (fun τ ↦ (Pi.single (T i σ) (1 : ℝ) : Ω → ℝ) (T i τ) * (ρ (T i τ) / ρ τ)) =
        (ρ (T i σ) / ρ σ) • (Pi.single σ (1 : ℝ) : Ω → ℝ) := by
      ext τ
      by_cases hτ : τ = σ
      · subst hτ; simp
      · have : T i τ ≠ T i σ := fun h ↦ hτ ((T i).injective h)
        simp [hτ, this]
    rw [hfun, map_smul, smul_eq_mul] at h
    change m (T i σ) = _ * m σ at h
    rw [h]
    have := (hρ σ).ne'; have := (hρ (T i σ)).ne'
    field_simp
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨σ₀⟩⟩
  · rw [apply_eq_sum, apply_eq_sum, gibbs_apply]
    simp
  have hconst : ∀ τ, m τ / ρ τ = m σ₀ / ρ σ₀ := by
    intro τ
    induction hconn σ₀ τ with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      rw [hstep, ih]
  set c := m σ₀ / ρ σ₀
  have hm : ∀ τ, m τ = c * ρ τ := fun τ ↦ by
    have := hconst τ
    have := (hρ τ).ne'
    field_simp at *
    linarith
  have hZ : 0 < ∑ σ, ρ σ := sum_pos (fun σ _ ↦ hρ σ) ⟨σ₀, mem_univ _⟩
  have hm' : ∀ τ, ω (Pi.single τ 1) = c * ρ τ := hm
  rw [apply_eq_sum, apply_eq_sum, gibbs_apply]
  simp only [hm', Pi.one_apply, one_mul]
  rw [← mul_sum, mul_assoc, mul_div_cancel₀ _ hZ.ne', mul_sum]
  exact sum_congr rfl fun σ _ ↦ by ring

/-- The move that multiplies the coordinate `e` of a configuration `E → G` by `g` on the left. -/
def mulUpdate {E G : Type*} [DecidableEq E] [Group G] (e : E) (g : G) : (E → G) ≃ (E → G) where
  toFun σ := Function.update σ e (g * σ e)
  invFun σ := Function.update σ e (g⁻¹ * σ e)
  left_inv σ := by ext x; by_cases hx : x = e <;> simp [hx]
  right_inv σ := by ext x; by_cases hx : x = e <;> simp [hx]

theorem mulUpdate_apply {E G : Type*} [DecidableEq E] [Group G] (e : E) (g : G) (σ : E → G) :
    mulUpdate e g σ = Function.update σ e (g * σ e) := rfl

/-- The moves `mulUpdate e g` connect any two configurations `E → G`. -/
theorem reflTransGen_mulUpdate {E G : Type*} [Finite E] [DecidableEq E] [Group G]
    (σ τ : E → G) :
    Relation.ReflTransGen (fun a b ↦ ∃ i : E × G, mulUpdate i.1 i.2 a = b) σ τ := by
  have := Fintype.ofFinite E
  suffices h : ∀ s : Finset E, ∀ σ : E → G, (∀ e ∉ s, σ e = τ e) →
      Relation.ReflTransGen (fun a b ↦ ∃ i : E × G, mulUpdate i.1 i.2 a = b) σ τ from
    h univ σ fun e he ↦ absurd (mem_univ e) he
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro σ hσ
    have : σ = τ := funext fun e ↦ hσ e (notMem_empty e)
    subst this; exact .refl
  | insert a s ha ih =>
    intro σ hσ
    refine .head ⟨(a, τ a * (σ a)⁻¹), rfl⟩ (ih _ fun e he ↦ ?_)
    rw [mulUpdate_apply, Function.update_apply]
    split_ifs with hea
    · subst hea; simp
    · exact hσ e (by simp [hea, he])

/-- **Flip equations for a finite group.** On configurations `E → G` with `E` and `G` finite, a
linear functional satisfying the flip equation of every move `mulUpdate e g` is `ω 1` times the
Gibbs expectation of the weight `ρ`. -/
theorem eq_smul_gibbs_of_mulUpdate {E G : Type*} [Fintype E] [DecidableEq E] [Group G]
    [Fintype G] {ρ : (E → G) → ℝ} (hρ : ∀ σ, 0 < ρ σ)
    (ω : ((E → G) → ℝ) →ₗ[ℝ] ℝ) (hω : ∀ e g, SatisfiesFlip ρ (mulUpdate e g) ω)
    (F : (E → G) → ℝ) : ω F = ω 1 * gibbs ρ F :=
  eq_smul_gibbs hρ (fun i : E × G ↦ mulUpdate i.1 i.2) reflTransGen_mulUpdate ω
    (fun i ↦ hω i.1 i.2) F

end FlipEquations
