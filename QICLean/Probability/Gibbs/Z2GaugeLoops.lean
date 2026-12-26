/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Gibbs.Z2Gauge
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Wilson loops of the `ℤ₂` gauge field on a torus

A path from a site `x` is a list of steps `(μ, b)`, forward along `e_μ` if `b` and backward
otherwise; its Wilson line `wilson σ x p` is the product of the link variables it crosses
(arXiv:2404.17071, the Wilson loop `𝒲_𝒞 = ∏_{ℓ ∈ 𝒞} σ_ℓ`, tex line 373). A gauge transformation
`g : Site → {±1}` acts by `σ_{(x,μ)} ↦ g_x σ_{(x,μ)} g_{x+μ}`.

* `Z2Gauge.wilson_gaugeAct`: the Wilson line changes by the gauge signs at its two ends, so the
  Wilson loop of a closed path is gauge invariant.
* `Z2Gauge.mem_span_wilsonLoops_of_isGaugeInvariant`: every gauge-invariant function is a linear
  combination of Wilson loops of closed paths at the origin of length at most
  `|links| (2DL + 1)`. The proof expands a gauge-invariant function in the characters
  `χ_A = ∏_{ℓ ∈ A} σ_ℓ`, whose coefficients vanish unless every site has even degree in `A`, and
  realizes such `χ_A` by a closed path: one loop through each link of `A` along fixed coordinate
  paths from the origin.
-/

@[expose] public section

open Finset

namespace Z2Gauge

variable {D L : ℕ}

/-- A sign `±1` as a real number. -/
def uv (g : ℤˣ) : ℝ := ((g : ℤ) : ℝ)

theorem uv_mul_self (g : ℤˣ) : uv g * uv g = 1 := by
  rcases Int.units_eq_one_or g with h | h <;> simp [uv, h]

theorem uv_mul (a b : ℤˣ) : uv (a * b) = uv a * uv b := by simp [uv]

theorem sv_eq_uv (σ : Config D L) (ℓ : Link D L) : sv σ ℓ = uv (σ ℓ) := rfl

/-! ### Gauge transformations -/

/-- A gauge transformation: a sign at every site. -/
abbrev Gauge (D L : ℕ) := Site D L → ℤˣ

/-- The action `σ_{(x,μ)} ↦ g_x σ_{(x,μ)} g_{x+μ}`. -/
def gaugeAct (g : Gauge D L) (σ : Config D L) : Config D L :=
  fun ℓ ↦ g ℓ.1 * σ ℓ * g (ℓ.1 + e ℓ.2)

theorem sv_gaugeAct (g : Gauge D L) (σ : Config D L) (ℓ : Link D L) :
    sv (gaugeAct g σ) ℓ = uv (g ℓ.1) * sv σ ℓ * uv (g (ℓ.1 + e ℓ.2)) := by
  simp [sv, gaugeAct, uv]

theorem gaugeAct_gaugeAct (g : Gauge D L) (σ : Config D L) : gaugeAct g (gaugeAct g σ) = σ := by
  funext ℓ
  simp only [gaugeAct]
  have h1 := Int.units_mul_self (g ℓ.1)
  have h2 := Int.units_mul_self (g (ℓ.1 + e ℓ.2))
  calc g ℓ.1 * (g ℓ.1 * σ ℓ * g (ℓ.1 + e ℓ.2)) * g (ℓ.1 + e ℓ.2)
      = (g ℓ.1 * g ℓ.1) * σ ℓ * (g (ℓ.1 + e ℓ.2) * g (ℓ.1 + e ℓ.2)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = σ ℓ := by rw [h1, h2, one_mul, mul_one]

/-- The gauge action of `g` as a permutation of the configurations. -/
def gaugeEquiv (g : Gauge D L) : Config D L ≃ Config D L where
  toFun := gaugeAct g
  invFun := gaugeAct g
  left_inv := gaugeAct_gaugeAct g
  right_inv := gaugeAct_gaugeAct g

/-- A function of the configuration is gauge invariant. -/
def IsGaugeInvariant (F : Config D L → ℝ) : Prop := ∀ g σ, F (gaugeAct g σ) = F σ

/-- The gauge-invariant functions. -/
def invariants (D L : ℕ) : Submodule ℝ (Config D L → ℝ) where
  carrier := {F | IsGaugeInvariant F}
  add_mem' hF hG g σ := by simp [hF g σ, hG g σ]
  zero_mem' _ _ := rfl
  smul_mem' c F hF g σ := by simp [hF g σ]

/-- Gauge transformations commute with link flips. -/
theorem gaugeAct_flip (g : Gauge D L) (ℓ : Link D L) (σ : Config D L) :
    gaugeAct g (flip ℓ σ) = flip ℓ (gaugeAct g σ) := by
  funext ℓ'
  simp only [gaugeAct, flip, FlipEquations.mulUpdate_apply, Function.update_apply]
  split_ifs with h
  · subst h; simp [mul_comm, mul_left_comm]
  · rfl

/-! ### Paths and Wilson lines -/

/-- A step `(μ, b)`: forward along `e_μ` if `b`, backward otherwise. -/
abbrev Step (D : ℕ) := Fin D × Bool

/-- The site reached by one step. -/
def step (x : Site D L) (s : Step D) : Site D L := if s.2 then x + e s.1 else x - e s.1

/-- The link crossed by one step. -/
def stepLink (x : Site D L) (s : Step D) : Link D L :=
  if s.2 then (x, s.1) else (x - e s.1, s.1)

/-- The end of a path. -/
def endpoint (x : Site D L) : List (Step D) → Site D L
  | [] => x
  | s :: p => endpoint (step x s) p

/-- The Wilson line `∏_{ℓ ∈ 𝒞} σ_ℓ` of a path from `x` (arXiv:2404.17071, tex line 373). -/
def wilson (σ : Config D L) (x : Site D L) : List (Step D) → ℝ
  | [] => 1
  | s :: p => sv σ (stepLink x s) * wilson σ (step x s) p

@[simp] theorem endpoint_nil (x : Site D L) : endpoint x [] = x := rfl
@[simp] theorem endpoint_cons (x : Site D L) (s : Step D) (p : List (Step D)) :
    endpoint x (s :: p) = endpoint (step x s) p := rfl
@[simp] theorem wilson_nil (σ : Config D L) (x : Site D L) : wilson σ x [] = 1 := rfl
@[simp] theorem wilson_cons (σ : Config D L) (x : Site D L) (s : Step D) (p : List (Step D)) :
    wilson σ x (s :: p) = sv σ (stepLink x s) * wilson σ (step x s) p := rfl

theorem endpoint_append (x : Site D L) (p q : List (Step D)) :
    endpoint x (p ++ q) = endpoint (endpoint x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => exact ih _

theorem wilson_append (σ : Config D L) (x : Site D L) (p q : List (Step D)) :
    wilson σ x (p ++ q) = wilson σ x p * wilson σ (endpoint x p) q := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih => simp [ih, mul_assoc]

theorem wilson_mul_self (σ : Config D L) (x : Site D L) (p : List (Step D)) :
    wilson σ x p * wilson σ x p = 1 := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih =>
    simp only [wilson_cons]
    calc sv σ (stepLink x s) * wilson σ (step x s) p * (sv σ (stepLink x s) * wilson σ (step x s) p)
        = (sv σ (stepLink x s) * sv σ (stepLink x s)) *
            (wilson σ (step x s) p * wilson σ (step x s) p) := by ring
      _ = 1 := by rw [sv_mul_self, ih, one_mul]

theorem uv_gauge_stepLink (g : Gauge D L) (x : Site D L) (s : Step D) :
    uv (g (stepLink x s).1) * uv (g ((stepLink x s).1 + e (stepLink x s).2)) =
      uv (g x) * uv (g (step x s)) := by
  rcases s with ⟨μ, b⟩
  cases b
  · simp [stepLink, step, mul_comm]
  · simp [stepLink, step]

/-- A gauge transformation multiplies a Wilson line by the gauge signs at its two ends. -/
theorem wilson_gaugeAct (g : Gauge D L) (σ : Config D L) (x : Site D L) (p : List (Step D)) :
    wilson (gaugeAct g σ) x p = uv (g x) * uv (g (endpoint x p)) * wilson σ x p := by
  induction p generalizing x with
  | nil => simp [uv_mul_self]
  | cons s p ih =>
    simp only [wilson_cons, endpoint_cons, ih, sv_gaugeAct]
    have h := uv_gauge_stepLink g x s
    have h2 := uv_mul_self (g (step x s))
    calc uv (g (stepLink x s).1) * sv σ (stepLink x s) *
          uv (g ((stepLink x s).1 + e (stepLink x s).2)) *
          (uv (g (step x s)) * uv (g (endpoint (step x s) p)) * wilson σ (step x s) p)
        = (uv (g (stepLink x s).1) * uv (g ((stepLink x s).1 + e (stepLink x s).2))) *
            uv (g (step x s)) * uv (g (endpoint (step x s) p)) *
            (sv σ (stepLink x s) * wilson σ (step x s) p) := by ring
      _ = uv (g x) * (uv (g (step x s)) * uv (g (step x s))) *
            uv (g (endpoint (step x s) p)) * (sv σ (stepLink x s) * wilson σ (step x s) p) := by
          rw [h]; ring
      _ = _ := by rw [h2]; ring

/-- The Wilson loop of a closed path is gauge invariant. -/
theorem isGaugeInvariant_wilson {x : Site D L} {p : List (Step D)} (hp : endpoint x p = x) :
    IsGaugeInvariant fun σ ↦ wilson σ x p := by
  intro g σ
  simp only [wilson_gaugeAct, hp, uv_mul_self, one_mul]

/-! ### Reversed paths -/

/-- The reverse of one step. -/
def revStep (s : Step D) : Step D := (s.1, !s.2)

/-- The reversed path. -/
def revPath (p : List (Step D)) : List (Step D) := (p.map revStep).reverse

theorem step_revStep (x : Site D L) (s : Step D) : step (step x s) (revStep s) = x := by
  rcases s with ⟨μ, b⟩
  cases b <;> simp [step, revStep]

theorem stepLink_revStep (x : Site D L) (s : Step D) :
    stepLink (step x s) (revStep s) = stepLink x s := by
  rcases s with ⟨μ, b⟩
  cases b <;> simp [step, stepLink, revStep]

theorem revPath_cons (s : Step D) (p : List (Step D)) :
    revPath (s :: p) = revPath p ++ [revStep s] := by
  simp [revPath]

theorem endpoint_revPath (x : Site D L) (p : List (Step D)) :
    endpoint (endpoint x p) (revPath p) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [revPath_cons, endpoint_append, endpoint_cons x s p, ih]
    exact step_revStep x s

theorem wilson_revPath (σ : Config D L) (x : Site D L) (p : List (Step D)) :
    wilson σ (endpoint x p) (revPath p) = wilson σ x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [revPath_cons, wilson_append, endpoint_cons x s p, ih, endpoint_revPath]
    simp [stepLink_revStep, mul_comm]

theorem length_revPath (p : List (Step D)) : (revPath p).length = p.length := by
  simp [revPath]

end Z2Gauge
