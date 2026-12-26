/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Gibbs.Z2Gauge
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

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

/-! ### Coordinate paths and a loop through one link -/

theorem endpoint_replicate (x : Site D L) (μ : Fin D) (k : ℕ) :
    endpoint x (List.replicate k (μ, true)) = x + Pi.single μ (k : ZMod L) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, endpoint_cons, ih]
    simp only [step, e, ite_true, Nat.cast_succ, Pi.single_add]
    abel

/-- The coordinate path from the origin to `x`: `x_0` steps along `e_0`, then `x_1` along `e_1`,
and so on. -/
def coordPath (x : Site D L) : List (Step D) :=
  (List.finRange D).flatMap fun μ ↦ List.replicate (x μ).val (μ, true)

theorem endpoint_flatMap_replicate (z x : Site D L) (l : List (Fin D)) :
    endpoint z (l.flatMap fun μ ↦ List.replicate (x μ).val (μ, true)) =
      z + (l.map fun μ ↦ Pi.single μ ((x μ).val : ZMod L)).sum := by
  induction l generalizing z with
  | nil => simp
  | cons μ l ih =>
    rw [List.flatMap_cons, endpoint_append, endpoint_replicate, ih]
    simp only [List.map_cons, List.sum_cons]
    abel

theorem endpoint_coordPath [NeZero L] (x : Site D L) :
    endpoint (0 : Site D L) (coordPath x) = x := by
  rw [coordPath, endpoint_flatMap_replicate, zero_add, ← Fin.sum_univ_def]
  simp only [ZMod.natCast_zmod_val]
  exact Finset.univ_sum_single x

theorem length_coordPath_le [NeZero L] (x : Site D L) : (coordPath x).length ≤ D * L := by
  rw [coordPath, List.length_flatMap]
  calc ((List.finRange D).map fun μ ↦ (List.replicate (x μ).val (μ, true)).length).sum
      ≤ ((List.finRange D).map fun μ ↦ (List.replicate (x μ).val (μ, true)).length).length * L :=
        List.sum_le_length_nsmul _ _ fun n hn ↦ by
          obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hn
          simpa using (ZMod.val_lt (x μ)).le
    _ = D * L := by simp

/-- The closed path from the origin through the link `ℓ` and back, along coordinate paths. -/
def linkLoop (ℓ : Link D L) : List (Step D) :=
  coordPath ℓ.1 ++ (ℓ.2, true) :: revPath (coordPath (ℓ.1 + e ℓ.2))

theorem endpoint_linkLoop [NeZero L] (ℓ : Link D L) : endpoint (0 : Site D L) (linkLoop ℓ) = 0 := by
  have h := endpoint_revPath (0 : Site D L) (coordPath (ℓ.1 + e ℓ.2))
  rw [endpoint_coordPath] at h
  rw [linkLoop, endpoint_append, endpoint_coordPath, endpoint_cons]
  simpa [step] using h

theorem wilson_linkLoop [NeZero L] (σ : Config D L) (ℓ : Link D L) :
    wilson σ 0 (linkLoop ℓ) = wilson σ 0 (coordPath ℓ.1) * sv σ ℓ *
      wilson σ 0 (coordPath (ℓ.1 + e ℓ.2)) := by
  have h := wilson_revPath σ (0 : Site D L) (coordPath (ℓ.1 + e ℓ.2))
  rw [endpoint_coordPath] at h
  rw [linkLoop, wilson_append, endpoint_coordPath, wilson_cons]
  simp only [stepLink, step, ite_true]
  rw [h, mul_assoc]

theorem length_linkLoop_le [NeZero L] (ℓ : Link D L) :
    (linkLoop ℓ).length ≤ 2 * D * L + 1 := by
  have h1 := length_coordPath_le ℓ.1
  have h2 := length_coordPath_le (ℓ.1 + e ℓ.2)
  simp only [linkLoop, List.length_append, List.length_cons, length_revPath]
  nlinarith

/-- The closed path at the origin that runs `linkLoop ℓ` for every link of `A` in turn. -/
noncomputable def loopOf (A : Finset (Link D L)) : List (Step D) := A.toList.flatMap linkLoop

theorem endpoint_flatMap_linkLoop [NeZero L] (l : List (Link D L)) :
    endpoint (0 : Site D L) (l.flatMap linkLoop) = 0 := by
  induction l with
  | nil => rfl
  | cons ℓ l ih => rw [List.flatMap_cons, endpoint_append, endpoint_linkLoop, ih]

theorem wilson_flatMap_linkLoop [NeZero L] (σ : Config D L) (l : List (Link D L)) :
    wilson σ 0 (l.flatMap linkLoop) = (l.map fun ℓ ↦ wilson σ 0 (linkLoop ℓ)).prod := by
  induction l with
  | nil => rfl
  | cons ℓ l ih =>
    rw [List.flatMap_cons, wilson_append, endpoint_linkLoop, ih, List.map_cons, List.prod_cons]

theorem endpoint_loopOf [NeZero L] (A : Finset (Link D L)) :
    endpoint (0 : Site D L) (loopOf A) = 0 :=
  endpoint_flatMap_linkLoop _

theorem length_loopOf_le [NeZero L] (A : Finset (Link D L)) :
    (loopOf A).length ≤ A.card * (2 * D * L + 1) := by
  rw [loopOf, List.length_flatMap]
  calc (A.toList.map fun ℓ ↦ (linkLoop ℓ).length).sum
      ≤ (A.toList.map fun ℓ ↦ (linkLoop ℓ).length).length * (2 * D * L + 1) :=
        List.sum_le_length_nsmul _ _ fun n hn ↦ by
          obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hn
          exact length_linkLoop_le ℓ
    _ = A.card * (2 * D * L + 1) := by simp

/-! ### Characters and the even subgraphs -/

/-- The character `χ_A = ∏_{ℓ ∈ A} σ_ℓ`. -/
def chi (A : Finset (Link D L)) (σ : Config D L) : ℝ := ∏ ℓ ∈ A, sv σ ℓ

/-- The degree of the site `x` in the set of links `A`. -/
def deg [NeZero L] (A : Finset (Link D L)) (x : Site D L) : ℕ :=
  #{ℓ ∈ A | ℓ.1 = x} + #{ℓ ∈ A | ℓ.1 + e ℓ.2 = x}

theorem prod_pow_card_filter [NeZero L] (A : Finset (Link D L)) (g : Link D L → Site D L)
    (π : Site D L → ℝ) : ∏ ℓ ∈ A, π (g ℓ) = ∏ x, π x ^ #{ℓ ∈ A | g ℓ = x} := by
  rw [← Finset.prod_fiberwise A g]
  refine prod_congr rfl fun x _ ↦ ?_
  rw [prod_congr rfl fun ℓ hℓ ↦ by rw [(mem_filter.mp hℓ).2], prod_const]

/-- If every site has even degree in `A`, the Wilson loop of `loopOf A` is `χ_A`. -/
theorem wilson_loopOf [NeZero L] {A : Finset (Link D L)} (hA : ∀ x, Even (deg A x))
    (σ : Config D L) : wilson σ 0 (loopOf A) = chi A σ := by
  set π : Site D L → ℝ := fun x ↦ wilson σ 0 (coordPath x)
  have hπ : ∀ x, π x * π x = 1 := fun x ↦ wilson_mul_self σ 0 (coordPath x)
  rw [loopOf, wilson_flatMap_linkLoop, Finset.prod_map_toList]
  simp only [wilson_linkLoop]
  have : ∏ ℓ ∈ A, (π ℓ.1 * sv σ ℓ * π (ℓ.1 + e ℓ.2)) =
      chi A σ * ((∏ ℓ ∈ A, π ℓ.1) * ∏ ℓ ∈ A, π (ℓ.1 + e ℓ.2)) := by
    rw [chi, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun ℓ _ ↦ by ring
  change ∏ ℓ ∈ A, (π ℓ.1 * sv σ ℓ * π (ℓ.1 + e ℓ.2)) = chi A σ
  rw [this, prod_pow_card_filter A (·.1) π, prod_pow_card_filter A (fun ℓ ↦ ℓ.1 + e ℓ.2) π,
    ← prod_mul_distrib]
  have h1 : ∀ x, π x ^ #{ℓ ∈ A | ℓ.1 = x} * π x ^ #{ℓ ∈ A | ℓ.1 + e ℓ.2 = x} = 1 := by
    intro x
    obtain ⟨k, hk⟩ := hA x
    rw [← pow_add, show #{ℓ ∈ A | ℓ.1 = x} + #{ℓ ∈ A | ℓ.1 + e ℓ.2 = x} = deg A x from rfl, hk,
      ← two_mul, pow_mul, sq, hπ, one_pow]
  rw [prod_congr rfl fun x _ ↦ h1 x, prod_const_one, mul_one]

/-- Completeness of the characters: `∑_A χ_A(σ) χ_A(τ) = 2^{|links|} [σ = τ]`. -/
theorem sum_chi_mul_chi [NeZero L] (σ τ : Config D L) :
    ∑ A : Finset (Link D L), chi A σ * chi A τ =
      if σ = τ then 2 ^ Fintype.card (Link D L) else 0 := by
  have hprod : ∑ A : Finset (Link D L), chi A σ * chi A τ =
      ∏ ℓ, (sv σ ℓ * sv τ ℓ + 1) := by
    rw [Finset.prod_add, ← Finset.powerset_univ]
    refine sum_congr rfl fun A _ ↦ ?_
    simp [chi, prod_mul_distrib]
  rw [hprod]
  split_ifs with h
  · subst h
    simp only [sv_mul_self]
    norm_num [prod_const, card_univ]
  · obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ ℓ) ?_
    rcases Int.units_eq_one_or (σ ℓ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (τ ℓ) with h2 | h2 <;> simp_all [sv]

/-- The character coefficient `F̂(A) = 2^{-|links|} ∑_σ F(σ) χ_A(σ)`. -/
noncomputable def coeff [NeZero L] (F : Config D L → ℝ) (A : Finset (Link D L)) : ℝ :=
  (∑ σ, F σ * chi A σ) / 2 ^ Fintype.card (Link D L)

theorem eq_sum_coeff_smul_chi [NeZero L] (F : Config D L → ℝ) :
    F = ∑ A, coeff F A • chi A := by
  funext τ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, div_mul_eq_mul_div, ← sum_div,
    sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero]
  rw [sum_ite_eq' univ τ]
  simp only [mem_univ, ↓reduceIte]
  field_simp

/-- The gauge transformation that is `-1` at the site `x` only. -/
def signAt (x : Site D L) : Gauge D L := fun y ↦ if y = x then -1 else 1

theorem uv_signAt (x y : Site D L) : uv (signAt x y) = if y = x then -1 else 1 := by
  unfold signAt; split_ifs <;> simp [uv]

theorem chi_gaugeAct_signAt [NeZero L] (A : Finset (Link D L)) (x : Site D L)
    (σ : Config D L) : chi A (gaugeAct (signAt x) σ) = (-1) ^ deg A x * chi A σ := by
  simp only [chi, sv_gaugeAct, prod_mul_distrib, uv_signAt, prod_ite, prod_const, deg, pow_add]
  ring

theorem coeff_eq_zero_of_not_even [NeZero L] {F : Config D L → ℝ} (hF : IsGaugeInvariant F)
    {A : Finset (Link D L)} {x : Site D L} (hx : ¬ Even (deg A x)) : coeff F A = 0 := by
  have hodd : (-1 : ℝ) ^ deg A x = -1 := (Nat.not_even_iff_odd.mp hx).neg_one_pow
  have hsum : ∑ σ, F σ * chi A σ = -∑ σ, F σ * chi A σ := by
    conv_lhs => rw [← (gaugeEquiv (signAt x)).sum_comp]
    simp only [gaugeEquiv, Equiv.coe_fn_mk, hF (signAt x), chi_gaugeAct_signAt, hodd]
    simp [sum_neg_distrib]
  have : ∑ σ, F σ * chi A σ = 0 := by linarith
  rw [coeff, this, zero_div]

/-! ### Gauge-invariant functions are combinations of Wilson loops -/

/-- The Wilson loops of closed paths of length at most `n`, as functions of the configuration. -/
def wilsonLoops (D L : ℕ) (n : ℕ) : Set (Config D L → ℝ) :=
  {F | ∃ x p, endpoint x p = x ∧ p.length ≤ n ∧ F = fun σ ↦ wilson σ x p}

/-- The length `|links| (2DL + 1)` beyond which the Wilson loops span all gauge-invariant
functions. -/
def spanLength (D L : ℕ) [NeZero L] : ℕ := Fintype.card (Link D L) * (2 * D * L + 1)

theorem wilsonLoops_subset_invariants (n : ℕ) : wilsonLoops D L n ⊆ invariants D L := by
  rintro F ⟨x, p, hp, -, rfl⟩
  exact isGaugeInvariant_wilson hp

theorem span_wilsonLoops_le_invariants (n : ℕ) :
    Submodule.span ℝ (wilsonLoops D L n) ≤ invariants D L :=
  Submodule.span_le.mpr (wilsonLoops_subset_invariants n)

theorem wilsonLoops_mono {m n : ℕ} (h : m ≤ n) : wilsonLoops D L m ⊆ wilsonLoops D L n := by
  rintro F ⟨x, p, hp, hl, rfl⟩
  exact ⟨x, p, hp, hl.trans h, rfl⟩

/-- **The Wilson loops span the gauge-invariant functions.** Every gauge-invariant function is a
linear combination of Wilson loops of closed paths of length at most `|links| (2DL + 1)`. -/
theorem mem_span_wilsonLoops_of_isGaugeInvariant [NeZero L] {F : Config D L → ℝ}
    (hF : IsGaugeInvariant F) : F ∈ Submodule.span ℝ (wilsonLoops D L (spanLength D L)) := by
  rw [eq_sum_coeff_smul_chi F]
  refine Submodule.sum_mem _ fun A _ ↦ ?_
  by_cases hA : ∀ x, Even (deg A x)
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, loopOf A, endpoint_loopOf A, ?_, ?_⟩)
    · exact (length_loopOf_le A).trans (Nat.mul_le_mul_right _ (card_le_univ A))
    · funext σ; exact (wilson_loopOf hA σ).symm
  · obtain ⟨x, hx⟩ := not_forall.mp hA
    rw [coeff_eq_zero_of_not_even hF hx, zero_smul]
    exact Submodule.zero_mem _

theorem span_wilsonLoops_eq_invariants [NeZero L] {n : ℕ} (hn : spanLength D L ≤ n) :
    Submodule.span ℝ (wilsonLoops D L n) = invariants D L :=
  le_antisymm (span_wilsonLoops_le_invariants n) fun _ hF ↦
    Submodule.span_mono (wilsonLoops_mono hn) (mem_span_wilsonLoops_of_isGaugeInvariant hF)

end Z2Gauge
