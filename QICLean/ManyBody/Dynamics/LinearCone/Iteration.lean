/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.Composition
public import QICLean.ManyBody.Dynamics.DrivenMidpoint
import QICLean.ManyBody.Dynamics.LinearCone.Bootstrap
import QICLean.Analysis.Real.LinearCone.Scale
import Mathlib.Tactic.Linarith

/-!
# A linear propagation cone by dyadic induction

The same initial scale serves every graph with the prescribed row sum.
Iterate on integrated strength. Even at arbitrarily long times only an
arbitrarily small prescribed loss in the original rate is needed.
-/

@[expose] public section

open Finset Real.LinearCone Filter

namespace ManyBody

universe u v w

variable {a c α m N : ℝ}

/-- One base scale works at all dyadic lengths. -/
theorem exists_dyadic_site_bound (ha : 0 < a) (hc : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ j : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)), P.length ≤ 2 ^ j →
      HasSiteBound G X P.evolve (coneWeight a α (2 ^ j * s)) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_hasSiteBound_double.{u, v} ha.le hα hα' hm hN)
  obtain ⟨s, hi, hs, hs'⟩ :=
    ((eventually_hasSiteBound_short.{u, v, w} ha hc hα hα' hm hN).and
      ((eventually_ge_atTop 1).and (eventually_ge_atTop R))).exists
  refine ⟨s, hs, ?_⟩
  intro j V _ _ G hG X _ _ ι _ T P hl
  induction j generalizing P with
  | zero =>
    rw [pow_zero] at hl
    rw [pow_zero, one_mul]
    exact hi G hG P hl
  | succ j ih =>
    obtain ⟨Q, D, hQ, hD, he⟩ := P.exists_half_length
    rw [pow_succ', mul_assoc]
    have hscale : R ≤ 2 ^ j * s :=
      hs'.trans (le_mul_of_one_le_left (zero_le_one.trans hs) (one_le_pow₀ one_le_two))
    have hhalf : P.length / 2 ≤ 2 ^ j := by rw [pow_succ] at hl; linarith
    exact hR _ hscale G hG X P.evolve Q.evolve D.evolve (fun A ↦ (P.norm_evolve A).le) he
      (ih Q (hQ.trans_le hhalf)) (ih D (hD.trans_le hhalf))

/-- A profile around a linear radius, with a uniform velocity and no growing
amplitude. Below unit strength the short-time estimate gives the sharper prefactor. -/
theorem exists_linear_site_bound (ha : 0 < a) (hc : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)),
        HasSiteBound G X P.evolve (coneProfile a α (v₀ * max 1 P.length)) := by
  obtain ⟨s, hs, h⟩ := exists_dyadic_site_bound.{u, v, w} ha hc hα hα' hm hN
  refine ⟨4 * s, by have := zero_lt_one.trans_le hs; positivity, ?_⟩
  intro V _ _ G hG X _ _ ι _ T P x y A hA B hB ha' hb'
  obtain ⟨j, hj, hj'⟩ := exists_dyadic_cover (le_max_left 1 P.length)
  have hi := h j G hG P ((le_max_right _ _).trans hj) x y A hA B hB ha' hb'
  have hs' := zero_le_one.trans hs
  refine hi.trans (mul_le_mul_of_nonneg_left
    (coneWeight_le_coneProfile ha.le hα.le (by positivity) ?_ _) zero_le_two)
  linarith [mul_le_mul_of_nonneg_right hj' hs']

end ManyBody
