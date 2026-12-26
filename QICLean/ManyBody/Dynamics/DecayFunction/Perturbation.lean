/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.RapidDecay
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched

/-!
# Decay bounds for a perturbed interaction

A uniformly local interaction has a decay bound for every stretched-exponential function, and two
interactions on the same system have together the sum of their decay bounds. Hence a uniformly local
interaction with a perturbation on balls of stretched-exponential decay satisfies the hypotheses of
the propagation bounds, with constants independent of the system.

## Main results

* `ManyBody.hasDecayBound_singleton` — on-site terms.
* `ManyBody.HasDecayBound.sumElim` — two interactions on the same system.
* `ManyBody.exists_hasDecayBound_append` — a uniformly local interaction with a perturbation.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:ham` and Definition `defn:perturbation`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- **On-site terms** of norm at most `b` have the decay bound `b` for every nonnegative function
that is at least `1` at distance zero. -/
theorem hasDecayBound_singleton {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {β : V → ℝ} {F : ℕ∞ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hF : ∀ d, 0 ≤ F d) (hF0 : 1 ≤ F 0)
    (hβ : ∀ v, β v ≤ b) : HasDecayBound G (fun v ↦ ({v} : Finset V)) β F b := fun x y ↦ by
  by_cases hxy : x = y
  · subst hxy
    rw [show (Finset.univ.filter fun v : V ↦ x ∈ ({v} : Finset V) ∧ x ∈ ({v} : Finset V)) = {x} by
      ext v; simp [eq_comm], Finset.sum_singleton, SimpleGraph.edist_self]
    exact (hβ x).trans (le_mul_of_one_le_right hb hF0)
  · rw [Finset.sum_eq_zero fun v hv ↦ ?_]
    · exact mul_nonneg hb (hF _)
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hv
      exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hxy

/-- Two families of weighted supports have together the sum of their decay bounds. -/
theorem HasDecayBound.sumElim {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {κ κ' : Type*} [Fintype κ] [Fintype κ'] {T : κ → Finset V} {T' : κ' → Finset V} {β : κ → ℝ}
    {β' : κ' → ℝ} {F : ℕ∞ → ℝ} {b b' : ℝ} (h : HasDecayBound G T β F b)
    (h' : HasDecayBound G T' β' F b') :
    HasDecayBound G (Sum.elim T T') (Sum.elim β β') F (b + b') := fun x y ↦ by
  have h1 := h x y
  have h2 := h' x y
  rw [Finset.sum_filter] at h1 h2 ⊢
  rw [Fintype.sum_sum_type, add_mul]
  exact add_le_add h1 h2

universe uV uX uk

/-- **Decay bound of a perturbed interaction.** Let `Φ` be uniformly local and let `Ψ` have terms on
the balls `B_r(u)` of norm at most `Cf e^{-cf r^α}`. The two interactions together have a
stretched-exponential decay bound whose constants depend on the listed parameters only. -/
theorem exists_hasDecayBound_append (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) (Cf : ℝ) {cf α : ℝ}
    (hcf : 0 < cf) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))),
        (∀ k, ‖Ψ.term k‖ ≤ Cf * Real.exp (-(cf * ((k.2 : ℕ) : ℝ) ^ α))) →
        HasDecayBound G (Sum.elim T fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
          (fun k ↦ ‖(Φ.append Ψ).term k‖) (stretchedDecayFunction c α (kg + 2)) b := by
  have hc : 0 ≤ cf / 4 := by positivity
  have hrate : (2 : ℝ) ^ α * (cf / 4) < cf := by
    calc (2 : ℝ) ^ α * (cf / 4) ≤ 2 * (cf / 4) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
      _ < cf := by linarith
  obtain ⟨C, hC, h⟩ :=
    exists_hasDecayBound_graphBall.{uV} Kg kg (abs_nonneg Cf) hα hα1 hc hrate
  have hm : 0 < stretchedDecayFunction (cf / 4) α (kg + 2) R := by
    rw [stretchedDecayFunction_natCast]; positivity
  refine ⟨|b₀| / stretchedDecayFunction (cf / 4) α (kg + 2) R + C * 1, cf / 4, by positivity,
    by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ N Ψ hΨ
  convert (hΦ.hasDecayBound (antitone_stretchedDecayFunction hc hα.le _)
    (stretchedDecayFunction_nonneg _ _ _) hm le_rfl).sumElim
    (h G hΦ.card_sphere_le 1 zero_le_one N (fun k ↦ ‖Ψ.term k‖) fun k ↦ ?_) using 1
  · ext k; cases k <;> rfl
  · refine (hΨ k).trans ?_
    rw [one_mul]
    gcongr
    exact le_abs_self Cf

end ManyBody
