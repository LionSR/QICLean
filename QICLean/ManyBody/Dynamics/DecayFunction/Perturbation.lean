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

/-!
# Decay bounds for a perturbed interaction

A uniformly local interaction has a decay bound for every stretched-exponential function, and two
interactions on the same system have together the sum of their decay bounds. Hence a uniformly local
interaction with a perturbation on balls of stretched-exponential decay satisfies the hypotheses of
the propagation bounds, with constants independent of the system and of the strength `J ≤ 1` of the
perturbation.

## Main results

* `ManyBody.HasDecayBound.sumElim` — two interactions on the same system.
* `ManyBody.exists_hasDecayBound_append` — a uniformly local interaction with a perturbation.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:ham` and Definition `defn:perturbation`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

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
the balls `B_r(u)` of norm at most `J f r` with `J ≤ 1` and `f` of stretched-exponential decay. The
interactions `Φ + s Ψ`, `|s| ≤ 1`, have a stretched-exponential decay bound whose constants depend
on the parameters of `Φ` and `f` only. -/
theorem exists_hasDecayBound_append (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) (Cf : ℝ) {cf α : ℝ}
    (hcf : 0 < cf) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ {f : ℕ → ℝ}, HasStretchedDecay f Cf cf α →
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) → ∀ s : ℝ, |s| ≤ 1 →
        HasDecayBound G (Sum.elim T fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
          (fun k ↦ ‖(Φ.append (s • Ψ)).term k‖) (stretchedDecayFunction c α (kg + 2)) b := by
  have hrate : (2 : ℝ) ^ α * (cf / 4) < cf := by
    calc (2 : ℝ) ^ α * (cf / 4) ≤ 2 * (cf / 4) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
      _ < cf := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_hasDecayBound_graphNeighborhood.{uV, uk} Kg kg R zero_le_one hα
    hα1 (by positivity : 0 ≤ cf / 4) hrate
  obtain ⟨C₂, hC₂, h₂⟩ := exists_hasDecayBound_graphBall.{uV} Kg kg (abs_nonneg Cf) hα hα1
    (by positivity : 0 ≤ cf / 4) hrate
  refine ⟨C₁ * |b₀| + C₂, cf / 4, by positivity, by positivity, ?_⟩
  intro f hf V _ _ X _ _ ι _ T G Φ hΦ N Ψ J hJ hJ1 hΨ s hs
  have hΦd : HasDecayBound G T (fun i ↦ ‖Φ.term i‖) (stretchedDecayFunction (cf / 4) α (kg + 2))
      (C₁ * |b₀|) := fun x y ↦ by
    have h := h₁ G hΦ.card_sphere_le hΦ.edist_le (fun i ↦ ‖Φ.term i‖) |b₀|
      (fun i ↦ norm_nonneg _) (fun x ↦ (hΦ.sum_norm_le x).trans (le_abs_self _)) 1
      (fun k ↦ ‖Φ.term k.1‖) (fun k ↦ by simp [Real.zero_rpow hα.ne']) x y
    simpa [Finset.sum_filter, Fintype.sum_prod_type] using h
  have hΨd := h₂ G hΦ.card_sphere_le 1 zero_le_one N (fun k ↦ ‖(s • Ψ).term k‖) fun k ↦ by
    calc ‖(s • Ψ).term k‖ = |s| * ‖Ψ.term k‖ := Interaction.norm_smul_term s Ψ k
      _ ≤ 1 * ‖Ψ.term k‖ := by gcongr
      _ ≤ 1 * (J * f k.2) := by gcongr; exact hΨ k
      _ ≤ 1 * (|Cf| * Real.exp (-(cf * ((k.2 : ℕ) : ℝ) ^ α))) := by
          have h3 : f k.2 ≤ |Cf| * Real.exp (-(cf * ((k.2 : ℕ) : ℝ) ^ α)) :=
            (hf k.2).trans (by gcongr; exact le_abs_self Cf)
          have h4 : 0 ≤ J * f k.2 := (norm_nonneg _).trans (hΨ k)
          rcases hJ.eq_or_lt with rfl | hJ0
          · simpa using by positivity
          · have h5 : 0 ≤ f k.2 := nonneg_of_mul_nonneg_right h4 hJ0
            nlinarith
  convert hΦd.sumElim hΨd using 1
  · ext k; cases k <;> rfl
  · ring

end ManyBody
