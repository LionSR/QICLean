/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
public import QICLean.ManyBody.Dynamics.DecayFunction.ExactTail
import QICLean.ManyBody.Dynamics.DecayFunction.RealGrowth

/-!
# Sharp spatial scale for stretched-exponential dynamics

The same constants control all rates and powers above fixed lower bounds.
For sphere growth `K(r+1)^k` the spatial profile is
`(l+1)^(k-p+1-α) exp(-c(l+1)^α)`. In particular no auxiliary polynomial
decay is needed when `0 < α < 1`.
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV un uk

variable {k p₀ c₀ α : ℝ}

/-- Convolution and exterior constants for arbitrary real sphere growth. -/
theorem exists_stretched_localization_constants (K : ℝ)
    (hc₀ : 0 < c₀) (hα : 0 < α) (hα' : α ≤ 1) (hp₀ : 0 ≤ p₀) (hk : α < 1 ∨ k + 1 < p₀) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) → ∀ {c p : ℝ}, c₀ ≤ c → p₀ ≤ p →
      (∃ N, IsDecayFunction G (stretchedDecayFunction c α p) N C) ∧
      ∀ (S : Finset V) (l : ℕ),
        ∑ x ∈ S, ∑ y ∈ (graphNeighborhood G S l)ᶜ, stretchedDecayFunction c α p (G.edist x y) ≤
          S.card * (T₀ * stretchedPower c α (k - p + (1 - α)) (l + 1)) := by
  obtain ⟨N, C, -, hC, h⟩ := exists_isDecayFunction_real_growth.{uV} K hc₀ hα hα' hp₀ hk
  obtain ⟨T₀, hT, ht⟩ := exists_sum_stretched_exact_tail.{uV} K k p₀ hc₀ hα hα'
  refine ⟨C, T₀, hC, hT, fun G hG c p hc hp ↦ ⟨⟨N, h G hG hc hp⟩, fun S l ↦ ?_⟩⟩
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx ↦ ht G x (hG x) hc hp _ l fun _ hy ↦
    lt_edist_of_notMem_graphNeighborhood (mem_compl.mp hy) hx

/-- All-time localization for static interactions at the sharp spatial scale. -/
theorem exists_norm_heisenbergEvolution_sub_le_stretched (K : ℝ)
    (hc₀ : 0 < c₀) (hα : 0 < α) (hα' : α ≤ 1) (hp₀ : 0 ≤ p₀) (hk : α < 1 ∨ k + 1 < p₀) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) → ∀ {c p : ℝ}, c₀ ≤ c → p₀ ≤ p →
      ∀ (Φ : LocalInteraction 𝓡 T) (b : ℝ), 0 ≤ b → (∀ i, (Φ.term i).IsHermitian) →
      HasDecayBound G T (fun i ↦ ‖Φ.term i‖) (stretchedDecayFunction c α p) b →
      ∀ S : Finset V, ∀ A ∈ 𝓡 S, ∀ (l : ℕ) (t : ℝ),
        ‖heisenbergEvolution Φ.hamiltonian t A - E (graphNeighborhood G S l)
          (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
        2 * ‖A‖ * ((exp (2 * b * C * |t|) - 1) / C) *
          (S.card * (T₀ * stretchedPower c α (k - p + (1 - α)) (l + 1))) := by
  obtain ⟨C, T₀, hC, hT, h⟩ := exists_stretched_localization_constants.{uV} K hc₀ hα hα' hp₀ hk
  refine ⟨C, T₀, hC, hT, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG c p hc hp Φ b hb hherm hd S A hA l t
  obtain ⟨⟨N, hF⟩, hs⟩ := h G hG hc hp
  refine (norm_heisenbergEvolution_sub_regionExpectation_le G hF hC Φ hb hherm hd
    subset_graphNeighborhood hA t).trans (mul_le_mul_of_nonneg_left (hs S l) ?_)
  have : 0 ≤ exp (2 * b * C * |t|) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  positivity

/-- Time-dependent analog with a prefactor that vanishes at the initial time. -/
theorem exists_norm_propagator_sub_le_stretched (K : ℝ)
    (hc₀ : 0 < c₀) (hα : 0 < α) (hα' : α ≤ 1) (hp₀ : 0 ≤ p₀) (hk : α < 1 ∨ k + 1 < p₀) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) → ∀ {c p : ℝ}, c₀ ≤ c → p₀ ≤ p →
      ∀ (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ) (b : ℝ), 0 ≤ b →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ((Φ t).term i).IsHermitian) →
      (∀ i, ContinuousOn (fun t ↦ (Φ t).term i) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ‖(Φ t).term i‖ ≤ β i) →
      HasDecayBound G T β (stretchedDecayFunction c α p) b →
      ∀ U : ℝ → Matrix n n ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ S : Finset V, ∀ A ∈ 𝓡 S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t - E (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
        2 * ‖A‖ * ((exp (2 * b * C * t) - 1) / C) *
          (S.card * (T₀ * stretchedPower c α (k - p + (1 - α)) (l + 1))) := by
  obtain ⟨C, T₀, hC, hT, h⟩ := exists_stretched_localization_constants.{uV} K hc₀ hα hα' hp₀ hk
  refine ⟨C, T₀, hC, hT, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG c p hc hp Φ β b hb hherm hcont hβ hd U hU0 hU S A hA l t ht
  obtain ⟨⟨N, hF⟩, hs⟩ := h G hG hc hp
  refine (norm_propagator_sub_regionExpectation_le G hF hC Φ β hb hherm hcont hβ hd U hU0 hU
    subset_graphNeighborhood hA ht).trans (mul_le_mul_of_nonneg_left (hs S l) ?_)
  have := ht.1
  have : 0 ≤ exp (2 * b * C * t) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  positivity

end ManyBody
