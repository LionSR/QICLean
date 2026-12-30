/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.DecayFunction.PowerTail

/-!
# All-time localization with the full summable power

The bound vanishes at time zero. Its spatial power is optimal on boxes
even for commuting two-body interactions.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV un uk

/-- The same convolution constant works uniformly for all rates `c ≥ 0`
and stretched exponents `0 < α ≤ 1`. Only `kg + 1` powers are lost to
volume growth. -/
theorem exists_norm_heisenbergEvolution_sub_graphNeighborhood_le_rpow (Kg : ℝ) (kg : ℕ)
    {q p : ℝ} (hq : 0 < q) (hp : p = (kg : ℝ) + (q + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c α : ℝ}, 0 ≤ c → 0 < α → α ≤ 1 →
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : LocalInteraction 𝓡 T) (b : ℝ), 0 ≤ b → (∀ k, (Φ.term k).IsHermitian) →
      HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction c α p) b →
      ∀ S : Finset V, ∀ A ∈ 𝓡 S, ∀ (l : ℕ) (t : ℝ),
        ‖heisenbergEvolution Φ.hamiltonian t A -
            E (graphNeighborhood G S l)
              (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
          2 * ‖A‖ * ((Real.exp (2 * b * C * |t|) - 1) / C) *
            (S.card * (|Kg| * Real.exp (-(c * ((l : ℝ) + 1) ^ α)) / (q * ((l : ℝ) + 1) ^ q))) := by
  obtain ⟨N, C, -, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction_of_lt.{uV} Kg
    (show (kg : ℝ) + 1 < p by linarith)
  refine ⟨C, hC, ?_⟩
  intro c α hc hα hα1 V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG Φ b hb0 hHerm hb S A hA l t
  refine (norm_heisenbergEvolution_sub_regionExpectation_le G (hF G hG c α hc hα hα1).1
    hC Φ hb0 hHerm hb subset_graphNeighborhood hA t).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_decay_exterior_le hc hα.le hq hp hG S l) ?_
  have : 0 ≤ Real.exp (2 * b * C * |t|) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (by positivity))
  positivity

end ManyBody
