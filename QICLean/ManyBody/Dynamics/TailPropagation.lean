/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.PowerDecay
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Dynamics.RemovedTerms
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayFunction.RapidDecay
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Locality of a propagator in terms of the tail of the interaction

Let the terms of a time-dependent interaction act on the balls `B_r(u)`, with norms at most `f r`.
Without the terms of radius above `R` the propagation bound has the decay function
`e^{-d / (R + 1)} (d + 1)^{-a}`, and the evolved operator is localized on the neighbourhood of
radius `l` up to `e^{-l / (R + 1)}`. The removed terms cost the tail `φ R` of
`∑_r (r + 1)^{kg + 1} f r`. A direct use of the propagation bound for a power law would instead
lose the number of sites of a ball.

## Main results

* `ManyBody.exists_norm_propagator_sub_regionExpectation_le_of_tail`
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX

/-- **Locality of the flow in terms of the tail of the interaction.** Let the terms on the balls
`B_r(u)` have norm at most `f r`, and let `φ R ≤ B (R + 1)^{-a}`, with `a > kg + 1`, bound the tails
of `∑_r (r + 1)^{kg + 1} f r`. The evolution at the times in `[0, 1]` moves an operator on `S` into
the neighbourhood of radius `l` of `S` up to `‖A‖ |S| C (e^{-l / (R + 1)} + φ R)`, for every `R`. -/
theorem exists_norm_propagator_sub_regionExpectation_le_of_tail (Kg : ℝ) (kg : ℕ) {B a : ℝ}
    (hB : 0 ≤ B) (ha : (kg : ℝ) + 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ {f φ : ℕ → ℝ}, (∀ r, 0 ≤ f r) →
      (∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ φ R) →
      (∀ R, φ R ≤ B / ((R : ℝ) + 1) ^ a) →
      ∀ (N : ℕ) (Ω : ℝ → Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Ω t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Ω t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Ω t).term k‖ ≤ f k.2) →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Ω t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l R : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t -
            regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          ‖A‖ * S.card * (C * (Real.exp (-(1 / ((R : ℝ) + 1) * l)) + φ R)) := by
  have ha0 : 0 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) kg]
  obtain ⟨N₀, C, hN₀, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction_of_lt.{uV} Kg ha
  set b : ℝ := |Kg| * (B * 2 ^ a * Real.exp 2) with hb
  have hb0 : 0 ≤ b := by positivity
  set E : ℝ := (Real.exp (2 * b * C) - 1) / C with hE
  have hE0 : 0 ≤ E := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  refine ⟨4 * |Kg| * (1 + E * N₀) + 4 * E * N₀ + 1, by positivity, ?_⟩
  intro V _ _ X _ _ G hG f φ hf0 hφ hφB N Ω hΩh hΩc hΩ U hU0 hU S A hA l R t ht
  have hφ0 : 0 ≤ φ R := by simpa using hφ R 0
  obtain ⟨hFd, hFs⟩ := hF G hG (1 / ((R : ℝ) + 1)) 1 (by positivity) one_pos le_rfl
  let p : V × Fin N → Prop := fun k ↦ (k.2 : ℕ) ≤ R
  have hdec : HasDecayBound G (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
      (fun k ↦ if p k then f k.2 else 0) (stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 a) b :=
    hasDecayBound_graphBall_truncated_of_tail hG hf0 hφ ha0 hB hφB R fun k ↦ le_rfl
  have hrem (y : V) : ∑ k : V × Fin N with y ∈ graphBall G k.1 (k.2 : ℕ) ∧ ¬ p k, f k.2 ≤
      |Kg| * φ R := by
    simpa only [p, not_le] using
      sum_graphBall_tail_le (β := fun k : V × Fin N ↦ f k.2) hG hf0 hφ R (fun k ↦ le_rfl) y
  -- the propagator without the terms of large radius
  have hrh (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k) : (((Ω s).restrict p).term k).IsHermitian :=
    LocalInteraction.isHermitian_restrict_term (hΩh s hs k)
  have hrc (k) : ContinuousOn (fun t ↦ ((Ω t).restrict p).term k) (Set.Icc 0 1) := by
    by_cases hk : p k
    · simpa [hk] using hΩc k
    · simpa [hk] using continuousOn_const
  have hrn (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k) :
      ‖((Ω s).restrict p).term k‖ ≤ if p k then f k.2 else 0 := by
    by_cases hk : p k
    · simpa [hk] using hΩ s hs k
    · simp [hk]
  obtain ⟨W, hW0, hW, -⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (G := fun t ↦ ((Ω t).restrict p).hamiltonian) (continuousOn_finsetSum _ fun k _ ↦ hrc k)
    fun s hs ↦ Interaction.isHermitian_hamiltonian (hrh s hs)
  have hsum (D : Finset V) (l : ℕ) (hD : ∀ x ∈ S, ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) :
      ∑ x ∈ S, ∑ y ∈ D, stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 a (G.edist x y) ≤
        S.card * (N₀ * Real.exp (-(1 / ((R : ℝ) + 1) * l))) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
    simpa only [Real.rpow_one] using hFs x D l (hD x hx)
  have h1 := norm_propagator_sub_restrict_le G hFd hC Ω (fun k ↦ f k.2) p hb0 hΩh hΩc hΩ hdec hrem
    hU0 hW0 hU hW hA ht
  have h2 := norm_propagator_sub_regionExpectation_le G hFd hC (fun t ↦ (Ω t).restrict p) _ hb0
    hrh hrc hrn hdec W hW0 hW (subset_graphNeighborhood (G := G) (l := l)) hA ht
  have h1' := h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (hsum Sᶜ 0 fun x _ y _ ↦ by simp) hE0) _) (by positivity))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (hsum _ l fun x hx y hy ↦
    (lt_edist_of_notMem_graphNeighborhood (Finset.mem_compl.mp hy) hx).le) (mul_nonneg
      (by positivity) (div_nonneg (sub_nonneg.mpr (Real.one_le_exp
        (mul_nonneg (by positivity) ht.1))) hC.le)))
  have hEt : (Real.exp (2 * b * C * t) - 1) / C ≤ E := by
    have : 2 * b * C * t ≤ 2 * b * C := mul_le_of_le_one_right (by positivity) ht.2
    rw [hE]
    gcongr
  set e := Real.exp (-(1 / ((R : ℝ) + 1) * l))
  have he : 0 < e := Real.exp_pos _
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _
    (regionExpectation_mem_supportedOperators _ ((W t)ᴴ * A * W t))).trans ?_
  calc _ ≤ 2 * (‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ + ‖(W t)ᴴ * A * W t -
          regionExpectation (graphNeighborhood G S l) ((W t)ᴴ * A * W t)‖) := by
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * (2 * ‖A‖ * (|Kg| * φ R) * (S.card + E * (S.card * (N₀ * 1))) +
          2 * ‖A‖ * E * (S.card * (N₀ * e))) := by
        gcongr
        · simpa using h1'
        · exact h2'.trans (by gcongr)
    _ = ‖A‖ * S.card * ((4 * |Kg| * (1 + E * N₀)) * φ R + (4 * E * N₀) * e) := by ring
    _ ≤ ‖A‖ * S.card * ((4 * |Kg| * (1 + E * N₀) + 4 * E * N₀ + 1) * φ R +
          (4 * |Kg| * (1 + E * N₀) + 4 * E * N₀ + 1) * e) := by
        have h3 : 0 ≤ 4 * |Kg| * (1 + E * N₀) := by positivity
        have h4 : 0 ≤ 4 * E * N₀ := by positivity
        gcongr <;> linarith
    _ = _ := by ring

end ManyBody
