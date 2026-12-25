/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.PoissonWord.SpatialOmission
public import QICLean.ManyBody.Hamiltonian.Models
import QICLean.ManyBody.Dynamics.ChannelWord.GroundVectors
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle

/-!
# Omitting distant events on finite lattice domains

This file proves the omission clause of the local-products lemma on a finite
domain `Λ ⊆ ℤ²` with its induced graph. For positive contractions `k_i`
anchored at `a_i` with bounded multiplicity and stretched-exponential
localization tails, run the full Poisson word and keep the events whose
anchors lie within distance `r` of `S`. Both the channel words and, on a
common zero vector `Ω` of the constraints, the products of the roots
`(I - k_i)^{1/2}` differ in expectation by at most
`C t |S| ‖B‖ e^{v t - c r^α}`. The constants depend only on the tail constants
and the multiplicity bound. The exact positive constraints of a gapped lattice
Hamiltonian satisfy the hypotheses by `ManyBody.latticePositiveConstraints` and
`ManyBody.card_anchor_fiber_le`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, Lemma 10.1, lines 42–72, proof at lines 188–226, at
revision `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

set_option autoImplicit false

open QuantumCircuit Matrix MeasureTheory
open scoped BigOperators Kronecker ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder
  ComplexOrder

open ManyBody (graphBall graphNeighborhood planeDomainGraph)

namespace ManyBody

/-- The Euclidean norm of a product vector is the product of the two norms. -/
private theorem norm_toLp_prod_vector {n m : Type*} [Fintype n] [Fintype m]
    (Ω : n → ℂ) (ξ : m → ℂ) :
    ‖WithLp.toLp 2 (fun p : n × m => Ω p.1 * ξ p.2)‖ =
      ‖WithLp.toLp 2 Ω‖ * ‖WithLp.toLp 2 ξ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

variable {C μ c α : ℝ} {q : ℕ} [NeZero q] {Λ : Finset (ℤ × ℤ)} {κ : Type*} [Fintype κ]
  {a : κ → ↥Λ} {k : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
  {Aux : Type*} [Fintype Aux] [DecidableEq Aux] {S : Finset ↥Λ}
  {B : Matrix ((↥Λ → Fin q) × Aux) ((↥Λ → Fin q) × Aux) ℂ}

/-- **Omission of distant events from constraint products on a lattice domain**
(Lemma 10.1, `eq:amplification-product-omission`, `09-amplification.tex`,
lines 42–72, proof at lines 188–226).
Let `C ≥ 0`, `c > 0`, `0 < α ≤ 1`. Let `k_i` be
positive contractions on a finite domain `Λ`, anchored at `a_i` with at most `μ`
labels per site, with `‖k_i - E_{N_l(a_i)} k_i‖ ≤ C e^{-c l^α}` for all `l`, and
`k_i Ω = 0` for a unit vector `Ω`. Retain the labels with `d_Λ(a_i, S) ≤ r`. On
each realization `w` of the full Poisson word, let `D(w)` be the chronological
product of the roots `(I - k_i)^{1/2}` over all events, later factors on the
left, and `D_ret(w)` the same product over the retained events. If `B` acts on
`S` and a finite spectator, then for every unit spectator vector `ξ`, the norm
`‖(D - D_ret) B (Ω ⊗ ξ)‖` is integrable with expectation at most
`A t |S| ‖B‖ e^{v t - γ r^α}`, with the constants `A = channelOmissionPrefactor C 2 μ c α`,
`v = channelOmissionRate C 2 μ c α` and `γ = channelOmissionExponent c α`. The source assumes `S`
nonempty and `r ≥ 1`; neither is needed here. -/
theorem domainConstraintWord_omission
    (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1)
    (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1) (hkΩ : ∀ i, k i *ᵥ WithLp.ofLp Ω = 0)
    (hB : ∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
      supportedOperators (fun _ ↦ Fin q) S)
    {ξ : Aux → ℂ} (hξ : ‖WithLp.toLp 2 ξ‖ = 1) (r : ℕ) (t : ℝ≥0) :
    let P := fun i : κ => a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
    let D := fun u : List κ =>
      ((u.reverse.map fun i => CFC.sqrt (1 - k i)).prod ⊗ₖ (1 : Matrix Aux Aux ℂ)) *ᵥ
        (B *ᵥ fun x => WithLp.ofLp Ω x.1 * ξ x.2)
    let F := fun w : PoissonWord.Word κ =>
      ‖WithLp.toLp 2 (D (List.ofFn w.2) - D ((List.ofFn w.2).filter fun i => decide (P i)))‖
    Integrable F (PoissonWord.measure κ t) ∧
    (∫ w, F w ∂PoissonWord.measure κ t) ≤
      channelOmissionPrefactor C 2 μ c α * t * S.card * ‖B‖ *
        Real.exp (channelOmissionRate C 2 μ c α * t -
          channelOmissionExponent c α * (r : ℝ) ^ α) := by
  intro P Dw F
  classical
  obtain ⟨hint, hle⟩ := graph_integrable_and_integral_channelWordOmissionDefect_le hC zero_le_two
    hμ hc hα hα₁ (planeDomainGraph Λ) a hk₀ hk₁ card_graphBall_planeDomainGraph_le hfiber htail P
    hB (Nat.cast_nonneg r)
    (fun i hi s hs => by
      rw [ENNReal.ofReal_natCast, SimpleGraph.edist_comm]
      exact_mod_cast ManyBody.lt_edist_of_notMem_graphNeighborhood
        (G := planeDomainGraph Λ) (S := S) (l := r) hi hs) t
  have hunit : ‖WithLp.toLp 2 (fun x : (↥Λ → Fin q) × Aux =>
      WithLp.ofLp Ω x.1 * ξ x.2)‖ = 1 := by
    rw [norm_toLp_prod_vector, hξ, mul_one]
    exact hΩ
  have hpt (w : PoissonWord.Word κ) :
      F w ≤ channelWordOmissionDefect k P (List.ofFn w.2) B := by
    have := norm_rootProduct_sub_le_channelWord_sub k hk₀ hk₁ hkΩ
      (List.ofFn w.2) ((List.ofFn w.2).filter fun i => decide (P i)) ξ B
    rwa [hunit, mul_one] at this
  have hFint : Integrable F (PoissonWord.measure κ t) :=
    hint.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt w)
  exact ⟨hFint, (integral_mono hFint hint hpt).trans hle⟩

end ManyBody
