/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ChannelWord.WeightedRow
public import QICLean.ManyBody.Dynamics.ChannelWord.Observables
public import QICLean.Analysis.Metric.ExponentialDistanceProfile
public import QICLean.Probability.PoissonWord.PoissonWordMarked
import QICLean.ManyBody.Dynamics.ChannelWord.ComponentOscillation
import QICLean.ManyBody.Sites.SpectatorSiteExpectation
import QICLean.Probability.PoissonWord.WeightedGrowth

/-!
# Spatial growth of physical channel words

The Poisson-word observable is the site oscillation of the actual chronological
composition of spectator root channels. The conversion by `List.ofFn` preserves
the empty word and appending an event. A supported initial matrix supplies the
initial indicator bound; the literal channel increment supplies the Poisson
recurrence. Thus the expected oscillation is integrable and has the spatial
exponential bound, with exact zero on components disjoint from the support.

The graph corollary derives the increment and the weighted row bound of the
event kernel from positive contraction effects, their localization tails,
quadratic ball growth and bounded anchor multiplicity.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–188, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

open QuantumCircuit Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open ManyBody (graphPseudoEMetricSpace graphPseudoEMetricSpace_edist_toReal)

namespace ManyBody

variable {q : ℕ} {ι κ Aux : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype Aux] [DecidableEq Aux]

/-- The Poisson-word concatenation applies the newly appended physical channel
after the entire prefix. Source: area law, `09-amplification.tex`, lines 161–173. -/
@[simp] theorem spectatorRootChannelWord_ofFn_append_singleton
    (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ) (u : PoissonWord.Word κ) (i : κ)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    spectatorRootChannelWord k
        (List.ofFn (PoissonWord.append u (PoissonWord.singleton i)).2) B =
      spectatorRootChannel (k i) (spectatorRootChannelWord k (List.ofFn u.2) B) := by
  simp only [PoissonWord.append, List.ofFn_fin_append, PoissonWord.ofFn_singleton,
    spectatorRootChannelWord_append_singleton]

variable [Fintype κ]

/-- A weighted graph kernel controlling the literal one-step physical
oscillations gives integrability, expected spatial decay and exact vanishing
at infinite distance from the initial support. The initial coefficient is
derived from the supported physical blocks of `B`, with no Hermiticity or
nonempty spectator hypothesis. Source: area law, `09-amplification.tex`,
lines 161–188. -/
theorem integrable_and_integral_siteOscillation_le_of_graph_kernel [NeZero q]
    (G : SimpleGraph ι) (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (A : ι → ι → ℝ) {β α v : ℝ}
    (hβ : 0 ≤ β) (hα : 0 < α) (hα₁ : α ≤ 1) (hv : 0 ≤ v)
    (hA : ∀ y z, 0 ≤ A y z)
    (hstep : ∀ (y : ι)
      (W : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ),
      (∑ i, (siteOscillation q y (spectatorRootChannel (k i) W) -
        siteOscillation q y W)) ≤ ∑ z, A y z * siteOscillation q z W)
    (hcomponent : ∀ y z, ¬ G.Reachable y z → A y z = 0)
    (hrow : ∀ y, (∑ z, A y z * Real.exp (β * (G.dist y z : ℝ) ^ α)) ≤ v)
    (S : Finset ι) (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ)
    (hB : ∀ a b : Aux, (Matrix.of fun σ τ => B (σ, a) (τ, b)) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q) S) (t : ℝ≥0) (y : ι) :
    letI := graphPseudoEMetricSpace G
    Integrable (fun u : PoissonWord.Word κ =>
        siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B))
      (PoissonWord.measure κ t) ∧
      (∫ u, siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B)
        ∂PoissonWord.measure κ t) ≤
        Real.exp (v * t) * (2 * ‖B‖) *
          Metric.exponentialDistanceProfile (S : Set ι) β α y ∧
      (∀ u : PoissonWord.Word κ, Metric.infEDist y (S : Set ι) = ⊤ →
        siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B) = 0) := by
  let := graphPseudoEMetricSpace G
  let f (u : PoissonWord.Word κ) (z : ι) :=
    siteOscillation q z (spectatorRootChannelWord k (List.ofFn u.2) B)
  have hf (u : PoissonWord.Word κ) (z : ι) : 0 ≤ f u z :=
    siteOscillation_nonneg z _
  have hnorm : 0 ≤ 2 * ‖B‖ := by positivity
  have hinitial (z : ι) :
      f PoissonWord.nil z ≤ 2 * ‖B‖ * (S : Set ι).indicator (fun _ => (1 : ℝ)) z := by
    simpa only [f, PoissonWord.nil, List.ofFn_zero, spectatorRootChannelWord_nil] using
      siteOscillation_le_support_indicator S B hB z
  have hword (u : PoissonWord.Word κ) (z : ι) :
      (∑ i, (f (PoissonWord.append u (PoissonWord.singleton i)) z - f u z)) ≤
        ∑ x, A z x * f u x := by
    simpa only [f, spectatorRootChannelWord_ofFn_append_singleton] using
      hstep z (spectatorRootChannelWord k (List.ofFn u.2) B)
  have hsupport (z x : ι) (hzx : edist z x = ⊤) : A z x = 0 :=
    hcomponent z x ((graphPseudoEMetricSpace_edist_eq_top G z x).mp hzx)
  have hmetric (z : ι) :
      (∑ x, A z x * Real.exp (β * (edist z x).toReal ^ α)) ≤ v := by
    simpa only [graphPseudoEMetricSpace_edist_toReal] using hrow z
  have h := PoissonWord.integrable_and_integral_le_of_spatial_growth t f A (S : Set ι)
    hβ hα hα₁ hf hA hv hnorm hinitial hword hsupport hmetric y
  refine ⟨h.1, h.2, fun u hy => ?_⟩
  exact PoissonWord.eq_zero_of_spatial_growth_of_infEDist_eq_top f A (S : Set ι)
    hβ hα hα₁ hf hA hv hnorm hinitial hword hsupport hmetric y hy u

/-- **Expected spatial decay of the oscillation of channel words.** Let the effects be positive
contractions with localization tails `C e^{-c l^α}` at every radius, on a graph with at most
`K (l + 1)²` sites in each ball of radius `l` and at most `μ` anchors at each site. For an
operator `B` acting on `S` and a finite spectator, the expected oscillation at `y` at time `t`
is at most `e^{v t} · 2 ‖B‖ · e^{-c / (4 · 2^α) d(y, S)^α}`, with
`v = channelEventRowConstant C K μ c α`, and the oscillation is zero for every word when `y` is
at infinite distance from `S`. Source: area law, `09-amplification.tex`, lines 139–188. -/
theorem integrable_and_integral_siteOscillation_le_of_forall_tail [NeZero q]
    (G : SimpleGraph ι) (a : κ → ι) {k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1)
    {C K μ c α : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hball : ∀ x l, ((graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2)
    (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    {S : Finset ι} {B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ}
    (hB : ∀ a b : Aux, (Matrix.of fun σ τ => B (σ, a) (τ, b)) ∈
      supportedOperators (fun _ ↦ Fin q) S) (t : ℝ≥0) (y : ι) :
    letI := graphPseudoEMetricSpace G
    Integrable (fun u : PoissonWord.Word κ =>
        siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B))
      (PoissonWord.measure κ t) ∧
      (∫ u, siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B)
        ∂PoissonWord.measure κ t) ≤
        Real.exp (channelEventRowConstant C K μ c α * t) * (2 * ‖B‖) *
          Metric.exponentialDistanceProfile (S : Set ι) (c / (4 * (2 : ℝ) ^ α)) α y ∧
      (∀ u : PoissonWord.Word κ, Metric.infEDist y (S : Set ι) = ⊤ →
        siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B) = 0) := by
  let N := Finset.univ.sup fun i ↦ Finset.univ.sup (G.dist (a i))
  exact integrable_and_integral_siteOscillation_le_of_graph_kernel G k
    (graphChannelEventKernel G a (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2))) (c / 2) α N)
    (by positivity) hα hα₁ (channelEventRowConstant_nonneg hμ C K c α)
    (graphChannelEventKernel_nonneg G a (by positivity) (c / 2) α N)
    (sum_siteOscillation_spectatorRootChannel_sub_le_graphChannelEventKernel G a k hk₀ hk₁
      (fun i ↦ mem_supportedOperators_component_of_forall_tail G (a i) hc hα (htail i)) hC hc hα hα₁
      N (fun i ↦ Finset.le_sup (f := fun i ↦ Finset.univ.sup (G.dist (a i))) (Finset.mem_univ i))
      fun i l _ ↦ htail i l)
    (graphChannelEventKernel_eq_zero_of_not_reachable G a _ _ _ _)
    (sum_graphChannelEventKernel_mul_exp_le_channelEventRowConstant hK hμ hc hα G a hball hfiber N)
    S B hB t y

end ManyBody
