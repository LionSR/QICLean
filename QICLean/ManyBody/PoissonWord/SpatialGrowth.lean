/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ChannelWord.WeightedRow
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Dynamics.ChannelWord.Observables
public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import QICLean.Analysis.Metric.ExponentialDistanceProfile
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Probability.PoissonWord.PoissonWordMarked
public import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Hamiltonian.Constraint.LatticeConstraints
import QICLean.Probability.PoissonWord.WeightedGrowth
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
import QICLean.ManyBody.Sites.SpectatorSiteExpectation

/-!
# Actual channel-family weighted rows on a finite lattice domain

The literal positive constraints produced from the filtered lattice Hamiltonian
satisfy the finite channel-increment and weighted row estimates for every
retained predicate of event labels, uniformly in the domain, local dimension,
spectator dimension and finite cutoff. The graph
ball and anchor multiplicity bounds are supplied by the existing lattice
counts. The scalar constants are chosen from the original positive-constraint
tails before any lattice or operator data; square-root tail constants are not
used here.

## References

OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–160, using the positive constraints in
`03-quasilocal.tex`, lines 220–246, and the lattice counts in
`01-preliminaries.tex`, lines 82–103, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

open QuantumCircuit SpectralFilter Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open ManyBody (IsGapped groundSpace AdmissibleSupport planeDomainGraph PlaneInteraction)

namespace ManyBody

/-- Actual positive-constraint channels on an induced lattice domain have a
uniform finite weighted row bound and satisfy literal summed oscillation
increment domination, also with arbitrary finite spectators. The witnesses
`C ≥ 0`, `c > 0` and `v ≥ 0` depend only on `p, R, J, Δ`: they precede the
local dimension, domain, Hamiltonian, anchors, ground vector, retained
predicate, spectator and cutoff. The same witnesses work for every retained
family, including the empty family; only retained anchors need satisfy the
cutoff condition. The kernel uses the original effect-tail constants, with
`D = 2 * (2 + 8 * sqrt C * exp (c / 2))`, `b = c / 2`, and weight exponent
`c / (4 * 2 ^ kernelExponent p)`. Ball growth is `K = 2` and anchor
multiplicity is `μ = 2 ^ (1 + 2 * R * (R + 1) - 1)`; neither is assumed.
Source: area law, `09-amplification.tex`, lines 139–160, with Proposition 4.3,
`03-quasilocal.tex`, lines 220–246. -/
theorem exists_latticeChannelEventKernel_bounds {p : ℕ} (hp : 1 ≤ p)
    (R : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C c v : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ v ∧
      ∀ {q : ℕ} [NeZero q] (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
          (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (a : AdmissibleSupport Λ R → ↥Λ), (∀ X, a X ∈ X.val) →
        ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ (P : AdmissibleSupport Λ R → Prop) [DecidablePred P]
          (Aux : Type*) [Fintype Aux] [DecidableEq Aux] (N : ℕ),
        (∀ i : {i // P i}, Finset.univ.sup ((planeDomainGraph Λ).dist (a i)) ≤ N) →
        let α := kernelExponent p
        let aP := fun i : {i // P i} => a i
        let k := fun i : {i // P i} => positiveConstraint (positiveNormalization p (Δ / 2) J)
          (centeredFilter p (Δ / 2) h.hamiltonian Ω (h.term i))
        let D := 2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2))
        (∀ y, (∑ z, graphChannelEventKernel (planeDomainGraph Λ) aP D (c / 2) α N y z *
          Real.exp (c / (4 * (2 : ℝ) ^ α) * ((planeDomainGraph Λ).dist y z : ℝ) ^ α)) ≤ v) ∧
        (∀ (y : ↥Λ)
            (B : Matrix ((↥Λ → Fin q) × Aux) ((↥Λ → Fin q) × Aux) ℂ),
          (∑ i, (siteOscillation q y (spectatorRootChannel (k i) B) -
            siteOscillation q y B)) ≤
          ∑ z, graphChannelEventKernel (planeDomainGraph Λ) aP D (c / 2) α N y z *
            siteOscillation q z B) := by
  obtain ⟨C, c, hC, hc, hpos⟩ := exists_latticePositiveConstraints hp R hJ hΔ
  obtain ⟨v, hv, hbounds⟩ := exists_graphChannelEventKernel_bounds_of_component_support
    hC (K := 2) zero_le_two
    (μ := ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ)) (Nat.cast_nonneg _)
    hc (kernelExponent_pos hp) (kernelExponent_le_one p)
  refine ⟨C, c, v, hC, hc, hv, ?_⟩
  intro q _ Λ h hh hhJ a ha E₀ Ω hΩ hgap hspan P _ Aux _ _ N hN α aP k D
  obtain ⟨-, hk, -, -, -, htail, hcomp⟩ := hpos Λ h hh hhJ a ha E₀ Ω hΩ hgap hspan
  exact hbounds ↥Λ {i // P i} Aux q (planeDomainGraph Λ) aP k
    (fun i => (hk i).1) (fun i => (hk i).2.1) (fun i => by
      have hi := hcomp i
      change IsSupportedOn _ _ at hi ⊢
      convert hi using 1
      ext x
      simp only [aP, Finset.mem_filter, Finset.mem_univ, true_and])
    card_graphBall_planeDomainGraph_le
    (fun x => by
      exact_mod_cast (card_anchor_fiber_subtype_le a P x).trans (card_anchor_fiber_le a ha x))
    N hN (fun i l _ => (htail i l).2.2)

end ManyBody

/-!
# Spatial growth of physical channel words

The Poisson-word observable is the site oscillation of the actual chronological
composition of spectator root channels. The conversion by `List.ofFn` preserves
the empty word and appending an event. A supported initial matrix supplies the
initial indicator bound; the literal channel increment supplies the Poisson
recurrence. Thus the expected oscillation is integrable and has the spatial
exponential bound, with exact zero on components disjoint from the support.

The graph corollary derives the increment from positive contraction effects,
component support and localization tails up to an explicit finite cutoff. It
retains the weighted row hypothesis for the actual graph-ball event kernel.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–188, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.

It also contains the following results.

* `ManyBody.exists_latticeChannelWord_spatial_growth`: expected spatial oscillation for
  retained lattice channel words.
-/

section GraphChannelPoissonGrowth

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

open Classical in
/-- The expected site oscillation of the actual physical channel word, from
component-supported positive contractions and their localization tails. The
cutoff covers every retained anchor, and the assumed row bound is for the
literal graph-ball incidence kernel with the derived tail coefficient.
Source: area law, `09-amplification.tex`, lines 139–188. -/
theorem integrable_and_integral_siteOscillation_le_graphChannelEventKernel [NeZero q]
    (G : SimpleGraph ι) (a : κ → ι) (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1)
    (hk : ∀ i, k i ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
        (Finset.univ.filter fun x ↦ G.Reachable (a i) x))
    {C c α v : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hv : 0 ≤ v) (N : ℕ) (hN : ∀ i, Finset.univ.sup (G.dist (a i)) ≤ N)
    (hε : ∀ i l, l ≤ N → ‖k i - ManyBody.regionExpectation (ManyBody.graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    (hrow : ∀ y, (∑ z,
      graphChannelEventKernel G a (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)))
        (c / 2) α N y z *
          Real.exp (c / (4 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α)) ≤ v)
    (S : Finset ι) (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ)
    (hB : ∀ a b : Aux, (Matrix.of fun σ τ => B (σ, a) (τ, b)) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q) S) (t : ℝ≥0) (y : ι) :
    letI := graphPseudoEMetricSpace G
    Integrable (fun u : PoissonWord.Word κ =>
        siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B))
      (PoissonWord.measure κ t) ∧
      (∫ u, siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B)
        ∂PoissonWord.measure κ t) ≤
        Real.exp (v * t) * (2 * ‖B‖) * Metric.exponentialDistanceProfile
          (S : Set ι) (c / (4 * (2 : ℝ) ^ α)) α y ∧
      (∀ u : PoissonWord.Word κ, Metric.infEDist y (S : Set ι) = ⊤ →
        siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B) = 0) := by
  apply integrable_and_integral_siteOscillation_le_of_graph_kernel G k
    (graphChannelEventKernel G a (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)))
      (c / 2) α N) (by positivity) hα hα₁ hv
    (graphChannelEventKernel_nonneg G a (by positivity) (c / 2) α N)
    (sum_siteOscillation_spectatorRootChannel_sub_le_graphChannelEventKernel
      G a k hk₀ hk₁ (fun i ↦ by
        have hi := hk i
        change IsSupportedOn _ _ at hi ⊢
        convert hi using 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]) hC hc hα hα₁ N hN hε)
    (graphChannelEventKernel_eq_zero_of_not_reachable G a _ _ _ _) hrow S B hB t y

end ManyBody

end GraphChannelPoissonGrowth

section LatticeChannelPoissonGrowth

/-!
## Expected spatial oscillation for retained lattice channel words

The actual positive constraints of the filtered lattice Hamiltonian define
chronological spectator root-channel words. Their site oscillations, started
from a supported operator, are integrable under the retained Poisson-word law
and satisfy the spatial exponential estimate. The constants are chosen before
the domain, local dimension, Hamiltonian, retained labels and spectator.

The finite cutoff is chosen internally by taking the maximum component radius
over retained anchors. The existing lattice channel kernel theorem supplies
both the literal physical increment and its uniform weighted row bound.
Disconnected components retain infinite distance and zero oscillation.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–188, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

open QuantumCircuit SpectralFilter Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open ManyBody (IsGapped groundSpace AdmissibleSupport planeDomainGraph PlaneInteraction)

namespace ManyBody

/-- The actual retained lattice channel evolution satisfies the expected
spatial oscillation bound. The constants depend only on `p, R, J, Δ`, and the
spatial weight is `c / (4 * 2 ^ kernelExponent p)`. Neither localization tails,
ball growth, label multiplicity, a weighted row estimate nor integrability is
assumed. Empty retained families, empty domains and empty spectators are
allowed. Source: area law, `09-amplification.tex`, lines 161–188, using the
actual kernel bounds at lines 139–160. -/
theorem exists_latticeChannelWord_spatial_growth {p : ℕ} (hp : 1 ≤ p)
    (R : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c v : ℝ, 0 < c ∧ 0 ≤ v ∧
      ∀ {q : ℕ} [NeZero q] (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
          (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (a : AdmissibleSupport Λ R → ↥Λ), (∀ X, a X ∈ X.val) →
        ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ (P : AdmissibleSupport Λ R → Prop) [DecidablePred P]
          (Aux : Type*) [Fintype Aux] [DecidableEq Aux] (S : Finset ↥Λ)
          (B : Matrix ((↥Λ → Fin q) × Aux) ((↥Λ → Fin q) × Aux) ℂ),
        (∀ a b : Aux, (Matrix.of fun σ τ => B (σ, a) (τ, b)) ∈
          ManyBody.supportedOperators (fun _ ↦ Fin q) S) →
        ∀ (t : ℝ≥0) (y : ↥Λ),
        letI := ManyBody.graphPseudoEMetricSpace (planeDomainGraph Λ)
        let α := kernelExponent p
        let k := fun i : {i // P i} => positiveConstraint (positiveNormalization p (Δ / 2) J)
          (centeredFilter p (Δ / 2) h.hamiltonian Ω (h.term i))
        Integrable (fun u : PoissonWord.Word {i // P i} =>
            siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B))
          (PoissonWord.measure {i // P i} t) ∧
          (∫ u, siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B)
            ∂PoissonWord.measure {i // P i} t) ≤
            Real.exp (v * t) * (2 * ‖B‖) * Metric.exponentialDistanceProfile
              (S : Set ↥Λ) (c / (4 * (2 : ℝ) ^ α)) α y ∧
          (∀ u : PoissonWord.Word {i // P i}, Metric.infEDist y (S : Set ↥Λ) = ⊤ →
            siteOscillation q y (spectatorRootChannelWord k (List.ofFn u.2) B) = 0) := by
  obtain ⟨C, c, v, hC, hc, hv, hbounds⟩ := exists_latticeChannelEventKernel_bounds hp R hJ hΔ
  refine ⟨c, v, hc, hv, ?_⟩
  intro q _ Λ h hh hhJ a ha E₀ Ω hΩ hgap hspan P _ Aux _ _ S B hB t y
  let α := kernelExponent p
  let aP := fun i : {i // P i} => a i
  let k := fun i : {i // P i} => positiveConstraint (positiveNormalization p (Δ / 2) J)
    (centeredFilter p (Δ / 2) h.hamiltonian Ω (h.term i))
  let N := Finset.univ.sup fun i : {i // P i} =>
    Finset.univ.sup ((planeDomainGraph Λ).dist (a i))
  have hN (i : {i // P i}) : Finset.univ.sup ((planeDomainGraph Λ).dist (a i)) ≤ N :=
    Finset.le_sup (f := fun i : {i // P i} =>
      Finset.univ.sup ((planeDomainGraph Λ).dist (a i))) (Finset.mem_univ i)
  obtain ⟨hrow, hstep⟩ := hbounds Λ h hh hhJ a ha E₀ Ω hΩ hgap hspan P Aux N hN
  exact integrable_and_integral_siteOscillation_le_of_graph_kernel (planeDomainGraph Λ) k
    (graphChannelEventKernel (planeDomainGraph Λ) aP
      (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2))) (c / 2) α N)
    (by positivity) (kernelExponent_pos hp) (kernelExponent_le_one p) hv
    (graphChannelEventKernel_nonneg (planeDomainGraph Λ) aP (by positivity) (c / 2) α N)
    hstep (graphChannelEventKernel_eq_zero_of_not_reachable (planeDomainGraph Λ) aP _ _ _ _)
    hrow S B hB t y

end ManyBody

end LatticeChannelPoissonGrowth
