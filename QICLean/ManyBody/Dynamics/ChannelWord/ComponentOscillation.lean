/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ChannelWord.LocalOscillation
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.ChannelWord.ShellOscillation

/-!
# Component support and stabilization of localized channels

An operator supported on the connected component of the anchor is fixed by graph
ball expectations once the ball contains that component. Consequently its
localized root channel equals its full root channel at every sufficiently
large finite radius. Conversely, a localization tail tending to zero at every
radius forces component support.

All channel statements allow arbitrary finite spectators and arbitrary,
not necessarily Hermitian, observables, with no spectator dimension factor.
The graph is the supplied finite graph, so an induced domain retains its own
geometry.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 124–139, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

open QuantumCircuit Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Aux : Type*} [Fintype Aux] [DecidableEq Aux]

/-- Localization tails at every radius force exact support on the anchor
component: beyond the largest distance in the component the graph balls stop
growing, while the tail tends to zero. Source: area law, `09-amplification.tex`,
lines 135–137. -/
theorem mem_supportedOperators_component_of_forall_tail
    (G : SimpleGraph ι) (a : ι) {k : Matrix (ι → Fin q) (ι → Fin q) ℂ}
    {C c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htail : ∀ l : ℕ, ‖k - regionExpectation (graphBall G a l) k‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α))) :
    k ∈ supportedOperators (fun _ ↦ Fin q) (componentFinset G a) := by
  have htend : Filter.Tendsto (fun l : ℕ => C * Real.exp (-(c * (l : ℝ) ^ α)))
      Filter.atTop (nhds 0) := by
    have h := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h)).const_mul C
  have hzero : ‖k - regionExpectation (componentFinset G a) k‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨Finset.univ.sup (G.dist a), fun l hl =>
      graphBall_eq_componentFinset G a hl ▸ htail l⟩)
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp hzero)]
  exact regionExpectation_mem_supportedOperators _ k

/-- Component support makes every sufficiently large ball expectation exact.
Source: area law, `09-amplification.tex`, lines 135–139. -/
theorem regionExpectation_graphBall_eq_of_component_support
    (G : SimpleGraph ι) (a : ι) {k : Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hk : k ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (componentFinset G a))
    {n : ℕ} (hn : Finset.univ.sup (G.dist a) ≤ n) :
    ManyBody.regionExpectation (ManyBody.graphBall G a n) k = k := by
  rw [graphBall_eq_componentFinset G a hn]
  exact regionExpectation_of_mem_supportedOperators hk

/-- Component support makes the localized and full root channels equal at
all sufficiently large finite radii. Source: area law,
`09-amplification.tex`, lines 124–139. -/
theorem localRootChannel_graphBall_eq_of_component_support
    (G : SimpleGraph ι) (a : ι) {k : Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hk : k ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (componentFinset G a))
    {n : ℕ} (hn : Finset.univ.sup (G.dist a) ≤ n)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    localRootChannel (ManyBody.graphBall G a n) k B = spectatorRootChannel k B := by
  rw [localRootChannel, regionExpectation_graphBall_eq_of_component_support G a hk hn]

end ManyBody
