/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ChannelWord.LocalRootChannel
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.SiteOscillation
import QICLean.Analysis.Real.StretchedExponentialSummability
import QICLean.ManyBody.Dynamics.ChannelWord.ExponentialShells

/-!
# Uniform weighted rows of the actual graph-ball incidence kernel

Quadratic bounds on graph balls and a uniform bound on anchor fibers imply a weighted row estimate
for the finite event kernel. Labels with the same anchor remain distinct. Balls use extended graph
distance, so incidences between disconnected components vanish.

## Main results

* `ManyBody.sum_siteOscillation_spectatorRootChannel_sub_le_graphChannelEventKernel`: the root
  channels change the site oscillations by at most the event kernel applied to them.
* `ManyBody.sum_graphChannelEventKernel_mul_exp_le_channelEventRowConstant`: the weighted row
  estimate, with the explicit constant `ManyBody.channelEventRowConstant`, a series in the tail
  constants and the growth and fiber bounds.

## References

OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–160, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

section GraphChannelEventKernel

/-!
## Finite event-family bounds for full graph channels

The sum of the actual oscillation increments of component-supported root
channels is bounded by a finite weighted ball-incidence count. Labels remain
distinct even when their anchors coincide. The channel estimate applies to
arbitrary operators with arbitrary finite spectators.
-/

open QuantumCircuit Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem sum_graphBall_eq_sum_card (G : SimpleGraph ι) (a : κ → ι)
    (l : ℕ) (y : ι) (d : ι → ℝ) :
    (∑ i, if y ∈ ManyBody.graphBall G (a i) l then ∑ z ∈ ManyBody.graphBall G (a i) l, d z else 0) =
      ∑ z, ((Finset.univ.filter fun i : κ =>
        y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l).card : ℝ) * d z := by
  classical
  calc
    _ = ∑ i, ∑ z, if y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l
        then d z else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hy : y ∈ ManyBody.graphBall G (a i) l <;> simp [hy]
    _ = ∑ z, ∑ i, if y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l
        then d z else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.natCast_card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp

/-- Reorder the finite shell sum into a count of labels whose ball contains
both sites. Repeated anchors retain their full multiplicity. Source: area law,
`09-amplification.tex`, lines 139–146, at a finite cutoff. -/
theorem sum_graphBall_shell_eq_sum_card (G : SimpleGraph ι) (a : κ → ι)
    (n : ℕ) (w : ℕ → ℝ) (y : ι) (d : ι → ℝ) :
    (∑ i, ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => G.edist (a i) y ≤ l),
      w l * ∑ z ∈ ManyBody.graphBall G (a i) l, d z) =
      ∑ l ∈ Finset.range (n + 1), w l *
        ∑ z, ((Finset.univ.filter fun i : κ =>
          y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l).card : ℝ) * d z := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = w l * ∑ i, if y ∈ ManyBody.graphBall G (a i) l
        then ∑ z ∈ ManyBody.graphBall G (a i) l, d z else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ManyBody.mem_graphBall, mul_ite, mul_zero]
    _ = _ := by rw [sum_graphBall_eq_sum_card]

variable {q : ℕ} {Aux : Type*} [Fintype Aux] [DecidableEq Aux]

/-- Sum the actual full-channel oscillation increments over a finite family of
event labels. Uniform actual localization tails and exact component support
give the explicit finite ball-incidence bound. No injectivity of the anchors
or Hermiticity of the input is required. Source: area law,
`09-amplification.tex`, lines 139–146, using the single-event estimate at
lines 124–139. The common cutoff contains every anchor component. -/
theorem sum_siteOscillation_spectatorRootChannel_sub_le_exp_card [NeZero q]
    (G : SimpleGraph ι) (a : κ → ι) (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1)
    (hk : ∀ i, k i ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (componentFinset G (a i)))
    {C c α : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (n : ℕ) (hn : ∀ i, Finset.univ.sup (G.dist (a i)) ≤ n)
    (hε : ∀ i l, l ≤ n → ‖k i - ManyBody.regionExpectation (ManyBody.graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    (y : ι) (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    (∑ i, (siteOscillation q y (spectatorRootChannel (k i) B) -
      siteOscillation q y B)) ≤
      2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)) *
        ∑ l ∈ Finset.range (n + 1), Real.exp (-(c / 2 * (l : ℝ) ^ α)) *
          ∑ z, ((Finset.univ.filter fun i : κ =>
            y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l).card : ℝ) *
              siteOscillation q z B := by
  classical
  calc
    _ ≤ ∑ i, 2 *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => G.edist (a i) y ≤ l),
          ((2 + 8 * Real.sqrt C * Real.exp (c / 2)) *
            Real.exp (-(c / 2 * (l : ℝ) ^ α))) *
              ∑ z ∈ ManyBody.graphBall G (a i) l, siteOscillation q z B := by
      apply Finset.sum_le_sum
      intro i _
      exact sub_le_iff_le_add'.mpr
        (siteOscillation_spectatorRootChannel_le_exp_of_component_support
          G (a i) (hk₀ i) (hk₁ i) (hk i) hC hc hα hα₁ n (hn i) (hε i) y B)
    _ = _ := by
      rw [← Finset.mul_sum, sum_graphBall_shell_eq_sum_card]
      simp_rw [mul_assoc, ← Finset.mul_sum]

end ManyBody

end GraphChannelEventKernel

section GraphChannelWeightedRow

open QuantumCircuit Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] in
/-- Retaining an arbitrary predicate of labels cannot increase any anchor
fiber. Distinct labels at the same anchor stay distinct. Source: area law,
`09-amplification.tex`, lines 139–160, where the same multiplicity bound is
used after retaining a subset of the events. -/
theorem card_anchor_fiber_subtype_le (a : κ → ι) (P : κ → Prop)
    [DecidablePred P] (x : ι) :
    (Finset.univ.filter fun i : {i // P i} => a i = x).card ≤
      (Finset.univ.filter fun i : κ => a i = x).card := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun i hi => by simpa using hi) (fun _ _ _ _ h => Subtype.ext h)

/-- The finite kernel in the actual event-family oscillation estimate. The
cardinality counts labels, including repeated anchors. Source: area law,
`09-amplification.tex`, lines 139–146. -/
noncomputable def graphChannelEventKernel (G : SimpleGraph ι) (a : κ → ι)
    (D b α : ℝ) (N : ℕ) (y z : ι) : ℝ := by
  classical
  exact D * ∑ l ∈ Finset.range (N + 1), Real.exp (-(b * (l : ℝ) ^ α)) *
    ((Finset.univ.filter fun i : κ =>
      y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l).card : ℝ)

/-- A nonnegative prefactor gives a nonnegative graph-ball incidence kernel,
without restrictions on the decay parameters or cutoff. -/
theorem graphChannelEventKernel_nonneg (G : SimpleGraph ι) (a : κ → ι)
    {D : ℝ} (hD : 0 ≤ D) (b α : ℝ) (N : ℕ) (y z : ι) :
    0 ≤ graphChannelEventKernel G a D b α N y z := by
  classical
  unfold graphChannelEventKernel
  exact mul_nonneg hD (Finset.sum_nonneg fun l _ => by positivity)

omit [DecidableEq ι] in
private theorem edist_le_two_mul_of_mem_graphBall {G : SimpleGraph ι} {x y z : ι}
    {l : ℕ} (hy : y ∈ ManyBody.graphBall G x l) (hz : z ∈ ManyBody.graphBall G x l) :
    G.edist y z ≤ (2 * l : ℕ) := by
  calc
    G.edist y z ≤ G.edist y x + G.edist x z := G.edist_triangle
    _ ≤ (l : ℕ∞) + l := add_le_add
      (by simpa only [G.edist_comm] using ManyBody.mem_graphBall.mp hy) (ManyBody.mem_graphBall.mp
          hz)
    _ = (2 * l : ℕ) := by simp [two_mul]

/-- Distinct graph components have no common ball incidence. In particular,
the zero convention of natural graph distance never creates a nonzero kernel
entry between components. Source: area law, `09-amplification.tex`, lines
139–155, with graph distance interpreted componentwise. -/
theorem graphChannelEventKernel_eq_zero_of_not_reachable
    (G : SimpleGraph ι) (a : κ → ι) (D b α : ℝ) (N : ℕ) (y z : ι)
    (hyz : ¬ G.Reachable y z) : graphChannelEventKernel G a D b α N y z = 0 := by
  classical
  have hempty (l : ℕ) : (Finset.univ.filter fun i : κ =>
      y ∈ ManyBody.graphBall G (a i) l ∧ z ∈ ManyBody.graphBall G (a i) l) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hy, hz⟩ := (Finset.mem_filter.mp hi).2
    have h := edist_le_two_mul_of_mem_graphBall hy hz
    rw [G.edist_eq_top_of_not_reachable hyz] at h
    exact (not_le_of_gt (ENat.natCast_lt_top (2 * l))) h
  simp [graphChannelEventKernel, hempty]

/-- The anchors whose balls of radius `l` contain `y` number at most `μ` times the size of the
ball of radius `l` about `y`.
Source: area law, `09-amplification.tex`, lines 152–154, the anchor-label count in the
weighted-row estimate. -/
theorem card_graphBall_anchors_le (G : SimpleGraph ι) (a : κ → ι)
    {μ : ℝ} (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (y : ι) (l : ℕ) :
    ((Finset.univ.filter fun i : κ => y ∈ ManyBody.graphBall G (a i) l).card : ℝ) ≤
      μ * (ManyBody.graphBall G y l).card := by
  classical
  have hcount := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (ManyBody.graphBall G y l) a
  have hsymm (i : κ) : (y ∈ ManyBody.graphBall G (a i) l) ↔ a i ∈ ManyBody.graphBall G y l := by
    simp only [ManyBody.mem_graphBall, G.edist_comm]
  simp_rw [hsymm]
  rw [← hcount, Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ ManyBody.graphBall G y l, μ := Finset.sum_le_sum fun x _ => hfiber x
    _ = _ := by simp [mul_comm]

omit [DecidableEq ι] in
private theorem weighted_graphBall_term_le (G : SimpleGraph ι)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) {x y z : ι} {l : ℕ}
    (hy : y ∈ ManyBody.graphBall G x l) (hz : z ∈ ManyBody.graphBall G x l) :
    Real.exp (-(b * (l : ℝ) ^ α)) *
        Real.exp (b / (2 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α) ≤
      Real.exp (-(b / 2 * (l : ℝ) ^ α)) := by
  have hdist : G.dist y z ≤ 2 * l := by
    exact_mod_cast G.natCast_dist_le_edist.trans (edist_le_two_mul_of_mem_graphBall hy hz)
  have hpow : (G.dist y z : ℝ) ^ α ≤ (2 : ℝ) ^ α * (l : ℝ) ^ α := by
    calc
      _ ≤ (2 * (l : ℝ)) ^ α := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hdist) hα.le
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  have htwo : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hweight : b / (2 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α ≤
      b / 2 * (l : ℝ) ^ α := by
    calc
      _ ≤ b / (2 * (2 : ℝ) ^ α) * ((2 : ℝ) ^ α * (l : ℝ) ^ α) := by
        gcongr
      _ = _ := by field_simp
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The finite geometric step: quadratic ball growth and bounded anchor
fibers reduce every weighted row to a fourth-power stretched-exponential
sum. Source: area law, `09-amplification.tex`, lines 146–160. -/
theorem sum_graphChannelEventKernel_mul_exp_le
    (G : SimpleGraph ι) (a : κ → ι) {D K μ b α : ℝ}
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hb : 0 < b) (hα : 0 < α)
    (hball : ∀ x l, ((ManyBody.graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2)
    (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (N : ℕ) (y : ι) :
    (∑ z, graphChannelEventKernel G a D b α N y z *
      Real.exp (b / (2 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α)) ≤
      D * μ * K ^ 2 * ∑ l ∈ Finset.range (N + 1), ((l : ℝ) + 1) ^ 4 *
        Real.exp (-(b / 2 * (l : ℝ) ^ α)) := by
  classical
  let w (l : ℕ) := Real.exp (-(b * (l : ℝ) ^ α))
  let v (l : ℕ) := Real.exp (-(b / 2 * (l : ℝ) ^ α)) * K * ((l : ℝ) + 1) ^ 2
  let d (z : ι) := Real.exp (b / (2 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α)
  have hrow : (∑ z, graphChannelEventKernel G a D b α N y z * d z) =
      D * ∑ i, ∑ l ∈ (Finset.range (N + 1)).filter
        (fun l : ℕ => G.edist (a i) y ≤ l), w l * ∑ z ∈ ManyBody.graphBall G (a i) l, d z := by
    rw [sum_graphBall_shell_eq_sum_card]
    simp only [graphChannelEventKernel, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hevent (i : κ) (l : ℕ) (hl : G.edist (a i) y ≤ l) :
      w l * ∑ z ∈ ManyBody.graphBall G (a i) l, d z ≤ v l := by
    calc
      _ = ∑ z ∈ ManyBody.graphBall G (a i) l, w l * d z := Finset.mul_sum ..
      _ ≤ ∑ _z ∈ ManyBody.graphBall G (a i) l, Real.exp (-(b / 2 * (l : ℝ) ^ α)) :=
        Finset.sum_le_sum fun z hz => weighted_graphBall_term_le G hb hα
            (ManyBody.mem_graphBall.mpr hl) hz
      _ = Real.exp (-(b / 2 * (l : ℝ) ^ α)) * (ManyBody.graphBall G (a i) l).card := by
        simp [mul_comm]
      _ ≤ v l := by
        dsimp [v]
        nlinarith only [hball (a i) l, Real.exp_pos (-(b / 2 * (l : ℝ) ^ α))]
  have hanchors (l : ℕ) :
      ((Finset.univ.filter fun i : κ => y ∈ ManyBody.graphBall G (a i) l).card : ℝ) ≤
        μ * K * ((l : ℝ) + 1) ^ 2 := by
    calc
      _ ≤ μ * (ManyBody.graphBall G y l).card := card_graphBall_anchors_le G a hfiber y l
      _ ≤ μ * (K * ((l : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left (hball y l) hμ
      _ = _ := by ring
  calc
    _ = D * ∑ i, ∑ l ∈ (Finset.range (N + 1)).filter
        (fun l : ℕ => G.edist (a i) y ≤ l), w l * ∑ z ∈ ManyBody.graphBall G (a i) l, d z := hrow
    _ ≤ D * ∑ i, ∑ l ∈ (Finset.range (N + 1)).filter
        (fun l : ℕ => G.edist (a i) y ≤ l), v l := by
      gcongr with i _ l hl
      exact hevent i l (Finset.mem_filter.mp hl).2
    _ = D * ∑ l ∈ Finset.range (N + 1), v l *
        ((Finset.univ.filter fun i : κ => y ∈ ManyBody.graphBall G (a i) l).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.natCast_card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ManyBody.mem_graphBall]
      split_ifs <;> simp
    _ ≤ D * ∑ l ∈ Finset.range (N + 1), v l * (μ * K * ((l : ℝ) + 1) ^ 2) := by
      gcongr with l _
      exact hanchors l
    _ = _ := by
      simp only [v, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- The row constant `D μ K² ∑ₗ (1 + l)⁴ e^{-(b/2) l^α}` of the finite graph-ball event
kernel. The series converges for `b, α > 0`. Source: area law, `09-amplification.tex`,
lines 146–160. -/
noncomputable def graphChannelRowConstant (D K μ b α : ℝ) : ℝ :=
  D * μ * K ^ 2 * ∑' l : ℕ, (1 + (l : ℝ)) ^ 4 * Real.exp (-(b / 2) * (l : ℝ) ^ α)

/-- The row constant is nonnegative. -/
theorem graphChannelRowConstant_nonneg {D K μ : ℝ} (hD : 0 ≤ D) (hμ : 0 ≤ μ) (b α : ℝ) :
    0 ≤ graphChannelRowConstant D K μ b α :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

/-- **Weighted rows with an explicit constant.** Every weighted row of the finite graph-ball
event kernel is at most `graphChannelRowConstant D K μ b α`, for every graph, anchoring and
cutoff with quadratic ball growth and anchor fibers bounded by `μ`. Source: area law,
`09-amplification.tex`, lines 146–160. -/
theorem sum_graphChannelEventKernel_mul_exp_le_graphChannelRowConstant
    (G : SimpleGraph ι) (a : κ → ι) {D K μ b α : ℝ}
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hb : 0 < b) (hα : 0 < α)
    (hball : ∀ x l, ((ManyBody.graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2)
    (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (N : ℕ) (y : ι) :
    (∑ z, graphChannelEventKernel G a D b α N y z *
      Real.exp (b / (2 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α)) ≤
      graphChannelRowConstant D K μ b α := by
  have hsum : ∑ l ∈ Finset.range (N + 1), ((l : ℝ) + 1) ^ 4 *
      Real.exp (-(b / 2 * (l : ℝ) ^ α)) ≤
      ∑' l : ℕ, (1 + (l : ℝ)) ^ 4 * Real.exp (-(b / 2) * (l : ℝ) ^ α) := by
    simpa only [add_comm (1 : ℝ), neg_mul] using
      (Real.summable_nat_pow_mul_exp_neg_mul_rpow 4 (half_pos hb) hα).sum_le_tsum
        (Finset.range (N + 1)) fun _ _ => by positivity
  exact (sum_graphChannelEventKernel_mul_exp_le G a hD hK hμ hb hα hball hfiber N y).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

variable {q : ℕ} [NeZero q] {Aux : Type*} [Fintype Aux] [DecidableEq Aux]

/-- The actual summed full-channel oscillation increments are dominated by
the finite graph-ball event kernel. The coefficient is the one derived from
the actual localization tails, including its factor of two. This is only a
finite reordering of the event-family estimate. Source: area law,
`09-amplification.tex`, lines 139–146. -/
theorem sum_siteOscillation_spectatorRootChannel_sub_le_graphChannelEventKernel
    (G : SimpleGraph ι) (a : κ → ι) (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1)
    (hk : ∀ i, k i ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (componentFinset G (a i)))
    {C c α : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (N : ℕ) (hN : ∀ i, Finset.univ.sup (G.dist (a i)) ≤ N)
    (hε : ∀ i l, l ≤ N → ‖k i - ManyBody.regionExpectation (ManyBody.graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    (y : ι) (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    (∑ i, (siteOscillation q y (spectatorRootChannel (k i) B) -
      siteOscillation q y B)) ≤
      ∑ z, graphChannelEventKernel G a (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)))
        (c / 2) α N y z * siteOscillation q z B := by
  have h := sum_siteOscillation_spectatorRootChannel_sub_le_exp_card
    G a k hk₀ hk₁ hk hC hc hα hα₁ N hN hε y B
  convert h using 1
  simp only [graphChannelEventKernel, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The row constant `graphChannelRowConstant (2 A) K μ (c / 2) α` with
`A = 2 + 8 √C e^{c/2}`, which bounds the weighted rows of the event kernel generated by
effects with localization tails `C e^{-c l^α}`. It is also the growth rate of the physical
oscillation. Source: area law, `09-amplification.tex`, lines 139–160. -/
noncomputable def channelEventRowConstant (C K μ c α : ℝ) : ℝ :=
  graphChannelRowConstant (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2))) K μ (c / 2) α

/-- The channel event row constant is nonnegative. -/
theorem channelEventRowConstant_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (C K c α : ℝ) :
    0 ≤ channelEventRowConstant C K μ c α :=
  graphChannelRowConstant_nonneg (by positivity) hμ _ _

/-- **Uniform weighted rows.** For localization tails `C e^{-c l^α}`, quadratic ball growth and
anchor fibers bounded by `μ`, the weighted rows of the event kernel are at most
`channelEventRowConstant C K μ c α`. Source: area law, `09-amplification.tex`,
lines 139–160. -/
theorem sum_graphChannelEventKernel_mul_exp_le_channelEventRowConstant {C K μ c α : ℝ}
    (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hc : 0 < c) (hα : 0 < α) (G : SimpleGraph ι) (a : κ → ι)
    (hball : ∀ x l, ((ManyBody.graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2)
    (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (N : ℕ) (y : ι) :
    (∑ z, graphChannelEventKernel G a (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)))
        (c / 2) α N y z * Real.exp (c / (4 * (2 : ℝ) ^ α) * (G.dist y z : ℝ) ^ α)) ≤
      channelEventRowConstant C K μ c α := by
  have h := sum_graphChannelEventKernel_mul_exp_le_graphChannelRowConstant G a
    (D := 2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2))) (by positivity) hK hμ
    (half_pos hc) hα hball hfiber N y
  rwa [show c / 2 / (2 * (2 : ℝ) ^ α) = c / (4 * (2 : ℝ) ^ α) by ring] at h

end ManyBody

end GraphChannelWeightedRow
