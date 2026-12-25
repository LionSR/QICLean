/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.PoissonWord.Omission
public import QICLean.ManyBody.Dynamics.ChannelWord.OmittedAnchorTail
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import QICLean.ManyBody.PoissonWord.SpatialGrowth
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.ManyBody.Dynamics.ChannelWord.ExponentialShells
import QICLean.ManyBody.Dynamics.ChannelWord.ComponentOscillation

/-!
# Spatial omission bounds for physical channel words

The full and retained words are coupled by filtering the same finite Poisson
word. Their expected operator-norm difference has a stretched-exponential
spatial bound, uniform in the graph, event labels, local dimension, spectator
and support. The proof derives the physical oscillation growth from
the effects and their localization tails, and combines it with the
omitted-prefix occupation identity and the graph anchor-tail estimate.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–215, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.

It also contains the following results.

* `ManyBody.norm_localRootChannel_sub_self_le_exp_sum_siteOscillation`,
  `ManyBody.norm_spectatorRootChannel_sub_self_le_exp_of_component_support`: one-event
  errors from channel shells.
-/

@[expose] public section

section GraphChannelEventError

/-!
## One-event errors from channel shells

Summing the localized channel shells bounds the operator-norm error of
a root channel by the physical site oscillations. At a finite radius containing
the anchor component, the localized channel equals the full channel exactly.
The coefficient is the shell coefficient itself, without the extra factor two
needed when bounding a site-oscillation increment.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 101–121 and 188–191, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

set_option autoImplicit false

open QuantumCircuit Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {q : ℕ} {ι Aux : Type*} [Fintype ι] [DecidableEq ι] [NeZero q]
  [Fintype Aux] [DecidableEq Aux]

/-- The finite shell sum controls the localized channel error in
operator norm. Source: area law, `09-amplification.tex`, lines 101–121 and 188–191. -/
theorem norm_localRootChannel_sub_self_le_exp_sum_siteOscillation
    (regions : ℕ → Finset ι) (hregions : Monotone regions)
    {k : Matrix (ι → Fin q) (ι → Fin q) ℂ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1)
    {C c α : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (n : ℕ)
    (hε : ∀ l ≤ n, ‖k - ManyBody.regionExpectation (regions l) k‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    ‖localRootChannel (regions n) k B - B‖ ≤
      ∑ l ∈ Finset.range (n + 1),
        ((2 + 8 * Real.sqrt C * Real.exp (c / 2)) *
          Real.exp (-(c / 2 * (l : ℝ) ^ α))) *
            ∑ z ∈ regions l, siteOscillation q z B := by
  revert hε
  induction n with
  | zero =>
    intro hε
    simpa only [localRootChannelShell, Nat.zero_add, Finset.sum_range_one] using
      norm_localRootChannelShell_le_exp_sum_siteOscillation
        regions hregions hk₀ hk₁ hC hc hα hα₁ 0 hε B
  | succ n ih =>
    intro hε
    have hprev := ih fun l hl => hε l (hl.trans (Nat.le_succ n))
    have hnext := norm_localRootChannelShell_le_exp_sum_siteOscillation
      regions hregions hk₀ hk₁ hC hc hα hα₁ (n + 1) hε B
    change ‖localRootChannel (regions (n + 1)) k B -
      localRootChannel (regions n) k B‖ ≤ _ at hnext
    rw [Finset.sum_range_succ]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (localRootChannel (regions n) k B) _).trans
      ((add_le_add hnext hprev).trans_eq (add_comm _ _))

/-- Once the graph-ball cutoff contains the anchor component, the finite shell
bound controls the full physical event error. Source: area law,
`09-amplification.tex`, lines 135–137 and 188–191. -/
theorem norm_spectatorRootChannel_sub_self_le_exp_of_component_support
    (G : SimpleGraph ι) (a : ι) {k : Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1)
    (hk : k ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (componentFinset G a))
    {C c α : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (n : ℕ) (hn : Finset.univ.sup (G.dist a) ≤ n)
    (hε : ∀ l ≤ n, ‖k - ManyBody.regionExpectation (ManyBody.graphBall G a l) k‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    ‖spectatorRootChannel k B - B‖ ≤
      ∑ l ∈ Finset.range (n + 1),
        ((2 + 8 * Real.sqrt C * Real.exp (c / 2)) *
          Real.exp (-(c / 2 * (l : ℝ) ^ α))) *
            ∑ z ∈ ManyBody.graphBall G a l, siteOscillation q z B := by
  rw [← localRootChannel_graphBall_eq_of_component_support G a hk hn]
  exact norm_localRootChannel_sub_self_le_exp_sum_siteOscillation
    (ManyBody.graphBall G a) (ManyBody.graphBall_mono G a) hk₀ hk₁ hC hc hα hα₁ n hε B

end ManyBody

end GraphChannelEventError

section GraphChannelSpatialOmission

set_option autoImplicit false

open QuantumCircuit Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

/-- The prefactor `2 A₀ L` of the spatial omission bound, with `A₀ = 2 + 8 √C e^{c/2}` and
`L = omittedAnchorTailConstant K μ (c / 2) (c / (4 · 2^α)) α`. Source: area law,
`09-amplification.tex`, lines 139–215. -/
noncomputable def channelOmissionPrefactor (C K μ c α : ℝ) : ℝ :=
  2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)) *
    omittedAnchorTailConstant K μ (c / 2) (c / (4 * (2 : ℝ) ^ α)) α

/-- The time rate `v + 1` of the spatial omission bound, where `v` is the row constant
`channelEventRowConstant C K μ c α`. Source: area law, `09-amplification.tex`,
lines 139–215. -/
noncomputable def channelOmissionRate (C K μ c α : ℝ) : ℝ :=
  channelEventRowConstant C K μ c α + 1

/-- The spatial exponent `γ = min (c / 2) (c / (4 · 2^α)) / 2` of the omission bound.
Source: area law, `09-amplification.tex`, lines 188–215. -/
noncomputable def channelOmissionExponent (c α : ℝ) : ℝ :=
  min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2

/-- The omission prefactor is nonnegative. -/
theorem channelOmissionPrefactor_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (C K c α : ℝ) :
    0 ≤ channelOmissionPrefactor C K μ c α :=
  mul_nonneg (by positivity) (omittedAnchorTailConstant_nonneg hμ _ _ _ _)

/-- The omission rate is positive. -/
theorem channelOmissionRate_pos {μ : ℝ} (hμ : 0 ≤ μ) (C K c α : ℝ) :
    0 < channelOmissionRate C K μ c α :=
  add_pos_of_nonneg_of_pos (channelEventRowConstant_nonneg hμ C K c α) one_pos

/-- The omission exponent is positive. -/
theorem channelOmissionExponent_pos {c : ℝ} (hc : 0 < c) (α : ℝ) :
    0 < channelOmissionExponent c α := by
  unfold channelOmissionExponent
  positivity

/-- **Uniform spatial decay of the omission defect.** For every graph with balls of at most
`K (l + 1)²` sites, every finite family of effects with at most `μ` anchors at
each site and localization tails `C e^{-c l^α}`, every retained predicate, spectator operator `B`
on `S` and time `T`, the operator-norm defect between the full and the retained word is
integrable with expectation at most `D T |S| ‖B‖ e^{v T - γ r^α}`, where
`D = channelOmissionPrefactor C K μ c α`, `v = channelOmissionRate C K μ c α` and
`γ = channelOmissionExponent c α` do not depend on the graph, the family, the observable or the
time. The operator `B` may be non-Hermitian and the finite spectator may be empty. The same
localization constants generate the event shells, the physical oscillation kernel, the growth of
the retained word and the tail of the omitted anchors. Source: area law, `09-amplification.tex`,
lines 139–215. -/
theorem graph_integrable_and_integral_channelWordOmissionDefect_le
    {C K μ c α : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hμ : 0 ≤ μ)
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    {ι κ Aux : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype Aux] [DecidableEq Aux] {q : ℕ} [NeZero q]
    (G : SimpleGraph ι) (a : κ → ι) {k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1)
    (hball : ∀ x l, ((ManyBody.graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2)
    (hfiber : ∀ x, ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ)
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α)))
    (P : κ → Prop) [DecidablePred P] {S : Finset ι}
    {B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ}
    (hB : ∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q) S)
    {r : ℝ} (hr : 0 ≤ r)
    (hfar : ∀ i, ¬ P i → ∀ s ∈ S, ENNReal.ofReal r < (G.edist (a i) s : ℝ≥0∞)) (T : ℝ≥0) :
    Integrable (fun w : PoissonWord.Word κ =>
      channelWordOmissionDefect k P (List.ofFn w.2) B) (PoissonWord.measure κ T) ∧
    (∫ w : PoissonWord.Word κ,
      channelWordOmissionDefect k P (List.ofFn w.2) B ∂PoissonWord.measure κ T) ≤
      channelOmissionPrefactor C K μ c α * T * S.card * ‖B‖ *
        Real.exp (channelOmissionRate C K μ c α * T - channelOmissionExponent c α * r ^ α) := by
  have hv : 0 ≤ channelEventRowConstant C K μ c α := channelEventRowConstant_nonneg hμ C K c α
  have hβ : 0 < c / (4 * (2 : ℝ) ^ α) := by positivity
  have homit := sum_omitted_graphBall_exponentialDistanceProfile_le
    hK hμ (half_pos hc) hβ hα hα₁
  unfold channelOmissionPrefactor channelOmissionRate channelOmissionExponent
  set v := channelEventRowConstant C K μ c α
  set L := omittedAnchorTailConstant K μ (c / 2) (c / (4 * (2 : ℝ) ^ α)) α
  set γ := min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2
  set A₀ := 2 + 8 * Real.sqrt C * Real.exp (c / 2)
  have hA₀ : 0 ≤ A₀ := by positivity
  have hL : 0 ≤ L := omittedAnchorTailConstant_nonneg hμ _ _ _ _
  classical
  let := ManyBody.graphPseudoEMetricSpace G
  let N := Finset.univ.sup fun i ↦ Finset.univ.sup (G.dist (a i))
  let k' (i : {i // P i}) := k i
  let W (u : PoissonWord.Word {i // P i}) := spectatorRootChannelWord k' (List.ofFn u.2) B
  let d (u : PoissonWord.Word {i // P i}) (z : ι) := siteOscillation q z (W u)
  let F (u : PoissonWord.Word {i // P i}) (i : κ) :=
    ‖spectatorRootChannel (k i) (W u) - W u‖
  let p (z : ι) := Metric.exponentialDistanceProfile (S : Set ι)
    (c / (4 * (2 : ℝ) ^ α)) α z
  let E := Finset.univ.filter fun i => ¬ P i
  have hgrowth (t : ℝ≥0) (z : ι) :=
    integrable_and_integral_siteOscillation_le_of_forall_tail
      G (fun i : {i // P i} ↦ a i) (k := k') (fun i => hk₀ i) (fun i => hk₁ i) hC hK hμ hc hα hα₁
      hball (fun x ↦ (Nat.cast_le.mpr (card_anchor_fiber_subtype_le a P x)).trans (hfiber x))
      (fun i => htail i) hB t z
  have hdint (t : ℝ≥0) (z : ι) : Integrable (fun u => d u z)
      (PoissonWord.measure {i // P i} t) := (hgrowth t z).1
  have hdbound (t : ℝ≥0) (z : ι) :
      (∫ u, d u z ∂PoissonWord.measure {i // P i} t) ≤
        Real.exp (v * t) * (2 * ‖B‖) * p z := (hgrowth t z).2.1
  have hevent (t : ℝ≥0) (i : κ) :
      (∫ u, F u i ∂PoissonWord.measure {i // P i} t) ≤
        A₀ * (Real.exp (v * t) * (2 * ‖B‖)) *
          ∑ l ∈ Finset.range (N + 1), Real.exp (-(c / 2) * (l : ℝ) ^ α) *
            ∑ z ∈ ManyBody.graphBall G (a i) l, p z := by
    let w (l : ℕ) := A₀ * Real.exp (-(c / 2 * (l : ℝ) ^ α))
    have hint (l : ℕ) : Integrable (fun u => w l *
        ∑ z ∈ ManyBody.graphBall G (a i) l, d u z) (PoissonWord.measure {i // P i} t) :=
      (integrable_finsetSum _ fun z _ => hdint t z).const_mul (w l)
    calc
      _ ≤ ∫ u, ∑ l ∈ Finset.range (N + 1), w l *
          ∑ z ∈ ManyBody.graphBall G (a i) l, d u z ∂PoissonWord.measure {i // P i} t := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _)
          (integrable_finsetSum _ fun l _ => hint l)
        apply Filter.Eventually.of_forall
        intro u
        exact norm_spectatorRootChannel_sub_self_le_exp_of_component_support
          G (a i) (hk₀ i) (hk₁ i)
          (mem_supportedOperators_component_of_forall_tail G (a i) hc hα (htail i)) hC hc hα hα₁ N
          (Finset.le_sup (f := fun i ↦ Finset.univ.sup (G.dist (a i))) (Finset.mem_univ i))
          (fun l _ ↦ htail i l) (W u)
      _ = ∑ l ∈ Finset.range (N + 1), w l *
          ∑ z ∈ ManyBody.graphBall G (a i) l,
            ∫ u, d u z ∂PoissonWord.measure {i // P i} t := by
        rw [integral_finsetSum _ fun l _ => hint l]
        apply Finset.sum_congr rfl
        intro l _
        rw [integral_const_mul, integral_finsetSum _ fun z _ => hdint t z]
      _ ≤ ∑ l ∈ Finset.range (N + 1), w l *
          ∑ z ∈ ManyBody.graphBall G (a i) l, Real.exp (v * t) * (2 * ‖B‖) * p z := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => hdbound t z) (by dsimp [w]; positivity)
      _ = _ := by
        simp only [w, Finset.mul_sum, neg_mul]
        refine Finset.sum_congr₂ fun l _ z _ ↦ ?_
        ring
  have hspatial : (∑ i ∈ E, ∑ l ∈ Finset.range (N + 1),
      Real.exp (-(c / 2) * (l : ℝ) ^ α) * ∑ z ∈ ManyBody.graphBall G (a i) l, p z) ≤
      L * S.card * Real.exp (-γ * r ^ α) :=
    homit ι κ G a hball hfiber E S N r hr
      (fun i hi => hfar i (Finset.mem_filter.mp hi).2)
  have hsum (s : ℝ) (hs : s ∈ Set.Ioc 0 (T : ℝ)) :
      (∑ i ∈ E, ∫ u, F u i ∂PoissonWord.measure {i // P i} (Real.toNNReal s)) ≤
        (2 * A₀ * L) * S.card * ‖B‖ * Real.exp ((v + 1) * T - γ * r ^ α) := by
    have hexp : Real.exp (v * (Real.toNNReal s : ℝ)) ≤ Real.exp ((v + 1) * T) := by
      rw [Real.toNNReal_of_nonneg hs.1.le]
      have hT : (0 : ℝ) ≤ T := T.coe_nonneg
      refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hs.2 hv).trans ?_)
      rw [add_mul, one_mul]
      linarith
    calc
      _ ≤ ∑ i ∈ E, A₀ * (Real.exp (v * (Real.toNNReal s : ℝ)) * (2 * ‖B‖)) *
          ∑ l ∈ Finset.range (N + 1), Real.exp (-(c / 2) * (l : ℝ) ^ α) *
            ∑ z ∈ ManyBody.graphBall G (a i) l, p z := Finset.sum_le_sum fun i _ => hevent _ i
      _ = A₀ * (Real.exp (v * (Real.toNNReal s : ℝ)) * (2 * ‖B‖)) *
          ∑ i ∈ E, ∑ l ∈ Finset.range (N + 1), Real.exp (-(c / 2) * (l : ℝ) ^ α) *
            ∑ z ∈ ManyBody.graphBall G (a i) l, p z := (Finset.mul_sum _ _ _).symm
      _ ≤ A₀ * (Real.exp (v * (Real.toNNReal s : ℝ)) * (2 * ‖B‖)) *
          (L * S.card * Real.exp (-γ * r ^ α)) :=
        mul_le_mul_of_nonneg_left hspatial (by positivity)
      _ ≤ A₀ * (Real.exp ((v + 1) * T) * (2 * ‖B‖)) *
          (L * S.card * Real.exp (-γ * r ^ α)) := by gcongr
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
  obtain ⟨hi, htime⟩ := integrable_and_integral_channelWordOmissionDefect_le k hk₀ hk₁ P B T
  refine ⟨hi, htime.trans ?_⟩
  change (∫ s : ℝ in Set.Ioc 0 (T : ℝ),
    ∑ i ∈ E, ∫ u, F u i ∂PoissonWord.measure {i // P i} (Real.toNNReal s)) ≤ _
  calc
    _ ≤ ∫ _s : ℝ in Set.Ioc 0 (T : ℝ),
        (2 * A₀ * L) * S.card * ‖B‖ * Real.exp ((v + 1) * T - γ * r ^ α) :=
      setIntegral_mono_of_nonneg
        (fun s _ => Finset.sum_nonneg fun i _ => integral_nonneg fun u => norm_nonneg _)
        hsum (integrable_const _)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul]
      ring

end ManyBody

end GraphChannelSpatialOmission
