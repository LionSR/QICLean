/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.StateTransfer
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.PSeries
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Dynamics with independent weak bonds

Bound the lower tail of the sum of capped reciprocal strengths by an exponential
moment. The resulting delay holds almost surely on all sufficiently long intervals
in a polynomially growing region, simultaneously for every admissible control.
Independent bonds may have different laws. Under a common linear lower bound on
the distribution functions near zero, the delay grows at least as m log m.

## Main results

* `ManyBody.WeakLink.prob_not_signalBound` controls the best signal at finite distance
  through a truncated mean, without a common law for the strengths.
* `ManyBody.WeakLink.ae_uniform_of_capped_mean` allows arbitrary length-dependent caps.
* `ManyBody.WeakLink.IndependentWeakBonds.ae_stretched_signal` gives a stretched
  exponential error up to a constant times m log m for distance m-1.
* `ManyBody.WeakLink.ae_no_ballistic_iid` excludes every ballistic subsequence if the
  reciprocal of the positive bond strength has infinite mean.
* `ManyBody.WeakLink.ae_slow_subsequence` gives arbitrarily delayed prefixes
  for nonintegrable subadditive costs of the reciprocal strength.
* `ManyBody.WeakLink.ae_signal_iff_integrable_cost` characterizes propagation to every
  sufficiently distant endpoint with a linear budget in any such cost.
* `ManyBody.WeakLink.ae_ballistic_iff_integrable` characterizes ballistic propagation
  for independent and identically distributed positive bond strengths.

## References

* C. L. Baldwin, A. Ehrenberg, A. Y. Guo and A. V. Gorshkov, *Disordered Lieb-Robinson
  bounds in one dimension*, arXiv:2208.05509, Section II and the question after (78).
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace ManyBody.WeakLink

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J : ℕ → Ω → ℝ}

/-- Independent nonnegative bond strengths with a uniform lower bound on their
distribution functions near zero. The laws may differ and need not have densities. -/
structure IndependentWeakBonds (μ : Measure Ω) (J : ℕ → Ω → ℝ) (c δ : ℝ) : Prop where
  /-- The bonds are independent. -/
  indep : iIndepFun J μ
  /-- Every bond strength is measurable. -/
  measurable : ∀ i, Measurable (J i)
  /-- Almost surely all bond strengths are nonnegative. -/
  nonneg : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ J i ω
  /-- Positive slope of the lower bound. -/
  slope : 0 < c
  /-- Positive upper limit of the range on which it holds. -/
  scale : 0 < δ
  /-- The probability of a weak bond is at least linear in the threshold. -/
  lower : ∀ i, ∀ u : ℝ, 0 < u → u ≤ δ → c * u ≤ μ.real {ω | J i ω ≤ u}

variable {c δ : ℝ}

universe u v

/-- The same estimate holds for every finite system, time horizon and choice of
controls satisfying the prescribed bond strengths. -/
def UniformBound (J : ℕ → ℝ) (a b : ℕ) (L d : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ}
    {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ},
    IsEvolution p J T U → Bounds p U T a b L d

/-- The normalized operator-norm commutator between columns at the ends of
`[a,b)` is at most `ε` up to time `t`, uniformly over admissible controls. -/
def SignalBound (J : ℕ → ℝ) (a b : ℕ) (t ε : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ}
    {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ},
    IsEvolution p J T U → U 0 = 1 →
    ∀ s ∈ Icc (0 : ℝ) T, s ≤ t → ∀ A B : Matrix (Config X) (Config X) ℂ,
      A ∈ supportedOperators X (left p (a + 1)) →
      B ∈ supportedOperators X (left p (b - 1))ᶜ →
      ‖evolve U A s * B - B * evolve U A s‖ ≤ 2 * ‖A‖ * ‖B‖ * ε

/-- Evaluate a uniform exponential bound at the last permitted time. -/
theorem UniformBound.signal {J : ℕ → ℝ} {a b : ℕ} {L d t ε : ℝ}
    (h : UniformBound.{u, v} J a b L d) (hL : 0 < L) (hε : Real.exp (t / L - d) ≤ ε) :
    SignalBound.{u, v} J a b t ε := by
  intro V _ _ X _ _ p U T hu h0 s hs hst A B hA hB
  refine ((h hu).comm_le hu h0 hs hA hB).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_trans (by gcongr) hε

/-- The reciprocal strength capped at `M`. For a broken bond this is `M`. -/
noncomputable def bondCost (M j : ℝ) := (max M⁻¹ j)⁻¹

variable {M B : ℝ}

private theorem cost_bounds (hM : 0 < M) (j : ℝ) :
    0 ≤ bondCost M j ∧ bondCost M j ≤ M ∧ j * bondCost M j ≤ 1 := by
  have ha : 0 < max M⁻¹ j := lt_max_of_lt_left (by positivity)
  exact ⟨(inv_pos.mpr ha).le, inv_le_of_inv_le₀ hM (le_max_left _ _),
    mul_inv_le_one_of_le₀ (le_max_right _ _) ha.le⟩

private theorem measurable_cost (M : ℝ) : Measurable (bondCost M) :=
  (measurable_const.max measurable_id).inv

private theorem integrable_cost {f : Ω → ℝ} (hf : Measurable f) (hM : 0 < M) :
    Integrable (fun ω ↦ bondCost M (f ω)) μ := by
  refine Integrable.of_bound ((measurable_cost M).comp hf).aestronglyMeasurable M ?_
  filter_upwards with ω
  obtain ⟨ha, hb, _⟩ := cost_bounds hM (f ω)
  exact (Real.norm_of_nonneg ha).trans_le hb

private theorem exp_neg_le_linear {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans (b := (1 - x / 2) * (x + 1)) ?_
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]

private theorem integral_exp_cost {f : Ω → ℝ} (hf : Measurable f) (hM : 0 < M)
    (hb : B ≤ ∫ ω, bondCost M (f ω) ∂μ) :
    (∫ ω, Real.exp (-(bondCost M (f ω) / M)) ∂μ) ≤ Real.exp (-(B / M) / 2) := by
  let Y (ω : Ω) := bondCost M (f ω) / M
  have hY : Integrable Y μ := (integrable_cost hf hM).div_const M
  have hn (ω : Ω) : 0 ≤ Y ω := div_nonneg (cost_bounds hM (f ω)).1 hM.le
  have h1 (ω : Ω) : Y ω ≤ 1 := (div_le_one hM).mpr (cost_bounds hM (f ω)).2.1
  have he : Integrable (fun ω ↦ Real.exp (-Y ω)) μ := by
    have hm : Measurable Y := ((measurable_cost M).comp hf).div_const M
    refine Integrable.of_bound hm.neg.exp.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hn ω)
  have hi := integral_mono he ((integrable_const (1 : ℝ)).sub (hY.div_const 2))
    (fun ω ↦ exp_neg_le_linear (hn ω) (h1 ω))
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (integrable_const _) (hY.div_const _), integral_const, probReal_univ,
    one_smul, integral_div] at hi
  unfold Y at hi
  rw [integral_div] at hi
  exact hi.trans (by linarith only [div_le_div_of_nonneg_right hb hM.le,
    Real.add_one_le_exp (-(B / M) / 2)])

private theorem integral_exp_sum_cost (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hM : 0 < M) (hb : ∀ i, B ≤ ∫ ω, bondCost M (J i ω) ∂μ) (S : Finset ℕ) :
    (∫ ω, Real.exp (-((∑ i ∈ S, bondCost M (J i ω)) / M)) ∂μ) ≤
      Real.exp (-(S.card * B) / (2 * M)) := by
  let f (x : ℝ) := Real.exp (-(bondCost M x / M))
  have hf : Measurable f := ((measurable_cost M).div_const M).neg.exp
  have hprod : (∫ ω, ∏ i ∈ S, f (J i ω) ∂μ) = ∏ i ∈ S, ∫ ω, f (J i ω) ∂μ := by
    have hS := iIndepFun.precomp (g := fun i : S ↦ i.val) Subtype.val_injective hi
    have h := hS.integral_fun_prod_comp (f := fun _ ↦ f)
      (fun i ↦ (hm i).aemeasurable) (fun _ ↦ hf.aestronglyMeasurable)
    have e₁ (ω : Ω) : ∏ i : S, f (J i ω) = ∏ i ∈ S, f (J i ω) :=
      Finset.prod_coe_sort S (fun i ↦ f (J i ω))
    have e₂ : (∏ i : S, ∫ ω, f (J i ω) ∂μ) = ∏ i ∈ S, ∫ ω, f (J i ω) ∂μ :=
      Finset.prod_coe_sort S (fun i ↦ ∫ ω, f (J i ω) ∂μ)
    simpa only [e₁, e₂] using h
  simp_rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine hprod.trans_le ?_
  calc
    _ ≤ ∏ _i ∈ S, Real.exp (-(B / M) / 2) := Finset.prod_le_prod₀
      (fun _ _ ↦ integral_nonneg (fun _ ↦ (Real.exp_pos _).le))
      (fun i _ ↦ integral_exp_cost (hm i) hM (hb i))
    _ = _ := by rw [Finset.prod_const, ← Real.exp_natCast_mul]; congr 1; ring

private theorem integrable_exp_sum_cost (hm : ∀ i, Measurable (J i)) (hM : 0 < M)
    (S : Finset ℕ) :
    Integrable (fun ω ↦ Real.exp (-((∑ i ∈ S, bondCost M (J i ω)) / M))) μ := by
  have hC : Measurable (fun ω ↦ ∑ i ∈ S, bondCost M (J i ω)) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ (measurable_cost M).comp (hm i))
  refine Integrable.of_bound (hC.div_const M).neg.exp.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun _ _ ↦ (cost_bounds hM _).1) hM.le)

/-- Finite-distance tail bound on the best signal achievable by any control.
The cap and the lower bound on its mean may be chosen separately for each
distance and time. No measurability of a protocol selection is assumed. -/
theorem prob_not_signalBound (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hj : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ J i ω) (hM : 0 < M)
    (hb : ∀ i, B ≤ ∫ ω, bondCost M (J i ω) ∂μ)
    (a n : ℕ) (t : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    ε * μ.real {ω | ¬SignalBound.{u, v} (fun i ↦ J i ω) a (a + n + 1) t ε} ≤
      Real.exp ((16 * Real.exp 1 * t - n * B / 2) / M) := by
  let S := Finset.Ioo a (a + n + 1)
  let F (ω : Ω) := Real.exp (-((∑ i ∈ S, bondCost M (J i ω)) / M))
  let c := Real.exp (16 * Real.exp 1 * t / M)
  have hc : 0 < c := Real.exp_pos _
  have hsub : {ω | ¬SignalBound.{u, v} (fun i ↦ J i ω) a (a + n + 1) t ε} ≤ᵐ[μ]
      {ω | ε ≤ c * F ω} := by
    filter_upwards [hj] with ω hω hbad
    by_contra! hs
    apply hbad
    apply UniformBound.signal (L := M / (16 * Real.exp 1))
      (d := (∑ i ∈ S, bondCost M (J i ω)) / M)
    · intro V _ _ X _ _ p U T hu
      have h := bounds_of_costs (a := a) (b := a + n + 1) hu hω zero_le_one hM
        (w := fun i ↦ bondCost M (J i ω)) (fun i _ ↦ cost_bounds hM _)
      rw [one_mul] at h
      exact h
    · positivity
    · unfold c F at hs
      rw [← Real.exp_add, ← sub_eq_add_neg, mul_comm (16 * Real.exp 1) t] at hs
      rw [div_div_eq_mul_div]
      exact hs.le
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hf : Integrable (fun ω ↦ c * F ω) μ := (integrable_exp_sum_cost hm hM S).const_mul c
  refine (mul_le_mul_of_nonneg_left hle he).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (f := fun ω ↦ c * F ω) ?_ hf _).trans ?_
  · filter_upwards with ω
    exact mul_nonneg hc.le (Real.exp_pos _).le
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_exp_sum_cost hi hm hM hb S) hc.le).trans_eq ?_
  have hcard : S.card = n := by unfold S; rw [Nat.card_Ioo]; omega
  unfold c
  rw [← Real.exp_add, hcard]
  congr 1
  ring

/-- A lower-tail estimate for the total capped reciprocal strength. A uniform
bound on the first moments suffices, even for different bond laws. -/
theorem prob_low_bondCost (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hM : 0 < M) (hb : ∀ i, B ≤ ∫ ω, bondCost M (J i ω) ∂μ) (S : Finset ℕ) :
    μ.real {ω | (∑ i ∈ S, bondCost M (J i ω)) < S.card * B / 4} ≤
      Real.exp (-(S.card * B) / (4 * M)) := by
  let C (ω : Ω) := ∑ i ∈ S, bondCost M (J i ω)
  let f (ω : Ω) := Real.exp (-(C ω / M))
  let x := -(S.card * B) / (4 * M)
  have hf : Integrable f μ := integrable_exp_sum_cost hm hM S
  have hsub : {ω | C ω < S.card * B / 4} ⊆ {ω | Real.exp x ≤ f ω} := by
    intro ω hω
    change C ω < _ at hω
    change Real.exp x ≤ Real.exp _
    rw [Real.exp_le_exp]
    unfold x
    field_simp
    linarith only [hω]
  refine (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans ?_
  change _ ≤ Real.exp x
  apply le_of_mul_le_mul_left _ (Real.exp_pos x)
  rw [← Real.exp_add, show x + x = -(S.card * B) / (2 * M) by unfold x; ring]
  refine (mul_meas_ge_le_integral_of_nonneg (f := f) ?_ hf _).trans
    (integral_exp_sum_cost hi hm hM hb S)
  filter_upwards with ω
  exact (Real.exp_pos _).le

private theorem prob_short_interval (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hM : 0 < M) (hB : 0 ≤ B) (hb : ∀ i, B ≤ ∫ ω, bondCost M (J i ω) ∂μ)
    {m : ℕ} (hm' : 2 ≤ m) (a : ℕ) :
    μ.real {ω | (∑ i ∈ Finset.Ioo a (a + m), bondCost M (J i ω)) < m * B / 8} ≤
      Real.exp (-(m * B) / (8 * M)) := by
  let S := Finset.Ioo a (a + m)
  have hcard : (m : ℝ) ≤ 2 * S.card := by
    have h : m ≤ 2 * S.card := by rw [show S = Finset.Ioo a (a + m) by rfl, Nat.card_Ioo]; omega
    exact_mod_cast h
  have hc := mul_le_mul_of_nonneg_right hcard hB
  refine le_trans (measureReal_mono (μ := μ) ?_ (measure_ne_top μ _))
    ((prob_low_bondCost hi hm hM hb S).trans ?_)
  · have hle : m * B / 8 ≤ S.card * B / 4 := by linarith only [hc]
    exact fun _ hw ↦ lt_of_lt_of_le hw hle
  rw [Real.exp_le_exp]
  field_simp
  linarith only [hc]

private def shortIntervals (J : ℕ → Ω → ℝ) (M B : ℕ → ℝ) (q m : ℕ) : Set Ω :=
  ⋃ a ∈ Finset.range (m ^ q),
    {ω | (∑ i ∈ Finset.Ioo a (a + m), bondCost (M m) (J i ω)) < m * B m / 8}

private theorem prob_shortIntervals (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    {M B : ℕ → ℝ} {m q : ℕ} (hm' : 2 ≤ m) (hM : 0 < M m) (hB : 0 ≤ B m)
    (hb : ∀ i, B m ≤ ∫ ω, bondCost (M m) (J i ω) ∂μ)
    (hg : (q + 2 : ℝ) * Real.log m ≤ m * B m / (8 * M m)) :
    μ.real (shortIntervals J M B q m) ≤ ((m : ℝ) ^ 2)⁻¹ := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have he : Real.exp (-(m * B m) / (8 * M m)) ≤ ((m : ℝ) ^ (q + 2))⁻¹ := by
    rw [neg_div, Real.exp_neg]
    apply inv_anti₀ (by positivity)
    rw [← Real.exp_log hp, ← Real.exp_natCast_mul, Real.exp_log hp, Real.exp_le_exp]
    push_cast
    exact hg
  unfold shortIntervals
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ Finset.range (m ^ q), ((m : ℝ) ^ (q + 2))⁻¹ :=
      Finset.sum_le_sum fun a _ ↦ (prob_short_interval hi hm hM hB hb hm' a).trans he
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, pow_add]
      field_simp

/-- A uniform quenched Lieb–Robinson bound from truncated reciprocal moments.
The cap `M m` and common lower bound `B m` on the means can depend on the length.
The last hypothesis makes all exceptional interval probabilities summable. -/
theorem ae_uniform_of_capped_mean (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hj : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ J i ω) (q : ℕ) {M B : ℕ → ℝ}
    (hh : ∀ᶠ m in atTop, 0 < M m ∧ 0 ≤ B m ∧
      (∀ i, B m ≤ ∫ ω, bondCost (M m) (J i ω) ∂μ) ∧
      (q + 2 : ℝ) * Real.log m ≤ m * B m / (8 * M m)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      UniformBound.{u, v} (fun i ↦ J i ω) a (a + m) (M m / (16 * Real.exp 1))
        (m * B m / (8 * M m)) := by
  let E := shortIntervals J M B q
  have hs : Summable (fun m ↦ μ.real (E m)) := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hh, eventually_ge_atTop 2] with m h h2
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact prob_shortIntervals hi hm h2 h.1 h.2.1 h.2.2.1 h.2.2.2
  have hsum : (∑' m : ℕ, μ (E m)) ≠ ∞ := by
    have he (m : ℕ) : ENNReal.ofReal (μ.real (E m)) = μ (E m) :=
      ofReal_measureReal (measure_ne_top μ _)
    simpa only [he] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum, hj] with ω hw hj'
  filter_upwards [hw, hh, eventually_ge_atTop 2] with m hc h h2 a ha
  have hcost : m * B m / 8 ≤ ∑ i ∈ Finset.Ioo a (a + m), bondCost (M m) (J i ω) :=
    le_of_not_gt fun h' ↦ hc (mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega), h'⟩)
  intro V _ _ X _ _ p U T hu
  apply (bounds_of_costs (a := a) (b := a + m) hu hj' zero_le_one h.1
    (w := fun i ↦ bondCost (M m) (J i ω)) (fun i _ ↦ cost_bounds h.1 _)).mono
  rw [one_mul]
  exact (show m * B m / (8 * M m) = m * B m / 8 / M m by ring).le.trans
    (div_le_div_of_nonneg_right hcost h.1.le)

/-- Evaluate a bound obtained from a capped mean at half its delay. -/
theorem UniformBound.signal_of_capped_mean {J : ℕ → ℝ} {a m : ℕ} (hM : 0 < M)
    (h : UniformBound.{u, v} J a (a + m) (M / (16 * Real.exp 1)) (m * B / (8 * M))) :
    SignalBound.{u, v} J a (a + m) (m * B / (256 * Real.exp 1))
      (Real.exp (-(m * B) / (16 * M))) := by
  apply UniformBound.signal (L := M / (16 * Real.exp 1)) (d := m * B / (8 * M))
  · exact @h
  · positivity
  exact le_of_eq (by congr 1; field_simp; ring)

private theorem integral_bondCost_double {f : Ω → ℝ} (hf : Measurable f) (hM : 0 < M) :
    (∫ ω, bondCost M (f ω) ∂μ) + μ.real {ω | f ω ≤ (2 * M)⁻¹} * M ≤
      ∫ ω, bondCost (2 * M) (f ω) ∂μ := by
  let E := {ω | f ω ≤ (2 * M)⁻¹}
  have hE : MeasurableSet E := measurableSet_le hf measurable_const
  have he := (integrable_const (μ := μ) M).indicator hE
  rw [← smul_eq_mul, ← integral_indicator_const M hE, ← integral_add (integrable_cost hf hM) he]
  refine integral_mono ((integrable_cost hf hM).add he) (integrable_cost hf (by positivity))
    fun ω ↦ ?_
  have hi := inv_anti₀ hM (by linarith : M ≤ 2 * M)
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h]
    change f ω ≤ (2 * M)⁻¹ at h
    simp only [bondCost, max_eq_left h, max_eq_left (h.trans hi), inv_inv]
    linarith
  · rw [indicator_of_notMem h, add_zero]
    exact inv_anti₀ (lt_max_of_lt_left (by positivity : 0 < (2 * M)⁻¹))
      (max_le_max hi le_rfl)

/-- Each doubling of the cap adds at least `c/2` to the mean capped reciprocal.
The estimate only uses the distribution function below `δ`. -/
theorem IndependentWeakBonds.mean_bondCost (h : IndependentWeakBonds μ J c δ) (k i : ℕ) :
    c * k / 2 ≤ ∫ ω, bondCost (2 ^ k / δ) (J i ω) ∂μ := by
  have hd := h.scale
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_div]
    exact integral_nonneg fun ω ↦ (cost_bounds (by positivity) _).1
  | succ k ih =>
    let M := (2 : ℝ) ^ k / δ
    have hM : 0 < M := by unfold M; positivity
    have hM' : (2 * M)⁻¹ ≤ δ := by
      apply inv_le_of_inv_le₀ hd
      unfold M
      rw [← mul_div_assoc, ← one_div]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    have hstep : c / 2 ≤ μ.real {ω | J i ω ≤ (2 * M)⁻¹} * M := by
      refine le_trans (b := c * (2 * M)⁻¹ * M) (le_of_eq (by field_simp))
        (mul_le_mul_of_nonneg_right (h.lower i _ (by positivity) hM') hM.le)
    rw [show (2 : ℝ) ^ (k + 1) / δ = 2 * M by unfold M; rw [pow_succ']; ring,
      Nat.cast_succ, show c * (k + 1 : ℝ) / 2 = c * k / 2 + c / 2 by ring]
    exact (add_le_add ih hstep).trans (integral_bondCost_double (h.measurable i) hM)

private theorem bondCost_mono {L : ℝ} (hM : 0 < M) (h : M ≤ L) (j : ℝ) :
    bondCost M j ≤ bondCost L j :=
  inv_anti₀ (lt_max_of_lt_left (inv_pos.mpr (hM.trans_le h))) (max_le_max (inv_anti₀ hM h) le_rfl)

private theorem IndependentWeakBonds.mean_power_cost (h : IndependentWeakBonds μ J c δ)
    {m : ℕ} {ε : ℝ} (hm : (0 : ℝ) < m) (hx : 2 * Real.log 2 ≤ Real.log m * ε) (i : ℕ) :
    c * ε / (4 * Real.log 2) * Real.log m ≤
      ∫ ω, bondCost ((m : ℝ) ^ ε / δ) (J i ω) ∂μ := by
  have hd := h.scale
  have hc := h.slope
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let x := Real.log m * ε / Real.log 2
  let k := ⌊x⌋₊
  have hx' : 2 ≤ x := (le_div_iff₀ h2).mpr hx
  have hk : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hk' : x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : (2 : ℝ) ^ k ≤ (m : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hm, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k),
      Real.log_pow, Real.exp_le_exp]
    exact (le_div_iff₀ h2).mp hk
  refine le_trans (b := c * k / 2) ?_ ((h.mean_bondCost k i).trans ?_)
  · calc
      _ = c * x / 4 := by unfold x; ring
      _ ≤ _ := by
        have h' : x ≤ 2 * k := by linarith
        linarith only [mul_le_mul_of_nonneg_left h' hc.le]
  · exact integral_mono (integrable_cost (h.measurable i) (by positivity))
      (integrable_cost (h.measurable i) (by positivity))
      fun _ ↦ bondCost_mono (by positivity) (div_le_div_of_nonneg_right hpow hd.le) _

private theorem large_power {ε : ℝ} (he : ε < 1) (b : ℝ) :
    ∀ᶠ m : ℕ in atTop, b ≤ (m : ℝ) ^ (1 - ε) :=
  ((tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop b)

private theorem large_log : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A delay of order `m log m` on every sufficiently long interval. Choosing any
`0 < ε < 1` gives an exponent of order `m^(1-ε) log m` outside the front.
The same realization works simultaneously over a polynomially growing region. -/
theorem IndependentWeakBonds.ae_logarithmic (h : IndependentWeakBonds μ J c δ)
    (q : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      UniformBound.{u, v} (fun i ↦ J i ω) a (a + m)
        ((m : ℝ) ^ ε / (16 * δ * Real.exp 1))
        (c * δ * ε / (32 * Real.log 2) * (m : ℝ) ^ (1 - ε) * Real.log m) := by
  have hd := h.scale
  have hc := h.slope
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let M (m : ℕ) := (m : ℝ) ^ ε / δ
  let B (m : ℕ) := c * ε / (4 * Real.log 2) * Real.log m
  let A := c * δ * ε / (32 * Real.log 2)
  have hA : 0 < A := by unfold A; positivity
  have hz (m : ℕ) (hm : (0 : ℝ) < m) :
      m * B m / (8 * M m) = A * (m : ℝ) ^ (1 - ε) * Real.log m := by
    unfold M B A
    rw [Real.rpow_sub hm, Real.rpow_one, ← mul_div_assoc 8, div_div_eq_mul_div]
    ring
  have hh : ∀ᶠ m in atTop, 0 < M m ∧ 0 ≤ B m ∧
      (∀ i, B m ≤ ∫ ω, bondCost (M m) (J i ω) ∂μ) ∧
      (q + 2 : ℝ) * Real.log m ≤ m * B m / (8 * M m) := by
    filter_upwards [large_power he' ((q + 2 : ℝ) / A),
      large_log.eventually (eventually_ge_atTop (2 * Real.log 2 / ε)),
      eventually_ge_atTop 1] with m hm hl hp
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hp
    have hp' : (0 : ℝ) < m := by linarith
    have hlog := Real.log_nonneg hm'
    refine ⟨by unfold M; positivity, by unfold B; positivity,
      h.mean_power_cost hp' ((div_le_iff₀ he).mp hl), ?_⟩
    rw [hz m hp', mul_comm A]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp hm) hlog
  filter_upwards [ae_uniform_of_capped_mean h.indep h.measurable h.nonneg q hh] with ω hw
  filter_upwards [hw, eventually_gt_atTop 0] with m h' hp a ha
  have hp' : (0 : ℝ) < m := by exact_mod_cast hp
  rw [show (m : ℝ) ^ ε / (16 * δ * Real.exp 1) = M m / (16 * Real.exp 1) by unfold M; ring,
    ← hz m hp']
  exact @h' a ha

/-- A uniform signal bound persists at shorter times and with larger error. -/
theorem SignalBound.mono {J : ℕ → ℝ} {a b : ℕ} {t t' ε ε' : ℝ}
    (h : SignalBound.{u, v} J a b t ε) (ht : t' ≤ t) (hε : ε ≤ ε') :
    SignalBound.{u, v} J a b t' ε' := by
  intro V _ _ X _ _ p U T hu h0 s hs hst A B hA hB
  exact (h hu h0 s hs (hst.trans ht) A B hA hB).trans
    (mul_le_mul_of_nonneg_left hε (by positivity))

/-- At a fixed positive multiple of the logarithmically delayed time scale, the
error decays at least as a stretched exponential with any chosen power below one. -/
theorem IndependentWeakBonds.ae_stretched_signal (h : IndependentWeakBonds μ J c δ)
    (q : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m)
        (c * ε / (1024 * Real.exp 1 * Real.log 2) * m * Real.log m)
        (Real.exp (-(c * δ * ε / (64 * Real.log 2) * (m : ℝ) ^ (1 - ε) * Real.log m))) := by
  have hd := h.scale
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.ae_logarithmic q he he'] with ω hω
  filter_upwards [hω, eventually_gt_atTop 0] with m hm hp a ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hp
  apply UniformBound.signal (L := (m : ℝ) ^ ε / (16 * δ * Real.exp 1))
    (d := c * δ * ε / (32 * Real.log 2) * (m : ℝ) ^ (1 - ε) * Real.log m)
  · exact @hm a ha
  · positivity
  rw [Real.rpow_sub hm', Real.rpow_one]
  exact le_of_eq (by congr 1; field_simp; ring)

/-- A single positive time constant works for all inverse powers of the distance. -/
theorem IndependentWeakBonds.ae_signal (h : IndependentWeakBonds μ J c δ) (q : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᵐ ω ∂μ, ∀ r : ℕ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (τ * m * Real.log m) ((m : ℝ) ^ r)⁻¹ := by
  have hd := h.scale
  have hc := h.slope
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let ε : ℝ := 1 / 2
  have he : 0 < ε := by norm_num [ε]
  have he' : ε < 1 := by norm_num [ε]
  let A := c * δ * ε / (64 * Real.log 2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨c * ε / (1024 * Real.exp 1 * Real.log 2), by positivity, ?_⟩
  filter_upwards [h.ae_stretched_signal q he he'] with ω hω r
  filter_upwards [hω, large_power he' (r / A), eventually_ge_atTop 1] with m hm hp hn a ha
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hn
  have hm'' : (0 : ℝ) < m := by linarith
  have hle := mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp hp) (Real.log_nonneg hm')
  rw [mul_comm _ A] at hle
  have ht := Real.exp_le_exp.mpr (neg_le_neg hle)
  rw [Real.exp_neg (↑r * Real.log ↑m), Real.exp_natCast_mul, Real.exp_log hm''] at ht
  apply SignalBound.mono (ε := Real.exp (-(A * (m : ℝ) ^ (1 - ε) * Real.log m)))
    (t := c * ε / (1024 * Real.exp 1 * Real.log 2) * m * Real.log m)
  · exact @hm a ha
  · exact le_rfl
  exact ht

private theorem eventually_linear_dominates_log {B M : ℝ} (hB : 0 < B) (hM : 0 < M) (q : ℕ) :
    ∀ᶠ m : ℕ in atTop, (q + 2 : ℝ) * Real.log m ≤ m * B / (8 * M) := by
  have hh := tendsto_natCast_atTop_atTop.eventually
    (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < B / (8 * M * (q + 2 : ℝ))))
  filter_upwards [hh, eventually_ge_atTop 1] with m hm hn
  have hn' : (1 : ℝ) ≤ m := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := by positivity
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (Real.log_nonneg hn'), abs_of_nonneg hm'] at hm
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (q + 2 : ℝ))).trans ?_
  exact le_of_eq (by field_simp)

/-- At each fixed linear time, uniform divergence of the capped means yields
exponential suppression in the distance. The rate can depend on the time slope. -/
theorem ae_exponential_of_divergent_mean (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hj : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ J i ω)
    (hD : ∀ B : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ i, B ≤ ∫ ω, bondCost M (J i ω) ∂μ)
    (q : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (C * m) (Real.exp (-(ρ * m))) := by
  let B := 256 * Real.exp 1 * C
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨M, hM, hmean⟩ := hD B
  refine ⟨B / (16 * M), by positivity, ?_⟩
  have h := ae_uniform_of_capped_mean hi hm hj q (M := fun _ ↦ M) (B := fun _ ↦ B)
    ((eventually_linear_dominates_log hB hM q).mono fun _ h ↦ ⟨hM, hB.le, hmean, h⟩)
  filter_upwards [h] with ω hw
  filter_upwards [hw] with m hw' a ha
  rw [show C * m = m * B / (256 * Real.exp 1) by unfold B; field_simp,
    show -(B / (16 * M) * m) = -(m * B) / (16 * M) by ring]
  apply UniformBound.signal_of_capped_mean hM
  exact @hw' a ha

/-- A single probability-one set rules out every ballistic subsequence, even if
the time slope and the controls are chosen after observing the strengths. -/
theorem ae_no_ballistic_of_divergent_mean (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hj : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ J i ω)
    (hD : ∀ B : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ i, B ≤ ∫ ω, bondCost M (J i ω) ∂μ)
    (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (C * m) (Real.exp (-(ρ * m))) := by
  have h : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) ((n + 1 : ℝ) * m) (Real.exp (-(ρ * m))) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    obtain ⟨ρ, hr, hw⟩ := ae_exponential_of_divergent_mean hi hm hj hD q
      (by positivity : 0 < (n + 1 : ℝ))
    filter_upwards [hw] with ω hω
    exact ⟨ρ, hr, hω⟩
  filter_upwards [h] with ω hw C
  obtain ⟨n, hn⟩ := exists_nat_ge C
  obtain ⟨ρ, hr, hn'⟩ := hw n
  refine ⟨ρ, hr, ?_⟩
  filter_upwards [hn'] with m hm' a ha
  apply SignalBound.mono (t := (n + 1 : ℝ) * m) (ε := Real.exp (-(ρ * m)))
  · exact @hm' a ha
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_rfl

/-- In the critical weak-bond regime the suppression at every linear time is
exponential in the distance. This applies to every sufficiently large length. -/
theorem IndependentWeakBonds.ae_no_ballistic (h : IndependentWeakBonds μ J c δ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (C * m) (Real.exp (-(ρ * m))) := by
  apply ae_no_ballistic_of_divergent_mean h.indep h.measurable h.nonneg _ q
  intro B
  have hc := h.slope
  have hd := h.scale
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * B / c)
  refine ⟨2 ^ k / δ, by positivity, fun i ↦ le_trans ?_ (h.mean_bondCost k i)⟩
  linarith [(div_le_iff₀ hc).mp hk]

/-- Infinite mean reciprocal strength is enough. No power-law assumption on the
distribution function is needed. -/
theorem ae_no_ballistic_iid (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hid : ∀ i, IdentDistrib (J i) (J 0) μ μ) (hj : ∀ᵐ ω ∂μ, ∀ i, 0 < J i ω)
    (hf : ¬Integrable (fun ω ↦ (J 0 ω)⁻¹) μ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (C * m) (Real.exp (-(ρ * m))) := by
  apply ae_no_ballistic_of_divergent_mean hi hm (hj.mono fun ω hω i ↦ (hω i).le) _ q
  intro B
  suffices ∃ M : ℝ, 0 < M ∧ B ≤ ∫ ω, bondCost M (J 0 ω) ∂μ by
    obtain ⟨M, hM, h⟩ := this
    exact ⟨M, hM, fun i ↦ h.trans_eq ((hid i).comp (measurable_cost M)).integral_eq.symm⟩
  by_contra! h
  let F (n : ℕ) (ω : Ω) := bondCost (n + 1) (J 0 ω)
  have hc : ∀ᵐ ω ∂μ, liminf (fun n ↦ ‖F n ω‖ₑ) atTop = ‖(J 0 ω)⁻¹‖ₑ := by
    filter_upwards [hj] with ω hw
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((J 0 ω)⁻¹))]
      with n hn
    have hn' : ((n : ℝ) + 1)⁻¹ ≤ J 0 ω :=
      inv_le_of_inv_le₀ (hw 0) (by linarith)
    simp only [F, bondCost, max_eq_right hn']
  apply hf
  refine ⟨(hm 0).inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, ← lintegral_congr_ae hc]
  refine lt_of_le_of_lt (lintegral_liminf_le (fun n ↦ ?_))
    (lt_of_le_of_lt (liminf_le_of_frequently_le' ?_) (ENNReal.ofReal_lt_top (r := B)))
  · exact ((measurable_cost _).comp (hm 0)).eNorm
  refine Frequently.of_forall fun n ↦ ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF (ω : Ω) : 0 ≤ F n ω := (cost_bounds hn _).1
  simp only [Real.eNorm_of_nonneg (hF _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cost (hm 0) hn) (Eventually.of_forall hF)]
  exact ENNReal.ofReal_le_ofReal (h _ hn).le

/-- A uniform signal bound with error strictly below one must end before
the sequential swap protocol finishes. A finite chain of qubits suffices to test it. -/
theorem SignalBound.lt_swapTime {J : ℕ → ℝ} {a b : ℕ} {t ε : ℝ}
    (h : SignalBound.{0, 0} J a b t ε) (hab : a < b) (hε : ε < 1)
    (hJ : ∀ i, 0 ≤ J i) (hj : ∀ i ∈ Finset.Ioc a (b - 1), 0 < J i) :
    t < swapTime J a (b - 1) := by
  by_contra! ht
  let v : ℕ → Fin b := fun i ↦ ⟨min i (b - 1), by omega⟩
  have hv (i : ℕ) (hi : i ∈ Finset.Icc a (b - 1)) : (v i).val = i :=
    min_eq_left (Finset.mem_Icc.mp hi).2
  have hab' : a ≤ b - 1 := by omega
  obtain ⟨U, A, B, hu, h0, hA, hB, hna, hnb, he⟩ :=
    exists_maximal_signal (p := Fin.val) v hab' hv hJ hj
  have hleft : ({v a} : Finset (Fin b)) ⊆ left Fin.val (a + 1) := by
    rw [Finset.singleton_subset_iff]
    simp [left, hv a (Finset.mem_Icc.mpr ⟨le_rfl, hab'⟩)]
  have hright : ({v (b - 1)} : Finset (Fin b)) ⊆ (left Fin.val (b - 1))ᶜ := by
    rw [Finset.singleton_subset_iff]
    simp [left, hv (b - 1) (Finset.mem_Icc.mpr ⟨hab', le_rfl⟩)]
    omega
  have hc := h hu h0 _ ⟨swapTime_nonneg hJ, le_rfl⟩ ht A B
    (supportedOperators_mono hleft hA) (supportedOperators_mono hright hB)
  rw [he, hna, hnb] at hc
  linarith

omit [IsProbabilityMeasure μ] in
/-- The almost sure time per site of sequential swaps for integrable reciprocal strengths. -/
theorem ae_tendsto_swapTime_div (hi : iIndepFun J μ)
    (hid : ∀ i, IdentDistrib (J i) (J 0) μ μ) (hf : Integrable (fun ω ↦ (J 0 ω)⁻¹) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ swapTime (fun i ↦ J i ω) 0 (m - 1) / m)
      atTop (𝓝 (Real.pi / 2 * ∫ ω, (J 0 ω)⁻¹ ∂μ)) := by
  have hI := hi.comp (fun _ x ↦ x⁻¹) (fun _ ↦ measurable_inv)
  have h := strong_law_ae_real (fun i ω ↦ (J i ω)⁻¹) hf (fun _ _ hij ↦ hI.indepFun hij)
    (fun i ↦ (hid i).comp measurable_inv)
  filter_upwards [h] with ω hw
  have h0 : Tendsto (fun m : ℕ ↦ (J 0 ω)⁻¹ / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := (hw.sub h0).const_mul (Real.pi / 2)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have he : Finset.range m = insert 0 (Finset.Ioc 0 (m - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  simp only [he, Finset.sum_insert (by simp : 0 ∉ Finset.Ioc 0 (m - 1)), swapTime]
  ring

/-- Almost surely, a constant-size signal along any unbounded sequence of distances
in linear time is possible exactly when the reciprocal strength is integrable.
In the finite-mean case sequential swaps in fact work at every sufficiently large distance. -/
theorem ae_ballistic_iff_integrable (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hid : ∀ i, IdentDistrib (J i) (J 0) μ μ) (hj : ∀ᵐ ω ∂μ, ∀ i, 0 < J i ω) :
    ∀ᵐ ω ∂μ, (∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ m : ℕ in atTop,
      ¬ SignalBound.{0, 0} (fun i ↦ J i ω) 0 m (C * m) ε) ↔ Integrable (fun ω ↦ (J 0 ω)⁻¹) μ := by
  by_cases hf : Integrable (fun ω ↦ (J 0 ω)⁻¹) μ
  · filter_upwards [ae_tendsto_swapTime_div hi hid hf, hj] with ω hw hj'
    refine iff_of_true ?_ hf
    let K := Real.pi / 2 * ∫ ω, (J 0 ω)⁻¹ ∂μ
    refine ⟨max 1 (K + 1), lt_max_of_lt_left zero_lt_one, 1 / 2, by norm_num, ?_⟩
    have hC : K < max 1 (K + 1) := lt_max_of_lt_right (by linarith)
    apply Eventually.frequently
    filter_upwards [hw.eventually_lt_const hC, eventually_gt_atTop 0] with m hm' hp h
    have hp' : (0 : ℝ) < m := by exact_mod_cast hp
    have hlt := SignalBound.lt_swapTime h hp (by norm_num) (fun i ↦ (hj' i).le) (fun i _ ↦ hj' i)
    exact (not_lt_of_ge hlt.le) ((div_lt_iff₀ hp').mp hm')
  have h := ae_no_ballistic_iid.{0, 0} hi hm hid hj hf 1
  filter_upwards [h] with ω hw
  refine iff_of_false ?_ hf
  rintro ⟨C, _, ε, he, hbad⟩
  obtain ⟨ρ, hr, hρ⟩ := hw C
  have hl : Tendsto (fun m : ℕ ↦ Real.exp (-(ρ * m))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop)
  obtain ⟨m, hbad', hm', he'⟩ := (hbad.and_eventually (hρ.and (hl.eventually_lt_const he))).exists
  apply hbad'
  apply SignalBound.mono (t := C * m) (ε := Real.exp (-(ρ * m)))
  · simpa only [zero_add] using! @hm' 0 (by simp)
  · exact le_rfl
  exact he'.le

omit [IsProbabilityMeasure μ] in
private theorem tsum_tail_eq_top {X : Ω → ℝ} (hm : Measurable X)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hf : ¬ Integrable X μ) {L : ℝ} (hl : 0 < L) :
    (∑' n : ℕ, μ {ω | n * L < X ω}) = ∞ := by
  let A (n : ℕ) := {ω | n * L < X ω}
  have ha (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const hm
  let F (ω : Ω) := ∑' n, (A n).indicator (1 : Ω → ℝ≥0∞) ω
  have hi (n : ℕ) : Measurable ((A n).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_one.indicator (ha n)
  have hmF : Measurable F := Measurable.tsum hi
  by_contra h
  have hF : (∫⁻ ω, F ω ∂μ) ≠ ∞ := by
    unfold F
    rw [lintegral_tsum fun n ↦ (hi n).aemeasurable]
    simp_rw [lintegral_indicator_one (ha _)]
    exact h
  apply hf
  refine ((integrable_toReal_of_lintegral_ne_top hmF.aemeasurable hF).mul_const L).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [hx, ae_lt_top hmF hF] with ω hω ht
  rw [Real.norm_of_nonneg hω]
  let k := ⌈X ω / L⌉₊
  have hc : (k : ℝ≥0∞) ≤ F ω := by
    have he : (∑ n ∈ Finset.range k, (A n).indicator (1 : Ω → ℝ≥0∞) ω) =
        (∑ _ ∈ Finset.range k, (1 : ℝ≥0∞)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hw : ω ∈ A n := (lt_div_iff₀ hl).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hn))
      exact Set.indicator_of_mem hw _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at he
    exact he.ge.trans (sum_le_tsum (f := fun n ↦ (A n).indicator 1 ω) _)
  rw [← div_le_iff₀ hl]
  exact (Nat.le_ceil _).trans ((ENNReal.toReal_natCast k).ge.trans
    (ENNReal.toReal_mono ht.ne hc))

private theorem ae_exceeds_linear {X : ℕ → Ω → ℝ} (hi : iIndepFun X μ)
    (hm : ∀ n, Measurable (X n)) (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) (hf : ¬ Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, ∀ L : ℝ, ∃ᶠ n : ℕ in atTop, n * L < X n ω := by
  have hh (L : ℕ) : ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, n * (L + 1 : ℝ) < X n ω := by
    let A (n : ℕ) := X n ⁻¹' Ioi (n * (L + 1 : ℝ))
    have ha (n : ℕ) : MeasurableSet (A n) := hm n measurableSet_Ioi
    have hai : iIndepSet A μ := by
      rw [iIndepSet_iff_meas_biInter ha]
      exact fun s ↦ iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi s
        (sets := fun n ↦ Ioi (n * (L + 1 : ℝ))) (fun _ _ ↦ measurableSet_Ioi)
    have ht : (∑' n, μ (A n)) = ∞ := by
      unfold A
      simp_rw [(hid _).measure_mem_eq measurableSet_Ioi]
      exact tsum_tail_eq_top (hm 0) hx hf (by positivity)
    have ha' : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
      (prob_compl_eq_zero_iff (.measurableSet_limsup ha)).mpr (measure_limsup_eq_one ha hai ht)
    exact ha'.mono fun _ h ↦ mem_limsup_iff_frequently_mem.mp h
  filter_upwards [ae_all_iff.mpr hh] with ω hω L
  obtain ⟨n, hn⟩ := exists_nat_gt L
  exact (hω n).mono fun i hi ↦
    (mul_le_mul_of_nonneg_left (by linarith : L ≤ n + (1 : ℝ)) (Nat.cast_nonneg i)).trans_lt hi

variable {g : ℝ → ℝ}

/-- If the cost of crossing just the last cut exceeds the cost budget by a
large enough factor, even a prescribed small signal is impossible. -/
theorem signal_of_last_cost {J : ℕ → ℝ} (hj : ∀ n, 0 < J n) (hg : IsSubadditiveCost g)
    {n N : ℕ} (hn : 0 < n) {ε t : ℝ} (hε : 0 < ε) (hN : 16 * Real.exp 1 ≤ ε * N)
    (hd : N * g t < g (J n)⁻¹) :
    SignalBound.{u, v} J 0 (n + 1) t ε := by
  intro V _ _ X _ _ p U T hu h₀ s hs hst A B hA hB
  have hp := inv_pos.mpr (hj n)
  have hdist : (J n)⁻¹ ≤ ∑ i ∈ Finset.Ioo 0 (n + 1), (J i)⁻¹ :=
    Finset.single_le_sum (f := fun i ↦ (J i)⁻¹) (fun i _ ↦ (inv_pos.mpr (hj i)).le)
      (Finset.mem_Ioo.mpr ⟨hn, Nat.lt_succ_self n⟩)
  have hlt : N * s < (J n)⁻¹ := by
    by_contra! h
    exact hd.not_ge ((hg.mono hp.le (hp.le.trans h) h).trans ((hg.nat_mul_le N hs.1).trans
      (mul_le_mul_of_nonneg_left (hg.mono hs.1 (hs.1.trans hst) hst) (Nat.cast_nonneg N))))
  have hb := hu.comm_mul_sum_inv_le hj h₀ hs hA hB
  have he : 16 * Real.exp 1 * s ≤ ε * (∑ i ∈ Finset.Ioo 0 (n + 1), (J i)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right hN hs.1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlt.le.trans hdist) hε.le
  apply le_of_mul_le_mul_right _ (hp.trans_le hdist)
  rw [mul_assoc (2 * ‖A‖ * ‖B‖) ε]
  exact hb.trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- For any nondecreasing subadditive time cost whose value on a reciprocal
strength has infinite mean, almost surely arbitrarily long prefixes suppress
every prescribed signal at every linear budget in that cost. -/
theorem ae_slow_subsequence (hi : iIndepFun J μ) (hm : ∀ n, Measurable (J n))
    (hid : ∀ n, IdentDistrib (J n) (J 0) μ μ) (hj : ∀ᵐ ω ∂μ, ∀ i, 0 < J i ω)
    (hg : IsSubadditiveCost g) (hf : ¬ Integrable (fun ω ↦ g (J 0 ω)⁻¹) μ) :
    ∀ᵐ ω ∂μ, ∀ K ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ t : ℝ, g t ≤ n * K → SignalBound.{u, v} (fun i ↦ J i ω) 0 (n + 1) t ε := by
  have hgm : Measurable (fun j : ℝ ↦ g j⁻¹) := hg.measurable.comp measurable_inv
  have hh := ae_exceeds_linear (X := fun i ω ↦ g (J i ω)⁻¹)
    (hi.comp (fun _ j ↦ g j⁻¹) (fun _ ↦ hgm)) (fun i ↦ hgm.comp (hm i))
    (fun i ↦ (hid i).comp hgm) (hj.mono fun _ h ↦ hg.nonneg (inv_pos.mpr (h 0)).le) hf
  filter_upwards [hh, hj] with ω hω hp K ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * Real.exp 1 / ε)
  have hN' : 16 * Real.exp 1 ≤ ε * N := by
    rw [mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hN).le
  refine ((hω (N * K)).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨hd, hn⟩ t ht
  refine signal_of_last_cost hp hg hn hε hN' ?_
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)).trans_lt
    ((mul_left_comm (N : ℝ) n K).trans_lt hd)

/-- An almost-sure criterion for an arbitrary nondecreasing subadditive time
cost. With a linear cost budget, a fixed nonzero signal at every sufficiently
large distance is possible exactly for finite mean cost of the reciprocal
strength. For a fractional power this is a moment criterion for polynomial time. -/
theorem ae_signal_iff_integrable_cost (hi : iIndepFun J μ) (hm : ∀ n, Measurable (J n))
    (hid : ∀ n, IdentDistrib (J n) (J 0) μ μ) (hj : ∀ᵐ ω ∂μ, ∀ i, 0 < J i ω)
    (hg : IsSubadditiveCost g) :
    ∀ᵐ ω ∂μ, (∃ K ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∃ t : ℝ,
      g t ≤ n * K ∧ ¬ SignalBound.{0, 0} (fun i ↦ J i ω) 0 (n + 1) t ε) ↔
      Integrable (fun ω ↦ g (J 0 ω)⁻¹) μ := by
  by_cases hf : Integrable (fun ω ↦ g (J 0 ω)⁻¹) μ
  · let X (n : ℕ) (ω : Ω) := g (J n ω)⁻¹
    have hgm : Measurable (fun j : ℝ ↦ g j⁻¹) := hg.measurable.comp measurable_inv
    have hi' : iIndepFun X μ := hi.comp (fun _ j ↦ g j⁻¹) (fun _ ↦ hgm)
    have hl := strong_law_ae_real X hf (fun _ _ h ↦ hi'.indepFun h)
      (fun n ↦ (hid n).comp hgm)
    filter_upwards [hl, hj] with ω hω hp
    let C := max 1 ((∫ ω, X 0 ω ∂μ) + 1)
    have hc : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
    have hgt : (∫ ω, X 0 ω ∂μ) < C := lt_max_of_lt_right (by linarith)
    refine iff_of_true ⟨4 * C, 1 / 2, by norm_num, ?_⟩ hf
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hω.eventually_lt_const hgt),
      eventually_gt_atTop 0] with n hn hn'
    refine ⟨swapTime (fun i ↦ J i ω) 0 n, ?_, ?_⟩
    · have hsub : Finset.Ioc 0 n ⊆ Finset.range (n + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hi).2)
      have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ X i ω) hsub
        (fun i _ _ ↦ hg.nonneg (inv_pos.mpr (hp i)).le)
      have hsn : (∑ i ∈ Finset.range (n + 1), X i ω) < C * ↑(n + 1) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(n + 1))).mp hn
      have hx (i : ℕ) : 0 ≤ (J i ω)⁻¹ := (inv_pos.mpr (hp i)).le
      unfold swapTime
      refine (hg.mul_le_two (Finset.sum_nonneg fun i _ ↦ hx i)
        (by positivity) (by linarith [Real.pi_lt_four])).trans ?_
      refine (mul_le_mul_of_nonneg_left ((hg.sum_le _ hx).trans (ht.trans hsn.le))
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      nlinarith
    · intro hs
      have ht := hs.lt_swapTime (Nat.succ_pos _) (by norm_num)
        (fun i ↦ (hp i).le) (fun i _ ↦ hp i)
      exact (lt_irrefl _ ht)
  filter_upwards [ae_slow_subsequence.{0, 0} hi hm hid hj hg hf] with ω hω
  refine iff_of_false ?_ hf
  rintro ⟨K, ε, he, hs⟩
  obtain ⟨n, hd, t, ht, hs'⟩ := ((hω K ε he).and_eventually hs).exists
  exact hs' (hd t ht)

end ManyBody.WeakLink
