/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CriticalDisorder
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Controlled propagation on finite-width random ladders

For positive independent horizontal bonds with a stationary law in each row,
the reciprocal of the sum across a single cut determines whether signals can
propagate ballistically. Switching between rows needs to be possible at bounded
cost only on a positive fraction of independent rungs. The switches that are
actually available on the other rungs can be arbitrary.

Between reliable rungs one can use a single row. The expected cost bound grows
polynomially with the gap length. The probability of the gap is geometric.
A maximal inequality on the space of realizations then controls the total
cost of every prefix by one random multiple of its length. The same
argument applied to a nondecreasing subadditive cost includes both the finite
time and fractional moment criteria.

## Main results

* `IndependentBonds.prob_not_signal` and `IndependentBonds.prob_no_crossing` give
  opposing finite-distance estimates from the same capped reciprocal strength.
* `IndependentBonds.prob_not_crossings` is a maximal inequality for all prefix lengths.
* `IndependentBonds.ae_crossing_iff_integrable_cost` treats subadditive functions of
  time, including fractional powers for sub-ballistic transport.
* `IndependentBonds.ae_no_ballistic` excludes linear times for all controls when the
  reciprocal of the sum has infinite mean.
* `IndependentBonds.ae_linear_crossing` gives actual edge routes with a linear bound
  for every prefix when the mean is finite.
* `IndependentBonds.ae_crossing_iff_integrable` gives the criterion even on subsequences.

## References

* C. L. Baldwin, A. Ehrenberg, A. Y. Guo and A. V. Gorshkov, *Disordered Lieb-Robinson
  bounds in one dimension*, arXiv:2208.05509, discussion following (83).
* D. Ahlberg, *Asymptotics of first-passage percolation on one-dimensional graphs*,
  Advances in Applied Probability 47 (2015), 182–209, in particular Proposition 2.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ManyBody.WeakLink.Ladder

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {θ : Ω → Ω} {δ : ℝ}

private def largeSums (θ : Ω → Ω) (F : Ω → ℝ) (a : ℝ) : Set Ω :=
  {ω | ∃ n : ℕ, n * a < ∑ r ∈ Finset.range n, F (θ^[r] ω)}

private theorem measurableSet_largeSums {F : Ω → ℝ} (hθ : Measurable θ) (hF : Measurable F)
    (a : ℝ) : MeasurableSet (largeSums θ F a) := by
  unfold largeSums
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun r _ ↦ hF.comp (hθ.iterate r))

private theorem prob_largeSums [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hθ : MeasurePreserving θ μ μ) (hF : Integrable F μ) (hn : ∀ ω, 0 ≤ F ω)
    {a : ℝ} (ha : 0 ≤ a) :
    a * μ.real (largeSums θ F a) ≤ ∫ ω, F ω ∂μ := by
  have hsub : largeSums θ F a ⊆
      {ω | (a : EReal) < birkhoffAverageSup θ (fun ω ↦ ‖F ω‖) ω} := by
    rintro ω ⟨n, hn'⟩
    rw [Set.mem_ofPred, birkhoffAverageSup, lt_iSup_iff]
    refine ⟨n, EReal.coe_lt_coe_iff.mpr ?_⟩
    rw [lt_birkhoffAverage_iff_lt_birkhoffSum ha]
    simpa only [birkhoffSum, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sub_pos, Real.norm_of_nonneg (hn _)] using hn'
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) ha).trans ?_
  simpa only [Real.norm_of_nonneg (hn _)] using
    mul_measureReal_lt_birkhoffAverageSup_le_norm μ hθ hF a

private theorem exists_integrable_majorant (F : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (F k)) (hn : ∀ k, 0 ≤ᵐ[μ] F k)
    (hi : ∀ k, Integrable (F k) μ) (hs : Summable fun k ↦ ∫ ω, F k ω ∂μ) :
    ∃ B : Ω → ℝ, Measurable B ∧ Integrable B μ ∧ (∀ ω, 0 ≤ B ω) ∧
      (∀ᵐ ω ∂μ, ∀ k, F k ω ≤ B ω) ∧ (∫ ω, B ω ∂μ) = ∑' k, ∫ ω, F k ω ∂μ := by
  let W := fun ω ↦ ∑' k, ENNReal.ofReal (F k ω)
  have hw : Measurable W := Measurable.tsum fun k ↦ (hm k).ennreal_ofReal
  have he : (∫⁻ ω, W ω ∂μ) = ENNReal.ofReal (∑' k, ∫ ω, F k ω ∂μ) := by
    unfold W
    rw [lintegral_tsum fun k ↦ (hm k).ennreal_ofReal.aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg_of_ae (hn k)) hs]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
  have hf : (∫⁻ ω, W ω ∂μ) ≠ ∞ := he.trans_ne ENNReal.ofReal_ne_top
  refine ⟨_, hw.ennreal_toReal, integrable_toReal_of_lintegral_ne_top hw.aemeasurable hf,
    fun _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
  · filter_upwards [ae_lt_top hw hf, ae_all_iff.mpr hn] with ω ht hω k
    exact (ENNReal.toReal_ofReal (hω k)).symm.le.trans
      (ENNReal.toReal_mono ht.ne (le_tsum (fun i ↦ ENNReal.ofReal (F i ω)) k))
  rw [integral_toReal hw.aemeasurable (ae_lt_top hw hf), he,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ integral_nonneg_of_ae (hn k))]

/-- The factor in the cost estimate for a strip of width `d`, with probability
`p` of a rung not permitting bounded-cost switching. The series converges for
`0 ≤ p < 1`. -/
noncomputable def routingFactor (d : ℕ) (p : ℝ) : ℝ :=
  d * ∑' k : ℕ, ((k : ℝ) + 1) ^ (d + 1) * p ^ k

/-- Every prefix can be crossed on the prescribed budget. The coefficient
`K` pays for horizontal motion. Switching on a marked rung costs at most `g C`.
The quantifiers allow any available vertical moves on the other rungs. -/
def HasCrossings (H : ℕ → ι → ℝ) (Y : ℕ → ℝ) (δ : ℝ) (g : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (C : ℝ) (R : ℕ → ι → ι → ℝ → Prop), 0 ≤ C →
    (∀ i, δ ≤ Y i → CanSwitch (R i) id C) →
    ∀ n : ℕ, ∃ (l m : ι) (T : ℝ),
      SwapRoute (Edge H R) (0, l) (Fin.last n, m) T ∧ g T ≤ n * (K + g C)

/-- Horizontal couplings are indexed by row, and the extra coordinate
records the availability of a vertical crossing. -/
def fields (H : ℕ → ι → Ω → ℝ) (Y : ℕ → Ω → ℝ) (z : ℕ × Option ι) : Ω → ℝ :=
  z.2.elim (Y z.1) (H z.1)

/-- All edge and marker variables are independent. The distribution of each
row, and of the marker, is constant along the strip. -/
structure IndependentBonds (μ : Measure Ω) (H : ℕ → ι → Ω → ℝ) (Y : ℕ → Ω → ℝ) : Prop where
  /-- Measurability of the coordinates. -/
  meas : ∀ z, Measurable (fields H Y z)
  /-- Joint independence, including the rung markers. -/
  indep : iIndepFun (fields H Y) μ
  /-- Stationarity of each row and of the marker. -/
  same : ∀ z, IdentDistrib (fields H Y z) (fields H Y (0, z.2)) μ μ
  /-- Almost sure positivity of the horizontal couplings. -/
  pos : ∀ l, ∀ᵐ ω ∂μ, 0 < H 0 l ω

variable {H : ℕ → ι → Ω → ℝ} {Y : ℕ → Ω → ℝ}

namespace IndependentBonds

variable (h : IndependentBonds μ H Y)

include h
private theorem mH (i : ℕ) (l : ι) : Measurable (H i l) :=
  h.meas (i, some l)

private theorem mY (i : ℕ) : Measurable (Y i) :=
  h.meas (i, none)

private theorem ae_pos [Countable ι] :
    ∀ᵐ ω ∂μ, ∀ i l, 0 < H i l ω :=
  ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun l ↦
    (h.same (i, some l)).symm.ae_snd (p := (0 < ·)) measurableSet_Ioi (h.pos l)

private theorem indep_choice (f : ι → ℕ) : iIndepFun (fun l ↦ H (f l) l) μ := by
  have hinj : Function.Injective (fun l : ι ↦ (f l, some l)) := by
    intro l m he
    exact Option.some.inj (congrArg Prod.snd he)
  exact h.indep.precomp hinj

private theorem same_choice [Finite ι] (f : ι → ℕ) :
    IdentDistrib (fun ω l ↦ H (f l) l ω) (fun ω l ↦ H 0 l ω) μ μ where
  aemeasurable_fst := (Measurable.of_eval fun l ↦ h.mH (f l) l).aemeasurable
  aemeasurable_snd := (Measurable.of_eval fun l ↦ h.mH 0 l).aemeasurable
  map_eq := by
    let := Fintype.ofFinite ι
    rw [(h.indep_choice f).map_fun_eq_pi_map (fun l ↦ (h.mH (f l) l).aemeasurable),
      (h.indep_choice (fun _ ↦ 0)).map_fun_eq_pi_map (fun l ↦ (h.mH 0 l).aemeasurable)]
    exact congrArg Measure.pi (funext fun l ↦ (h.same (f l, some l)).map_eq)

private theorem same_recip [Fintype ι] (f : ι → ℕ) :
    IdentDistrib (fun ω ↦ (∑ l, H (f l) l ω)⁻¹) (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ μ :=
  (h.same_choice f).comp (show Measurable (fun s : ι → ℝ ↦ (∑ l, s l)⁻¹) by fun_prop)

private abbrev Samples (ι : Type*) := (ℕ × Option ι) → ℝ

private def X (i : ℕ) (l : ι) (ω : Samples ι) := ω (i, some l)

private def Z (i : ℕ) (ω : Samples ι) := ω (i, none)

private def shift (ω : Samples ι) (z : ℕ × Option ι) := ω (z.1 + 1, z.2)

private def samples (H : ℕ → ι → Ω → ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) (z : ℕ × Option ι) :=
  fields H Y z ω

private theorem measurable_samples : Measurable (samples H Y) :=
  Measurable.of_eval h.meas

omit h in
private theorem mshift : Measurable (shift (ι := ι)) :=
  Measurable.of_eval fun z ↦ measurable_pi_apply (z.1 + 1, z.2)

private theorem preserves_shift :
    MeasurePreserving shift (μ.map (samples H Y)) (μ.map (samples H Y)) where
  measurable := mshift
  map_eq := by
    let s (z : ℕ × Option ι) := (z.1 + 1, z.2)
    have hinj : Function.Injective s := by
      intro ⟨n, l⟩ ⟨m, r⟩
      simp [s]
    rw [Measure.map_map mshift h.measurable_samples]
    change μ.map (fun ω z ↦ fields H Y (s z) ω) = μ.map (fun ω z ↦ fields H Y z ω)
    rw [(h.indep.precomp hinj).map_fun_eq_infinitePi_map (fun z ↦ h.meas (s z)),
      h.indep.map_fun_eq_infinitePi_map h.meas]
    exact congrArg Measure.infinitePi (funext fun z ↦
      (h.same (s z)).map_eq.trans (h.same z).map_eq.symm)

omit h in
private theorem samples_apply (ω : Samples ι) (z : ℕ × Option ι) :
    fields X Z z ω = ω z := by
  rcases z with ⟨n, _ | l⟩ <;> rfl

omit h in
private theorem iter_shift (ω : Samples ι) (n : ℕ) (z : ℕ × Option ι) :
    (shift^[n] ω) z = ω (z.1 + n, z.2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem independent_samples [IsProbabilityMeasure μ] :
    IndependentBonds (μ.map (samples H Y)) X Z := by
  have hms := h.measurable_samples
  have hmf (z : ℕ × Option ι) : Measurable (fields X Z z) := by
    rw [show fields X Z z = fun ω ↦ ω z by exact funext fun ω ↦ samples_apply ω z]
    exact measurable_pi_apply z
  have hmap (z : ℕ × Option ι) :
      (μ.map (samples H Y)).map (fields X Z z) = μ.map (fields H Y z) := by
    rw [Measure.map_map (hmf z) hms]
    exact congrArg (fun g ↦ μ.map g) (funext fun ω ↦ samples_apply _ z)
  have := (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  refine ⟨hmf, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmf]
    simp_rw [samples_apply, hmap]
    rw [show (fun ω : Samples ι ↦ fun z ↦ ω z) = id from rfl, Measure.map_id]
    exact h.indep.map_fun_eq_infinitePi_map h.meas
  · intro z
    exact ⟨(hmf _).aemeasurable, (hmf _).aemeasurable,
      (hmap _).trans ((h.same z).map_eq.trans (hmap _).symm)⟩
  · intro l
    exact (ae_map_iff (p := fun ω ↦ 0 < X 0 l ω) hms.aemeasurable
      (measurableSet_lt measurable_const (hmf (0, some l)))).mpr (h.pos l)

omit h in
private theorem disjoint_tuples {I A B : Type*} {V : I → Ω → ℝ} (hi : iIndepFun V μ)
    (hm : ∀ i, Measurable (V i)) (f : A → I) (g : B → I) (hd : ∀ a b, f a ≠ g b) :
    IndepFun (fun ω a ↦ V (f a) ω) (fun ω b ↦ V (g b) ω) μ := by
  have hdis : Disjoint (range f) (range g) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hd a b hb.symm
  let φ (v : range f → ℝ) (a : A) := v ⟨f a, mem_range_self a⟩
  let ψ (v : range g → ℝ) (b : B) := v ⟨g b, mem_range_self b⟩
  exact (hi.indepFun_set _ _ hdis hm).comp (φ := φ) (ψ := ψ)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private theorem independent_markers :
    IndepFun (fun ω i ↦ Y i ω) (fun ω (p : ℕ × ι) ↦ H p.1 p.2 ω) μ := by
  exact disjoint_tuples h.indep h.meas (fun i ↦ (i, none))
    (fun p : ℕ × ι ↦ (p.1, some p.2)) (by simp)

private theorem independent_rows :
    iIndepFun (fun i ω l ↦ H i l ω) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t ht
  induction s using Finset.induction_on with
  | empty =>
    have := h.indep.isProbabilityMeasure
    simp
  | @insert i s hi ih =>
    have hi' := disjoint_tuples h.indep h.meas (fun l ↦ (i, some l))
      (fun p : ↥s × ι ↦ (p.1.val, some p.2)) (by
        intro _ p e
        have he : i = p.1.val := congrArg Prod.fst e
        exact hi (he.symm ▸ p.1.property))
    let group (w : ↥s × ι → ℝ) (j : ↥s) (l : ι) := w (j, l)
    let P := ⋂ j : ↥s, (fun w ↦ group w j) ⁻¹' t j
    have hm : MeasurableSet P :=
      MeasurableSet.iInter fun j ↦ (ht _ (Finset.mem_insert_of_mem j.property)).preimage
        (Measurable.of_eval fun l ↦ measurable_pi_apply _)
    have he : (fun ω (p : ↥s × ι) ↦ H p.1.val p.2 ω) ⁻¹' P =
        ⋂ j ∈ s, (fun ω l ↦ H j l ω) ⁻¹' t j := by
      ext ω
      simp [P, group]
    have hp := hi'.measure_inter_preimage_eq_mul (t i) P (ht i (by simp)) hm
    change μ ((fun ω l ↦ H i l ω) ⁻¹' t i ∩
      (fun ω (p : ↥s × ι) ↦ H p.1.val p.2 ω) ⁻¹' P) =
        μ ((fun ω l ↦ H i l ω) ⁻¹' t i) *
        μ ((fun ω (p : ↥s × ι) ↦ H p.1.val p.2 ω) ⁻¹' P) at hp
    rw [he, ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))] at hp
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    exact hp

private theorem cut_iid [Fintype ι] [Nonempty ι] :
    iIndepFun (fun i ω ↦ ∑ l, H i l ω) μ ∧
    (∀ i, Measurable (fun ω ↦ ∑ l, H i l ω)) ∧
    (∀ i, IdentDistrib (fun ω ↦ ∑ l, H i l ω) (fun ω ↦ ∑ l, H 0 l ω) μ μ) ∧
    (∀ᵐ ω ∂μ, ∀ i, 0 < ∑ l, H i l ω) := by
  have hm : Measurable (fun x : ι → ℝ ↦ ∑ l, x l) := by fun_prop
  refine ⟨h.independent_rows.comp (fun _ x ↦ ∑ l, x l) (fun _ ↦ hm),
    fun i ↦ hm.comp (Measurable.of_eval (f := fun ω l ↦ H i l ω) (h.mH i)),
    fun i ↦ (h.same_choice (fun _ ↦ i)).comp hm, ?_⟩
  filter_upwards [h.ae_pos] with ω hω i
  exact Finset.sum_pos (fun l _ ↦ hω i l) Finset.univ_nonempty

universe u v

/-- Infinite mean reciprocal *total* cut strength excludes every ballistic
subsequence even with arbitrary dynamics inside columns. No positive frequency
of reliable rungs is needed in this direction. -/
theorem ae_no_ballistic [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    (hf : ¬Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ ∑ l, H i l ω) a (a + m) (C * m) (Real.exp (-(ρ * m))) := by
  obtain ⟨hi, hm, he, hp⟩ := h.cut_iid
  exact ae_no_ballistic_iid hi hm he hp hf q

private def gap (Y : ℕ → Ω → ℝ) (δ : ℝ) (k : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.range k, Y i ⁻¹' Iio δ

private theorem measurable_gap (δ : ℝ) (k : ℕ) :
    MeasurableSet (gap Y δ k) :=
  MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (h.mY i) measurableSet_Iio

private theorem gap_prob (δ : ℝ) (k : ℕ) :
    μ.real (gap Y δ k) = μ.real {ω | Y 0 ω < δ} ^ k := by
  have hi : iIndepFun Y μ :=
    h.indep.precomp (g := fun i ↦ (i, none)) (fun _ _ e ↦ congrArg Prod.fst e)
  have he (i : ℕ) : μ (Y i ⁻¹' Iio δ) = μ (Y 0 ⁻¹' Iio δ) :=
    (h.same (i, none)).measure_mem_eq measurableSet_Iio
  have he' := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi
    (sets := fun _ ↦ Iio δ) (Finset.range k) (fun _ _ ↦ measurableSet_Iio)
  rw [measureReal_def, gap, he']
  simp only [he, Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  rfl

variable [Fintype ι] [DecidableEq ι]

variable {g : ℝ → ℝ} (hg : IsSubadditiveCost g)

private noncomputable def cost (g : ℝ → ℝ) (H : ℕ → ι → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (k + 1 : ℝ) * Fintype.card ι *
    ∑ f : ι → Fin (k + 1), g (Real.pi / 2 * (∑ l, H (f l) l ω)⁻¹)

include hg

omit h [MeasurableSpace Ω] in
private theorem le_cost {H : ℕ → ι → Ω → ℝ} {ω : Ω} (hp : ∀ i l, 0 < H i l ω) (k : ℕ) :
    g (blockCost (fun i l ↦ H i l ω) (k + 1)) ≤ cost g H k ω := by
  let W (f : ι → Fin (k + 1)) := Real.pi / 2 * (∑ l, H (f l) l ω)⁻¹
  have hw (f : ι → Fin (k + 1)) : 0 ≤ W f :=
    mul_nonneg (by positivity) (inv_nonneg.mpr (Finset.sum_nonneg fun l _ ↦ (hp _ _).le))
  let m := (k + 1) * Fintype.card ι
  have he : blockCost (fun i l ↦ H i l ω) (k + 1) = m * ∑ f, W f := by
    unfold blockCost m W
    rw [← Finset.mul_sum, Nat.cast_mul]
    ring
  rw [he]
  refine (hg.nat_mul_le m (Finset.sum_nonneg fun f _ ↦ hw f)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (hg.sum_le Finset.univ hw) (Nat.cast_nonneg m)
  simpa only [m, W, cost, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using ht

private theorem measurable_cost (k : ℕ) : Measurable (cost g H k) := by
  unfold cost
  have := h.mH
  have := hg.measurable
  fun_prop

private theorem independent_cost (δ : ℝ) (k : ℕ) :
    IndepFun ((gap Y δ k).indicator (1 : Ω → ℝ)) (cost g H k) μ := by
  let I : Set (ℕ → ℝ) := ⋂ i ∈ Finset.range k, (fun y ↦ y i) ⁻¹' Iio δ
  have hm : MeasurableSet I := MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
    (measurable_pi_apply i) measurableSet_Iio
  let F (s : ℕ × ι → ℝ) := cost g (fun i l w ↦ w (i, l)) k s
  have hf : Measurable F := by
    have := hg.measurable
    unfold F cost
    fun_prop
  have hi := h.independent_markers.comp
    ((measurable_one : Measurable (1 : (ℕ → ℝ) → ℝ)).indicator hm) hf
  have he : (gap Y δ k).indicator (1 : Ω → ℝ) =
      (I.indicator (1 : (ℕ → ℝ) → ℝ)) ∘ (fun ω i ↦ Y i ω) := by
    ext ω
    simp [gap, I, Set.indicator]
  rw [he]
  exact hi

omit [DecidableEq ι] in
private theorem same_cost (f : ι → ℕ) :
    IdentDistrib (fun ω ↦ g (Real.pi / 2 * (∑ l, H (f l) l ω)⁻¹))
      (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) μ μ :=
  (h.same_recip f).comp (hg.measurable.comp (measurable_const.mul measurable_id))

private theorem cost_integrable
    (hf : Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) μ) (k : ℕ) :
    Integrable (cost g H k) μ := by
  have ht (f : ι → Fin (k + 1)) :
      Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H (f l) l ω)⁻¹)) μ :=
    (h.same_cost hg (fun l ↦ f l)).symm.integrable_snd hf
  exact (integrable_finsetSum Finset.univ (fun f _ ↦ ht f)).const_mul _

private theorem cost_integral
    (hf : Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) μ) (k : ℕ) :
    (∫ ω, cost g H k ω ∂μ) =
      ((k : ℝ) + 1) ^ (Fintype.card ι + 1) *
        (Fintype.card ι * ∫ ω, g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹) ∂μ) := by
  have ht (f : ι → Fin (k + 1)) :
      Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H (f l) l ω)⁻¹)) μ :=
    (h.same_cost hg (fun l ↦ f l)).symm.integrable_snd hf
  have he (f : ι → Fin (k + 1)) :
      (∫ ω, g (Real.pi / 2 * (∑ l, H (f l) l ω)⁻¹) ∂μ) =
      ∫ ω, g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹) ∂μ :=
    (h.same_cost hg (fun l ↦ f l)).integral_eq
  unfold cost
  rw [integral_const_mul, integral_finsetSum _ (fun f _ ↦ ht f)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  ring

private noncomputable def gapCost (g : ℝ → ℝ) (H : ℕ → ι → Ω → ℝ) (Y : ℕ → Ω → ℝ) (δ : ℝ)
    (k : ℕ) : Ω → ℝ :=
  (gap Y δ k).indicator 1 * cost g H k

private theorem gapCost_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ᵐ[μ] gapCost g H Y δ k := by
  filter_upwards [h.ae_pos] with ω hω
  change 0 ≤ (gap Y δ k).indicator (1 : Ω → ℝ) ω * cost g H k ω
  apply mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  unfold cost
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun f _ ↦ hg.nonneg (mul_nonneg (by positivity)
    (inv_nonneg.mpr (Finset.sum_nonneg fun l _ ↦ (hω (f l) l).le)))

omit h hg in
private theorem summable_shifted {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p < 1) (d : ℕ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ d * p ^ k := by
  have hnr : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg h₀]
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * p ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d hnr
  have hsum : Summable (fun n : ℕ ↦ (2 : ℝ) ^ d * ((n : ℝ) ^ d * p ^ n) +
      p ^ n) := (hs.mul_left _).add (summable_geometric_of_norm_lt_one hnr)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
  rcases k with _ | k
  · simp
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)]) d) (by positivity)

variable [IsProbabilityMeasure μ]

private theorem majorant
    (hf : Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) μ)
    (hp : μ.real {ω | Y 0 ω < δ} < 1) :
    ∃ B : Ω → ℝ, Measurable B ∧ Integrable B μ ∧ (∀ ω, 0 ≤ B ω) ∧
      (∀ᵐ ω ∂μ, ∀ k, gapCost g H Y δ k ω ≤ B ω) ∧
      (∫ ω, B ω ∂μ) = routingFactor (Fintype.card ι) (μ.real {ω | Y 0 ω < δ}) *
        ∫ ω, g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹) ∂μ := by
  have hm (k : ℕ) : Measurable ((gap Y δ k).indicator (1 : Ω → ℝ)) :=
    measurable_one.indicator (h.measurable_gap δ k)
  let m := ∫ ω, g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹) ∂μ
  let p := μ.real {ω | Y 0 ω < δ}
  have he (k : ℕ) : (∫ ω, gapCost g H Y δ k ω ∂μ) =
      ((k : ℝ) + 1) ^ (Fintype.card ι + 1) * p ^ k * (Fintype.card ι * m) := by
    rw [gapCost, (h.independent_cost hg δ k).integral_mul_eq_mul_integral
      (hm k).aestronglyMeasurable (h.measurable_cost hg k).aestronglyMeasurable,
      integral_indicator_one (h.measurable_gap δ k), h.gap_prob, h.cost_integral hg hf]
    unfold p m
    ring
  have hs := (summable_shifted measureReal_nonneg hp (Fintype.card ι + 1)).mul_right
    (Fintype.card ι * m)
  obtain ⟨B, hb, hi, hn, hd, he'⟩ := exists_integrable_majorant (gapCost g H Y δ)
    (fun k ↦ (hm k).mul (h.measurable_cost hg k)) (h.gapCost_nonneg hg δ)
    (fun k ↦ (h.independent_cost hg δ k).integrable_mul
      ((integrable_const (1 : ℝ)).indicator (h.measurable_gap δ k)) (h.cost_integrable hg hf k))
    (hs.congr fun k ↦ (he k).symm)
  refine ⟨B, hb, hi, hn, hd, he'.trans ?_⟩
  simp_rw [he]
  rw [tsum_mul_right, routingFactor]
  unfold m p
  ring

omit h [IsProbabilityMeasure μ] in
private theorem cost_for_gap {σ : Samples ι} {i k : ℕ} {B : Samples ι → ℝ}
    (hpos : ∀ i l, 0 < X i l σ) (hk : 0 < k)
    (hu : ∀ r < k - 1, ¬δ ≤ Z (i + r + 1) σ)
    (hd : ∀ k, gapCost g X Z δ k (shift^[i + 1] σ) ≤ B (shift^[i + 1] σ)) :
    g (blockCost (fun r l ↦ X (i + r + 1) l σ) k) ≤ B (shift^[i + 1] σ) := by
  cases k with
  | zero => omega
  | succ k =>
    have hm : shift^[i + 1] σ ∈ gap Z δ k := by
      refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
      change Z r _ < δ
      rw [Z, iter_shift]
      change Z (r + (i + 1)) σ < δ
      rw [show r + (i + 1) = i + r + 1 by omega]
      exact lt_of_not_ge (hu r (Finset.mem_range.mp hr))
    have he (r : ℕ) (l : ι) : X r l (shift^[i + 1] σ) = X (i + r + 1) l σ := by
      rw [X, iter_shift]
      change X (r + (i + 1)) l σ = _
      rw [show r + (i + 1) = i + r + 1 by omega]
    have hgap := hd k
    rw [gapCost, Pi.mul_apply, Set.indicator_of_mem hm, Pi.one_apply, one_mul] at hgap
    have hp (r : ℕ) (l : ι) : 0 < X r l (shift^[i + 1] σ) := by
      rw [he]
      exact hpos _ _
    have hle := (le_cost hg hp k).trans hgap
    simp_rw [he] at hle
    exact hle

variable [Nonempty ι]

omit h [IsProbabilityMeasure μ] in
private theorem crossings_of_budget {σ : Samples ι} {B : Samples ι → ℝ} {K : ℝ}
    (hpos : ∀ i l, 0 < X i l σ) (hn : ∀ ω, 0 ≤ B ω)
    (hd : ∀ i k, gapCost g X Z δ k (shift^[i + 1] σ) ≤ B (shift^[i + 1] σ))
    (hs : shift σ ∉ largeSums shift B K) :
    HasCrossings (fun i l ↦ X i l σ) (fun i ↦ Z i σ) δ g K := by
  intro C R hc hr n
  obtain ⟨l, m, T, ht, hb⟩ := exists_crossing_for_costs n
    (H := fun i l ↦ X i l σ) (G := fun i ↦ δ ≤ Z i σ) hpos hc hr
  refine ⟨l, m, T, ht, ?_⟩
  let D (i : ℕ) := B (shift^[i + 1] σ)
  have hm : (∑ i ∈ Finset.range n, D i) ≤ n * K := by
    have he : (∑ i ∈ Finset.range n, B (shift^[i] (shift σ))) ≤ n * K :=
      le_of_not_gt (fun h ↦ hs ⟨n, h⟩)
    simp only [← Function.iterate_succ_apply] at he
    exact he
  rw [mul_add]
  exact (hb g D hg (fun _ ↦ hn _) (fun i _ hk _ hu ↦
    cost_for_gap hg hpos hk hu (hd i))).trans (add_le_add_left hm _)

omit [DecidableEq ι] in
/-- Maximal inequality for passage times. The exceptional set is measured
by outer probability and the guarantee holds for every prefix and all
allowed vertical networks at once. -/
theorem prob_not_crossings
    (hf : Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) μ)
    (hp : μ.real {ω | Y 0 ω < δ} < 1) {K : ℝ} (hk : 0 ≤ K) :
    K * μ.real {ω | ¬ HasCrossings (fun i l ↦ H i l ω) (fun i ↦ Y i ω) δ g K} ≤
      routingFactor (Fintype.card ι) (μ.real {ω | Y 0 ω < δ}) *
        ∫ ω, g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹) ∂μ := by
  classical
  have hs := h.measurable_samples
  have := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hi := h.independent_samples
  have hm : Measurable (fun ω : Samples ι ↦ g (Real.pi / 2 * (∑ l, X 0 l ω)⁻¹)) := by
    have := hi.mH
    have := hg.measurable
    fun_prop
  have hfc := (integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable).mpr hf
  have he : (μ.map (samples H Y)).real {ω | Z 0 ω < δ} = μ.real {ω | Y 0 ω < δ} := by
    rw [measureReal_def, Measure.map_apply hs (measurableSet_lt (hi.mY 0) measurable_const)]
    rfl
  obtain ⟨F, hmf, hF, hn, hd, hEF⟩ := hi.majorant hg hfc (he.trans_lt hp)
  have hshift := h.preserves_shift
  have hall : ∀ᵐ σ ∂μ.map (samples H Y), ∀ i k,
      gapCost g X Z δ k (shift^[i + 1] σ) ≤ F (shift^[i + 1] σ) :=
    ae_all_iff.mpr fun i ↦ (hshift.iterate (i + 1)).quasiMeasurePreserving.ae hd
  let bad := {ω | ¬ HasCrossings (fun i l ↦ H i l ω) (fun i ↦ Y i ω) δ g K}
  have hsub : bad ≤ᵐ[μ] (shift ∘ samples H Y) ⁻¹' largeSums shift F K := by
    filter_upwards [h.ae_pos, ae_of_ae_map hs.aemeasurable hall] with ω hω hd' hbad
    by_contra hgood
    exact hbad (crossings_of_budget hg hω hn hd' hgood)
  have hpre : MeasurePreserving (shift ∘ samples H Y) μ (μ.map (samples H Y)) :=
    hshift.comp ⟨hs, rfl⟩
  have hle : μ.real bad ≤ (μ.map (samples H Y)).real (largeSums shift F K) := by
    rw [← hpre.measureReal_preimage (measurableSet_largeSums mshift hmf K).nullMeasurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine (mul_le_mul_of_nonneg_left hle hk).trans ((prob_largeSums hshift hF hn hk).trans_eq ?_)
  rw [hEF, he, integral_map hs.aemeasurable hm.aestronglyMeasurable]
  rfl

omit [DecidableEq ι] in
/-- An integrable cost of the reciprocal cut strength gives one almost sure
linear cost bound simultaneously at all distances. -/
theorem ae_crossings
    (hf : Integrable (fun ω ↦ g (∑ l, H 0 l ω)⁻¹) μ)
    (hp : μ.real {ω | Y 0 ω < δ} < 1) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ HasCrossings (fun i l ↦ H i l ω) (fun i ↦ Y i ω) δ g K := by
  have hi : Integrable (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) μ := by
    have hm : Measurable (fun ω ↦ g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹)) := by
      have := hg.measurable
      have := h.mH
      fun_prop
    refine (hf.const_mul 2).mono' hm.aestronglyMeasurable ?_
    filter_upwards [h.ae_pos] with ω hω
    have hpos : 0 ≤ (∑ l, H 0 l ω)⁻¹ :=
      inv_nonneg.mpr (Finset.sum_nonneg fun l _ ↦ (hω _ _).le)
    rw [Real.norm_of_nonneg (hg.nonneg (mul_nonneg (by positivity) hpos))]
    exact hg.mul_le_two hpos (by positivity) (by linarith [Real.pi_lt_four])
  let bad := {ω | ¬∃ K : ℝ, 0 ≤ K ∧
    HasCrossings (fun i l ↦ H i l ω) (fun i ↦ Y i ω) δ g K}
  change μ bad = 0
  apply (measureReal_eq_zero_iff).mp
  by_contra! h'
  have hb : 0 < μ.real bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm h')
  let A := routingFactor (Fintype.card ι) (μ.real {ω | Y 0 ω < δ}) *
    ∫ ω, g (Real.pi / 2 * (∑ l, H 0 l ω)⁻¹) ∂μ
  obtain ⟨K, hk⟩ := exists_gt (max 0 (A / μ.real bad))
  obtain ⟨hk₀, hk⟩ := max_lt_iff.mp hk
  have hsub : bad ⊆ {ω | ¬ HasCrossings (fun i l ↦ H i l ω) (fun i ↦ Y i ω) δ g K} :=
    fun _ hω hK ↦ hω ⟨K, hk₀.le, hK⟩
  exact ((div_lt_iff₀ hb).mp hk).not_ge ((mul_le_mul_of_nonneg_left
    (measureReal_mono hsub) hk₀.le).trans (h.prob_not_crossings hg hi hp hk₀.le))

omit [DecidableEq ι] in
/-- A divergent mean cost forces infinitely many obstructed lengths, even
under unrestricted vertical motion. The conclusion concerns all dynamics
satisfying the aggregate cut bounds, including coherent parallel controls. -/
theorem ae_slow_subsequence
    (hf : ¬ Integrable (fun ω ↦ g (∑ l, H 0 l ω)⁻¹) μ) :
    ∀ᵐ ω ∂μ, ∀ K ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∀ t : ℝ,
      g t ≤ n * K → SignalBound.{u, v} (fun i ↦ ∑ l, H i l ω) 0 (n + 1) t ε := by
  obtain ⟨hi, hm, he, hp⟩ := h.cut_iid
  exact WeakLink.ae_slow_subsequence hi hm he hp hg hf

omit [DecidableEq ι] in
/-- Exact criterion for a linear cost budget at every sufficiently large
distance, simultaneously for all vertical networks with the required switches. -/
theorem ae_crossing_iff_integrable_cost (hp : μ.real {ω | Y 0 ω < δ} < 1) :
    ∀ᵐ ω ∂μ, ∀ (C : ℝ) (R : ℕ → ι → ι → ℝ → Prop), 0 ≤ C →
      (∀ i, δ ≤ Y i ω → CanSwitch (R i) id C) →
      ((∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∃ (l m : ι) (T : ℝ),
        SwapRoute (Edge (fun i r ↦ H i r ω) R) (0, l) (Fin.last n, m) T ∧ g T ≤ n * K) ↔
        Integrable (fun ω ↦ g (∑ l, H 0 l ω)⁻¹) μ) := by
  classical
  by_cases hf : Integrable (fun ω ↦ g (∑ l, H 0 l ω)⁻¹) μ
  · filter_upwards [h.ae_crossings hg hf hp] with ω hω C R hc hr
    obtain ⟨K, hk, hK⟩ := hω
    exact iff_of_true ⟨K + g C, add_nonneg hk (hg.nonneg hc),
      Eventually.of_forall (hK C R hc hr)⟩ hf
  filter_upwards [h.ae_slow_subsequence hg hf, h.ae_pos] with ω hω hpos C R _ _
  refine iff_of_false ?_ hf
  rintro ⟨K, _, hK⟩
  obtain ⟨n, hs, l, m, T, hroute, ht⟩ := ((hω K (1 / 2) (by norm_num)).and_eventually hK).exists
  obtain ⟨U, A, B, hu, he, hA, hB, hna, hnb, hsig⟩ := crossing_signal hpos hroute
  have hsig' := hs T ht he hu.start T ⟨hroute.nonneg, le_rfl⟩ le_rfl A B hA hB
  rw [hsig, hna, hnb] at hsig'
  norm_num at hsig'

omit hg

omit [DecidableEq ι] in
/-- If a cut has finite mean reciprocal strength and a rung of bounded switching
time has positive probability, almost surely every prefix admits a linear-time
crossing. The same coefficient works for all vertical networks with the given
switching bound, and the endpoint rows may depend on the realization. -/
theorem ae_linear_crossing (hf : Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ)
    (hg : μ.real {ω | Y 0 ω < δ} < 1) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (R : ℕ → ι → ι → ℝ → Prop), 0 ≤ C →
      (∀ i, δ ≤ Y i ω → CanSwitch (R i) id C) →
      ∀ n : ℕ, ∃ (l m : ι) (T : ℝ),
        SwapRoute (Edge (fun i r ↦ H i r ω) R) (0, l) (Fin.last n, m) T ∧
        T ≤ n * (K + C) := by
  exact h.ae_crossings IsSubadditiveCost.id hf hg

omit [DecidableEq ι] in
/-- Almost surely, a bounded time per column even on a subsequence of
crossings is equivalent to integrability of the reciprocal cut strength.
The witnesses use individually allowed edges, while the obstruction rules
out even unrestricted vertical operations. -/
theorem ae_crossing_iff_integrable (hg : μ.real {ω | Y 0 ω < δ} < 1) :
    ∀ᵐ ω ∂μ, ∀ (C : ℝ) (R : ℕ → ι → ι → ℝ → Prop), 0 ≤ C →
      (∀ i, δ ≤ Y i ω → CanSwitch (R i) id C) →
      ((∃ K : ℝ, 0 ≤ K ∧ ∃ᶠ n : ℕ in atTop, ∃ (l m : ι) (T : ℝ),
        SwapRoute (Edge (fun i r ↦ H i r ω) R) (0, l) (Fin.last n, m) T ∧ T ≤ n * K) ↔
        Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ) := by
  classical
  by_cases hf : Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ
  · filter_upwards [h.ae_linear_crossing hf hg] with ω hω C R hc hr
    obtain ⟨K, hk, hK⟩ := hω
    exact iff_of_true ⟨K + C, add_nonneg hk hc,
      (Eventually.of_forall (hK C R hc hr)).frequently⟩ hf
  filter_upwards [h.ae_no_ballistic hf 1, h.ae_pos] with ω hω hp C R _ _
  refine iff_of_false ?_ hf
  rintro ⟨K, hk, hK⟩
  obtain ⟨ρ, hr, hd⟩ := hω K
  obtain ⟨n, ⟨l, m, T, hroute, ht⟩, hn⟩ := (hK.and_eventually
    ((tendsto_add_atTop_nat 1).eventually hd)).exists
  obtain ⟨U, A, B, hu, he, hA, hB, hna, hnb, hsig⟩ := crossing_signal hp hroute
  have htime : T ≤ K * (↑(n + 1) : ℝ) := by
    rw [mul_comm]
    exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk)
  have hsig' := hn 0 (by simp) he hu.start T ⟨hroute.nonneg, le_rfl⟩ htime A B hA
    (by simpa only [zero_add, Nat.add_sub_cancel] using hB)
  have hsmall : Real.exp (-(ρ * (↑(n + 1) : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  rw [hsig, hna, hnb, mul_one, mul_one] at hsig'
  linarith

omit h [IsProbabilityMeasure μ] [Nonempty ι] [Fintype ι] [DecidableEq ι] in
private theorem cap_recip {t j : ℝ} (ht : 0 < t) (hj : 0 < j) :
    min (Real.pi / 2 * j⁻¹) (Real.pi / 2 * t) = Real.pi / 2 * bondCost t j := by
  rw [← mul_min_of_nonneg _ _ (by positivity : 0 ≤ Real.pi / 2), bondCost]
  rcases le_total t⁻¹ j with h | h
  · have he := inv_anti₀ (inv_pos.mpr ht) h
    rw [inv_inv] at he
    rw [max_eq_right h, min_eq_left he]
  · have he := inv_anti₀ hj h
    rw [inv_inv] at he
    rw [max_eq_left h, inv_inv, min_eq_right he]

omit [DecidableEq ι] in
/-- At a fixed time the probability of a failed crossing is controlled by the
same capped mean reciprocal strength as the obstruction to propagation.
All shorter prefixes and all allowed vertical networks are covered at once. -/
theorem prob_no_crossing (hp : μ.real {ω | Y 0 ω < δ} < 1)
    {C t : ℝ} (hc : 0 ≤ C) (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    t * μ.real {ω | ¬∀ R : ℕ → ι → ι → ℝ → Prop,
      (∀ i, δ ≤ Y i ω → CanSwitch (R i) id C) → ∀ m ≤ n, ∃ (l r : ι) (T : ℝ),
        SwapRoute (Edge (fun i z ↦ H i z ω) R) (0, l) (Fin.last m, r) T ∧ T ≤ t} ≤
      n * (C + routingFactor (Fintype.card ι) (μ.real {ω | Y 0 ω < δ}) *
        (Real.pi / 2 * ∫ ω, bondCost t (∑ l, H 0 l ω) ∂μ)) := by
  let J (ω : Ω) := ∑ l, H 0 l ω
  let b := Real.pi / 2 * t
  have hb : t < b := by
    unfold b
    exact lt_mul_of_one_lt_left ht (by linarith [Real.pi_gt_three])
  have hm : Measurable J := Finset.measurable_fun_sum _ fun l _ ↦ h.mH 0 l
  have hf : Integrable (fun ω ↦ min (Real.pi / 2 * (J ω)⁻¹) b) μ := by
    refine Integrable.of_bound (by fun_prop) b ?_
    filter_upwards [h.cut_iid.2.2.2] with ω hω
    have hj : 0 < J ω := hω 0
    rw [Real.norm_of_nonneg (le_min (by positivity) (ht.trans hb).le)]
    exact min_le_right _ _
  have he : (∫ ω, min (Real.pi / 2 * (J ω)⁻¹) b ∂μ) =
      Real.pi / 2 * ∫ ω, bondCost t (J ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.cut_iid.2.2.2] with ω hω
    exact cap_recip ht (hω 0)
  let K := max 0 (t / n - C)
  have hk : 0 ≤ K := le_max_left _ _
  have hbound := h.prob_not_crossings (IsSubadditiveCost.cap (ht.trans hb).le)
    hf hp hk
  rw [he] at hbound
  let bad := {ω | ¬∀ R : ℕ → ι → ι → ℝ → Prop,
    (∀ i, δ ≤ Y i ω → CanSwitch (R i) id C) → ∀ m ≤ n, ∃ (l r : ι) (T : ℝ),
      SwapRoute (Edge (fun i z ↦ H i z ω) R) (0, l) (Fin.last m, r) T ∧ T ≤ t}
  have hle : μ.real bad ≤ 1 := by
    simpa [measureReal_def] using measureReal_mono (μ := μ) (subset_univ bad)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hhor : K * μ.real bad ≤ routingFactor (Fintype.card ι) (μ.real {ω | Y 0 ω < δ}) *
      (Real.pi / 2 * ∫ ω, bondCost t (J ω) ∂μ) := by
    by_cases htc : t / n ≤ C
    · have h0 : K = 0 := max_eq_left (sub_nonpos.mpr htc)
      rw [h0, zero_mul] at hbound ⊢
      exact hbound
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hk).trans hbound
    intro ω hbad hgood
    apply hbad
    intro R hr m hm'
    obtain ⟨l, r, T, hroute, hs⟩ := hgood C R hc hr m
    have htime : min T b ≤ t := by
      have he' : K + C = t / n := by
        rw [show K = t / n - C from max_eq_right (sub_nonneg.mpr (le_of_not_ge htc))]
        exact sub_add_cancel _ _
      refine hs.trans ?_
      calc
        _ ≤ (n : ℝ) * (K + C) :=
          mul_le_mul (by exact_mod_cast hm') (add_le_add_right (min_le_left _ _) K)
            (add_nonneg hk (le_min hc (ht.trans hb).le)) hnp.le
        _ = t := by rw [he', mul_div_cancel₀ _ hnp.ne']
    exact ⟨l, r, T, hroute, le_of_not_gt fun ht' ↦
      (lt_min_iff.mpr ⟨ht', hb⟩).not_ge htime⟩
  have hct : t ≤ n * (C + K) := by
    rw [mul_comm, ← div_le_iff₀ hnp]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  calc
    _ ≤ n * (C + K) * μ.real bad := mul_le_mul_of_nonneg_right hct measureReal_nonneg
    _ = n * (C * μ.real bad + K * μ.real bad) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_right hc hle) hhor) hnp.le

omit [DecidableEq ι] in
/-- Control-independent companion to the crossing probability bound. For large
n times the capped mean divided by t, exceeding any fixed signal is exponentially
unlikely, regardless of the vertical strengths or the horizontal control scheme. -/
theorem prob_not_signal {t ε : ℝ} (ht : 0 < t) (he : 0 ≤ ε) (n : ℕ) :
    ε * μ.real {ω | ¬SignalBound.{u, v} (fun i ↦ ∑ l, H i l ω) 0 (n + 1) t ε} ≤
      Real.exp (16 * Real.exp 1 -
        n * (∫ ω, bondCost t (∑ l, H 0 l ω) ∂μ) / (2 * t)) := by
  obtain ⟨hi, hm, hd, hj⟩ := h.cut_iid
  have hc : Measurable (bondCost t) := (measurable_const.max measurable_id).inv
  have hbound := prob_not_signalBound.{u, v} hi hm (hj.mono fun _ hw i ↦ (hw i).le)
    ht (fun i ↦ ((hd i).comp hc).integral_eq.ge) 0 n t he
  simp only [zero_add, Function.comp_apply] at hbound
  refine hbound.trans_eq ?_
  congr 1
  field_simp

end IndependentBonds

end ManyBody.WeakLink.Ladder
