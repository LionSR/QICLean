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
cost of every prefix by one random multiple of its length.

## Main results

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

private theorem ae_linear_sum [IsProbabilityMeasure μ] {F : Ω → ℝ} (hθ : MeasurePreserving θ μ μ)
    (hF : Integrable F μ) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ n : ℕ, (∑ r ∈ Finset.range n, F (θ^[r] ω)) ≤ n * K := by
  let bad := {ω | ¬∃ K : ℝ, 0 ≤ K ∧
    ∀ n : ℕ, (∑ r ∈ Finset.range n, F (θ^[r] ω)) ≤ n * K}
  change μ bad = 0
  apply (measureReal_eq_zero_iff).mp
  by_contra! h
  have hb : 0 < μ.real bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  obtain ⟨a, ha⟩ := exists_gt (max 0 ((∫ ω, ‖F ω‖ ∂μ) / μ.real bad))
  obtain ⟨ha₀, ha⟩ := max_lt_iff.mp ha
  have hsub : bad ⊆ {ω | (a : EReal) < birkhoffAverageSup θ (fun ω ↦ ‖F ω‖) ω} := by
    intro ω hω
    obtain ⟨n, hn⟩ := not_forall.mp (fun h' ↦ hω ⟨a, ha₀.le, h'⟩)
    rw [Set.mem_ofPred, birkhoffAverageSup, lt_iSup_iff]
    refine ⟨n, EReal.coe_lt_coe_iff.mpr ?_⟩
    rw [lt_birkhoffAverage_iff_lt_birkhoffSum ha₀.le]
    simp only [birkhoffSum, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sub_pos]
    exact (lt_of_not_ge hn).trans_le (Finset.sum_le_sum fun i _ ↦ Real.le_norm_self _)
  exact ((div_lt_iff₀ hb).mp ha).not_ge ((mul_le_mul_of_nonneg_left
    (measureReal_mono hsub) ha₀.le).trans
    (mul_measureReal_lt_birkhoffAverageSup_le_norm μ hθ hF a))
private theorem exists_integrable_majorant (F : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (F k)) (hn : ∀ k, 0 ≤ᵐ[μ] F k)
    (hi : ∀ k, Integrable (F k) μ) (hs : Summable fun k ↦ ∫ ω, F k ω ∂μ) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ ω, 0 ≤ B ω) ∧ ∀ᵐ ω ∂μ, ∀ k, F k ω ≤ B ω := by
  let W := fun ω ↦ ∑' k, ENNReal.ofReal (F k ω)
  have hw : Measurable W := Measurable.tsum fun k ↦ (hm k).ennreal_ofReal
  have hf : (∫⁻ ω, W ω ∂μ) ≠ ∞ := by
    unfold W
    rw [lintegral_tsum fun k ↦ (hm k).ennreal_ofReal.aemeasurable]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
    exact hs.tsum_ofReal_ne_top
  refine ⟨_, integrable_toReal_of_lintegral_ne_top hw.aemeasurable hf,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_lt_top hw hf, ae_all_iff.mpr hn] with ω ht hω k
  exact (ENNReal.toReal_ofReal (hω k)).symm.le.trans
    (ENNReal.toReal_mono ht.ne (le_tsum (fun i ↦ ENNReal.ofReal (F i ω)) k))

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

universe u v

/-- Infinite mean reciprocal *total* cut strength excludes every ballistic
subsequence even with arbitrary dynamics inside columns. No positive frequency
of reliable rungs is needed in this direction. -/
theorem ae_no_ballistic [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    (hf : ¬Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ ∑ l, H i l ω) a (a + m) (C * m) (Real.exp (-(ρ * m))) := by
  have hm : Measurable (fun x : ι → ℝ ↦ ∑ l, x l) := by fun_prop
  refine ae_no_ballistic_iid (J := fun i ω ↦ ∑ l, H i l ω)
    (h.independent_rows.comp (fun _ x ↦ ∑ l, x l) (fun _ ↦ hm))
    (fun i ↦ hm.comp (Measurable.of_eval (f := fun ω l ↦ H i l ω) (h.mH i)))
    (fun i ↦ (h.same_choice (fun _ ↦ i)).comp hm) ?_ hf q
  filter_upwards [h.ae_pos] with ω hω i
  exact Finset.sum_pos (fun l _ ↦ hω i l) Finset.univ_nonempty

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

private noncomputable def cost (H : ℕ → ι → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  blockCost (fun i l ↦ H i l ω) (k + 1)

private theorem measurable_cost (k : ℕ) : Measurable (cost H k) := by
  unfold cost blockCost
  have := h.mH
  fun_prop

private theorem independent_cost (δ : ℝ) (k : ℕ) :
    IndepFun ((gap Y δ k).indicator (1 : Ω → ℝ)) (cost H k) μ := by
  let I : Set (ℕ → ℝ) := ⋂ i ∈ Finset.range k, (fun y ↦ y i) ⁻¹' Iio δ
  have hm : MeasurableSet I := MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
    (measurable_pi_apply i) measurableSet_Iio
  let F (s : ℕ × ι → ℝ) := blockCost (fun i l ↦ s (i, l)) (k + 1)
  have hf : Measurable F := by unfold F blockCost; fun_prop
  have hg := h.independent_markers.comp
    ((measurable_one : Measurable (1 : (ℕ → ℝ) → ℝ)).indicator hm) hf
  have he : (gap Y δ k).indicator (1 : Ω → ℝ) =
      (I.indicator (1 : (ℕ → ℝ) → ℝ)) ∘ (fun ω i ↦ Y i ω) := by
    ext ω
    simp [gap, I, Set.indicator]
  rw [he]
  exact hg

private theorem cost_integrable (hf : Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ) (k : ℕ) :
    Integrable (cost H k) μ := by
  have ht (f : ι → Fin (k + 1)) : Integrable (fun ω ↦ (∑ l, H (f l) l ω)⁻¹) μ :=
    (h.same_recip (fun l ↦ f l)).symm.integrable_snd hf
  exact (integrable_finsetSum Finset.univ (fun f _ ↦ ht f)).const_mul _

private theorem cost_integral (hf : Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ) (k : ℕ) :
    (∫ ω, cost H k ω ∂μ) =
      ((k : ℝ) + 1) ^ (Fintype.card ι + 1) *
        (Real.pi / 2 * Fintype.card ι * ∫ ω, (∑ l, H 0 l ω)⁻¹ ∂μ) := by
  have ht (f : ι → Fin (k + 1)) : Integrable (fun ω ↦ (∑ l, H (f l) l ω)⁻¹) μ :=
    (h.same_recip (fun l ↦ f l)).symm.integrable_snd hf
  have he (f : ι → Fin (k + 1)) :
      (∫ ω, (∑ l, H (f l) l ω)⁻¹ ∂μ) = ∫ ω, (∑ l, H 0 l ω)⁻¹ ∂μ :=
    (h.same_recip (fun l ↦ f l)).integral_eq
  unfold cost blockCost
  rw [integral_const_mul, integral_finsetSum _ (fun f _ ↦ ht f)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  ring

private noncomputable def gapCost (H : ℕ → ι → Ω → ℝ) (Y : ℕ → Ω → ℝ) (δ : ℝ) (k : ℕ) :
    Ω → ℝ :=
  (gap Y δ k).indicator 1 * cost H k

private theorem gapCost_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ᵐ[μ] gapCost H Y δ k := by
  filter_upwards [h.ae_pos] with ω hω
  change 0 ≤ (gap Y δ k).indicator (1 : Ω → ℝ) ω * cost H k ω
  apply mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  unfold cost blockCost
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun f _ ↦ inv_nonneg.mpr
    (Finset.sum_nonneg fun l _ ↦ (hω (f l) l).le)

omit h in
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

private theorem majorant (hf : Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ)
    (hg : μ.real {ω | Y 0 ω < δ} < 1) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ ω, 0 ≤ B ω) ∧
      ∀ᵐ ω ∂μ, ∀ k, gapCost H Y δ k ω ≤ B ω := by
  have hm (k : ℕ) : Measurable ((gap Y δ k).indicator (1 : Ω → ℝ)) :=
    measurable_one.indicator (h.measurable_gap δ k)
  refine exists_integrable_majorant _ (fun k ↦ (hm k).mul (h.measurable_cost k))
    (h.gapCost_nonneg δ) (fun k ↦ (h.independent_cost δ k).integrable_mul
      ((integrable_const (1 : ℝ)).indicator (h.measurable_gap δ k)) (h.cost_integrable hf k)) ?_
  have hs := (summable_shifted measureReal_nonneg hg (Fintype.card ι + 1)).mul_right
    (Real.pi / 2 * Fintype.card ι * ∫ ω, (∑ l, H 0 l ω)⁻¹ ∂μ)
  refine hs.congr fun k ↦ ?_
  rw [gapCost, (h.independent_cost δ k).integral_mul_eq_mul_integral
    (hm k).aestronglyMeasurable (h.measurable_cost k).aestronglyMeasurable,
    integral_indicator_one (h.measurable_gap δ k), h.gap_prob, h.cost_integral hf]
  ring

private theorem ae_budget (hf : Integrable (fun ω ↦ (∑ l, H 0 l ω)⁻¹) μ)
    (hg : μ.real {ω | Y 0 ω < δ} < 1) :
    ∀ᵐ ω ∂μ, ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
      (∀ i k, 0 < k → (∀ r < k - 1, ¬δ ≤ Y (i + r + 1) ω) →
        blockCost (fun r l ↦ H (i + r + 1) l ω) k ≤ B i) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (∑ i ∈ Finset.range n, B i) ≤ n * K := by
  have hs := h.measurable_samples
  have := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have hi := h.independent_samples
  have hm : Measurable (fun ω : Samples ι ↦ (∑ l, X 0 l ω)⁻¹) := by
    have := hi.mH
    fun_prop
  have hfc := (integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable).mpr hf
  have hgc : (μ.map (samples H Y)).real {ω | Z 0 ω < δ} < 1 := by
    rw [measureReal_def, Measure.map_apply hs (measurableSet_lt (hi.mY 0) measurable_const)]
    exact hg
  obtain ⟨F, hF, hn, hd⟩ := hi.majorant hfc hgc
  have hp := h.preserves_shift
  have hall : ∀ᵐ σ ∂μ.map (samples H Y), ∀ i k,
      gapCost X Z δ k (shift^[i + 1] σ) ≤ F (shift^[i + 1] σ) :=
    ae_all_iff.mpr fun i ↦ (hp.iterate (i + 1)).quasiMeasurePreserving.ae hd
  have hl := hp.quasiMeasurePreserving.ae (ae_linear_sum hp hF)
  filter_upwards [ae_of_ae_map hs.aemeasurable hall, ae_of_ae_map hs.aemeasurable hl]
    with ω hω hK
  refine ⟨fun i ↦ F (shift^[i + 1] (samples H Y ω)), fun _ ↦ hn _, ?_, ?_⟩
  case refine_2 =>
    simp only [← Function.iterate_succ_apply] at hK
    exact hK
  rintro i (_ | k) hk hg'
  · omega
  have hm' : shift^[i + 1] (samples H Y ω) ∈ gap Z δ k := by
    refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
    have hr' : r < k := Finset.mem_range.mp hr
    change Z r _ < δ
    rw [Z, iter_shift]
    change Y (r + (i + 1)) ω < δ
    rw [show r + (i + 1) = i + r + 1 by omega]
    exact lt_of_not_ge (hg' r hr')
  have hgap := hω i k
  rw [gapCost, Pi.mul_apply, Set.indicator_of_mem hm', Pi.one_apply, one_mul] at hgap
  have he (r : ℕ) (l : ι) :
      X r l (shift^[i + 1] (samples H Y ω)) = H (i + r + 1) l ω := by
    rw [X, iter_shift]
    change H (r + (i + 1)) l ω = _
    rw [show r + (i + 1) = i + r + 1 by omega]
  unfold cost at hgap
  simp_rw [he] at hgap
  exact hgap

variable [Nonempty ι]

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
  classical
  filter_upwards [h.ae_budget hf hg, h.ae_pos] with ω hw hp
  obtain ⟨B, hn, hd, K, hk, hs⟩ := hw
  refine ⟨K, hk, ?_⟩
  intro C R hc hr n
  obtain ⟨l, m, T, hroute, ht⟩ :=
    exists_crossing n (H := fun i r ↦ H i r ω) (G := fun i ↦ δ ≤ Y i ω) hp hc hr hn hd
  refine ⟨l, m, T, hroute, ht.trans ?_⟩
  rw [mul_add]
  exact add_le_add_left (hs n) _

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

end IndependentBonds

end ManyBody.WeakLink.Ladder
