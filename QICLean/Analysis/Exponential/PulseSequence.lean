/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.UnitPulse
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth schedule for a noncommutative product

Use a unit pulse in each slot, in reverse order for left evolution.
The same schedule works with arbitrary gate generators, in particular
when some of the generators are switched off. Repeated letters share
a control, and even the sum of all speeds is bounded by the peak
for a single slot.
-/

public section

open Real (IsUnitPulse exists_isUnitPulse)

namespace NormedSpace

variable {ι : Type*} [DecidableEq ι] {v u : ℝ → ℝ} {K : ℝ}

private noncomputable def rate (v : ℝ → ℝ) : List ι → ℝ → ι → ℝ
  | [], _, _ => 0
  | a :: l, s, i => (if i = a then v (s - l.length) else 0) + rate v l s i

private theorem rate_smooth (hv : IsUnitPulse v u K) (l : List ι) (i : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ rate v l s i) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    simp only [rate]
    split
    · exact (hv.smooth.comp (contDiff_id.sub contDiff_const)).add ih
    · exact contDiff_const.add ih

private theorem rate_nonneg (hv : IsUnitPulse v u K) (l : List ι) (s : ℝ) (i : ι) :
    0 ≤ rate v l s i := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (ite_nonneg (hv.nonneg _) le_rfl) ih

private theorem rate_start (hv : IsUnitPulse v u K) (l : List ι) (s : ℝ) (hs : s ≤ 0)
    (i : ι) : rate v l s i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [rate, ih, hv.before _ (sub_nonpos.mpr (hs.trans (Nat.cast_nonneg l.length)))]

private theorem rate_end (hv : IsUnitPulse v u K) (l : List ι) (s : ℝ) (hs : l.length ≤ s)
    (i : ι) : rate v l s i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    simp [rate, ih (by linarith), hv.after (s - l.length) (by linarith)]

private theorem rate_disjoint (hv : IsUnitPulse v u K) (l : List ι) (s : ℝ) (i j : ι)
    (hij : i ≠ j) : rate v l s i * rate v l s j = 0 := by
  induction l with
  | nil => simp [rate]
  | cons a l ih =>
    rcases le_total s (l.length : ℝ) with hs | hs
    · simpa only [rate, hv.before _ (sub_nonpos.mpr hs), ite_self, zero_add] using ih
    · by_cases hi : i = a
      · subst a
        simp [rate, hij.symm, rate_end hv l s hs]
      · simp [rate, hi, rate_end hv l s hs]

private theorem integral_rate (hv : IsUnitPulse v u K) (l : List ι) (i : ι)
    {s : ℝ} (hs : l.length ≤ s) : (∫ t in (0 : ℝ)..s, rate v l t i) = l.count i := by
  induction l with
  | nil => simp [rate]
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    specialize ih (by linarith)
    simp only [rate, List.count_cons, beq_iff_eq]
    by_cases h : i = a
    · subst a
      have hc := hv.smooth.continuous
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [intervalIntegral.integral_add (f := fun t ↦ v (t - l.length))
        ((hc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        ((rate_smooth hv l i).continuous.intervalIntegrable _ _), ih,
        intervalIntegral.integral_comp_sub_right,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hv.deriv x)
          (hc.intervalIntegrable _ _), hv.left _ (sub_nonpos.mpr (Nat.cast_nonneg _)),
        hv.right _ (by linarith), sub_zero, add_comm]
    · simpa [h, Ne.symm h] using ih

variable [Fintype ι]

private theorem sum_rate_le (hv : IsUnitPulse v u K) (l : List ι) (s : ℝ) :
    ∑ i, rate v l s i ≤ K := by
  induction l with
  | nil => simpa [rate] using (hv.nonneg 0).trans (hv.le 0)
  | cons a l ih =>
    simp only [rate, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rcases le_total s (l.length : ℝ) with hs | hs
    · rw [hv.before _ (sub_nonpos.mpr hs), zero_add]
      exact ih
    · simpa [rate_end hv l s hs] using hv.le (s - l.length)

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

private noncomputable def traj (u : ℝ → ℝ) (A : ι → E) : List ι → ℝ → E
  | [], _ => 1
  | a :: l, s => exp (u (s - l.length) • A a) * traj u A l s

omit [Fintype ι] [DecidableEq ι] [CompleteSpace E] in
private theorem traj_start (hv : IsUnitPulse v u K) (A : ι → E) (l : List ι) :
    traj u A l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [traj, hv.left _ (sub_nonpos.mpr (Nat.cast_nonneg _)), zero_smul, exp_zero, one_mul, ih]

omit [Fintype ι] [DecidableEq ι] [CompleteSpace E] in
private theorem traj_end (hv : IsUnitPulse v u K) (A : ι → E) (l : List ι)
    {s : ℝ} (hs : l.length ≤ s) :
    traj u A l s = (l.map fun i ↦ exp (A i)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    rw [traj, hv.right _ (by linarith), one_smul, ih (by linarith), List.map_cons,
      List.prod_cons]

private theorem traj_deriv (hv : IsUnitPulse v u K) (A : ι → E) (l : List ι) (s : ℝ) :
    HasDerivAt (traj u A l) ((∑ i, rate v l s i • A i) * traj u A l s) s := by
  induction l with
  | nil =>
    simp only [rate, zero_smul, Finset.sum_const_zero, zero_mul]
    exact hasDerivAt_const s (1 : E)
  | cons a l ih =>
    have hu : HasDerivAt (fun t : ℝ ↦ u (t - l.length)) (v (s - l.length)) s := by
      simpa [Function.comp_def] using
        (hv.deriv (s - l.length)).comp s ((hasDerivAt_id' s).sub_const (l.length : ℝ))
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A a) (u (s - l.length))).scomp s hu
    rw [show traj u A (a :: l) = fun t ↦ exp (u (t - l.length) • A a) * traj u A l t
      from funext fun _ ↦ by rw [traj]]
    refine (h.mul ih).congr_deriv ?_
    simp only [Function.comp_apply, rate, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_mul, smul_mul_assoc, mul_assoc]
    rcases le_total s (l.length : ℝ) with hs | hs
    · simp [hv.left _ (sub_nonpos.mpr hs)]
    · simp [rate_end hv l s hs]

/-- A smooth, non-overlapping, nonnegative control, with unit area
per occurrence and a common word evaluation across all choices of generators. -/
structure IsWordSchedule (E : Type*) [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (l : List ι) (β : ℝ → ι → ℝ) (M : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ β s i)
  nonneg : ∀ s i, 0 ≤ β s i
  le : ∀ s, ∑ i, β s i ≤ M
  disjoint : ∀ s i j, i ≠ j → β s i * β s j = 0
  off : ∀ s i, s ≤ 0 ∨ 1 ≤ s → β s i = 0
  area : ∀ i, (∫ s in (0 : ℝ)..1, β s i) = l.count i
  realizes : ∀ A : ι → E, ∃ U : ℝ → E, U 0 = 1 ∧
    (∀ s, HasDerivAt U ((∑ i, β s i • A i) * U s) s) ∧
    U 1 = (l.map fun i ↦ exp (A i)).prod

/-- **A common smooth schedule for all evaluations of a word.**
The time-one propagator is the ordered exponential product, with a
peak speed at most `K` times the word length for any `K > 1`. -/
theorem exists_word_schedule (E : Type*) [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (hK : 1 < K) (l : List ι) : ∃ β, IsWordSchedule E l β (K * l.length) := by
  obtain ⟨v, u, hv⟩ := exists_isUnitPulse hK
  let N := (l.length : ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨fun s i ↦ N * rate v l (N * s) i, fun i ↦ contDiff_const.mul
    ((rate_smooth hv l i).comp (contDiff_const.mul contDiff_id)),
    fun s i ↦ mul_nonneg hN (rate_nonneg hv _ _ _), fun s ↦ ?_, fun s i j hij ↦ ?_,
    fun s i hs ↦ ?_, fun i ↦ ?_, fun A ↦ ?_⟩
  · rw [← Finset.mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (sum_rate_le hv _ _) hN
  · rw [mul_mul_mul_comm, rate_disjoint hv l _ i j hij, mul_zero]
  · rcases hs with hs | hs
    · rw [rate_start hv l _ (mul_nonpos_of_nonneg_of_nonpos hN hs), mul_zero]
    · rw [rate_end hv l _ (le_mul_of_one_le_right hN hs), mul_zero]
  · by_cases h : N = 0
    · have hl : l = [] := List.length_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)
      simp [h, hl]
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun t ↦ rate v l t i) h, mul_zero, mul_one,
        integral_rate hv l i (s := N) le_rfl, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ h, one_mul]
  · refine ⟨fun s ↦ traj u A l (N * s), by simp only [mul_zero, traj_start hv], fun s ↦ ?_, ?_⟩
    · have h : HasDerivAt (fun t : ℝ ↦ N * t) N s := by
        simpa using (hasDerivAt_id' s).const_mul N
      refine ((traj_deriv hv A l (N * s)).scomp s h).congr_deriv ?_
      simp only [← smul_mul_assoc, Finset.smul_sum, mul_smul]
    · simpa only [mul_one] using traj_end hv A l (s := N) le_rfl

/-- **Exact speed threshold for a nonempty word.** The length
is the infimum of the admissible peaks, and is never attained. -/
theorem exists_word_schedule_iff (E : Type*) [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {l : List ι} (hl : l ≠ []) {M : ℝ} :
    (∃ β, IsWordSchedule E l β M) ↔ (l.length : ℝ) < M := by
  have hn : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hl
  constructor
  · rintro ⟨β, h⟩
    have hc : Continuous fun t ↦ ∑ i, β t i :=
      continuous_finsetSum _ fun i _ ↦ (h.smooth i).continuous
    have ha : (∫ t in (0 : ℝ)..1, ∑ i, β t i) = l.length := by
      rw [intervalIntegral.integral_finsetSum (f := fun i t ↦ β t i)
        fun i _ ↦ (h.smooth i).continuous.intervalIntegrable _ _]
      simp only [h.area, ← Nat.cast_sum]
      congr 1
      simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset ι))
        fun _ _ ↦ Finset.mem_univ _
    have hm : 0 < M := by
      have h₀ := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (f := fun t ↦ ∑ i, β t i) (g := fun _ ↦ M)
        zero_le_one (hc.intervalIntegrable _ _) intervalIntegrable_const (fun s _ ↦ h.le s)
      simpa [ha] using lt_of_lt_of_le (ha.symm ▸ hn : 0 < ∫ t in (0 : ℝ)..1, ∑ i, β t i) h₀
    have hzero (i) := h.off 0 i (Or.inl le_rfl)
    rw [← ha]
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ ↦ M) zero_lt_one hc.continuousOn continuousOn_const (fun s _ ↦ h.le s)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [hzero] using hm⟩
  · intro h
    simpa only [div_mul_cancel₀ _ hn.ne'] using exists_word_schedule E ((one_lt_div hn).mpr h) l

end NormedSpace
