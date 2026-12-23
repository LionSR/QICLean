/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Maximal variance and the minimum enclosing radius

For a nonempty finite family in a real inner-product space, the maximum variance over
probability weights is the squared minimum enclosing radius. The mean of every
maximizing distribution is the center, and its positive weights occur only at points on
the enclosing sphere. These properties also characterize all maximizing distributions.

This extends the planar variance-radius identity in [Audenaert, Theorem 3 and Lemma 2
(arXiv:0907.3913)](https://arxiv.org/abs/0907.3913). The proof varies the probability
distribution toward each point mass and uses compactness only for the weights.
-/

@[expose] public section

namespace FinitePointFamily

open scoped BigOperators InnerProductSpace
open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The probability-weight vectors on a finite index type. -/
def probabilityWeights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem isCompact_probabilityWeights : IsCompact (probabilityWeights ι) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : ι → ℝ) 1)).of_isClosed_subset
  · rw [show probabilityWeights ι =
        (⋂ i, {p : ι → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} from by
          ext p
          simp [probabilityWeights]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · intro p hp
    refine ⟨hp.1, fun i => ?_⟩
    change p i ≤ (1 : ℝ)
    rw [← hp.2]
    exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)

/-- The weighted mean of a finite family. -/
noncomputable def mean (x : ι → E) (p : ι → ℝ) : E :=
  ∑ i, p i • x i

/-- The weighted squared distance from the mean. -/
noncomputable def variance (x : ι → E) (p : ι → ℝ) : ℝ :=
  ∑ i, p i * ‖x i - mean x p‖ ^ 2

/-- The weighted squared distance from a center is the variance plus the squared
distance of that center from the mean. -/
theorem sum_sq_dist_eq_variance_add (x : ι → E) {p : ι → ℝ} (hp : ∑ i, p i = 1) (c : E) :
    ∑ i, p i * ‖x i - c‖ ^ 2 = variance x p + ‖mean x p - c‖ ^ 2 := by
  let m := mean x p
  have hcenter : (∑ i, p i • (x i - m)) = 0 := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul]
    exact sub_self m
  have hcross : (∑ i, p i * ⟪x i - m, m - c⟫_ℝ) = 0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, hcenter, inner_zero_left]
  calc
    ∑ i, p i * ‖x i - c‖ ^ 2 =
        ∑ i, (p i * ‖x i - m‖ ^ 2 + 2 * (p i * ⟪x i - m, m - c⟫_ℝ) +
          p i * ‖m - c‖ ^ 2) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sub_add_sub_cancel (x i) m c, norm_add_sq_real]
      ring
    _ = variance x p + ‖m - c‖ ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hcross, ← sum_mul, hp]
      simp [variance, m]

/-- Any sphere enclosing the family bounds every probability variance, with a
nonnegative correction for displacement of its center from the mean. -/
theorem variance_add_sq_dist_le_of_enclosing (x : ι → E) {p : ι → ℝ}
    (hp : p ∈ probabilityWeights ι) (c : E) {s : ℝ} (hs : ∀ i, ‖x i - c‖ ^ 2 ≤ s) :
    variance x p + ‖mean x p - c‖ ^ 2 ≤ s := by
  rw [← sum_sq_dist_eq_variance_add x hp.2]
  calc
    ∑ i, p i * ‖x i - c‖ ^ 2 ≤ ∑ i, p i * s :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hp.1 i)
    _ = s := by rw [← sum_mul, hp.2, one_mul]

private noncomputable def towardPoint [DecidableEq ι] (p : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  fun j => (1 - t) * p j + if j = i then t else 0

private lemma towardPoint_mem [DecidableEq ι] {p : ι → ℝ} (hp : p ∈ probabilityWeights ι)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    towardPoint p i t ∈ probabilityWeights ι := by
  refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 j)) ?_, ?_⟩
  · split_ifs <;> positivity
  · simp [towardPoint, sum_add_distrib, ← mul_sum, hp.2]

private lemma mean_towardPoint [DecidableEq ι] (x : ι → E) (p : ι → ℝ) (i : ι) (t : ℝ) :
    mean x (towardPoint p i t) = (1 - t) • mean x p + t • x i := by
  simp only [mean, towardPoint, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
  congr 1
  simp [ite_smul]

omit [InnerProductSpace ℝ E] in
private lemma sum_sq_dist_towardPoint [DecidableEq ι] (x : ι → E) (p : ι → ℝ)
    (i : ι) (t : ℝ) (c : E) :
    ∑ j, towardPoint p i t j * ‖x j - c‖ ^ 2 =
      (1 - t) * (∑ j, p j * ‖x j - c‖ ^ 2) + t * ‖x i - c‖ ^ 2 := by
  simp only [towardPoint, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  congr 1
  simp [ite_mul]

private lemma variance_towardPoint [DecidableEq ι] (x : ι → E) {p : ι → ℝ}
    (hp : p ∈ probabilityWeights ι) (i : ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    variance x (towardPoint p i t) =
      (1 - t) * variance x p + t * (1 - t) * ‖x i - mean x p‖ ^ 2 := by
  have hq := (towardPoint_mem hp i ht ht').2
  have h := sum_sq_dist_eq_variance_add x hq (mean x p)
  rw [sum_sq_dist_towardPoint, mean_towardPoint, show
    (1 - t) • mean x p + t • x i - mean x p = t • (x i - mean x p) from by
      rw [sub_smul, one_smul, smul_sub]
      abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow] at h
  change (1 - t) * variance x p + t * ‖x i - mean x p‖ ^ 2 =
    variance x (towardPoint p i t) + t ^ 2 * ‖x i - mean x p‖ ^ 2 at h
  linarith

/-- The mean of a variance-maximizing distribution encloses the family at squared
radius equal to the attained variance. -/
theorem sq_dist_mean_le_variance_of_maximizer (x : ι → E) {p : ι → ℝ}
    (hp : p ∈ probabilityWeights ι)
    (hmax : ∀ q ∈ probabilityWeights ι, variance x q ≤ variance x p) (i : ι) :
    ‖x i - mean x p‖ ^ 2 ≤ variance x p := by
  classical
  by_contra! h
  let D := ‖x i - mean x p‖ ^ 2
  let V := variance x p
  have hV : 0 ≤ V := sum_nonneg fun j _ => mul_nonneg (hp.1 j) (sq_nonneg _)
  have hD : 0 < D := hV.trans_lt h
  let t := (D - V) / (2 * D)
  have ht : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
  have ht' : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * D)).mpr (by linarith)
  have heq : t * (2 * D) = D - V := div_mul_cancel₀ _ (by positivity)
  have hq := hmax (towardPoint p i t) (towardPoint_mem hp i ht.le ht')
  rw [variance_towardPoint x hp i ht.le ht'] at hq
  change (1 - t) * V + t * (1 - t) * D ≤ V at hq
  have hgain := mul_pos ht (sub_pos.mpr (show V < D from h))
  have hs := congrArg (fun y : ℝ => t * y) heq
  nlinarith only [hgain, hs, hq]

/-- Every nonempty finite family has a maximizing probability distribution. This
uses no finite-dimensionality or completeness hypothesis on the ambient space. -/
theorem exists_variance_maximizer [Nonempty ι] (x : ι → E) :
    ∃ p ∈ probabilityWeights ι, ∀ q ∈ probabilityWeights ι, variance x q ≤ variance x p := by
  classical
  let i : ι := Classical.choice ‹Nonempty ι›
  have hP : (probabilityWeights ι).Nonempty := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, by simp⟩
    change 0 ≤ (if j = i then 1 else 0 : ℝ)
    split_ifs <;> positivity
  have hc : Continuous (variance x) := by
    unfold variance mean
    fun_prop
  obtain ⟨p, hp, hmax⟩ := isCompact_probabilityWeights.exists_isMaxOn hP hc.continuousOn
  exact ⟨p, hp, fun q hq => hmax hq⟩

/-- If all squared distances from a center are bounded by a scalar, attainment
of that scalar as a variance forces positive weights to be on the sphere and
forces the mean to equal the center. The two conditions also suffice. -/
theorem variance_eq_enclosingSquared_iff (x : ι → E) {p : ι → ℝ}
    (hp : p ∈ probabilityWeights ι) {c : E} {s : ℝ} (hs : ∀ i, ‖x i - c‖ ^ 2 ≤ s) :
    variance x p = s ↔ mean x p = c ∧ ∀ i, 0 < p i → ‖x i - c‖ ^ 2 = s := by
  constructor
  · intro hv
    have hb := variance_add_sq_dist_le_of_enclosing x hp c hs
    have hzero : ‖mean x p - c‖ = 0 := by nlinarith [norm_nonneg (mean x p - c)]
    have hm := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    refine ⟨hm, fun i hi => ?_⟩
    have hsum : ∑ j, p j * (s - ‖x j - c‖ ^ 2) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul]
      rw [sum_sq_dist_eq_variance_add x hp.2, hv, hm, sub_self, norm_zero]
      ring
    have hterm := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp.1 j) (sub_nonneg.mpr (hs j)))).mp hsum i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne')).symm
  · rintro ⟨hm, hsupport⟩
    have heq (i : ι) : p i * ‖x i - c‖ ^ 2 = p i * s := by
      by_cases hi : 0 < p i
      · rw [hsupport i hi]
      · rw [le_antisymm (le_of_not_gt hi) (hp.1 i), zero_mul, zero_mul]
    rw [variance, hm]
    simp only [heq, ← sum_mul, hp.2, one_mul]

/-- The exact maximum variance is the least squared enclosing radius, both
attained. Any enclosing squared radius at another center exceeds the optimum
by at least the squared displacement. -/
theorem exists_variance_enclosing_certificate [Nonempty ι] (x : ι → E) :
    ∃ p ∈ probabilityWeights ι,
      (∀ i, ‖x i - mean x p‖ ^ 2 ≤ variance x p) ∧
      (∀ i, 0 < p i → ‖x i - mean x p‖ ^ 2 = variance x p) ∧
      (∀ q ∈ probabilityWeights ι, variance x q ≤ variance x p) ∧
      ∀ (c : E) (s : ℝ), (∀ i, ‖x i - c‖ ^ 2 ≤ s) →
        variance x p + ‖mean x p - c‖ ^ 2 ≤ s := by
  obtain ⟨p, hp, hmax⟩ := exists_variance_maximizer x
  have hs := sq_dist_mean_le_variance_of_maximizer x hp hmax
  exact ⟨p, hp, hs, ((variance_eq_enclosingSquared_iff x hp hs).mp rfl).2,
    hmax, fun c _ hc => variance_add_sq_dist_le_of_enclosing x hp c hc⟩

/-- A distribution is variance-maximizing exactly when its mean encloses all points
with squared radius at most that distribution's variance. -/
theorem variance_maximizer_iff (x : ι → E) {p : ι → ℝ} (hp : p ∈ probabilityWeights ι) :
    (∀ q ∈ probabilityWeights ι, variance x q ≤ variance x p) ↔
      ∀ i, ‖x i - mean x p‖ ^ 2 ≤ variance x p := by
  refine ⟨sq_dist_mean_le_variance_of_maximizer x hp, fun hs q hq => ?_⟩
  have hb := variance_add_sq_dist_le_of_enclosing x hq (mean x p) hs
  linarith [sq_nonneg ‖mean x q - mean x p‖]

/-- Twice the variance is the mean squared pairwise distance of two independent
samples of the same distribution. -/
theorem sum_pairwise_sq_dist_eq_two_variance (x : ι → E) {p : ι → ℝ}
    (hp : ∑ i, p i = 1) :
    ∑ i, ∑ j, p i * p j * ‖x j - x i‖ ^ 2 = 2 * variance x p := by
  calc
    (∑ i, ∑ j, p i * p j * ‖x j - x i‖ ^ 2) =
        ∑ i, p i * (variance x p + ‖x i - mean x p‖ ^ 2) := by
      refine sum_congr rfl fun i _ => ?_
      rw [norm_sub_rev (x i) (mean x p)]
      simp only [mul_assoc, ← mul_sum, sum_sq_dist_eq_variance_add x hp]
    _ = 2 * variance x p := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, hp, one_mul]
      change variance x p + variance x p = 2 * variance x p
      ring

/-- A pairwise squared distance bound controls the variance, with the diagonal
terms contributing nothing. In particular, concentrated probability weights
improve the estimate over the bound that uses all pairs. -/
theorem two_variance_le_pairwise_bound (x : ι → E) {p : ι → ℝ}
    (hp : p ∈ probabilityWeights ι) {D : ℝ} (hD : ∀ i j, i ≠ j → ‖x j - x i‖ ^ 2 ≤ D) :
    2 * variance x p ≤ (1 - ∑ i, (p i) ^ 2) * D := by
  classical
  rw [← sum_pairwise_sq_dist_eq_two_variance x hp.2]
  calc
    (∑ i, ∑ j, p i * p j * ‖x j - x i‖ ^ 2) ≤
        ∑ i, ∑ j, p i * p j * (if i = j then 0 else D) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp.1 i) (hp.1 j))
      by_cases h : i = j
      · simp [h]
      · simpa only [ite_eq_right h] using hD i j h
    _ = (1 - ∑ i, (p i) ^ 2) * D := by
      have hrow (i : ι) :
          (∑ j, p i * p j * (if i = j then 0 else D)) = (p i - (p i) ^ 2) * D := by
        simp_rw [show ∀ j, (if i = j then (0 : ℝ) else D) = D - (if i = j then D else 0)
          from fun j => by split_ifs <;> simp, mul_sub, sum_sub_distrib]
        rw [← sum_mul, ← mul_sum, hp.2, mul_one]
        simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
        ring
      simp only [hrow, ← sum_mul, sum_sub_distrib, hp.2]

end FinitePointFamily
