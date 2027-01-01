/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.HeightKernel
public import QICLean.Probability.PositiveKernel
import Mathlib.Tactic.Linarith

/-!
# Height correlations and the decay of a symmetric semigroup

Consider finitely many integer heights, with positive jump rates equal
in the two directions and with a nonnegative, even, submodular
potential. Suppose a symmetric semigroup in a real Hilbert basis solves
the heat equation up to a scalar exponential factor and fixes a
nonnegative unit vector. Each height times this vector is assumed
square integrable. Then all two-time height correlations are nonnegative,
and their sum detects the exact norm decay on the orthogonal complement.

This is the implication from the coordinate heat equation to the
correlation criterion in [the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
It does not construct the semigroup or estimate its gap.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {r : ι → ℝ} {V : (ι → ℤ) → ℝ}

/-- Simultaneous inversion of the two heights preserves the kernel for
an even potential and equal upward and downward rates at each site. -/
theorem IsHeightKernel.neg {K : ℝ → (ι → ℤ) × (ι → ℤ) → ℝ}
    (h : IsHeightKernel (fun j ↦ r j.1) V K) (hr : ∀ i, 0 ≤ r i)
    (hV : ∀ x, 0 ≤ V x) (he : ∀ x, V (-x) = V x) {t : ℝ} (ht : 0 ≤ t) (x y : ι → ℤ) :
    K t (-x, -y) = K t (x, y) := by
  let L := fun s (z : (ι → ℤ) × (ι → ℤ)) ↦ K s (-z.1, -z.2)
  have hL : IsHeightKernel (fun j ↦ r j.1) V L := by
    constructor
    · intro a b
      simp [L, h.initial]
    · intro T hT
      obtain ⟨B, hb⟩ := h.bounded T hT
      exact ⟨B, fun s hs z ↦ hb s hs _⟩
    · intro s hs a b
      convert h.equation s hs (-a) (-b) using 1
      simp only [L, JumpEvolution.generator, he, Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hn (d : Bool) : -(heightStep (i, d) a) = heightStep (i, !d) (-a) := by
        ext k
        cases d <;> by_cases hk : k = i <;> simp [heightStep, hk, add_comm]
      rw [hn, hn]
      exact add_comm _ _
  exact congrFun (hL.eq h (fun j ↦ hr j.1) hV ht) (x, y)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric height evolution with equal upward and downward rates.
The scalar `c` accounts for the shift between the killed jump generator
and the normalization fixing `w`. For `H = V - ∑ r_j S_j` at ground
energy `e` take `c = e + ∑ r_j`, counting both directions. -/
structure IsHeightEvolution (b : HilbertBasis (ι → ℤ) ℝ E)
    (r : ι → ℝ) (V : (ι → ℤ) → ℝ) (c : ℝ) (S : ℝ → E →L[ℝ] E) (w : E) : Prop where
  rate_pos : ∀ i, 0 < r i
  nonneg : ∀ x, 0 ≤ V x
  even : ∀ x, V (-x) = V x
  submodular : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y
  zero : S 0 = 1
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t
  symmetric : ∀ t, 0 ≤ t → (S t).toLinearMap.IsSymmetric
  kernel : IsHeightKernel (fun j ↦ r j.1) V
    (fun t z ↦ Real.exp (-c * t) * ⟪b z.1, S t (b z.2)⟫_ℝ)
  unit : ‖w‖ = 1
  stationary : ∀ t, 0 ≤ t → S t w = w
  amplitude : ∀ i, 0 ≤ b.repr w i

namespace IsHeightEvolution

variable {b : HilbertBasis (ι → ℤ) ℝ E} {c : ℝ} {S : ℝ → E →L[ℝ] E} {w : E}

/-- Log-supermodularity in the normalization fixing the stationary vector. -/
theorem isMTP2 (h : IsHeightEvolution b r V c S w) {t : ℝ} (ht : 0 ≤ t) :
    IsMTP2 (fun z : (ι → ℤ) × (ι → ℤ) ↦ ⟪b z.1, S t (b z.2)⟫_ℝ) := by
  have H := (h.kernel.isMTP2 (fun j ↦ (h.rate_pos j.1).le) h.nonneg h.submodular ht).1
  refine ⟨fun z ↦ nonneg_of_mul_nonneg_right (H.1 z) (Real.exp_pos _), fun x y ↦ ?_⟩
  have hh := H.2 x y
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp _) _ (Real.exp _) _] at hh
  exact le_of_mul_le_mul_left hh (mul_pos (Real.exp_pos _) (Real.exp_pos _))

/-- The normalized kernel is strictly positive at every positive time. -/
theorem pos (h : IsHeightEvolution b r V c S w) {t : ℝ} (ht : 0 < t) (x y : ι → ℤ) :
    0 < ⟪b x, S t (b y)⟫_ℝ :=
  pos_of_mul_pos_right
    (h.kernel.pos (fun j ↦ h.rate_pos j.1) h.nonneg h.submodular ht x y) (Real.exp_pos _).le

variable [CompleteSpace E]

/-- The nonnegative stationary vector has strictly positive coordinates
satisfying the lattice condition. -/
theorem invariant (h : IsHeightEvolution b r V c S w) :
    (∀ i, 0 < b.repr w i) ∧ IsMTP2 (fun i ↦ b.repr w i) :=
  (h.isMTP2 zero_le_one).stationary_of_pos (h.symmetric _ zero_le_one)
    (h.pos one_pos) h.unit (h.stationary _ zero_le_one) h.amplitude

/-- Inversion leaves the stationary amplitude unchanged. -/
theorem amplitude_neg (h : IsHeightEvolution b r V c S w) (x : ι → ℤ) :
    b.repr w (-x) = b.repr w x := by
  have H := b.norm_le_and_eq_of_positive (h.symmetric _ zero_le_one) (h.pos one_pos)
    h.invariant.1 (h.stationary _ zero_le_one)
  have hl (y : E) (hy : S 1 (S 1 y) = y) : ∃ a : ℝ, y = a • w :=
    (H y).2 ((H y).1.antisymm (by simpa only [hy] using (H (S 1 y)).1))
  have hd := b.tendsto_diagonal_even (h.symmetric _ zero_le_one) (fun y ↦ (H y).1)
    h.unit (h.stationary _ zero_le_one) hl
  have hpow (n : ℕ) : S 1 ^ n = S (n : ℝ) := by
    induction n with
    | zero => simp [h.zero]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, h.add _ _ (by positivity) zero_le_one]
  have he (n : ℕ) : ⟪b (-x), (S 1 ^ (n + n)) (b (-x))⟫_ℝ =
      ⟪b x, (S 1 ^ (n + n)) (b x)⟫_ℝ := by
    rw [hpow]
    exact mul_left_cancel₀ (Real.exp_pos _).ne'
      (h.kernel.neg (fun i ↦ (h.rate_pos i).le) h.nonneg h.even (Nat.cast_nonneg _) x x)
  have hs := tendsto_nhds_unique (hd (-x)) ((hd x).congr' (.of_forall fun n ↦ (he n).symm))
  exact (le_of_sq_le_sq hs.le (h.amplitude _)).antisymm
    (le_of_sq_le_sq hs.ge (h.amplitude _))

/-- The ground-state mean of an odd observation vanishes. -/
theorem inner_eq_zero (h : IsHeightEvolution b r V c S w)
    {f : (ι → ℤ) → ℝ} (hf : ∀ i, f (-i) = -f i)
    {u : E} (hu : ∀ i, b.repr u i = f i * b.repr w i) : ⟪w, u⟫_ℝ = 0 := by
  have H : HasSum (fun i ↦ b.repr w i * (f i * b.repr w i)) ⟪w, u⟫_ℝ := by
    simp_rw [← hu]
    simpa only [b.repr_apply_apply, real_inner_comm _ w] using b.hasSum_inner_mul_inner w u
  have he := (Equiv.neg (ι → ℤ)).tsum_eq (fun i ↦ b.repr w i * (f i * b.repr w i))
  simp only [Equiv.neg_apply, h.amplitude_neg, hf, neg_mul, mul_neg, tsum_neg, H.tsum_eq] at he
  linarith

/-- A two-time correlation between increasing observations is nonnegative
if the first observation is odd. This includes time zero. -/
theorem correlation_nonneg (h : IsHeightEvolution b r V c S w)
    {f g : (ι → ℤ) → ℝ} (hf : Monotone f) (hg : Monotone g)
    (ho : ∀ i, f (-i) = -f i) {u v : E}
    (hu : ∀ i, b.repr u i = f i * b.repr w i)
    (hv : ∀ i, b.repr v i = g i * b.repr w i)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ⟪u, S t v⟫_ℝ := by
  have H := (h.isMTP2 ht).inner_cov_nonneg (h.symmetric t ht) (h.stationary t ht)
    h.unit h.invariant.2 hf hg hu hv
  rwa [h.inner_eq_zero ho hu, zero_mul] at H

/-- The two assertions of the height correlation criterion. Each `u i`
is the stationary vector multiplied by the height at site `i`. A rate
with an arbitrary finite prefactor for the sum of all correlations is
equivalent to a norm estimate with prefactor one on the orthogonal
complement. The theorem estimates no rate. -/
theorem correlations (h : IsHeightEvolution b r V c S w) {u : ι → E}
    (hu : ∀ i x, b.repr (u i) x = (x i : ℝ) * b.repr w x) :
    (∀ i j t, 0 ≤ t → 0 ≤ ⟪u i, S t (u j)⟫_ℝ) ∧
    ∀ m : ℝ, (∀ t, 0 ≤ t → ∀ y, ⟪w, y⟫_ℝ = 0 → ‖S t y‖ ≤ Real.exp (-m * t) * ‖y‖) ↔
      ∃ C : ℝ, ∀ t, 0 ≤ t → (∑ i, ∑ j, ⟪u i, S t (u j)⟫_ℝ) ≤ C * Real.exp (-m * t) := by
  constructor
  · intro i j t ht
    exact h.correlation_nonneg (f := fun x ↦ (x i : ℝ)) (g := fun x ↦ (x j : ℝ))
      (fun _ _ hxy ↦ Int.cast_le.mpr (hxy i)) (fun _ _ hxy ↦ Int.cast_le.mpr (hxy j))
      (by simp) (hu i) (hu j) ht
  · intro m
    have hu' (x : ι → ℤ) : b.repr (∑ i, u i) x = (∑ i, (x i : ℝ)) * b.repr w x := by
      simp only [b.repr_apply_apply, inner_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simpa only [b.repr_apply_apply] using hu i x
    have hz := h.inner_eq_zero (f := fun x ↦ ∑ i, (x i : ℝ)) (by simp) hu'
    have H := norm_le_iff_rank_decay_of_pos_semigroup h.zero h.add h.symmetric (h.pos one_pos)
      (fun t ht ↦ h.isMTP2 ht.le) h.unit h.stationary h.amplitude sum_int_add_one_le_of_lt hu' m
    simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, map_sum, sum_inner] at H
    simpa only [inner_sum] using H

end IsHeightEvolution

end ProbabilityTheory
