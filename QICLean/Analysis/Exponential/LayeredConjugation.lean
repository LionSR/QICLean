/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import QICLean.Analysis.Exponential.ExpConjugation

/-!
# Conjugation by the exponential of a layered matrix

Let `H = ∑_{j < n} W_j`, where `W_i` and `W_j` commute for `|i - j| ≥ 2` and `‖W_j‖ ≤ w`, and let
`A` commute with `W_j` for `j ≥ 1`. In an iterated commutator of `A` with the layers, each new
commutator involves a layer reached before or the next one. The number of the nonzero iterated
commutators of order `m` is therefore at most the Bell number `B_m`, and
`‖e^{zH} A e^{-zH}‖ ≤ ‖A‖ exp(e^{2w|z|} - 1)` for every complex `z`, independently of `n`.

## Main results

* `Matrix.norm_exp_conjugation_layers_le`: the bound for all complex `z`.

## References

* H. Araki, *Gibbs states of a one dimensional quantum lattice*, Commun. Math. Phys. 14 (1969).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset GaussianFilter

namespace Matrix

/-- The sums `∑_k (k + p)^m / k!` of Dobiński's formula; at `p = 0` this is `e` times the Bell
number `B_m`. -/
private noncomputable def bellSum (m p : ℕ) : ℝ := ∑' k : ℕ, ((k + p : ℕ) : ℝ) ^ m / k.factorial

private theorem summable_bellSum (m p : ℕ) :
    Summable fun k : ℕ ↦ ((k + p : ℕ) : ℝ) ^ m / k.factorial := by
  have h := (Real.summable_pow_div_factorial (Real.exp 1)).mul_left (m.factorial * Real.exp p)
  refine h.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have h1 := Real.pow_div_factorial_le_exp ((k + p : ℕ) : ℝ) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ (Real.exp ((k + p : ℕ) : ℝ) * m.factorial) / k.factorial := by gcongr
    _ = _ := by
      rw [← Real.exp_natCast_mul, mul_one, Nat.cast_add, Real.exp_add]
      ring

private theorem bellSum_nonneg (m p : ℕ) : 0 ≤ bellSum m p :=
  tsum_nonneg fun k ↦ by positivity

private theorem bellSum_zero (p : ℕ) : bellSum 0 p = Real.exp 1 := by
  rw [bellSum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp

private theorem bellSum_succ (m p : ℕ) :
    bellSum (m + 1) p = p * bellSum m p + bellSum m (p + 1) := by
  have h1 : bellSum m (p + 1) = ∑' k : ℕ, (k : ℝ) * (((k + p : ℕ) : ℝ) ^ m / k.factorial) := by
    have hs : Summable fun k : ℕ ↦ (k : ℝ) * (((k + p : ℕ) : ℝ) ^ m / k.factorial) := by
      refine (summable_bellSum (m + 1) p).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
      rw [pow_succ', mul_div_assoc]
      gcongr
      exact Nat.le_add_right k p
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, bellSum]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.factorial_succ, show k + 1 + p = k + (p + 1) by ring]
    push_cast
    field_simp
  have hs : Summable fun k : ℕ ↦ (k : ℝ) * (((k + p : ℕ) : ℝ) ^ m / k.factorial) := by
    refine (summable_bellSum (m + 1) p).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [pow_succ', mul_div_assoc]
    gcongr
    exact Nat.le_add_right k p
  rw [h1, bellSum, bellSum, ← tsum_mul_left, ← ((summable_bellSum m p).mul_left _).tsum_add hs]
  refine tsum_congr fun k ↦ ?_
  push_cast
  ring

/-- The exponential generating function of `m ↦ bellSum m 0`. -/
private theorem sum_pow_mul_bellSum_le {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    ∑ m ∈ range M, x ^ m / m.factorial * bellSum m 0 ≤ Real.exp (Real.exp x) := by
  simp only [bellSum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun m _ ↦ (summable_bellSum m 0).mul_left _,
    show Real.exp (Real.exp x) = ∑' k : ℕ, Real.exp x ^ k / k.factorial by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_sum fun m _ ↦ (summable_bellSum m 0).mul_left _)
    (Real.summable_pow_div_factorial _)
  have h := Real.sum_le_exp_of_nonneg (x := k * x) (by positivity) M
  rw [Real.exp_natCast_mul] at h
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ k.factorial))
  rw [sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [add_zero, mul_pow]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem norm_commutatorCLM_layers_pow_le_aux {W : ℕ → Matrix n n ℂ} {N : ℕ}
    (hN : ∀ j, N ≤ j → W j = 0) (hW : ∀ i j, i + 2 ≤ j → Commute (W i) (W j)) {w : ℝ}
    (hw : ∀ j, ‖W j‖ ≤ w) (m p : ℕ) (A : Matrix n n ℂ) (hA : ∀ j, p + 1 ≤ j → Commute (W j) A) :
    ‖(commutatorCLM (∑ j ∈ range N, W j) ^ m) A‖ ≤
      Real.exp (-1) * (2 * w) ^ m * bellSum m p * ‖A‖ := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw 0)
  induction m generalizing p A with
  | zero =>
    rw [bellSum_zero, pow_zero, pow_zero, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]
    rfl
  | succ m ih =>
    have hc (j : ℕ) : ‖W j * A - A * W j‖ ≤ 2 * w * ‖A‖ := by
      calc _ ≤ ‖W j‖ * ‖A‖ + ‖A‖ * ‖W j‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ w * ‖A‖ + ‖A‖ * w := by gcongr <;> exact hw j
        _ = _ := by ring
    set Y := ∑ j ∈ range p, (W j * A - A * W j) with hY
    set Z := W p * A - A * W p with hZ
    have hsplit : commutatorCLM (∑ j ∈ range N, W j) A = Y + Z := by
      have hz (k : ℕ) (hk : ∀ j, k ≤ j → W j * A - A * W j = 0) (l : ℕ) (hl : k ≤ l) :
          ∑ j ∈ range k, (W j * A - A * W j) = ∑ j ∈ range l, (W j * A - A * W j) :=
        sum_subset (range_mono hl) fun j _ hj ↦ hk j (not_lt.1 fun h ↦ hj (mem_range.2 h))
      rw [commutatorCLM_apply, sum_mul, mul_sum, ← sum_sub_distrib,
        hz N (fun j hj ↦ by simp [hN j hj]) _ (le_max_left N (p + 1)),
        ← hz (p + 1) (fun j hj ↦ sub_eq_zero.2 (hA j hj)) _ (le_max_right N (p + 1)),
        sum_range_succ]
    have hYc (j : ℕ) (hj : p + 1 ≤ j) : Commute (W j) Y := by
      refine Commute.sum_right _ _ _ fun i hi ↦ ?_
      have h1 : Commute (W j) (W i) := (hW i j (by have := mem_range.1 hi; omega)).symm
      exact (h1.mul_right (hA j hj)).sub_right ((hA j hj).mul_right h1)
    have hZc (j : ℕ) (hj : p + 1 + 1 ≤ j) : Commute (W j) Z := by
      have h1 : Commute (W j) (W p) := (hW p j (by omega)).symm
      have h2 := hA j (by omega)
      exact (h1.mul_right h2).sub_right (h2.mul_right h1)
    have hYn : ‖Y‖ ≤ p * (2 * w * ‖A‖) := by
      refine (norm_sum_le_of_le _ fun j _ ↦ hc j).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    have hb1 := bellSum_nonneg m p
    have hb2 := bellSum_nonneg m (p + 1)
    rw [pow_succ, mul_apply_eq_comp, hsplit, map_add]
    calc _ ≤ Real.exp (-1) * (2 * w) ^ m * bellSum m p * ‖Y‖ +
          Real.exp (-1) * (2 * w) ^ m * bellSum m (p + 1) * ‖Z‖ :=
          (norm_add_le _ _).trans (add_le_add (ih p Y hYc) (ih (p + 1) Z hZc))
      _ ≤ Real.exp (-1) * (2 * w) ^ m * bellSum m p * (p * (2 * w * ‖A‖)) +
          Real.exp (-1) * (2 * w) ^ m * bellSum m (p + 1) * (2 * w * ‖A‖) := by
          gcongr
          exact hc p
      _ = _ := by
          rw [bellSum_succ]
          ring

/-- Growth of the iterated commutators with the first `N` layers. -/
private theorem norm_commutatorCLM_layers_pow_le {W : ℕ → Matrix n n ℂ}
    (hW : ∀ i j, i + 2 ≤ j → Commute (W i) (W j)) {w : ℝ} (hw : ∀ j, ‖W j‖ ≤ w) (N m : ℕ)
    (A : Matrix n n ℂ) (hA : ∀ j, 1 ≤ j → Commute (W j) A) :
    ‖(commutatorCLM (∑ j ∈ range N, W j) ^ m) A‖ ≤
      Real.exp (-1) * (2 * w) ^ m * bellSum m 0 * ‖A‖ := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw 0)
  let W' : ℕ → Matrix n n ℂ := fun j ↦ if j < N then W j else 0
  have hsumW : ∑ j ∈ range N, W j = ∑ j ∈ range N, W' j :=
    sum_congr rfl fun j hj ↦ (ite_eq_left (mem_range.1 hj)).symm
  have hgrow := norm_commutatorCLM_layers_pow_le_aux (W := W') (N := N) (w := w)
    (fun j hj ↦ ite_eq_right (not_lt.2 hj))
    (fun i j hij ↦ by
      dsimp only [W']
      split_ifs
      exacts [hW i j hij, Commute.zero_right _, Commute.zero_left _, Commute.zero_left _])
    (fun j ↦ by
      dsimp only [W']
      split_ifs
      exacts [hw j, by rwa [norm_zero]])
    m 0 A (fun j hj ↦ by
      dsimp only [W']
      split_ifs
      exacts [hA j hj, Commute.zero_left _])
  rwa [← hsumW] at hgrow

/-- **Conjugation by a layered exponential.** Let `H = ∑_{j < N} W_j`, where `W_i` and `W_j`
commute for `j ≥ i + 2` and `‖W_j‖ ≤ w`, and let `A` commute with `W_j` for `j ≥ 1`. Then
`‖e^{zH} A e^{-zH}‖ ≤ ‖A‖ exp(e^{2w|z|} - 1)` for every complex `z`. The bound does not depend on
the number `N` of layers. -/
theorem norm_exp_conjugation_layers_le {W : ℕ → Matrix n n ℂ} (N : ℕ)
    (hW : ∀ i j, i + 2 ≤ j → Commute (W i) (W j)) {w : ℝ} (hw : ∀ j, ‖W j‖ ≤ w)
    {A : Matrix n n ℂ} (hA : ∀ j, 1 ≤ j → Commute (W j) A) (z : ℂ) :
    ‖NormedSpace.exp (z • ∑ j ∈ range N, W j) * A *
        NormedSpace.exp (-(z • ∑ j ∈ range N, W j))‖ ≤
      ‖A‖ * Real.exp (Real.exp (2 * w * ‖z‖) - 1) := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw 0)
  have hgrow (m : ℕ) := norm_commutatorCLM_layers_pow_le hW hw N m A hA
  set H := ∑ j ∈ range N, W j
  have hsum := ContinuousLinearMap.hasSum_exp_smul_apply_pow (commutatorCLM H) z A
  rw [exp_smul_commutatorCLM_apply] at hsum
  refine le_of_tendsto hsum.tendsto_sum_nat.norm (Filter.Eventually.of_forall fun M ↦ ?_)
  calc _ ≤ ∑ m ∈ range M, Real.exp (-1) * ‖A‖ *
        ((2 * w * ‖z‖) ^ m / m.factorial * bellSum m 0) := by
        refine norm_sum_le_of_le _ fun m _ ↦ ?_
        rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
        calc _ ≤ ‖z‖ ^ m / m.factorial * (Real.exp (-1) * (2 * w) ^ m * bellSum m 0 * ‖A‖) := by
              gcongr
              exact hgrow m
          _ = _ := by
              rw [mul_pow (2 * w)]
              ring
    _ ≤ Real.exp (-1) * ‖A‖ * Real.exp (Real.exp (2 * w * ‖z‖)) := by
        rw [← mul_sum]
        gcongr
        exact sum_pow_mul_bellSum_le (by positivity) M
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring

/-- Iterated commutators of order `m` involve only the first `m` layers. -/
private theorem commutatorCLM_layers_pow_eq {W : ℕ → Matrix n n ℂ}
    (hW : ∀ i j, i + 2 ≤ j → Commute (W i) (W j)) {N N' : ℕ} (hN : N ≤ N') (m p : ℕ)
    (hm : m + p ≤ N) (A : Matrix n n ℂ) (hA : ∀ j, p + 1 ≤ j → Commute (W j) A) :
    (commutatorCLM (∑ j ∈ range N, W j) ^ m) A = (commutatorCLM (∑ j ∈ range N', W j) ^ m) A := by
  induction m generalizing p A with
  | zero => rfl
  | succ m ih =>
    have hz (l : ℕ) (hl : p + 1 ≤ l) : commutatorCLM (∑ j ∈ range l, W j) A =
        ∑ j ∈ range (p + 1), (W j * A - A * W j) := by
      rw [commutatorCLM_apply, sum_mul, mul_sum, ← sum_sub_distrib]
      exact (sum_subset (range_mono hl) fun j _ hj ↦
        sub_eq_zero.2 (hA j (not_lt.1 fun h ↦ hj (mem_range.2 h)))).symm
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hz N (by omega),
      hz N' (by omega)]
    refine ih (p + 1) (by omega) _ fun j hj ↦ Commute.sum_right _ _ _ fun i hi ↦ ?_
    have h1 : Commute (W j) (W i) := (hW i j (by have := mem_range.1 hi; omega)).symm
    have h2 := hA j (by omega)
    exact (h1.mul_right h2).sub_right (h2.mul_right h1)

/-- **Locality of a layered conjugation.** In the setting of
`Matrix.norm_exp_conjugation_layers_le`, omitting all layers from the `N`-th on changes
`e^{zH} A e^{-zH}` by at most `2 ‖A‖ θ^N exp(e^{2w|z|/θ} - 1)`, for every `0 < θ ≤ 1`. The
conjugation is therefore approximated by the first `N` layers with an error smaller than every
exponential in `N`. -/
theorem norm_exp_conjugation_layers_sub_le {W : ℕ → Matrix n n ℂ} {N N' : ℕ} (hN : N ≤ N')
    (hW : ∀ i j, i + 2 ≤ j → Commute (W i) (W j)) {w : ℝ} (hw : ∀ j, ‖W j‖ ≤ w)
    {A : Matrix n n ℂ} (hA : ∀ j, 1 ≤ j → Commute (W j) A) (z : ℂ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ‖NormedSpace.exp (z • ∑ j ∈ range N', W j) * A *
          NormedSpace.exp (-(z • ∑ j ∈ range N', W j)) -
        NormedSpace.exp (z • ∑ j ∈ range N, W j) * A *
          NormedSpace.exp (-(z • ∑ j ∈ range N, W j))‖ ≤
      2 * ‖A‖ * θ ^ N * Real.exp (Real.exp (2 * w * ‖z‖ / θ) - 1) := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw 0)
  have hs (l : ℕ) := ContinuousLinearMap.hasSum_exp_smul_apply_pow
    (commutatorCLM (∑ j ∈ range l, W j)) z A
  have hsum := (hs N').sub (hs N)
  rw [exp_smul_commutatorCLM_apply, exp_smul_commutatorCLM_apply] at hsum
  refine le_of_tendsto hsum.tendsto_sum_nat.norm (Filter.Eventually.of_forall fun M ↦ ?_)
  calc _ ≤ ∑ m ∈ range M, 2 * Real.exp (-1) * ‖A‖ * θ ^ N *
        ((2 * w * ‖z‖ / θ) ^ m / m.factorial * bellSum m 0) := by
        refine norm_sum_le_of_le _ fun m _ ↦ ?_
        have hb := bellSum_nonneg m 0
        rcases le_or_gt m N with hm | hm
        · rw [commutatorCLM_layers_pow_eq hW hN m 0 hm A hA, sub_self, norm_zero]
          positivity
        rw [← smul_sub, norm_smul, norm_div, norm_pow, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ θ ^ N / θ ^ m :=
          (one_le_div (by positivity)).2 (pow_le_pow_of_le_one hθ.le hθ1 hm.le)
        calc _ ≤ ‖z‖ ^ m / m.factorial *
              (2 * (Real.exp (-1) * (2 * w) ^ m * bellSum m 0 * ‖A‖)) := by
              gcongr
              rw [two_mul]
              exact (norm_sub_le _ _).trans (add_le_add
                (norm_commutatorCLM_layers_pow_le hW hw N' m A hA)
                (norm_commutatorCLM_layers_pow_le hW hw N m A hA))
          _ ≤ ‖z‖ ^ m / m.factorial *
              (2 * (Real.exp (-1) * (2 * w) ^ m * bellSum m 0 * ‖A‖)) * (θ ^ N / θ ^ m) :=
              le_mul_of_one_le_right (by positivity) h1
          _ = _ := by
              rw [div_pow, mul_pow (2 * w)]
              ring
    _ ≤ 2 * Real.exp (-1) * ‖A‖ * θ ^ N * Real.exp (Real.exp (2 * w * ‖z‖ / θ)) := by
        rw [← mul_sum]
        gcongr
        exact sum_pow_mul_bellSum_le (by positivity) M
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring

end Matrix
