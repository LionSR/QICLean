/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.LongRangeOrder
import QICLean.ManyBody.ReflectionPositivity.LatticeGreenBound
import QICLean.ManyBody.ReflectionPositivity.TorusMoments

/-!
# Numerical bounds for the sums `I_ℓ` and `Ĩ_ℓ`

In every dimension `d ≥ 3` the sums of Theorem `thm LRO nn` satisfy `I_ℓ ≤ 1.17` and
`Ĩ_ℓ ≤ 0.414` on all sufficiently large tori of even side length. In particular `2 I_ℓ Ĩ_ℓ < 1`,
which is the condition for long-range order of the Heisenberg antiferromagnet of spin `1/2`. In
dimension two, `I_ℓ ≤ 1.3934` and `Ĩ_ℓ ≤ 0.6471`, and `(1 - J²/J¹) I_ℓ Ĩ_ℓ < 1` is the condition
for long-range order of the ground state for spin `1/2`.

The terms of `k` and `k + π` are added, `(1 - u²)^{-1/2}` is bounded by a Taylor polynomial in `u²`
with remainder, and the moments of `|u|` are bounded. In dimension two the even moments are known
exactly, and those of odd order `2i + 1` are bounded by their limits for `i < 4` and by the
Cauchy-Schwarz inequality for larger `i`.

## Main results

* `ManyBody.exists_latticeSum_le`, `ManyBody.exists_latticeSum_two_le`
-/

@[expose] public section

open Filter
open Real (centralProb trinomialProb oddMomentBound)

namespace ManyBody

variable {d m : ℕ} [NeZero m] [NeZero d]

/-- The wave vectors different from `0` and `π`. -/
private noncomputable def innerVectors (d m : ℕ) [NeZero m] : Finset (Torus d (2 * m)) :=
  Finset.univ.filter fun k ↦ k ≠ antiferromagneticVector d m ∧ k ≠ 0

omit [NeZero d] in
private theorem mem_innerVectors {k : Torus d (2 * m)} (hk : k ∈ innerVectors d m) :
    -1 < meanCos k ∧ meanCos k < 1 := by
  have h := (Finset.mem_filter.mp hk).2
  exact ⟨neg_one_lt_meanCos h.1, meanCos_lt_one h.2⟩

/-- Reduction of sums over `k ≠ 0` whose term at `π` vanishes to sums of even functions of `u`. -/
private theorem sum_ne_zero_eq (f : ℝ → ℝ) (hf : f (-1) = 0) :
    ∑ k : Torus d (2 * m) with k ≠ 0, f (meanCos k) =
      ∑ k ∈ innerVectors d m, (f (meanCos k) + f (-meanCos k)) / 2 := by
  have h1 : ∑ k : Torus d (2 * m) with k ≠ 0, f (meanCos k) =
      ∑ k ∈ innerVectors d m, f (meanCos k) := by
    symm
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hk' ↦ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
    · have h0 := (Finset.mem_filter.mp hk).2
      have hπ : k = antiferromagneticVector d m := by
        by_contra h
        exact hk' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, h0⟩)
      rw [hπ, meanCos_antiferromagneticVector, hf]
  have h2 := sum_add_antiferromagneticVector fun k : Torus d (2 * m) ↦ f (meanCos k)
  simp only [meanCos_add_antiferromagneticVector] at h2
  rw [h1, ← Finset.sum_div, Finset.sum_add_distrib]
  change _ = (_ + ∑ k ∈ innerVectors d m, f (-meanCos k)) / 2
  rw [show ∑ k ∈ innerVectors d m, f (-meanCos k) = ∑ k ∈ innerVectors d m, f (meanCos k) from h2]
  ring

private theorem sqrt_ratio {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    √((1 + u) / (1 - u)) = (1 + u) * (1 / √(1 - u ^ 2)) := by
  have hp : 0 < 1 + u := by linarith
  have hq : 0 < 1 - u := by linarith
  rw [show (1 + u) / (1 - u) = (1 + u) ^ 2 / (1 - u ^ 2) by
    rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]; field_simp,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le, mul_one_div]

/-- `I_ℓ = ℓ^{-d} ∑_{k≠0,π} (1 - u²)^{-1/2}`. -/
private theorem latticeSum_eq : latticeSum d m =
    1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k ∈ innerVectors d m, 1 / √(1 - meanCos k ^ 2) := by
  simp only [latticeSum, dispersion_ratio]
  congr 1
  rw [sum_ne_zero_eq (fun u ↦ √((1 + u) / (1 - u))) (by norm_num)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨h1, h2⟩ := mem_innerVectors hk
  rw [sqrt_ratio h1 h2, sqrt_ratio (by linarith) (by linarith), neg_sq]
  ring

/-- `Ĩ_ℓ = ½ ℓ^{-d} ∑_{k≠0,π} (|u| + u²)(1 - u²)^{-1/2}`. -/
private theorem latticeSumPos_eq : latticeSumPos d m =
    1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k ∈ innerVectors d m,
      1 / 2 * ((|meanCos k| + meanCos k ^ 2) * (1 / √(1 - meanCos k ^ 2))) := by
  simp only [latticeSumPos, dispersion_ratio]
  congr 1
  rw [sum_ne_zero_eq (fun u ↦ √((1 + u) / (1 - u)) * max u 0) (by norm_num)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨h1, h2⟩ := mem_innerVectors hk
  rw [sqrt_ratio h1 h2, sqrt_ratio (by linarith) (by linarith), neg_sq]
  rcases le_total 0 (meanCos k) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring

omit [NeZero d] in
private theorem card_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by
  have := NeZero.pos m; positivity

/-- `ℓ^{-d} ∑_{k≠0,π} |u|ʲ (1 - u²)^{-1/2}`. -/
private noncomputable def weightedSum (d m : ℕ) [NeZero m] (j : ℕ) : ℝ :=
  1 / ((2 * m : ℕ) : ℝ) ^ d *
    ∑ k ∈ innerVectors d m, |meanCos k| ^ j * (1 / √(1 - meanCos k ^ 2))

omit [NeZero d] in
private theorem weightedSum_nonneg (j : ℕ) : 0 ≤ weightedSum d m j := by
  unfold weightedSum; positivity

private theorem latticeSum_eq' : latticeSum d m = weightedSum d m 0 := by
  simp only [latticeSum_eq, weightedSum, pow_zero, one_mul]

private theorem latticeSumPos_eq' :
    latticeSumPos d m = (weightedSum d m 1 + weightedSum d m 2) / 2 := by
  simp only [latticeSumPos_eq, weightedSum, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib,
    pow_one, sq_abs]
  ring

omit [NeZero d] in
/-- A bound for the weighted sum with a Taylor polynomial of degree `M`, in terms of bounds `μᵢ`
for the averages of `|u|^{j+2i}` and a bound `C` for the average of `(1 - u)^{-3/4}`. -/
private theorem weightedSum_le {j M : ℕ} {μ : ℕ → ℝ}
    (hmom : ∀ i ∈ Finset.range M, ∑ k : Torus d (2 * m), |meanCos k| ^ (j + 2 * i) ≤
      ((2 * m : ℕ) : ℝ) ^ d * μ i)
    {C : ℝ} (hC : ∑ k : Torus d (2 * m) with k ≠ 0, (1 - meanCos k) ^ (-(3 / 4) : ℝ) ≤
      C * ((2 * m : ℕ) : ℝ) ^ d) :
    weightedSum d m j ≤
      ∑ i ∈ Finset.range M, centralProb i * μ i + √(centralProb M) * (2 * C) := by
  have hL := card_pos (d := d) (m := m)
  rw [weightedSum]
  set L : ℝ := ((2 * m : ℕ) : ℝ) ^ d
  have hpow : ∀ i ∈ Finset.range M,
      1 / L * ∑ k ∈ innerVectors d m, |meanCos k| ^ (j + 2 * i) ≤ μ i := fun i hi ↦ by
    rw [one_div_mul_eq_div, div_le_iff₀ hL, mul_comm (μ i)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      pow_nonneg (abs_nonneg _) _).trans (hmom i hi)
  -- the remainder
  have hgreen : ∑ k ∈ innerVectors d m, (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) ≤ 2 * C * L := by
    have hsub : ∑ k ∈ innerVectors d m, (1 - meanCos k) ^ (-(3 / 4) : ℝ) ≤ C * L := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k hk _ ↦ ?_) hC
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
      · have := meanCos_lt_one (Finset.mem_filter.mp hk).2
        exact Real.rpow_nonneg (by linarith) _
    have h2 : ∑ k ∈ innerVectors d m, (1 + meanCos k) ^ (-(3 / 4) : ℝ) =
        ∑ k ∈ innerVectors d m, (1 - meanCos k) ^ (-(3 / 4) : ℝ) := by
      have h := sum_add_antiferromagneticVector
        fun k : Torus d (2 * m) ↦ (1 - meanCos k) ^ (-(3 / 4) : ℝ)
      simp only [meanCos_add_antiferromagneticVector, sub_neg_eq_add] at h
      exact h
    have h3 : ∀ k ∈ innerVectors d m, (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) ≤
        (1 - meanCos k) ^ (-(3 / 4) : ℝ) + (1 + meanCos k) ^ (-(3 / 4) : ℝ) := fun k hk ↦ by
      obtain ⟨h1, h2⟩ := mem_innerVectors hk
      have hp : 0 < 1 + meanCos k := by linarith
      have hq : 0 < 1 - meanCos k := by linarith
      rcases le_total 0 (meanCos k) with h | h
      · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg hp.le _)
        exact Real.rpow_le_rpow_of_nonpos hq (by nlinarith) (by norm_num)
      · refine le_add_of_nonneg_of_le (Real.rpow_nonneg hq.le _) ?_
        exact Real.rpow_le_rpow_of_nonpos hp (by nlinarith) (by norm_num)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, h2]
    linarith
  have hrem : 1 / L * ∑ k ∈ innerVectors d m,
      √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) ≤ √(centralProb M) * (2 * C) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div, div_le_iff₀ hL, mul_assoc]
    gcongr
  have hbound : ∀ k ∈ innerVectors d m, |meanCos k| ^ j * (1 / √(1 - meanCos k ^ 2)) ≤
      ∑ i ∈ Finset.range M, centralProb i * |meanCos k| ^ (j + 2 * i) +
        √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := mem_innerVectors hk
    have h3 : 0 < 1 - meanCos k ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left (Real.one_div_sqrt_one_sub_le' M (sq_nonneg _)
      (by linarith)) (pow_nonneg (abs_nonneg _) j)).trans ?_
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) ?_
    · rw [pow_add, pow_mul, sq_abs]; ring
    · exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_meanCos_le_one k))
  calc _ ≤ 1 / L * ∑ k ∈ innerVectors d m, (∑ i ∈ Finset.range M,
          centralProb i * |meanCos k| ^ (j + 2 * i) +
            √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
    _ = ∑ i ∈ Finset.range M,
          centralProb i * (1 / L * ∑ k ∈ innerVectors d m, |meanCos k| ^ (j + 2 * i)) +
        1 / L * ∑ k ∈ innerVectors d m,
          √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hpow i hi) (Real.centralProb_pos i).le) hrem

omit [NeZero m] [NeZero d] in
/-- A bound for the weighted sums on large tori from asymptotic bounds `μᵢ` for the averages of
`|u|^{j+2i}`. -/
private theorem eventually_weightedSum_le (hd : 2 ≤ d) {j : ℕ} {μ : ℕ → ℝ}
    (hmom : ∀ i, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ∑ k : Torus d (2 * m), |meanCos k| ^ (j + 2 * i) ≤ ((2 * m : ℕ) : ℝ) ^ d * (μ i + ε))
    {S a : ℝ} (hS : ∀ M, ∑ i ∈ Finset.range M, centralProb i * μ i ≤ S) (ha : S < a) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], weightedSum d m j ≤ a := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC0, hC⟩ := exists_sum_one_sub_meanCos_rpow_le (d := d) (p := 3 / 4) (by norm_num)
    (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
  -- the remainder is small for a Taylor polynomial of large degree
  obtain ⟨M, hM⟩ : ∃ M : ℕ, √(centralProb M) * (2 * C) < (a - S) / 2 := by
    have hlim : Tendsto (fun M ↦ √(centralProb M) * (2 * C)) atTop (nhds 0) := by
      simpa using (Real.tendsto_centralProb.sqrt).mul_const (2 * C)
    exact (hlim.eventually_lt_const (half_pos (sub_pos.mpr ha))).exists
  set ε : ℝ := (a - S) / 2 / (M + 1) with hε
  have hε0 : 0 < ε := div_pos (half_pos (sub_pos.mpr ha)) (by positivity)
  filter_upwards [(Finset.eventually_all (Finset.range M)).mpr fun i _ ↦ hmom i ε hε0] with m hm _
  refine (weightedSum_le (fun i hi ↦ hm i hi) (hC (2 * m))).trans ?_
  have h1 : ∑ i ∈ Finset.range M, centralProb i * (μ i + ε) ≤ S + M * ε := by
    simp only [mul_add, Finset.sum_add_distrib]
    refine add_le_add (hS M) ((Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_left hε0.le (Real.centralProb_le_one i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : (M : ℝ) * ε ≤ (a - S) / 2 := by
    have : (M + 1 : ℝ) * ε = (a - S) / 2 := by rw [hε]; field_simp
    linarith
  linarith

omit [NeZero d] in
/-- The Cauchy-Schwarz inequality for averages of powers of `|u|`. -/
private theorem sum_abs_meanCos_pow_odd_le {ℓ : ℕ} [NeZero ℓ] (i : ℕ) {A B : ℝ}
    (h0 : ∑ k : Torus d ℓ, meanCos k ^ (2 * i) ≤ A)
    (h1 : ∑ k : Torus d ℓ, meanCos k ^ (2 * (i + 1)) ≤ B) :
    (∑ k : Torus d ℓ, |meanCos k| ^ (1 + 2 * i)) ^ 2 ≤ A * B := by
  have hA : 0 ≤ ∑ k : Torus d ℓ, meanCos k ^ (2 * i) :=
    Finset.sum_nonneg fun k _ ↦ (even_two_mul i).pow_nonneg _
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ ↦ (even_two_mul i).pow_nonneg _) (fun k _ ↦ (even_two_mul (i + 1)).pow_nonneg _)
    fun k _ ↦ le_of_eq ?_).trans (mul_le_mul h0 h1 ?_ (hA.trans h0))
  · rw [← pow_mul, show (1 + 2 * i) * 2 = 2 * (1 + 2 * i) by ring, pow_mul, sq_abs, ← pow_mul]
    ring
  · exact Finset.sum_nonneg fun k _ ↦ (even_two_mul (i + 1)).pow_nonneg _

omit [NeZero d] in
/-- `(ℓ^{-d} ∑ |u|(1 - u²)^{-1/2})² ≤ ℓ^{-d} ∑ (1 - u²)^{-1/2} · ℓ^{-d} ∑ u²(1 - u²)^{-1/2}`. -/
private theorem weightedSum_one_sq_le :
    weightedSum d m 1 ^ 2 ≤ weightedSum d m 0 * weightedSum d m 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (innerVectors d m)
    (r := fun k ↦ |meanCos k| ^ 1 * (1 / √(1 - meanCos k ^ 2)))
    (f := fun k ↦ |meanCos k| ^ 0 * (1 / √(1 - meanCos k ^ 2)))
    (g := fun k ↦ |meanCos k| ^ 2 * (1 / √(1 - meanCos k ^ 2)))
    (fun k _ ↦ by positivity) (fun k _ ↦ by positivity) (fun k _ ↦ le_of_eq (by ring))
  rw [weightedSum, mul_pow]
  calc _ ≤ (1 / ((2 * m : ℕ) : ℝ) ^ d) ^ 2 * (_ * _) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [weightedSum, weightedSum]; ring

omit [NeZero m] [NeZero d] in
/-- Exact bounds for the even moments are asymptotic bounds. -/
private theorem eventually_even_moment_le (j : ℕ) {ν : ℕ → ℝ}
    (hν : ∀ (m : ℕ) [NeZero m] (i : ℕ), 2 * i < 2 * m →
      ∑ k : Torus d (2 * m), meanCos k ^ (2 * i) ≤ ((2 * m : ℕ) : ℝ) ^ d * ν i)
    (i : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ∑ k : Torus d (2 * m), |meanCos k| ^ (2 * j + 2 * i) ≤
        ((2 * m : ℕ) : ℝ) ^ d * (ν (i + j) + ε) := by
  filter_upwards [eventually_gt_atTop (i + j)] with m hm _
  have h := hν m (i + j) (by omega)
  have hL := card_pos (d := d) (m := m)
  calc _ = ∑ k : Torus d (2 * m), meanCos k ^ (2 * (i + j)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show 2 * j + 2 * i = 2 * (i + j) by ring, pow_mul, sq_abs, ← pow_mul]
    _ ≤ _ := h.trans (by gcongr; linarith)

omit [NeZero d] in
/-- **Numerical bounds for the lattice sums.** In dimension `d ≥ 3`, `I_ℓ ≤ 1.17` and
`Ĩ_ℓ ≤ 0.414` for all sufficiently large even `ℓ = 2m`. -/
theorem exists_latticeSum_le (hd : 3 ≤ d) : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    latticeSum d m ≤ 117 / 100 ∧ latticeSumPos d m ≤ 414 / 1000 := by
  have : NeZero d := ⟨by omega⟩
  have hmom := fun j ↦ eventually_even_moment_le (d := d) j
    (ν := fun i ↦ centralProb i * trinomialProb i)
    fun m _ i hi ↦ sum_meanCos_pow_le (ℓ := 2 * m) hd hi
  have h0 := eventually_weightedSum_le (d := d) (by omega) (hmom 0)
    (a := 117 / 100)
    (fun M ↦ (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [add_zero]; ring)).trans
      (Real.sum_centralProb_sq_mul_le M)) (by norm_num)
  have h2 := eventually_weightedSum_le (d := d) (by omega) (hmom 1)
    (a := 2678 / 10000) Real.sum_centralProb_mul_succ_le (by norm_num)
  obtain ⟨m₀, h⟩ := eventually_atTop.mp (h0.and h2)
  refine ⟨m₀, fun m _ hm ↦ ?_⟩
  obtain ⟨h0, h2⟩ := h m hm
  have h0 : weightedSum d m 0 ≤ 117 / 100 := h0
  have h2 : weightedSum d m 2 ≤ 2678 / 10000 := h2
  have h1 : weightedSum d m 1 ≤ 560 / 1000 := by
    refine le_of_sq_le_sq (weightedSum_one_sq_le.trans ((mul_le_mul h0 h2
      (weightedSum_nonneg 2) (by norm_num)).trans (by norm_num))) (by norm_num)
  rw [latticeSum_eq', latticeSumPos_eq']
  exact ⟨h0, by linarith⟩

/-- The moments of odd order in dimension two. -/
private theorem eventually_odd_moment_le (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∑ k : Torus 2 (2 * m), |meanCos k| ^ (1 + 2 * i) ≤
      ((2 * m : ℕ) : ℝ) ^ 2 * (oddMomentBound i + ε) := by
  rw [oddMomentBound]
  split_ifs with hi
  · rw [← Real.sinePowerMean_odd]
    set w := Real.sinePowerMean (2 * i + 1) with hw
    have hlim : Tendsto (fun m : ℕ ↦ (w + ((2 * i + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2) atTop
        (nhds (w ^ 2)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat _).const_add w).pow 2
    filter_upwards [hlim.eventually_lt_const (lt_add_of_pos_right _ hε)] with m hm _
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have h := sum_abs_meanCos_pow_two_le (m := m) (2 * i + 1)
    rw [add_comm 1]
    calc _ ≤ ((2 * m : ℕ) : ℝ) ^ 2 * (w + ((2 * i + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 := by
          refine h.trans (le_of_eq ?_)
          rw [← mul_pow, ← hw]
          congr 1
          push_cast
          field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_gt_atTop (i + 1)] with m hm _
    have hq := Real.centralProb_pos i
    have hq' := Real.centralProb_pos (i + 1)
    have h := sum_abs_meanCos_pow_odd_le (d := 2) (ℓ := 2 * m) i
      (sum_meanCos_pow_two (by omega)).le (sum_meanCos_pow_two (i := i + 1) (by omega)).le
    refine (le_of_sq_le_sq (h.trans (le_of_eq (by ring))) (by positivity :
      0 ≤ ((2 * m : ℕ) : ℝ) ^ 2 * (centralProb i * centralProb (i + 1)))).trans ?_
    gcongr
    linarith

/-- **Numerical bounds for the lattice sums in dimension two.** `I_ℓ ≤ 1.3934` and
`Ĩ_ℓ ≤ 0.6471` for all sufficiently large even `ℓ = 2m`; the values of arXiv:2204.12896 for the
limits are `1.393` and `0.6468`. -/
theorem exists_latticeSum_two_le : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    latticeSum 2 m ≤ 13934 / 10000 ∧ latticeSumPos 2 m ≤ 6471 / 10000 := by
  have hmom := fun j ↦ eventually_even_moment_le (d := 2) j
    (ν := fun i ↦ centralProb i * centralProb i)
    fun m _ i hi ↦ (sum_meanCos_pow_two (ℓ := 2 * m) hi).le
  have h0 := eventually_weightedSum_le le_rfl (hmom 0) (a := 13934 / 10000)
    (fun M ↦ (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [add_zero]; ring)).trans
      (Real.sum_centralProb_cube_le M)) (by norm_num)
  have h1 := eventually_weightedSum_le le_rfl eventually_odd_moment_le (a := 7429 / 10000)
    Real.sum_centralProb_mul_oddMomentBound_le (by norm_num)
  have h2 := eventually_weightedSum_le le_rfl (hmom 1) (a := 5513 / 10000)
    (fun M ↦ (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)).trans
      (Real.sum_centralProb_mul_succ_sq_le M)) (by norm_num)
  obtain ⟨m₀, h⟩ := eventually_atTop.mp (h0.and (h1.and h2))
  refine ⟨m₀, fun m _ hm ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := h m hm
  have h0 : weightedSum 2 m 0 ≤ 13934 / 10000 := h0
  have h1 : weightedSum 2 m 1 ≤ 7429 / 10000 := h1
  have h2 : weightedSum 2 m 2 ≤ 5513 / 10000 := h2
  rw [latticeSum_eq', latticeSumPos_eq']
  exact ⟨h0, by linarith⟩

end ManyBody
