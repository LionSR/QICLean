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
dimension two, `I_ℓ ≤ 1.394` and `Ĩ_ℓ ≤ 0.7147`, and `I_ℓ Ĩ_ℓ < 1` is the condition for the
XY model of spin `1/2` in the ground state.

The terms of `k` and `k + π` are added, `(1 - u²)^{-1/2}` is bounded by a Taylor polynomial in `u²`
with remainder, and the even moments of `u` are bounded by their values in three dimensions,
or computed in dimension two.

## Main results

* `ManyBody.exists_latticeSum_le`, `ManyBody.exists_latticeSum_two_le`
-/

@[expose] public section

open Real (centralProb)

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

omit [NeZero d] in
/-- The bounds for `(1 - u²)^{-1/2}` and `u²(1 - u²)^{-1/2}` with a Taylor polynomial of degree
`M < m`, in terms of bounds `qᵢ pᵢ` for the moments of `u²` and a bound `C` for the average of
`(1 - u)^{-3/4}`. -/
private theorem inner_sums_le {p : ℕ → ℝ} (hmom : ∀ i, 2 * i < 2 * m →
      ∑ k : Torus d (2 * m), meanCos k ^ (2 * i) ≤
        ((2 * m : ℕ) : ℝ) ^ d * (centralProb i * p i)) {S₀ S₂ : ℝ}
    (h0 : ∀ M, ∑ i ∈ Finset.range M, centralProb i ^ 2 * p i ≤ S₀)
    (h2 : ∀ M, ∑ i ∈ Finset.range M, centralProb i * (centralProb (i + 1) * p (i + 1)) ≤ S₂)
    {C : ℝ} (hC : ∑ k : Torus d (2 * m) with k ≠ 0, (1 - meanCos k) ^ (-(3 / 4) : ℝ) ≤
      C * ((2 * m : ℕ) : ℝ) ^ d) {M : ℕ} (hM : M < m) :
    1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k ∈ innerVectors d m, 1 / √(1 - meanCos k ^ 2) ≤
        S₀ + √(centralProb M) * (2 * C) ∧
      1 / ((2 * m : ℕ) : ℝ) ^ d *
          ∑ k ∈ innerVectors d m, meanCos k ^ 2 * (1 / √(1 - meanCos k ^ 2)) ≤
        S₂ + √(centralProb M) * (2 * C) := by
  have hL := card_pos (d := d) (m := m)
  set L : ℝ := ((2 * m : ℕ) : ℝ) ^ d
  have hpow : ∀ i, 2 * i < 2 * m → 1 / L * ∑ k ∈ innerVectors d m, (meanCos k ^ 2) ^ i ≤
      centralProb i * p i := fun i hi ↦ by
    rw [one_div_mul_eq_div, div_le_iff₀ hL, mul_comm (centralProb i * _)]
    refine le_trans ?_ (hmom i hi)
    simp only [← pow_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      (even_two_mul i).pow_nonneg _
  have ht : ∀ k ∈ innerVectors d m, 0 ≤ meanCos k ^ 2 ∧ meanCos k ^ 2 < 1 := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := mem_innerVectors hk
    exact ⟨sq_nonneg _, by nlinarith⟩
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
  have hbound : ∀ k ∈ innerVectors d m, 1 / √(1 - meanCos k ^ 2) ≤
      ∑ i ∈ Finset.range M, centralProb i * (meanCos k ^ 2) ^ i +
        √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) := fun k hk ↦
    Real.one_div_sqrt_one_sub_le' M (ht k hk).1 (ht k hk).2
  constructor
  · calc _ ≤ 1 / L * ∑ k ∈ innerVectors d m, (∑ i ∈ Finset.range M,
            centralProb i * (meanCos k ^ 2) ^ i +
              √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
      _ = ∑ i ∈ Finset.range M,
            centralProb i * (1 / L * ∑ k ∈ innerVectors d m, (meanCos k ^ 2) ^ i) +
          1 / L * ∑ k ∈ innerVectors d m,
            √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ i ∈ Finset.range M, centralProb i ^ 2 * p i + √(centralProb M) * (2 * C) := by
          refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) hrem
          have := Finset.mem_range.mp hi
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hpow _ (by omega)) (Real.centralProb_pos i).le
      _ ≤ _ := add_le_add (h0 M) le_rfl
  · calc _ ≤ 1 / L * ∑ k ∈ innerVectors d m, (∑ i ∈ Finset.range M,
            centralProb i * (meanCos k ^ 2) ^ (i + 1) +
              √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
          obtain ⟨ht0, ht1⟩ := ht k hk
          have h1' : 0 < 1 - meanCos k ^ 2 := by linarith
          refine (mul_le_mul_of_nonneg_left (hbound k hk) ht0).trans ?_
          rw [mul_add, Finset.mul_sum]
          refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)) ?_
          exact mul_le_of_le_one_left (by positivity) ht1.le
      _ = ∑ i ∈ Finset.range M,
            centralProb i * (1 / L * ∑ k ∈ innerVectors d m, (meanCos k ^ 2) ^ (i + 1)) +
          1 / L * ∑ k ∈ innerVectors d m,
            √(centralProb M) * (1 - meanCos k ^ 2) ^ (-(3 / 4) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ i ∈ Finset.range M, centralProb i * (centralProb (i + 1) * p (i + 1)) +
            √(centralProb M) * (2 * C) := by
          refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) hrem
          have := Finset.mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (hpow _ (by omega)) (Real.centralProb_pos i).le
      _ ≤ _ := add_le_add (h2 M) le_rfl

omit [NeZero m] [NeZero d] in
/-- Bounds for the lattice sums from bounds `qᵢ pᵢ` for the even moments of `u`. -/
private theorem exists_latticeSum_le_of_moments (hd : 2 ≤ d) {p : ℕ → ℝ}
    (hmom : ∀ (m : ℕ) [NeZero m] (i : ℕ), 2 * i < 2 * m →
      ∑ k : Torus d (2 * m), meanCos k ^ (2 * i) ≤
        ((2 * m : ℕ) : ℝ) ^ d * (centralProb i * p i)) {S₀ S₂ : ℝ}
    (hS₀ : ∀ M, ∑ i ∈ Finset.range M, centralProb i ^ 2 * p i ≤ S₀)
    (hS₂ : ∀ M, ∑ i ∈ Finset.range M, centralProb i * (centralProb (i + 1) * p (i + 1)) ≤ S₂)
    {a b : ℝ} (ha : S₀ < a) (hb : S₂ < b) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
      latticeSum d m ≤ a ∧ latticeSumPos d m ≤ (√(a * b) + b) / 2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC0, hC⟩ := exists_sum_one_sub_meanCos_rpow_le (d := d) (p := 3 / 4) (by norm_num)
    (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
  -- the remainder is small for a Taylor polynomial of large degree
  obtain ⟨M, hMa, hMb⟩ : ∃ M : ℕ, √(centralProb M) * (2 * C) < a - S₀ ∧
      √(centralProb M) * (2 * C) < b - S₂ := by
    have hlim : Filter.Tendsto (fun M ↦ √(centralProb M) * (2 * C)) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_centralProb.sqrt).mul_const (2 * C)
    exact ((hlim.eventually_lt_const (sub_pos.mpr ha)).and
      (hlim.eventually_lt_const (sub_pos.mpr hb))).exists
  refine ⟨M + 1, fun m _ hm ↦ ?_⟩
  obtain ⟨h0, h2⟩ := inner_sums_le (m := m) (hmom m) hS₀ hS₂ (hC (2 * m)) (M := M) (by omega)
  have hL := card_pos (d := d) (m := m)
  rw [latticeSum_eq, latticeSumPos_eq]
  set L : ℝ := ((2 * m : ℕ) : ℝ) ^ d
  set K0 := 1 / L * ∑ k ∈ innerVectors d m, 1 / √(1 - meanCos k ^ 2) with hK0
  set K2 := 1 / L * ∑ k ∈ innerVectors d m, meanCos k ^ 2 * (1 / √(1 - meanCos k ^ 2)) with hK2
  have h0' : K0 ≤ a := by linarith
  have h2' : K2 ≤ b := by linarith
  refine ⟨h0', ?_⟩
  set K1 := 1 / L * ∑ k ∈ innerVectors d m, |meanCos k| * (1 / √(1 - meanCos k ^ 2)) with hK1
  have hw : ∀ k : Torus d (2 * m), 0 ≤ 1 / √(1 - meanCos k ^ 2) := fun k ↦ by positivity
  have hK00 : 0 ≤ K0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hw k)
  have hK20 : 0 ≤ K2 := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hw k))
  -- the Cauchy-Schwarz inequality
  have hcs : K1 ^ 2 ≤ K0 * K2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (innerVectors d m)
      (r := fun k ↦ |meanCos k| * (1 / √(1 - meanCos k ^ 2)))
      (f := fun k ↦ 1 / √(1 - meanCos k ^ 2))
      (g := fun k ↦ meanCos k ^ 2 * (1 / √(1 - meanCos k ^ 2)))
      (fun k _ ↦ hw k) (fun k _ ↦ mul_nonneg (sq_nonneg _) (hw k))
      (fun k _ ↦ le_of_eq (by rw [mul_pow, sq_abs]; ring))
    rw [hK1, mul_pow, hK0, hK2]
    calc _ ≤ (1 / L) ^ 2 * (_ * _) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hK1' : K1 ≤ √(a * b) :=
    Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul h0' h2' hK20 (hK00.trans h0')))
  have hsum : 1 / L * ∑ k ∈ innerVectors d m,
      1 / 2 * ((|meanCos k| + meanCos k ^ 2) * (1 / √(1 - meanCos k ^ 2))) =
      1 / 2 * (K1 + K2) := by
    simp only [hK1, hK2, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    ring
  rw [hsum]
  linarith

omit [NeZero d] in
/-- **Numerical bounds for the lattice sums.** In dimension `d ≥ 3`, `I_ℓ ≤ 1.17` and
`Ĩ_ℓ ≤ 0.414` for all sufficiently large even `ℓ = 2m`. -/
theorem exists_latticeSum_le (hd : 3 ≤ d) : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    latticeSum d m ≤ 117 / 100 ∧ latticeSumPos d m ≤ 414 / 1000 := by
  obtain ⟨m₀, h⟩ := exists_latticeSum_le_of_moments (d := d) (by omega)
    (fun m _ i hi ↦ sum_meanCos_pow_le (ℓ := 2 * m) hd hi) Real.sum_centralProb_sq_mul_le
    Real.sum_centralProb_mul_succ_le (a := 117 / 100) (b := 2678 / 10000) (by norm_num)
    (by norm_num)
  refine ⟨m₀, fun m _ hm ↦ ⟨(h m hm).1, (h m hm).2.trans ?_⟩⟩
  have : √(117 / 100 * (2678 / 10000)) ≤ 560 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- **Numerical bounds for the lattice sums in dimension two.** `I_ℓ ≤ 1.394` and
`Ĩ_ℓ ≤ 0.7147` for all sufficiently large even `ℓ = 2m`. -/
theorem exists_latticeSum_two_le : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    latticeSum 2 m ≤ 1394 / 1000 ∧ latticeSumPos 2 m ≤ 7147 / 10000 := by
  obtain ⟨m₀, h⟩ := exists_latticeSum_le_of_moments (d := 2) le_rfl
    (fun m _ i hi ↦ (sum_meanCos_pow_two (ℓ := 2 * m) hi).le)
    (S₀ := 13936 / 10000) (S₂ := 5518 / 10000)
    (fun M ↦ by simpa only [← pow_succ] using Real.sum_centralProb_cube_le M)
    (fun M ↦ by simpa only [← sq] using Real.sum_centralProb_mul_succ_sq_le M)
    (a := 1394 / 1000) (b := 552 / 1000) (by norm_num) (by norm_num)
  refine ⟨m₀, fun m _ hm ↦ ⟨(h m hm).1, (h m hm).2.trans ?_⟩⟩
  have : √(1394 / 1000 * (552 / 1000)) ≤ 8773 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

end ManyBody
