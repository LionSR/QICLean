/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import QICLean.Init.EmptyIndex

/-!
# Sums over the vertices of a regular pentagon

The sums over `j = 0, …, 4` of the powers up to the sixth of `cos (v + j θ)`, with `θ = 4 π / 5`,
and a polynomial inequality for them that excludes an auxiliary case in the analysis of the doubled
Fibonacci model.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace StringNet

/-- The angle `4 π / 5`, the argument of the topological spin of the Fibonacci anyon. -/
noncomputable def pentagonAngle : ℝ := 4 * Real.pi / 5

local notation "θ" => pentagonAngle

/-- The sum of `cos (x + k j θ)` over the five vertices vanishes if `5` does not divide `k`. -/
theorem sum_cos_pentagon (x : ℝ) (k : ℕ) (hk : ¬5 ∣ k) :
    ∑ j ∈ range 5, Real.cos (x + k * (j * θ)) = 0 := by
  set w : ℂ := Complex.exp ((k * θ : ℝ) * Complex.I) with hw
  have hw5 : w ^ 5 = 1 := by
    rw [hw, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨2 * k, ?_⟩
    rw [pentagonAngle]
    push_cast
    ring
  have hw1 : w ≠ 1 := by
    rw [hw, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h1 : ((k * θ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      rw [hn]
      push_cast
      ring
    have h2 : (k * θ : ℝ) = n * (2 * Real.pi) := by exact_mod_cast h1
    rw [pentagonAngle] at h2
    have h3 : (2 * k : ℝ) = 5 * n := by
      have := Real.pi_pos.ne'
      field_simp at h2
      linarith
    have h4 : (2 * k : ℤ) = 5 * n := by exact_mod_cast h3
    omega
  have hsum : ∑ j ∈ range 5, w ^ j = 0 := by
    have h := mul_neg_geom_sum w 5
    rw [hw5, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hw1.symm)
  have hcos (j : ℕ) : Real.cos (x + k * (j * θ)) = (Complex.exp (x * Complex.I) * w ^ j).re := by
    rw [hw, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  simp only [hcos]
  rw [← Complex.re_sum, ← Finset.mul_sum, hsum, mul_zero, Complex.zero_re]

/-- The first six moments of `cos (v + j θ)`. -/
theorem pentagon_moments (v : ℝ) :
    ∑ j ∈ range 5, Real.cos (v + j * θ) = 0 ∧
    ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 2 = 5 / 2 ∧
    ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 3 = 0 ∧
    ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 4 = 15 / 8 ∧
    |∑ j ∈ range 5, Real.cos (v + j * θ) ^ 5| ≤ 5 / 16 ∧
    ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 6 = 25 / 16 := by
  have hc (k : ℕ) (hk : ¬5 ∣ k) : ∑ j ∈ range 5, Real.cos (k * (v + j * θ)) = 0 := by
    rw [← sum_cos_pentagon (k * v) k hk]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  have c1 := hc 1 (by norm_num)
  have c2 := hc 2 (by norm_num)
  have c3 := hc 3 (by norm_num)
  have c4 := hc 4 (by norm_num)
  have c6 := hc 6 (by norm_num)
  push_cast at c1 c2 c3 c4 c6
  have p2 (y : ℝ) : Real.cos y ^ 2 = 1 / 2 + 1 / 2 * Real.cos (2 * y) := by
    rw [Real.cos_two_mul]; ring
  have p3 (y : ℝ) : Real.cos y ^ 3 = 3 / 4 * Real.cos (1 * y) + 1 / 4 * Real.cos (3 * y) := by
    rw [Real.cos_three_mul, one_mul]; ring
  have p4 (y : ℝ) : Real.cos y ^ 4 =
      3 / 8 + 1 / 2 * Real.cos (2 * y) + 1 / 8 * Real.cos (4 * y) := by
    rw [show 4 * y = 2 * (2 * y) by ring, Real.cos_two_mul (2 * y), Real.cos_two_mul]; ring
  have p5 (y : ℝ) : Real.cos y ^ 5 =
      5 / 8 * Real.cos (1 * y) + 5 / 16 * Real.cos (3 * y) + 1 / 16 * Real.cos (5 * y) := by
    rw [show 5 * y = 2 * y + 3 * y by ring, Real.cos_add, Real.cos_three_mul, Real.cos_two_mul,
      Real.sin_two_mul, Real.sin_three_mul, one_mul]
    linear_combination (3 / 8 * Real.cos y - 1 / 2 * Real.cos y * Real.sin y ^ 2 -
      1 / 2 * Real.cos y * (1 - Real.cos y ^ 2)) * Real.sin_sq_add_cos_sq y
  have p6 (y : ℝ) : Real.cos y ^ 6 = 5 / 16 + 15 / 32 * Real.cos (2 * y) +
      3 / 16 * Real.cos (4 * y) + 1 / 32 * Real.cos (6 * y) := by
    rw [show 6 * y = 3 * (2 * y) by ring, show 4 * y = 2 * (2 * y) by ring, Real.cos_three_mul,
      Real.cos_two_mul (2 * y), Real.cos_two_mul]
    ring
  refine ⟨by simpa using c1, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p2, Finset.sum_add_distrib, ← Finset.mul_sum, c2]; norm_num
  · simp only [p3, Finset.sum_add_distrib, ← Finset.mul_sum, c1, c3]; norm_num
  · simp only [p4, Finset.sum_add_distrib, ← Finset.mul_sum, c2, c4]; norm_num
  · simp only [p5, Finset.sum_add_distrib, ← Finset.mul_sum, c1, c3]
    have h : |∑ j ∈ range 5, Real.cos (5 * (v + j * θ))| ≤ 5 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ Real.abs_cos_le_one _).trans (by norm_num)
    rw [mul_zero, mul_zero, add_zero, zero_add, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    linarith
  · simp only [p6, Finset.sum_add_distrib, ← Finset.mul_sum, c2, c4, c6]; norm_num

/-- The quantity `(1 - 2 y) 5 / 4` for the weight `y` of the first and the last label, as a function
of `D = sin δ`, `t = sin μ` and `c = cos (v + j θ)`. -/
def defect (D t c : ℝ) : ℝ := D ^ 2 + D * t * c - c ^ 2

/-- Twice the sum of the squares of the probabilities, minus one. -/
noncomputable def excess (D t c : ℝ) : ℝ :=
  4 / 5 * (1 - t ^ 2) * ((1 - D ^ 2) * c ^ 2 + D ^ 2 * (1 - c ^ 2)) - 1 / 2 +
    8 / 25 * defect D t c ^ 2

/-- The excess cannot be nonnegative at all five vertices: a weighted mean of it is negative. -/
theorem exists_excess_neg (v : ℝ) {D t : ℝ} (hD : D ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1) :
    ∃ j ∈ range 5, excess D t (Real.cos (v + j * θ)) < 0 := by
  by_contra! h
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := pentagon_moments v
  set M5 := ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 5
  have hP : ∑ j ∈ range 5, excess D t (Real.cos (v + j * θ)) =
      5 * (2 / 5 * (1 - t ^ 2) - 19 / 50 + 8 / 25 * D ^ 4 - 4 / 25 * D ^ 2 -
        4 / 25 * D ^ 2 * (1 - t ^ 2)) := by
    have e (c : ℝ) : excess D t c = (4 / 5 * (1 - t ^ 2) * D ^ 2 - 1 / 2 + 8 / 25 * D ^ 4) * 1 +
        16 / 25 * D ^ 3 * t * c + (4 / 5 * (1 - t ^ 2) * (1 - 2 * D ^ 2) +
          8 / 25 * (D ^ 2 * t ^ 2 - 2 * D ^ 2)) * c ^ 2 - 16 / 25 * D * t * c ^ 3 +
        8 / 25 * c ^ 4 := by
      rw [excess, defect]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, m1, m2, m3, m4]
    norm_num
    ring
  have hX : ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 2 * excess D t (Real.cos (v + j * θ)) =
      5 * (3 / 10 * (1 - t ^ 2) - 8 / 25 * D ^ 2 * (1 - t ^ 2) - 3 / 20 + 4 / 25 * D ^ 4 -
        3 / 25 * D ^ 2) - 16 / 25 * D * t * M5 := by
    have e (c : ℝ) : c ^ 2 * excess D t c =
        (4 / 5 * (1 - t ^ 2) * D ^ 2 - 1 / 2 + 8 / 25 * D ^ 4) * c ^ 2 +
        16 / 25 * D ^ 3 * t * c ^ 3 + (4 / 5 * (1 - t ^ 2) * (1 - 2 * D ^ 2) +
          8 / 25 * (D ^ 2 * t ^ 2 - 2 * D ^ 2)) * c ^ 4 - 16 / 25 * D * t * c ^ 5 +
        8 / 25 * c ^ 6 := by
      rw [excess, defect]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, m2, m3, m4, m6]
    ring
  have h1 : 0 ≤ ∑ j ∈ range 5, Real.cos (v + j * θ) ^ 2 * excess D t (Real.cos (v + j * θ)) :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (sq_nonneg _) (h j hj)
  have h2 : 0 ≤ ∑ j ∈ range 5, (1 - Real.cos (v + j * θ) ^ 2) *
      excess D t (Real.cos (v + j * θ)) :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (sub_nonneg.mpr (Real.cos_sq_le_one _)) (h j hj)
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at h2
  rw [hP, hX] at h2
  rw [hX] at h1
  -- the odd term is at most `|D| / 5`
  have h3 : |16 / 25 * D * t * M5| ≤ |D| / 5 := by
    have ht' : |t| ≤ 1 := (sq_le_one_iff_abs_le_one t).mp ht
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 25)]
    calc 16 / 25 * |D| * |t| * |M5| ≤ 16 / 25 * |D| * 1 * (5 / 16) := by gcongr
      _ = |D| / 5 := by ring
  have h4 := abs_le.mp h3
  have hA : |D| ^ 2 = D ^ 2 := sq_abs D
  have hA0 := abs_nonneg D
  set A := |D|
  have hA1 : A ≤ 1 := by nlinarith
  rw [show D ^ 4 = (D ^ 2) ^ 2 by ring, ← hA] at h1 h2
  have ht0 := sq_nonneg t
  rcases le_total (A ^ 2) (1 / 2) with hh | hh
  · have h6 : A ≤ 0.7072 * A ^ 2 + 0.3536 := by nlinarith [sq_nonneg (A - 0.7071)]
    have hu0 : 0 ≤ A ^ 2 := sq_nonneg A
    set u := A ^ 2
    have h7 : (1 - t ^ 2) * (1 / 10 + 4 / 25 * u) ≤ 1 * (1 / 10 + 4 / 25 * u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h8 : u ^ 2 ≤ 1 / 2 * u := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hh hu0
    linarith
  · have h6 : A ≤ 0.7072 * A ^ 2 + 0.3536 := by nlinarith [sq_nonneg (A - 0.7071)]
    have hu1 : A ^ 2 ≤ 1 := by nlinarith
    set u := A ^ 2
    rcases le_total u (15 / 16) with hu | hu
    · have h7 : (1 - t ^ 2) * (3 / 10 - 8 / 25 * u) ≤ 3 / 10 - 8 / 25 * u := by
        nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ 3 / 10 - 8 / 25 * u)]
      have h8 : 0 ≤ (u - 1 / 2) * (1 - u) :=
        mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu1)
      linarith
    · have h7 : (1 - t ^ 2) * (3 / 10 - 8 / 25 * u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h8 : 0 ≤ (u - 15 / 16) * (1 - u) :=
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu1)
      linarith

private theorem small_excess_neg {w f : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 7 / 20) (hf : f ≤ 1) :
    4 / 5 * f * w - 1 / 2 + 8 / 25 * w ^ 2 < 0 := by
  have h1 : f * w ≤ 1 * w := mul_le_mul_of_nonneg_right hf hw0
  have h2 : w ^ 2 ≤ (7 / 20) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  linarith

private theorem sqrt_five_bounds : (22 / 10 : ℝ) ≤ √5 ∧ √5 ≤ 5 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

/-- The defect lies between `- 5 / 4` and `5 / 4` when `t² = 1`. -/
private theorem defect_bounds {D t c : ℝ} (hD : D ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) (ht : t ^ 2 = 1) :
    -(5 / 4) ≤ defect D t c ∧ defect D t c ≤ 5 / 4 := by
  have e1 : 5 / 4 * D ^ 2 - defect D t c = (D / 2 - t * c) ^ 2 := by
    rw [defect]; linear_combination (-c ^ 2) * ht
  have e2 : defect D t c + 5 / 4 * c ^ 2 = (D + t * c / 2) ^ 2 := by
    rw [defect]; linear_combination (-c ^ 2 / 4) * ht
  constructor
  · linarith [sq_nonneg (D + t * c / 2)]
  · linarith [sq_nonneg (D / 2 - t * c)]

/-- **The analysis at the five vertices.** If at every vertex the excess is nonnegative or the
probabilities are uniform, then `sin δ = ± 1/2`, `sin μ = ± 1`, and at some vertex the first and the
last label carry the whole probability. The variables are `C = cos δ`, `D = sin δ`, `m = cos μ` and
`t = sin μ`. -/
theorem vertices_analysis (v : ℝ) {C D m t : ℝ} (hCD : C ^ 2 + D ^ 2 = 1) (hmt : m ^ 2 + t ^ 2 = 1)
    (h : ∀ j : ℕ, 0 ≤ excess D t (Real.cos (v + j * θ)) ∨
      (defect D t (Real.cos (v + j * θ)) = 0 ∧ C * m * Real.cos (v + j * θ) = 0 ∧
        D * m * Real.sin (v + j * θ) = 0)) :
    m = 0 ∧ D ^ 2 = 1 / 4 ∧ ∃ j : ℕ, defect D t (Real.cos (v + j * θ)) = -(5 / 4) := by
  have hD1 : D ^ 2 ≤ 1 := by linarith [sq_nonneg C]
  have ht1 : t ^ 2 ≤ 1 := by linarith [sq_nonneg m]
  obtain ⟨j₀, -, hj₀⟩ := exists_excess_neg v hD1 ht1
  obtain ⟨hE, hCc, hDs⟩ := (h j₀).resolve_left (not_le.mpr hj₀)
  -- the angle `θ`
  have hθ2 : Real.cos θ ^ 2 = (3 + √5) / 8 := by
    have h1 : Real.cos θ = -((1 + √5) / 4) := by
      rw [← Real.cos_pi_div_five, ← Real.cos_pi_sub]
      congr 1
      rw [pentagonAngle]; ring
    rw [h1]
    linear_combination (1 / 16) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  obtain ⟨h5, h5'⟩ := sqrt_five_bounds
  have hθs : Real.sin θ ^ 2 = (5 - √5) / 8 := by
    rw [Real.sin_sq, hθ2]; ring
  have hnext : v + ((j₀ + 1 : ℕ) : ℝ) * θ = v + j₀ * θ + θ := by push_cast; ring
  have hj1 := h (j₀ + 1)
  rw [hnext, Real.cos_add (v + j₀ * θ)] at hj1
  have hsc := Real.sin_sq_add_cos_sq (v + j₀ * θ)
  have hm : m = 0 := by
    by_contra hm
    have hCc' : C * Real.cos (v + j₀ * θ) = 0 := by
      have : m * (C * Real.cos (v + j₀ * θ)) = 0 := by linear_combination hCc
      exact (mul_eq_zero.mp this).resolve_left hm
    have hDs' : D * Real.sin (v + j₀ * θ) = 0 := by
      have : m * (D * Real.sin (v + j₀ * θ)) = 0 := by linear_combination hDs
      exact (mul_eq_zero.mp this).resolve_left hm
    rcases mul_eq_zero.mp hCc' with hC | hc
    · -- `cos δ = 0` and `sin (v + j₀ θ) = 0`
      have hD2 : D ^ 2 = 1 := by rw [hC] at hCD; linarith
      have hD0 : D ≠ 0 := fun h0 ↦ by rw [h0] at hD2; norm_num at hD2
      have hs0 := (mul_eq_zero.mp hDs').resolve_left hD0
      have hc2 : Real.cos (v + j₀ * θ) ^ 2 = 1 := by rw [hs0] at hsc; linarith
      have hc0 : Real.cos (v + j₀ * θ) ≠ 0 := fun h0 ↦ by rw [h0] at hc2; norm_num at hc2
      have ht : t = 0 := by
        rw [defect, hD2, hc2] at hE
        have : D * Real.cos (v + j₀ * θ) * t = 0 := by linear_combination hE
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hD0 hc0)
      rw [hs0, zero_mul, sub_zero] at hj1
      have hq : (Real.cos (v + j₀ * θ) * Real.cos θ) ^ 2 = (3 + √5) / 8 := by
        rw [mul_pow, hc2, one_mul, hθ2]
      set c := Real.cos (v + j₀ * θ) * Real.cos θ
      have hd : defect D t c = (5 - √5) / 8 := by
        rw [defect, ht, hD2, hq]; ring
      rw [excess, hd, ht, hD2, hq] at hj1
      have hn := small_excess_neg (w := (5 - √5) / 8) (by linarith) (by linarith) le_rfl
      rcases hj1 with h1 | ⟨h1, -, -⟩
      · refine absurd h1 (not_le.mpr (lt_of_eq_of_lt ?_ hn))
        ring
      · rw [h1] at hd; linarith [Real.sqrt_lt' (show (0 : ℝ) < 5 by norm_num) |>.mpr
          (show (5 : ℝ) < 5 ^ 2 by norm_num)]
    · -- `cos (v + j₀ θ) = 0` and `sin δ = 0`
      have hs2 : Real.sin (v + j₀ * θ) ^ 2 = 1 := by rw [hc] at hsc; linarith
      have hs0 : Real.sin (v + j₀ * θ) ≠ 0 := fun h0 ↦ by rw [h0] at hs2; norm_num at hs2
      have hD : D = 0 := (mul_eq_zero.mp hDs').resolve_right hs0
      rw [hc, zero_mul, zero_sub] at hj1
      have hq : (-(Real.sin (v + j₀ * θ) * Real.sin θ)) ^ 2 = (5 - √5) / 8 := by
        rw [neg_sq, mul_pow, hs2, one_mul, hθs]
      set c := -(Real.sin (v + j₀ * θ) * Real.sin θ)
      have hd : defect D t c = -((5 - √5) / 8) := by
        rw [defect, hD, hq]; ring
      rw [excess, hd, hD, hq] at hj1
      have hn := small_excess_neg (w := (5 - √5) / 8) (f := 1 - t ^ 2) (by linarith) (by linarith)
        (by linarith [sq_nonneg t])
      rcases hj1 with h1 | ⟨h1, -, -⟩
      · refine absurd h1 (not_le.mpr (lt_of_eq_of_lt ?_ hn))
        ring
      · linarith [Real.sqrt_lt' (show (0 : ℝ) < 5 by norm_num) |>.mpr
          (show (5 : ℝ) < 5 ^ 2 by norm_num)]
  have ht2 : t ^ 2 = 1 := by rw [hm] at hmt; linarith
  obtain ⟨m1, m2, m3, m4, -, -⟩ := pentagon_moments v
  by_cases hex : ∃ j : ℕ, defect D t (Real.cos (v + j * θ)) = -(5 / 4)
  · obtain ⟨j, hj⟩ := hex
    refine ⟨hm, ?_, j, hj⟩
    have hc1 := Real.cos_sq_le_one (v + j * θ)
    set c := Real.cos (v + j * θ)
    rw [defect] at hj
    have e : (D + t * c / 2) ^ 2 + 5 / 4 * (1 - c ^ 2) = 0 := by
      linear_combination hj + c ^ 2 / 4 * ht2
    have e1 : c ^ 2 = 1 := by linarith [sq_nonneg (D + t * c / 2)]
    have e2 : D + t * c / 2 = 0 := by
      have : (D + t * c / 2) ^ 2 = 0 := by rw [e1] at e; linarith
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have e3 : D = -(t * c / 2) := by linarith
    rw [e3]
    linear_combination (c ^ 2 / 4) * ht2 + 1 / 4 * e1
  · exfalso
    push Not at hex
    -- the defect is `0` or `5 / 4` at every vertex
    have hval (j : ℕ) : defect D t (Real.cos (v + j * θ)) ^ 2 =
        5 / 4 * defect D t (Real.cos (v + j * θ)) := by
      rcases h j with h1 | ⟨h1, -, -⟩
      · have hc1 := Real.cos_sq_le_one (v + j * θ)
        have hne := hex j
        set c := Real.cos (v + j * θ)
        set E := defect D t c with hEdef
        rw [excess, ht2, ← hEdef] at h1
        have h2 : 25 / 16 ≤ E ^ 2 := by linarith
        obtain ⟨h4, h3⟩ : -(5 / 4) ≤ E ∧ E ≤ 5 / 4 := defect_bounds hD1 hc1 ht2
        have h5 : -(5 / 4) < E := lt_of_le_of_ne h4 (Ne.symm hne)
        have h6 : E = 5 / 4 := by
          have h7 : 0 ≤ (E - 5 / 4) * (E + 5 / 4) := by linarith
          have h8 := nonneg_of_mul_nonneg_left h7 (by linarith)
          linarith
        rw [h6]; norm_num
      · rw [h1]; norm_num
    have hs := Finset.sum_congr rfl fun j (_ : j ∈ range 5) ↦ hval j
    have e1 (c : ℝ) : defect D t c ^ 2 = D ^ 4 * 1 + 2 * D ^ 3 * t * c +
        (D ^ 2 * t ^ 2 - 2 * D ^ 2) * c ^ 2 - 2 * D * t * c ^ 3 + 1 * c ^ 4 := by
      rw [defect]; ring
    have e2 (c : ℝ) : defect D t c = D ^ 2 * 1 + D * t * c - 1 * c ^ 2 := by
      rw [defect]; ring
    rw [← Finset.mul_sum] at hs
    simp only [e1] at hs
    simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, m1, m2, m3, m4,
      ht2] at hs
    have hs' : 5 * D ^ 4 - 35 / 4 * D ^ 2 + 5 = 0 := by
      norm_num at hs
      linarith
    nlinarith [sq_nonneg (D ^ 2 - 7 / 8)]

end StringNet
