/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.StringNet.DoubledFibonacci

/-!
# States without a uniform frame

If the sum of the squares of the four weights of a unit vector is at least `1 / 2` in each of the
six frames `1` and `S T^j`, `j = 0, …, 4`, then the vector is a multiple of the vector fixed by `S`
and `T`. This is a step in the proof of the conjecture of arXiv:2605.22424.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StringNet

/-- Orthogonality of the harmonics up to the second order on the vertices of a regular pentagon. -/
theorem sum_sq_harmonics (k0 k1 k2 k3 k4 : ℝ) :
    ∑ j ∈ range 5, (k0 + k1 * Real.cos (j * pentagonAngle) + k2 * Real.sin (j * pentagonAngle) +
      k3 * Real.cos (2 * (j * pentagonAngle)) + k4 * Real.sin (2 * (j * pentagonAngle))) ^ 2 =
      5 * k0 ^ 2 + 5 / 2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2 + k4 ^ 2) := by
  have hc (k : ℕ) (hk : ¬5 ∣ k) : ∑ j ∈ range 5, Real.cos (k * (j * pentagonAngle)) = 0 := by
    simpa using sum_cos_pentagon 0 k hk
  have hs (k : ℕ) (hk : ¬5 ∣ k) : ∑ j ∈ range 5, Real.sin (k * (j * pentagonAngle)) = 0 := by
    have h := sum_cos_pentagon (-(Real.pi / 2)) k hk
    simpa [neg_add_eq_sub, Real.cos_sub_pi_div_two] using h
  have c1 := hc 1 (by norm_num)
  have c2 := hc 2 (by norm_num)
  have c3 := hc 3 (by norm_num)
  have c4 := hc 4 (by norm_num)
  have s1 := hs 1 (by norm_num)
  have s2 := hs 2 (by norm_num)
  have s3 := hs 3 (by norm_num)
  have s4 := hs 4 (by norm_num)
  push_cast at c1 c2 c3 c4 s1 s2 s3 s4
  simp only [one_mul] at c1 s1
  have key (x : ℝ) : (k0 + k1 * Real.cos x + k2 * Real.sin x + k3 * Real.cos (2 * x) +
      k4 * Real.sin (2 * x)) ^ 2 =
      (k0 ^ 2 + (k1 ^ 2 + k2 ^ 2 + k3 ^ 2 + k4 ^ 2) / 2) +
      (2 * k0 * k1 + k1 * k3 + k2 * k4) * Real.cos x +
      (2 * k0 * k2 + k1 * k4 - k2 * k3) * Real.sin x +
      (2 * k0 * k3 + (k1 ^ 2 - k2 ^ 2) / 2) * Real.cos (2 * x) +
      (2 * k0 * k4 + k1 * k2) * Real.sin (2 * x) +
      (k1 * k3 - k2 * k4) * Real.cos (3 * x) + (k1 * k4 + k2 * k3) * Real.sin (3 * x) +
      (k3 ^ 2 - k4 ^ 2) / 2 * Real.cos (4 * x) + k3 * k4 * Real.sin (4 * x) := by
    have e3c : Real.cos (3 * x) =
        Real.cos (2 * x) * Real.cos x - Real.sin (2 * x) * Real.sin x := by
      rw [← Real.cos_add]; ring_nf
    have e3s : Real.sin (3 * x) =
        Real.sin (2 * x) * Real.cos x + Real.cos (2 * x) * Real.sin x := by
      rw [← Real.sin_add]; ring_nf
    have e4c : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have e4s : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
      rw [← Real.sin_two_mul]; ring_nf
    have h2 := Real.sin_sq_add_cos_sq (2 * x)
    have h1 := Real.sin_sq_add_cos_sq x
    rw [e3c, e3s, e4c, e4s]
    have g1 : Real.cos x = Real.cos (2 * x) * Real.cos x + Real.sin (2 * x) * Real.sin x := by
      rw [← Real.cos_sub]; ring_nf
    have g2 : Real.sin x = Real.sin (2 * x) * Real.cos x - Real.cos (2 * x) * Real.sin x := by
      rw [← Real.sin_sub]; ring_nf
    have g3 := Real.cos_two_mul x
    have g4 := Real.sin_two_mul x
    linear_combination (-(k1 * k3 + k2 * k4)) * g1 - (k1 * k4 - k2 * k3) * g2 -
      (k1 ^ 2 - k2 ^ 2) / 2 * g3 - k1 * k2 * g4 + k2 ^ 2 * h1 + k4 ^ 2 * h2
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, c1, c2, c3, c4, s1, s2, s3, s4]
  simp
  ring

/-- The sum of the squares of the weights in the frame `S T^j`, as a sum of squares of
trigonometric polynomials in the angle `x = j θ`. Here `σ` and `e` are the sum and the difference
of the outer coefficients, and `(p, q)`, `(r, u)` are the real and imaginary parts of the sum and of
the difference of the inner ones. -/
theorem two_mul_sum_sq_frame (ψ : Fin 4 → ℂ) (j : ℕ) {σ e d s : ℂ} (hσ : ψ 0 + ψ 3 = σ)
    (he : ψ 3 - ψ 0 = e) (hs : ψ 1 + ψ 2 = s) (hd : ψ 1 - ψ 2 = d) :
    2 * ∑ a, (‖((modularS * modularT ^ j) *ᵥ ψ) a‖ ^ 2) ^ 2 =
      (((σ.re ^ 2 + σ.im ^ 2) / 2 + (e.re ^ 2 + e.im ^ 2) / 10 +
          (s.re ^ 2 + s.im ^ 2 + d.re ^ 2 + d.im ^ 2) / 5) +
        2 / 5 * (e.re * s.re + e.im * s.im) * Real.cos (j * pentagonAngle) +
        2 / 5 * (e.im * d.re - e.re * d.im) * Real.sin (j * pentagonAngle) +
        (s.re ^ 2 + s.im ^ 2 - d.re ^ 2 - d.im ^ 2) / 5 * Real.cos (2 * (j * pentagonAngle)) +
        2 / 5 * (s.im * d.re - s.re * d.im) * Real.sin (2 * (j * pentagonAngle))) ^ 2 +
      ((2 / 5 * (e.re ^ 2 + e.im ^ 2) + 3 / 10 * (s.re ^ 2 + s.im ^ 2 + d.re ^ 2 + d.im ^ 2)) +
        -(2 / 5) * (e.re * s.re + e.im * s.im) * Real.cos (j * pentagonAngle) +
        -(2 / 5) * (e.im * d.re - e.re * d.im) * Real.sin (j * pentagonAngle) +
        -(1 / 5) * (s.re ^ 2 + s.im ^ 2 - d.re ^ 2 - d.im ^ 2) *
          Real.cos (2 * (j * pentagonAngle)) +
        -(2 / 5) * (s.im * d.re - s.re * d.im) * Real.sin (2 * (j * pentagonAngle))) ^ 2 +
      ((σ.re * e.re + σ.im * e.im) +
        2 * (σ.re * s.re + σ.im * s.im) * Real.cos (j * pentagonAngle) +
        2 * (σ.im * d.re - σ.re * d.im) * Real.sin (j * pentagonAngle) +
        0 * Real.cos (2 * (j * pentagonAngle)) + 0 * Real.sin (2 * (j * pentagonAngle))) ^ 2 / 5 +
      ((s.re * d.re + s.im * d.im) +
        -2 * (e.re * d.re + e.im * d.im) * Real.cos (j * pentagonAngle) +
        -2 * (e.im * s.re - e.re * s.im) * Real.sin (j * pentagonAngle) +
        0 * Real.cos (2 * (j * pentagonAngle)) +
        0 * Real.sin (2 * (j * pentagonAngle))) ^ 2 / 5 := by
  rw [frame_mulVec, two_mul_sum_sq_frameVec, hσ, he]
  generalize (j * pentagonAngle : ℝ) = x
  have g3 := Real.cos_two_mul x
  have g4 := Real.sin_two_mul x
  have g := Real.sin_sq_add_cos_sq x
  have hψ1 : ψ 1 = (s + d) / 2 := by rw [← hs, ← hd]; ring
  have hψ2 : ψ 2 = (s - d) / 2 := by rw [← hs, ← hd]; ring
  have hz : Complex.exp ((x : ℂ) * Complex.I) = ⟨Real.cos x, Real.sin x⟩ :=
    Complex.ext (Complex.exp_ofReal_mul_I_re x) (Complex.exp_ofReal_mul_I_im x)
  have hz' : Complex.exp (-((x : ℂ) * Complex.I)) = ⟨Real.cos x, -Real.sin x⟩ := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hw : Complex.exp ((x : ℂ) * Complex.I) * ψ 1 + Complex.exp (-((x : ℂ) * Complex.I)) * ψ 2 =
      ⟨s.re * Real.cos x - d.im * Real.sin x, s.im * Real.cos x + d.re * Real.sin x⟩ := by
    rw [hψ1, hψ2, hz, hz']
    apply Complex.ext <;> simp <;> ring
  have hw' : Complex.exp ((x : ℂ) * Complex.I) * ψ 1 - Complex.exp (-((x : ℂ) * Complex.I)) * ψ 2 =
      ⟨d.re * Real.cos x - s.im * Real.sin x, d.im * Real.cos x + s.re * Real.sin x⟩ := by
    rw [hψ1, hψ2, hz, hz']
    apply Complex.ext <;> simp <;> ring
  rw [hw, hw', g3, g4]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, add_zero]
  generalize Real.cos x = c at *
  generalize Real.sin x = t at *
  congr 1
  · congr 1
    · congr 1
      · congr 1
        linear_combination 2 / 5 * (d.re ^ 2 + d.im ^ 2) * g
      · congr 1
        linear_combination (1 / 10 * (d.re ^ 2 + d.im ^ 2) + 1 / 2 * (s.re ^ 2 + s.im ^ 2)) * g
    · ring
  · congr 2
    linear_combination (s.re * d.re + s.im * d.im) * g

/-- **The average over the frames.** If the sum of the squares of the four weights of a unit vector
is at least `1 / 2` in the frames `1` and `S T^j`, `j < 5`, then the vector is a multiple of the
vector `(1, 0, 0, 1)`. -/
theorem outer_eq_of_half_le {ψ : Fin 4 → ℂ} (h1 : ∑ a, ‖ψ a‖ ^ 2 = 1)
    (h0 : 1 / 2 ≤ ∑ a, (‖ψ a‖ ^ 2) ^ 2)
    (h : ∀ j : ℕ, 1 / 2 ≤ ∑ a, (‖((modularS * modularT ^ j) *ᵥ ψ) a‖ ^ 2) ^ 2) :
    ψ 1 = 0 ∧ ψ 2 = 0 ∧ ψ 3 = ψ 0 := by
  -- the two outer coefficients in terms of their sum and difference
  set σ := ψ 0 + ψ 3 with hσ
  set e := ψ 3 - ψ 0 with he
  set a := ‖σ‖ ^ 2 / 2 with ha
  set X := 2 * ψ 1 * ψ 2 + e ^ 2 / 2 with hX
  set b := ‖e‖ ^ 2 / 2 + ‖ψ 1‖ ^ 2 + ‖ψ 2‖ ^ 2 with hb
  have hab : a + b = 1 := by
    rw [← h1, Fin.sum_univ_four, ha, hb, hσ, he]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hXb : ‖X‖ ≤ b := by
    have h2 : ‖X‖ ≤ 2 * ‖ψ 1‖ * ‖ψ 2‖ + ‖e‖ ^ 2 / 2 := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp
    linarith [two_mul_le_add_sq ‖ψ 1‖ ‖ψ 2‖]
  have hre : ((starRingEnd ℂ σ) ^ 2 * X).re ≤ 2 * a * b := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_conj, show 2 * a = ‖σ‖ ^ 2 by rw [ha]; ring]
    exact mul_le_mul_of_nonneg_left hXb (sq_nonneg _)
  have key : 2 * ∑ a, (‖ψ a‖ ^ 2) ^ 2 +
      ∑ j ∈ range 5, 2 * ∑ a, (‖((modularS * modularT ^ j) *ᵥ ψ) a‖ ^ 2) ^ 2 =
      6 * (a + b) ^ 2 - 2 * (2 * a * b + b ^ 2 / 5 + 3 / 5 * ‖X‖ ^ 2 -
        ((starRingEnd ℂ σ) ^ 2 * X).re) := by
    simp only [two_mul_sum_sq_frame ψ _ hσ.symm he.symm rfl rfl, Finset.sum_add_distrib,
      ← Finset.sum_div, sum_sq_harmonics]
    have h0' : ψ 0 = (σ - e) / 2 := by rw [hσ, he]; ring
    have h3' : ψ 3 = (σ + e) / 2 := by rw [hσ, he]; ring
    rw [Fin.sum_univ_four, h0', h3', ha, hb, hX]
    generalize ψ 1 = f
    generalize ψ 2 = g
    clear_value σ e
    obtain ⟨σ₁, σ₂⟩ := σ
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    simp only [Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im, sq, Complex.conj_re,
      Complex.conj_im]
    ring
  have h2 : (6 : ℝ) ≤ 2 * ∑ a, (‖ψ a‖ ^ 2) ^ 2 +
      ∑ j ∈ range 5, 2 * ∑ a, (‖((modularS * modularT ^ j) *ᵥ ψ) a‖ ^ 2) ^ 2 := by
    have h3 : ∑ j ∈ range 5, (1 : ℝ) ≤
        ∑ j ∈ range 5, 2 * ∑ a, (‖((modularS * modularT ^ j) *ᵥ ψ) a‖ ^ 2) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by linarith [h j]
    simp only [sum_const, card_range, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  rw [key, hab] at h2
  have hb0 : b ^ 2 ≤ 0 := by linarith [sq_nonneg ‖X‖]
  have hb1 : b = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hb0 (sq_nonneg _))
  have n1 := sq_nonneg ‖e‖
  have n2 := sq_nonneg ‖ψ 1‖
  have n3 := sq_nonneg ‖ψ 2‖
  refine ⟨?_, ?_, sub_eq_zero.mp (?_ : e = 0)⟩ <;>
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))

end StringNet
