/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.SineExpansion

/-!
# Spectral leakage under the sine taper

Multiplying by a cosine only needs two frequency translates. Iterating
the same estimate twice controls the squared polynomial. Normalizing
costs at most `2n` thanks to the positive cosine band.
-/

@[expose] public section

open Real Finset

namespace Telegraph

namespace Sine

variable {n i j : ℕ} {T a ε γ v ω : ℝ} {μ : Window T}

private noncomputable def wave (ω t : ℝ) := Complex.exp ((ω : ℂ) * Complex.I * t)

private theorem twice_cos (x ω t : ℝ) :
    (2 * cos (x * t)) • wave ω t = wave (ω + x) t + wave (ω - x) t := by
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
    Complex.two_cos, add_mul]
  unfold wave
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul]
  congr 2 <;> ring

private theorem avg_cos_wave {x D : ℝ} {f : ℝ → ℝ}
    (hp : ‖μ.avg (fun t ↦ f t • wave (ω + x) t)‖ ≤ D)
    (hm : ‖μ.avg (fun t ↦ f t • wave (ω - x) t)‖ ≤ D) :
    ‖μ.avg (fun t ↦ cos (x * t) • (f t • wave ω t))‖ ≤ D := by
  have he (t) : (2 : ℝ) • cos (x * t) • (f t • wave ω t) =
      f t • wave (ω + x) t + f t • wave (ω - x) t := by
    rw [smul_smul, smul_comm, twice_cos, smul_add]
  have h := congrArg μ.avg (funext he)
  rw [Window.avg_smul, Window.avg_add] at h
  have ht := (norm_add_le _ _).trans (add_le_add hp hm)
  rw [← h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  linarith

/-- The translated frequencies of the degree-`n` taper. -/
noncomputable def shift (n : ℕ) (a : ℝ) (j : Fin n × Bool) : ℝ :=
  if j.2 then freq n a (j.1.val + 1) else -freq n a (j.1.val + 1)

theorem shift_bound (ha : 0 ≤ a) (j : Fin n × Bool) :
    |shift n a j| ≤ a * ((n - 1) / 2) := by
  unfold shift
  split
  · exact freq_bound_interior ha (mem_range.mpr j.1.isLt)
  rw [abs_neg]
  exact freq_bound_interior ha (mem_range.mpr j.1.isLt)

private theorem poly_wave_bound {f : ℝ → ℝ} {D : ℝ}
    (h : ∀ j : Fin n × Bool, ‖μ.avg (fun t ↦ f t • wave (ω + shift n a j) t)‖ ≤ D) :
    ‖μ.avg (fun t ↦ poly n a t • (f t • wave ω t))‖ ≤
      (∑ i ∈ range n, coeff n (i + 1)) * D := by
  simp only [poly, Finset.sum_smul, ← smul_smul]
  rw [μ.avg_sum (range n) (fun i t ↦ coeff n (i + 1) •
      cos (freq n a (i + 1) * t) • (f t • wave ω t)), sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [μ.avg_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (coeff_pos hi)]
  refine mul_le_mul_of_nonneg_left (avg_cos_wave ?_ ?_) (coeff_pos hi).le
  · exact h (⟨i, mem_range.mp hi⟩, true)
  · simpa only [shift, Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg] using
      h (⟨i, mem_range.mp hi⟩, false)

namespace PositiveBand

variable (h : PositiveBand μ n a)
include h

/-- Reweighting yields a bounded second moment. The constant is
independent of the cutoff time once `n a` is fixed. -/
theorem avg_sq_tilt (hn : 0 < n) (ha : 0 < a) (hb : a * T ≤ π) :
    (μ.tilt (fun t ↦ poly n a t ^ 2) (fun _ ↦ sq_nonneg _) (h.mass_pos hn)).avg
      (fun t ↦ t ^ 2) ≤ (π ^ 2 / (2 * (n * a))) ^ 2 := by
  refine ((Window.avg_sq_le_of_cos _ ha hb (h.cos_tilt hn))).trans
    (pow_le_pow_left₀ (by have := angle_pos n; positivity) ?_ _)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [angle]
  field_simp
  linarith

theorem growth_tilt (hn : 0 < n) (hv : 0 ≤ v) (hg : μ.HasGrowth γ v) :
    (μ.tilt (fun t ↦ poly n a t ^ 2) (fun _ ↦ sq_nonneg _) (h.mass_pos hn)).avg
      (fun t ↦ exp (v * |t|) - 1) ≤
      2 * n * (exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ)) :=
  hg.tilt_bound hv (by positivity) fun t ↦
    (sq_le_sq.mpr ((abs_poly_le n a t).trans (le_abs_self _))).trans h.mass

/-- A gap at every shifted frequency bounds leakage after the taper. -/
theorem laplace_tilt (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i j : Fin n × Bool,
      ‖μ.laplace (↑(ω + shift n a i + shift n a j) * Complex.I)‖ ≤ D) :
    ‖(μ.tilt (fun t ↦ poly n a t ^ 2) (fun _ ↦ sq_nonneg _) (h.mass_pos hn)).laplace
      (ω * Complex.I)‖ ≤ 2 * n * D := by
  let S := ∑ i ∈ range n, coeff n (i + 1)
  have hi (i : Fin n × Bool) :
      ‖μ.avg (fun t ↦ poly n a t • wave (ω + shift n a i) t)‖ ≤ S * D := by
    have he := poly_wave_bound (μ := μ) (f := fun _ ↦ 1) (ω := ω + shift n a i)
      (n := n) (a := a) (D := D) (fun j ↦ by
        simpa only [one_smul, wave, Window.avg_exp] using hd i j)
    simpa only [one_smul] using he
  have he := poly_wave_bound hi
  rw [Window.laplace_tilt, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (h.mass_pos hn), div_le_iff₀ (h.mass_pos hn)]
  simp only [sq, ← smul_smul]
  refine he.trans ?_
  rw [← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right h.mass hD).trans_eq
    (by simp only [sq]; rw [mul_right_comm])

end PositiveBand

end Sine

end Telegraph
