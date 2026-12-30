/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.Compression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Reweighting a finite time window

A nonnegative taper modifies the growth estimate by at most the ratio
between its maximum and its mean. Concentration of the tilted law can be
read off at a single cosine frequency inside the first half turn.
-/

@[expose] public section

open Real Finset

namespace Telegraph

namespace Window

variable {T v γ D : ℝ} (μ : Window T)

theorem avg_mono {f g : ℝ → ℝ} (h : ∀ t, |t| ≤ T → f t ≤ g t) :
    μ.avg f ≤ μ.avg g :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h _ (μ.bound i)) (μ.nonneg _)

theorem avg_nonneg {f : ℝ → ℝ} (h : ∀ t, |t| ≤ T → 0 ≤ f t) : 0 ≤ μ.avg f :=
  sum_nonneg fun i _ ↦ mul_nonneg (μ.nonneg _) (h _ (μ.bound i))

theorem avg_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) :
    μ.avg (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, μ.avg (f i) := by
  simp only [avg, Finset.smul_sum]
  exact Finset.sum_comm

theorem avg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (f : ℝ → E) :
    μ.avg (fun t ↦ c • f t) = c • μ.avg f := by
  rw [avg, avg, Finset.smul_sum]
  exact sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem avg_mul (c : ℝ) (f : ℝ → ℝ) : μ.avg (fun t ↦ c * f t) = c * μ.avg f :=
  μ.avg_smul _ _

/-- Concentration from a single normalized cosine moment. -/
theorem avg_sq_le_of_cos {a θ : ℝ} (ha : 0 < a) (hb : a * T ≤ π)
    (hc : cos θ ≤ μ.avg (fun t ↦ cos (a * t))) :
    μ.avg (fun t ↦ t ^ 2) ≤ (π * θ / (2 * a)) ^ 2 := by
  have he := μ.avg_mono (f := fun t ↦ cos (a * t))
    (g := fun t ↦ 1 - (2 / π ^ 2 * a ^ 2) * t ^ 2) (fun t ht ↦ by
      rw [mul_assoc, ← mul_pow]
      exact cos_le_one_sub_mul_cos_sq (by
        rw [abs_mul, abs_of_pos ha]; exact (mul_le_mul_of_nonneg_left ht ha.le).trans hb))
  rw [avg_sub, avg_const, avg_mul] at he
  have h := (one_sub_sq_div_two_le_cos (x := θ)).trans (hc.trans he)
  rw [sub_le_sub_iff_left] at h
  exact (le_div_iff₀' (by positivity : 0 < 2 / π ^ 2 * a ^ 2)).mpr h |>.trans_eq
    (by field_simp)

theorem avg_abs_le_of_sq {L : ℝ} (hL : 0 < L)
    (hs : μ.avg (fun t ↦ t ^ 2) ≤ L ^ 2) : μ.avg (fun t ↦ |t|) ≤ L := by
  have he := μ.avg_mono (f := fun t ↦ 2 * L * |t|) (g := fun t ↦ L ^ 2 + t ^ 2)
    fun t _ ↦ by nlinarith [sq_abs t, sq_nonneg (|t| - L)]
  rw [avg_mul, avg_add, avg_const] at he
  exact le_of_mul_le_mul_left (by linarith : 2 * L * μ.avg (fun t ↦ |t|) ≤ 2 * L * L)
    (by positivity)

variable {μ} {f : ℝ → ℝ}

/-- Normalized tilt by a nonnegative profile. -/
noncomputable def tilt (μ : Window T) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hp : 0 < μ.avg f) : Window T where
  size := μ.size
  time := μ.time
  weight i := μ.weight i * f (μ.time i) / μ.avg f
  bound := μ.bound
  nonneg i := div_nonneg (mul_nonneg (μ.nonneg i) (hf _)) hp.le
  total := by
    rw [← sum_div]
    exact div_self hp.ne'

variable {hf : ∀ t, 0 ≤ f t} {hp : 0 < μ.avg f}

theorem avg_tilt (g : ℝ → ℝ) :
    (μ.tilt f hf hp).avg g = μ.avg (fun t ↦ f t * g t) / μ.avg f := by
  simp only [tilt, avg, smul_eq_mul, Finset.sum_div, div_mul_eq_mul_div, mul_assoc]
  rfl

theorem laplace_tilt (z : ℂ) : (μ.tilt f hf hp).laplace z =
    μ.avg (fun t ↦ f t • Complex.exp (z * t)) / ↑(μ.avg f) := by
  simp only [tilt, laplace, avg, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_mul, Finset.sum_div, div_mul_eq_mul_div, mul_assoc]
  rfl

theorem HasGrowth.tilt_bound (hg : μ.HasGrowth γ v) (hv : 0 ≤ v)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ t, f t ≤ A * μ.avg f) :
    (μ.tilt f hf hp).avg (fun t ↦ exp (v * |t|) - 1) ≤
      A * (exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ)) := by
  rw [avg_tilt, div_le_iff₀ hp]
  refine le_trans (μ.avg_mono (g := fun t ↦ (A * μ.avg f) * (exp (v * |t|) - 1))
    (fun t _ ↦ mul_le_mul_of_nonneg_right (h t) (sub_nonneg.mpr (one_le_exp (by positivity))))) ?_
  rw [avg_mul]
  exact (mul_le_mul_of_nonneg_left hg (mul_nonneg ha hp.le)).trans_eq (by ring)

end Window

end Telegraph
