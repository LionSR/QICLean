/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.SineKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite short-time filters with exponentially small leakage

Reserve a frequency width `ε` from the spectral gap. A sine taper
then bounds the second time moment independently of the window
length. The leakage and exponential growth estimates share a loss
only linear in `ε T`. Recompression removes all sideband frequencies
from the final node count.
-/

@[expose] public section

open Real Finset

namespace Telegraph

open Sine

variable {n i j : ℕ} {T a ε γ v ω : ℝ} {μ : Window T}
variable {ι : Type*}

/-- Overhead of concentrating a window using a spectral margin `ε`. -/
noncomputable def taperLoss (ε T : ℝ) := 2 * (1 + ε * T / π)

/-- Uniform bound on the root mean square time after tapering. -/
noncomputable def shortTime (ε : ℝ) := π ^ 2 / (2 * ε)

theorem taperLoss_pos (hε : 0 ≤ ε) (hT : 0 ≤ T) : 0 < taperLoss ε T := by
  unfold taperLoss
  positivity

theorem shortTime_pos (hε : 0 < ε) : 0 < shortTime ε := by
  unfold shortTime
  positivity

/-- Below the gap the imaginary-frequency transform is positive. -/
theorem transform_imag_low (hω : |ω| ≤ γ) (T : ℝ) :
    transform γ T (ω * Complex.I) = ↑(Real.cosh (T * √(γ ^ 2 - ω ^ 2))) := by
  have ht : ω ^ 2 ≤ γ ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hω 2
  rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  apply transform_eq
  rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht), mul_pow, Complex.I_sq]
  push_cast
  ring

private theorem cos_nonneg (hω : |ω| ≤ γ)
    (he : μ.laplace (ω * Complex.I) = transform γ T (ω * Complex.I) / ↑(cosh (T * γ))) :
    0 ≤ μ.avg (fun t ↦ cos (ω * t)) := by
  rw [transform_imag_low hω, ← Complex.ofReal_div, ← μ.avg_exp] at he
  have hr := congrArg Complex.re he
  have hs (t : ℝ) : (Complex.exp (ω * Complex.I * t)).re = cos (ω * t) := by
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
  rw [μ.re_avg, Complex.ofReal_re] at hr
  simp only [hs] at hr
  rw [hr]
  exact div_nonneg (cosh_pos _).le (cosh_pos _).le

private theorem exists_band [Finite ι] (hγ : 0 ≤ γ) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hgap : n * a ≤ γ) (v : ℝ) (w : ι → ℝ) :
    ∃ μ : Window T, PositiveBand μ n a ∧ μ.HasGrowth γ v ∧
      ∀ k, γ + n * a ≤ |w k| → ∀ i j : Fin n × Bool,
        ‖μ.laplace (↑(w k + shift n a i + shift n a j) * Complex.I)‖ ≤ 1 / cosh (T * γ) := by
  let := Fintype.ofFinite ι
  let x (i : Fin n) := freq n a (i.val + 1)
  let y (j : Fin (n + 2)) := freq n a j
  let l : Fin n × Fin (n + 2) × Bool → ℝ := fun p ↦
    if p.2.2 then x p.1 - y p.2.1 else x p.1 + y p.2.1
  let r : ι × (Fin n × Bool) × (Fin n × Bool) → ℝ := fun p ↦
    w p.1 + shift n a p.2.1 + shift n a p.2.2
  let z := Sum.elim (fun b : Bool ↦ if b then (v : ℂ) else ↑(-v))
    (Sum.elim (fun p ↦ (l p : ℂ) * Complex.I) (fun p ↦ (r p : ℂ) * Complex.I))
  obtain ⟨μ, -, he⟩ := exists_transform_window hγ hT z
  refine ⟨μ, ?_, Window.growth_of_tilts hT (he (.inl true)) (he (.inl false)), ?_⟩
  · intro i hi j hj
    have hb : |freq n a (i + 1)| + |freq n a j| ≤ γ := by
      linarith only [hgap, freq_bound_interior ha hi, freq_bound ha hj]
    let p : Fin n := ⟨i, mem_range.mp hi⟩
    let q : Fin (n + 2) := ⟨j, by omega⟩
    exact ⟨cos_nonneg ((abs_sub _ _).trans hb) (he (.inr (.inl (p, q, true)))),
      cos_nonneg ((abs_add_le _ _).trans hb) (he (.inr (.inl (p, q, false))))⟩
  intro k hk i j
  have hb : γ ≤ |w k + shift n a i + shift n a j| := by
    have hl := abs_add_le (w k + shift n a i + shift n a j) (-(shift n a j))
    have hm := abs_add_le (w k + shift n a i) (-(shift n a i))
    rw [add_neg_cancel_right, abs_neg] at hl hm
    linarith only [shift_bound ha i, shift_bound ha j, hk, ha, hl, hm]
  have hz : μ.laplace (↑(w k + shift n a i + shift n a j) * Complex.I) = _ :=
    he (.inr (.inr (k, i, j)))
  rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cosh_pos _)]
  exact div_le_div_of_nonneg_right (norm_transform_imag_le hγ hb T) (cosh_pos _).le

/-- **A bounded second moment and exponential frequency suppression.**
Only the final `m` frequencies, not the number of internal sidebands,
enter the node count. -/
theorem exists_short_window [Fintype ι] (hε : 0 < ε) (hγ : ε ≤ γ) (hT : 0 ≤ T)
    (hv : 0 ≤ v) (w : ι → ℝ) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card ι + 3 ∧
      μ.avg (fun t ↦ t ^ 2) ≤ shortTime ε ^ 2 ∧
      μ.avg (fun t ↦ exp (v * |t|) - 1) ≤
        taperLoss ε T * (exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ)) ∧
      ∀ i, γ + ε ≤ |w i| →
        ‖μ.laplace (w i * Complex.I)‖ ≤ taperLoss ε T / cosh (T * γ) := by
  let n := ⌊ε * T / π⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : 2 * n ≤ taperLoss ε T := by
    unfold taperLoss n
    push_cast
    linarith [Nat.floor_le (show 0 ≤ ε * T / π by positivity)]
  let a := ε / n
  have ha : 0 < a := div_pos hε hn'
  have hna : n * a = ε := mul_div_cancel₀ _ hn'.ne'
  have hb : a * T ≤ π := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ hn', mul_comm π]
    exact ((div_lt_iff₀ pi_pos).mp (show ε * T / π < (n : ℝ) by
      unfold n; push_cast; exact Nat.lt_floor_add_one _)).le
  obtain ⟨ν, hp, hg, hh⟩ := exists_band (hε.le.trans hγ) hT ha.le (hna.le.trans hγ) v w
  rw [hna] at hh
  let η := ν.tilt (fun t ↦ poly n a t ^ 2) (fun _ ↦ sq_nonneg _) (hp.mass_pos hn)
  obtain ⟨μ, hm, he, hs, hf⟩ := η.exists_match (fun i ↦ w i * Complex.I)
    (fun t ↦ t ^ 2) (fun t ↦ exp (v * |t|) - 1)
  refine ⟨μ, hm, hs.trans_le ?_, hf.trans_le ?_, fun i hi ↦ ?_⟩
  · rw [shortTime, ← hna]
    exact hp.avg_sq_tilt hn ha hb
  · exact (hp.growth_tilt hn hv hg).trans
      (mul_le_mul_of_nonneg_right hl (div_nonneg (exp_pos _).le (cosh_pos _).le))
  rw [he]
  refine (hp.laplace_tilt hn (one_div_nonneg.mpr (cosh_pos _).le) (hh i hi)).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hl (cosh_pos _).le

end Telegraph
