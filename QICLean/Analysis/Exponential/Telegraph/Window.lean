/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.Telegraph.PathSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The time growth cost of a finite telegraph average

Sample both real tilts together with any needed imaginary frequencies.
The time cost and the frequency leakage then have the very same denominator.
The subtraction at time zero absorbs the decaying exponential of the
hyperbolic cosine, removing a factor two from the growth estimate.
-/

@[expose] public section

open Real Finset

namespace Telegraph

variable {T γ v D : ℝ}

namespace Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Window T)

/-- Evaluate a function at the finitely many sample times and average. -/
noncomputable def avg (f : ℝ → E) : E :=
  ∑ i, μ.weight i • f (μ.time i)

theorem avg_const (A : E) : μ.avg (fun _ ↦ A) = A := by
  rw [avg, ← sum_smul, total, one_smul]

theorem avg_add (f g : ℝ → E) :
    μ.avg (fun t ↦ f t + g t) = μ.avg f + μ.avg g := by
  simp [avg, smul_add, sum_add_distrib]

theorem avg_sub (f g : ℝ → E) :
    μ.avg (fun t ↦ f t - g t) = μ.avg f - μ.avg g := by
  simp [avg, smul_sub, sum_sub_distrib]

theorem norm_avg_le_avg {f : ℝ → E} {g : ℝ → ℝ}
    (h : ∀ t : ℝ, |t| ≤ T → ‖f t‖ ≤ g t) : ‖μ.avg f‖ ≤ μ.avg g := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg i), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h _ (μ.bound i)) (μ.nonneg i)

theorem norm_avg_le {f : ℝ → E} (h : ∀ t : ℝ, |t| ≤ T → ‖f t‖ ≤ D) :
    ‖μ.avg f‖ ≤ D :=
  (μ.norm_avg_le_avg (g := fun _ ↦ D) h).trans_eq (μ.avg_const D)

theorem laplace_zero : μ.laplace 0 = 1 := by
  simp [laplace, ← Complex.ofReal_sum, total]

theorem laplace_real (v : ℝ) :
    μ.laplace v = ↑(μ.avg (fun t ↦ exp (v * t))) := by
  simp [laplace, avg, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_exp]

/-- Control of the average growth of a real-time error vanishing at zero. -/
def HasGrowth (μ : Window T) (γ v : ℝ) : Prop :=
  μ.avg (fun t ↦ exp (v * |t|) - 1) ≤ exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ)

variable {μ}

theorem HasGrowth.norm_avg_le (hμ : μ.HasGrowth γ v) (hD : 0 ≤ D)
    {f : ℝ → E} (h : ∀ t : ℝ, |t| ≤ T → ‖f t‖ ≤ D * (exp (v * |t|) - 1)) :
    ‖μ.avg f‖ ≤ D * exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ) := by
  refine (μ.norm_avg_le_avg h).trans ?_
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hμ hD)
  unfold avg
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ ↦ mul_left_comm _ _ _)

/-- Sampling the two opposite real frequencies controls growth on the whole rule. -/
theorem growth_of_tilts (hT : 0 ≤ T)
    (hp : μ.laplace v = transform γ T v / ↑(cosh (T * γ)))
    (hn : μ.laplace ↑(-v) = transform γ T ↑(-v) / ↑(cosh (T * γ))) :
    μ.HasGrowth γ v := by
  let r := T * √(γ ^ 2 + v ^ 2)
  have hr : 0 ≤ r := by unfold r; positivity
  rw [laplace_real, transform_real, ← Complex.ofReal_div, Complex.ofReal_inj] at hp
  rw [laplace_real, transform_real, neg_sq, ← Complex.ofReal_div, Complex.ofReal_inj] at hn
  have he : μ.avg (fun t ↦ exp (v * |t|)) ≤
      μ.avg (fun t ↦ exp (v * t)) + μ.avg (fun t ↦ exp (-v * t)) := by
    rw [← avg_add]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (μ.nonneg _)
    dsimp only
    rcases le_total 0 (μ.time i) with ht | ht
    · rw [abs_of_nonneg ht]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos ht, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  rw [hp, hn] at he
  unfold HasGrowth
  rw [avg_sub μ (fun t ↦ exp (v * |t|)) (fun _ ↦ 1), avg_const]
  refine (sub_le_sub_right he 1).trans ?_
  change cosh r / cosh (T * γ) + cosh r / cosh (T * γ) - 1 ≤ exp r / cosh (T * γ)
  rw [← add_div, sub_le_iff_le_add, div_le_iff₀ (cosh_pos _), add_mul,
    div_mul_cancel₀ _ (cosh_pos _).ne', one_mul]
  linarith [one_le_cosh (T * γ), exp_le_one_iff.mpr (neg_nonpos.mpr hr), cosh_eq r]

end Window

/-- Match all required frequencies and the two real tilts in one finite rule.
At most `2m+5` times are needed for `m` frequencies. -/
theorem exists_window_le (hγ : 0 ≤ γ) (hT : 0 ≤ T) (v : ℝ)
    {ι : Type*} [Fintype ι] (ω : ι → ℝ) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card ι + 5 ∧ μ.HasGrowth γ v ∧
      ∀ i, γ ≤ |ω i| → ‖μ.laplace (ω i * Complex.I)‖ ≤ 1 / cosh (T * γ) := by
  let z : ι ⊕ Bool → ℂ := Sum.elim (fun i ↦ ω i * Complex.I)
    (fun b ↦ if b then (v : ℂ) else ↑(-v))
  obtain ⟨μ, hμ, he⟩ := exists_transform_window hγ hT z
  refine ⟨μ, ?_, Window.growth_of_tilts hT (he (.inr true)) (he (.inr false)), ?_⟩
  · rw [Fintype.card_sum, Fintype.card_bool] at hμ
    omega
  intro i hi
  have hv : μ.laplace (ω i * Complex.I) = _ := he (.inl i)
  rw [hv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cosh_pos _)]
  exact div_le_div_of_nonneg_right (norm_transform_imag_le hγ hi T) (cosh_pos _).le

end Telegraph
