/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.WindowFilter
public import QICLean.Analysis.Exponential.Telegraph.ShortWindow

/-!
# Ground-space filters with a first moment budget

With zero spectral margin one has the full exponential rate. Reserving
any positive margin costs a linear prefactor but bounds the first time
moment independently of cutoff and system size. Both versions use a
single rule for all observables in a possibly degenerate ground space.
-/

@[expose] public section

open Real Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace Telegraph

variable {T γ δ ε v L b r : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H P : Matrix n n ℂ} {μ : Window T}
local notation "M" => Matrix n n ℂ

/-- First moment budget, with full bandwidth available at zero margin. -/
noncomputable def timeBudget (ε T : ℝ) : ℝ := if ε = 0 then T else min T (shortTime ε)

/-- Multiplicative cost relative to the same telegraph bandwidth. -/
noncomputable def filterLoss (ε T : ℝ) : ℝ := if ε = 0 then 1 else taperLoss ε T

theorem filterLoss_pos (hε : 0 ≤ ε) (hT : 0 ≤ T) : 0 < filterLoss ε T := by
  unfold filterLoss
  split
  · exact one_pos
  exact taperLoss_pos hε hT

theorem timeBudget_le (ε T : ℝ) : timeBudget ε T ≤ T := by
  unfold timeBudget
  split
  · exact le_rfl
  exact min_le_left _ _

theorem timeBudget_le_shortTime (hε : 0 < ε) (T : ℝ) : timeBudget ε T ≤ shortTime ε := by
  rw [timeBudget, ite_eq_right hε.ne']
  exact min_le_right _ _

namespace Window

/-- Bounds needed when filtering an integral of time-evolved currents. -/
structure HasFilterBounds (μ : Window T) (H P : M) (v L b r : ℝ) : Prop where
  /-- Average duration, controlling the norm of the integrated current. -/
  duration : μ.avg (fun t ↦ |t|) ≤ L
  /-- Cost of averaging a propagation estimate. -/
  growth : μ.avg (fun t ↦ exp (v * |t|) - 1) ≤ b
  /-- Residual on ground vectors after removing the conserved component. -/
  residual : ∀ A : M, ‖μ.evolve H A * P - P * A * P‖ ≤ r * ‖(1 - P) * A * P‖

theorem avg_abs_le (μ : Window T) : μ.avg (fun t ↦ |t|) ≤ T :=
  (μ.avg_mono (g := fun _ ↦ T) fun _ ht ↦ ht).trans_eq (μ.avg_const T)

private theorem exists_budgets {ι : Type*} [Fintype ι] (hε : 0 ≤ ε)
    (hm : ε ≤ γ) (hT : 0 ≤ T) (hv : 0 ≤ v) (ω : ι → ℝ) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card ι + 3 ∧
      μ.avg (fun t ↦ |t|) ≤ timeBudget ε T ∧
      μ.avg (fun t ↦ exp (v * |t|) - 1) ≤
        filterLoss ε T * exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ) ∧
      ∀ i, γ + ε ≤ |ω i| →
        ‖μ.laplace (ω i * Complex.I)‖ ≤ filterLoss ε T / cosh (T * γ) := by
  rcases hε.eq_or_lt with he | h
  · subst ε
    obtain ⟨ν, -, hg, hs⟩ := exists_window_le hm hT v ω
    obtain ⟨μ, hμ, he, -, ha⟩ := ν.exists_match (fun i ↦ ω i * Complex.I)
      (fun t ↦ |t|) (fun t ↦ exp (v * |t|) - 1)
    simp only [timeBudget, filterLoss, ↓reduceIte, one_mul, add_zero]
    exact ⟨μ, hμ, μ.avg_abs_le, ha.trans_le hg, fun i hi ↦ by rw [he]; exact hs i hi⟩
  obtain ⟨μ, hμ, ht, hg, hs⟩ := exists_short_window h hm hT hv ω
  simp only [timeBudget, filterLoss, h.ne', ↓reduceIte, mul_div_assoc]
  exact ⟨μ, hμ, le_min μ.avg_abs_le (μ.avg_abs_le_of_sq (shortTime_pos h) ht), hg, hs⟩

end Window

/-- **Uniform short-time filter.** At positive margin `ε` the first
moment is at most `π²/(2ε)` even as `T` tends to infinity. The remaining
bandwidth `γ` governs both the growth and the leakage. -/
theorem _root_.ManyBody.IsLowEnergyPatch.exists_timeFilter
    (hP : IsLowEnergyPatch H P 0 δ) (hH : H.IsHermitian)
    (hε : 0 ≤ ε) (hm : ε ≤ γ) (hd : γ + ε ≤ δ) (hT : 0 ≤ T) (hv : 0 ≤ v) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card n + 3 ∧
      μ.HasFilterBounds H P v (timeBudget ε T)
        (filterLoss ε T * exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ))
        (filterLoss ε T / cosh (T * γ)) := by
  obtain ⟨ω, hω⟩ := hP.exists_groundFrequencies hH
  obtain ⟨μ, hμ, hl, hg, hs⟩ := Window.exists_budgets hε hm hT hv ω
  refine ⟨μ, hμ, hl, hg, fun A ↦ ?_⟩
  have he := hω μ (div_nonneg (filterLoss_pos hε hT).le (cosh_pos _).le)
    (fun i hi ↦ hs i (hd.trans hi)) A
  simpa only [sub_mul, one_mul, μ.compression hP hH] using he

end Telegraph
