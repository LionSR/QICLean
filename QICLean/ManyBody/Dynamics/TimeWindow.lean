/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.Analysis.Exponential.Telegraph.Window
import QICLean.Analysis.Exponential.ComplexTime
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Finite positive time averages

The same finite rule can be used on several different Hamiltonians. This
allows one to compare the averages term by term without taking any limits
of operators or constructing a continuous kernel.
-/

@[expose] public section

open Matrix ManyBody Real
open scoped Matrix.Norms.L2Operator

namespace Telegraph.Window

variable {T γ v C : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H A B P W : Matrix n n ℂ} {μ : Window T}
local notation "M" => Matrix n n ℂ

/-- The observable obtained by averaging the Heisenberg orbit. -/
noncomputable def evolve (μ : Window T) (H A : M) : M :=
  μ.avg fun t ↦ heisenbergEvolution H t A

theorem norm_evolve_le (μ : Window T) (hH : H.IsHermitian) (A : M) :
    ‖μ.evolve H A‖ ≤ ‖A‖ :=
  μ.norm_avg_le (fun t _ ↦ (norm_heisenbergEvolution hH t A).le)

theorem evolve_conjTranspose (μ : Window T) (hH : H.IsHermitian) (A : M) :
    μ.evolve H Aᴴ = (μ.evolve H A)ᴴ := by
  simp only [evolve, avg, conjTranspose_sum, conjTranspose_smul, star_trivial,
    heisenbergEvolution, conjTranspose_mul, SpectralFilter.hermitianUnitaryPath_conjTranspose hH,
    neg_neg, Matrix.mul_assoc]

theorem isHermitian_evolve (μ : Window T) (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (μ.evolve H A).IsHermitian := by
  rw [IsHermitian, ← evolve_conjTranspose μ hH, hA.eq]

theorem evolve_sub (μ : Window T) (H A B : M) :
    μ.evolve H (A - B) = μ.evolve H A - μ.evolve H B := by
  simp only [evolve, heisenbergEvolution, mul_sub, sub_mul]
  exact μ.avg_sub _ _

/-- Between two energies the multiplier is the Laplace transform at their
imaginary difference. -/
theorem evolve_apply (μ : Window T) {a : n → ℝ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (he : ∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k) (A : M) (i j : n) :
    (Wᴴ * μ.evolve H A * W) i j =
      μ.laplace ((a i - a j) * Complex.I) * (Wᴴ * A * W) i j := by
  simp only [evolve, avg, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, laplace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show heisenbergEvolution H (μ.time k) A = complexTime H A (μ.time k) from
    (complexTime_real _ _ _).symm, complexTime_apply hW hW' he]
  rw [mul_comm (_ * Complex.I) (↑(μ.time k) : ℂ), ← mul_assoc (↑(μ.time k) : ℂ),
    mul_assoc (μ.weight k : ℂ)]

/-- A time-dependent commutator estimate need only hold on the window. -/
theorem HasGrowth.norm_commutator_le (hμ : μ.HasGrowth γ v) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, |t| ≤ T → ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      C * (exp (v * |t|) - 1)) :
    ‖μ.evolve H A * B - B * μ.evolve H A‖ ≤
      C * exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ) := by
  have he := hμ.norm_avg_le hC h
  simpa only [avg, evolve, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub, Finset.sum_sub_distrib] using he

end Telegraph.Window
