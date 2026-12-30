/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ShortFilter
public import QICLean.ManyBody.Dynamics.WindowCurrent
import QICLean.Spectral.Projection.ProjectionBounds

/-!
# Local corrections from a decomposition of the current

The cost of localizing a correction is proportional to the current.
The spectral cost only involves the block of the original observable
connecting the selected sector to its complement. Both estimates use
operator norm and so hold simultaneously on the entire sector.
-/

@[expose] public section

open Matrix Real ManyBody Telegraph
open scoped Matrix.Norms.L2Operator

namespace Telegraph.Window.HasFilterBounds

variable {T v L b r : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H K A Q P : Matrix n n ℂ} {μ : Window T}
local notation "M" => Matrix n n ℂ

theorem norm_le (h : μ.HasFilterBounds H P v L b r) (hK : K.IsHermitian) (A : M) :
    ‖μ.integrated K A‖ ≤ L * ‖A‖ :=
  (μ.norm_integrated_le hK A).trans (mul_le_mul_of_nonneg_right h.duration (norm_nonneg _))

theorem local_error (h : μ.HasFilterBounds H P v L b r)
    (hv : 0 < v) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s, ‖heisenbergEvolution H s A - heisenbergEvolution K s A‖ ≤
      C * (exp (v * |s|) - 1)) :
    ‖μ.integrated H A - μ.integrated K A‖ ≤ b / v * C := by
  rw [mul_comm]
  have ht : 0 ≤ μ.avg (fun t ↦ |t|) := μ.avg_nonneg fun _ _ ↦ abs_nonneg _
  exact (μ.norm_integrated_sub_le hv hC hg).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ ht).trans (div_le_div_of_nonneg_right h.growth hv.le)) hC)

/-- The estimate only needs an approximation to the full primitive on the selected sector. -/
theorem residual_le (h : μ.HasFilterBounds H P v L b r) (Q K : M) :
    ‖(Q - K) * P - P * Q * P‖ ≤ r * ‖(1 - P) * Q * P‖ +
      ‖(μ.integrated H (Complex.I • (H * Q - Q * H)) - K) * P‖ := by
  rw [integrated_current]
  refine le_trans (le_of_eq (congrArg norm
    (show (Q - K) * P - P * Q * P =
      μ.evolve H Q * P - P * Q * P + (Q - μ.evolve H Q - K) * P by
        simp only [sub_mul]
        abel))) ?_
  exact (norm_add_le _ _).trans (add_le_add_left (h.residual Q) _)

/-- **Simultaneous correction of a whole sector** from termwise
approximations to the primitive. The local Hamiltonians need not agree
with each other. There is no requirement of a gap in these Hamiltonians. -/
theorem corrected_le {ι : Type*} {s : Finset ι} {J : ι → M} (h : μ.HasFilterBounds H P v L b r)
    (hP : IsStarProjection P) (hJ : ∑ i ∈ s, J i = Complex.I • (H * Q - Q * H))
    {F : ι → M} {e : ι → ℝ} (he : ∀ i ∈ s, ‖μ.integrated H (J i) - F i‖ ≤ e i) :
    ‖(Q - ∑ i ∈ s, F i) * P - P * Q * P‖ ≤ r * ‖(1 - P) * Q * P‖ + ∑ i ∈ s, e i := by
  refine (h.residual_le Q _).trans (add_le_add le_rfl ?_)
  rw [← hJ, integrated_sum, ← Finset.sum_sub_distrib]
  exact (norm_mul_projection_le _ hP).trans (norm_sum_le_of_le _ he)

/-- A propagation estimate with common velocity and individual amplitudes. -/
theorem corrected_le_growth {ι : Type*} {s : Finset ι} {J D : ι → M} {C : ι → ℝ}
    (h : μ.HasFilterBounds H P v L b r) (hP : IsStarProjection P)
    (hJ : ∑ i ∈ s, J i = Complex.I • (H * Q - Q * H)) (hv : 0 < v)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hg : ∀ i ∈ s, ∀ u,
      ‖heisenbergEvolution H u (J i) - heisenbergEvolution (D i) u (J i)‖ ≤
        C i * (exp (v * |u|) - 1)) :
    ‖(Q - ∑ i ∈ s, μ.integrated (D i) (J i)) * P - P * Q * P‖ ≤
      r * ‖(1 - P) * Q * P‖ + b / v * ∑ i ∈ s, C i := by
  rw [Finset.mul_sum]
  exact h.corrected_le hP hJ fun i hi ↦ h.local_error hv (hC i hi) (hg i hi)

end Telegraph.Window.HasFilterBounds
