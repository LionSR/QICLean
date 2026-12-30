/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.LadderMotion
public import QICLean.ManyBody.Dynamics.SpinTransfer.Rotation

/-!
# Weighted bounds in every Clifford representation

The Euclidean dynamics on a finite path solve the Heisenberg equation
on the linear span of the generators. Truncating this expansion loses
at most the square root of the discarded mass.
-/

@[expose] public section

open Matrix Finset SpinRotation Real
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
  {C : Fin (n + 1) → Matrix d d ℂ} {w : Fin n → ℝ} {q : Fin (n + 1) → ℝ} {K r : ℝ}

local notation "Site" => Fin (n + 1)
local notation "Op" => Matrix d d ℂ

/-- The full trajectory of any real combination of generators. -/
theorem evolve_sum (hC : IsCliffordFamily C) (w : Fin n → ℝ) (x : Site → ℝ) (t : ℝ) :
    heisenbergEvolution (generator C w) t (∑ j, x j • C j) =
      ∑ j, motion w x t j • C j := by
  refine heisenbergEvolution_eq_of_hasDerivAt (f := fun u ↦ ∑ j, motion w x u j • C j)
    (by simp) (fun s ↦ ?_) t
  exact (hasDerivAt_motion_sum w x C s).congr_deriv (generator_sum hC _ _).symm

/-- Starting at one generator gives the column of the path rotation. -/
theorem evolve_site (hC : IsCliffordFamily C) (w : Fin n → ℝ) (i : Site) (t : ℝ) :
    heisenbergEvolution (generator C w) t (C i) = ∑ j, motion w (source i) t j • C j := by
  simpa [source] using evolve_sum hC w (source i) t

/-- Keep the coordinates in `D`. -/
noncomputable def restrictSum (C : Site → Op) (w : Fin n → ℝ) (i : Site) (t : ℝ)
    (D : Finset Site) : Op := ∑ j ∈ D, motion w (source i) t j • C j

variable [Nonempty d]

theorem norm_restrictSum_le (hC : IsCliffordFamily C) (w : Fin n → ℝ)
    (i : Site) (t : ℝ) (D : Finset Site) : ‖restrictSum C w i t D‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [restrictSum, hC.norm_sum_sq]
  refine (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans ?_
  rw [sum_sq_motion]
  simp [source, ite_pow]

/-- One bound for all the excluded sites, with no summation prefactor. -/
theorem norm_sub_restrictSum_le (hC : IsCliffordFamily C) (h : HasFluxBound w q K)
    {i : Site} {D : Finset Site} (hd : ∀ j ∈ Dᶜ, r ≤ q j - q i) (t : ℝ) :
    ‖heisenbergEvolution (generator C w) t (C i) - restrictSum C w i t D‖ ≤
      exp (K * |t| - r) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [evolve_site hC, ← sum_add_sum_compl D, restrictSum, add_sub_cancel_left, hC.norm_sum_sq]
  exact h.sum_sq_le _ _ hd _

end ManyBody.SpinTransfer
