/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Region
public import QICLean.ManyBody.Dynamics.SpinTransfer.Localization
public import QICLean.Analysis.Spin.UniformChain
import Mathlib.Tactic.Ring

/-!
# Exact error for an edge spin in a general rotation chain

The observable starting on the first qubit has a single-string
expansion. Its best approximation error on any proper subsystem is
exactly half a single-site commutator norm. The homogeneous chain
has an easily accessible lower bound for this signal.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Real

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

variable {w : Fin n → ℝ} {S D : Finset (Fin (n + 1))}
  {q : Fin (n + 1) → ℝ} {K r J s : ℝ}
  {A B : Matrix (Config (fun _ : Fin (n + 1) ↦ Bool)) (Config (fun _ : Fin (n + 1) ↦ Bool)) ℂ}

open Ising

/-- Signal at site `k` from the initial spin flip at the origin. -/
noncomputable def signal (w : Fin n → ℝ) (k : Site) (t : ℝ) : ℝ :=
  ‖tailOp (motion w (source 0) t) k‖

theorem signal_nonneg (w : Fin n → ℝ) (k : Site) (t : ℝ) : 0 ≤ signal w k t :=
  norm_nonneg _

theorem signal_sq (w : Fin n → ℝ) (k : Site) (t : ℝ) :
    signal w k t ^ 2 = ∑ j ∈ Ici k, motion w (source 0) t j ^ 2 :=
  norm_tailOp_sq _ _

theorem edge_evolution (w : Fin n → ℝ) (t : ℝ) :
    heisenbergEvolution (chain w).hamiltonian t (spinFlip 0) =
      ∑ j, motion w (source 0) t j • stringOp j := by
  rw [hamiltonian_chain, ← stringOp_zero, evolve_site (clifford n)]

/-- Both the initial observable and the detector are one-site Hermitian unitaries. -/
theorem edge_commutator (w : Fin n → ℝ) (k : Site) (t : ℝ) :
    let A := heisenbergEvolution (chain w).hamiltonian t (spinFlip 0)
    ‖A * detector k - detector k * A‖ = 2 * signal w k t := by
  dsimp only
  rw [edge_evolution]
  exact norm_sum_detector _ _

/-- Every approximation missing `k` has at least this much error. -/
theorem signal_le_error (w : Fin n → ℝ) {k : Site} (hk : k ∉ D)
    (hB : B ∈ supportedOperators Spins D) (t : ℝ) :
    signal w k t ≤ ‖heisenbergEvolution (chain w).hamiltonian t (spinFlip 0) - B‖ := by
  rw [edge_evolution]
  exact tailOp_le_error _ _ hk hB

theorem optimal_edge_error (w : Fin n → ℝ) {k : Site} (hi : Iio k ⊆ D) (hk : k ∉ D) (t : ℝ) :
    let A := heisenbergEvolution (chain w).hamiltonian t (spinFlip 0)
    IsLeast {r : ℝ | ∃ B ∈ supportedOperators Spins D, ‖A - B‖ = r} (signal w k t) := by
  let f := motion w (source 0) t
  refine ⟨⟨prefixOp f k, supportedOperators_mono hi (prefixOp_mem _ _), ?_⟩, ?_⟩
  · rw [edge_evolution, ← prefixOp_add_tailOp f k, add_sub_cancel_left]
    rfl
  rintro _ ⟨B, hB, rfl⟩
  exact signal_le_error w hk hB t

/-- No loss in the prefactor, even at vanishing tilt. -/
theorem HasBudget.signal_le (hw : HasBudget w J) (hs : 0 ≤ s) (k : Site) (t : ℝ) :
    signal w k t ≤ exp (2 * sinh s * (J * |t|) - s * k.val) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [signal_sq, show 2 * sinh s * (J * |t|) = 2 * J * sinh s * |t| by ring]
  refine (hw.flux_linear hs).sum_sq_le _ _ (fun j hj ↦ ?_) t
  rw [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fin.le_def.mp (mem_Ici.mp hj))) hs

theorem signal_le_one (w : Fin n → ℝ) (k : Site) (t : ℝ) : signal w k t ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [signal_sq]
  refine (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans ?_
  rw [sum_sq_motion]
  simp [source, ite_pow]

theorem hasBudget_uniform (n : ℕ) : HasBudget (uniformWeights n) 1 := by
  intro j
  rw [mul_one]
  exact row_uniform j

theorem edgeAmplitude_le_signal (t : ℝ) (j : Site) :
    |edgeAmplitude t j| ≤ signal (uniformWeights n) j t := by
  apply le_of_sq_le_sq _ (signal_nonneg _ _ _)
  rw [sq_abs, signal_sq]
  exact single_le_sum (f := fun k ↦ motion (uniformWeights n) (source 0) t k ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_Ici.mpr le_rfl)

end ManyBody.SpinTransfer
