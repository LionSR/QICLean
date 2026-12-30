/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Support

/-!
# Ising bonds and spin flips

The common binary spin operators used for both Gibbs states and dynamics.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.Ising

variable {V : Type*} [Fintype V] [DecidableEq V] {x y : V}
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "Ω" => Config Spins

/-- Product of the two classical Ising spins. -/
def sign (x y : V) (σ : Ω) : ℝ := if σ x = σ y then 1 else -1

/-- Ising energy `-J Zₓ Zᵧ` on binary spins, with arbitrary spectator sites. -/
noncomputable def bond (x y : V) (J : ℝ) : Matrix Ω Ω ℂ :=
  diagonal fun σ ↦ ((-J * sign x y σ : ℝ) : ℂ)

/-- A bond acts only at its ends. -/
theorem bond_mem (x y : V) (J : ℝ) : bond x y J ∈ supportedOperators Spins {x, y} := by
  apply diagonal_mem_supportedOperators
  intro σ τ h
  simp only [sign, h x (by simp), h y (by simp)]

omit [DecidableEq V] in
/-- Real energies give a Hermitian Hamiltonian for either sign of the coupling. -/
theorem bond_isHermitian (x y : V) (J : ℝ) : (bond x y J).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- Operator norm of the bond. -/
@[simp]
theorem norm_bond (x y : V) (J : ℝ) : ‖bond x y J‖ = |J| := by
  rw [bond, l2_opNorm_diagonal]
  let f : Ω → ℂ := fun σ ↦ ((-J * sign x y σ : ℝ) : ℂ)
  have he (σ : Ω) : ‖f σ‖ = |J| := by
    by_cases h : σ x = σ y <;> simp [f, sign, h]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg J)).mpr fun σ ↦ (he σ).le)
    ((he (fun _ ↦ false)).symm.le.trans (norm_le_pi_norm f _))

/-- Involutive permutation of configurations that flips only the spin at `x`. -/
def flipAt (x : V) : Ω ≃ Ω where
  toFun σ v := if v = x then !(σ v) else σ v
  invFun σ v := if v = x then !(σ v) else σ v
  left_inv σ := by ext v; by_cases h : v = x <;> simp [h]
  right_inv σ := by ext v; by_cases h : v = x <;> simp [h]

omit [Fintype V] in
/-- Flipping exactly one end reverses the sign of the bond. -/
theorem flip_sign (h : x ≠ y) (σ : Ω) :
    sign x y (flipAt x σ) = -sign x y σ := by
  simp only [sign, flipAt, Equiv.coe_fn_mk, ite_eq_right h.symm]
  cases σ x <;> cases σ y <;> norm_num

end ManyBody.Ising
