/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Intervals
public import QICLean.ManyBody.Dynamics.SpinTransfer.Couplings
import QICLean.Analysis.Norm.Commutator
import QICLean.ManyBody.Dynamics.WeightedCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbations by individual bonds

An evolved bond is a product of two evolved strings times a scalar.
Replacing each string by its restriction to a common interval produces
a genuinely local spin operator. Its error controls the commutator with
an arbitrary spin observable off that interval.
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

private theorem norm_mul_error {M N U V : Matrix Ω Ω ℂ}
    (hN : ‖N‖ ≤ 1) (hU : ‖U‖ ≤ 1) :
    ‖M * N - U * V‖ ≤ ‖M - U‖ + ‖N - V‖ := by
  rw [show M * N - U * V = (M - U) * N + U * (N - V) by rw [sub_mul, mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hN))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)))

/-- An approximately local product of two strings in a possibly
inhomogeneous metric. -/
theorem norm_sub_restrictSum_mul_le (h : HasFluxBound w q K)
    (hr : ∀ j ∈ Dᶜ, r ≤ q j) (x y : Site) (t : ℝ) :
    ‖heisenbergEvolution (generator stringOp w) t (stringOp x * stringOp y) -
      restrictSum stringOp w x t D * restrictSum stringOp w y t D‖ ≤
      (exp (q x - r) + exp (q y - r)) * exp (K * |t|) := by
  have he (i : Site) : ‖heisenbergEvolution (generator stringOp w) t (stringOp i) -
      restrictSum stringOp w i t D‖ ≤ exp (q i - r) * exp (K * |t|) := by
    refine (norm_sub_restrictSum_le (r := r - q i) (clifford n) h
      (fun j hj ↦ sub_le_sub (hr j hj) le_rfl) t).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [heisenbergEvolution_mul, add_mul]
  refine (norm_mul_error ?_ (norm_restrictSum_le (clifford n) _ _ _ _)).trans
    (add_le_add (he _) (he _))
  rw [norm_heisenbergEvolution (isHermitian_generator (clifford n) w), (clifford n).norm]

private theorem norm_commutator_product (h : HasFluxBound w q K)
    (hD : Set.OrdConnected (D : Set Site)) (hd : Disjoint D S) (hr : ∀ j ∈ Dᶜ, r ≤ q j)
    (hA : A ∈ supportedOperators Spins S) (x y : Site) (t : ℝ) :
    let M := stringOp x * stringOp y
    let B := heisenbergEvolution (generator stringOp w) t A
    ‖M * B - B * M‖ ≤ 2 * ‖A‖ * ((exp (q x - r) + exp (q y - r)) * exp (K * |t|)) := by
  dsimp only
  let M := stringOp x * stringOp y
  let H := generator stringOp w
  let R := restrictSum stringOp w x (-t) D * restrictSum stringOp w y (-t) D
  have hc : Commute R A := commute_of_mem_supportedOperators_of_disjoint
    (restrictSum_mul_mem hD w x y (-t)) hA hd
  rw [norm_sub_rev, norm_commutator_heisenbergEvolution_neg (isHermitian_generator (clifford n) w)]
  have he := norm_commutator_le (heisenbergEvolution H (-t) M - R) A
  rw [sub_mul, mul_sub, hc.eq, sub_sub_sub_cancel_right] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [abs_neg] using norm_sub_restrictSum_mul_le h hr x y (-t)

/-- The coefficient pays the absolute angular speed of just this bond. -/
theorem norm_commutator_term_le (h : HasFluxBound w q K)
    (hD : Set.OrdConnected (D : Set Site)) (hd : Disjoint D S) (hr : ∀ j ∈ Dᶜ, r ≤ q j)
    (hA : A ∈ supportedOperators Spins S) (i : Fin n) (t : ℝ) :
    let B := heisenbergEvolution (chain w).hamiltonian t A
    ‖(chain w).term i * B - B * (chain w).term i‖ ≤
      ‖A‖ * |w i| * (exp (q i.succ - r) + exp (q i.castSucc - r)) * exp (K * |t|) := by
  dsimp only
  rw [hamiltonian_chain]
  simp only [chain, cliffordPlane]
  rw [smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, norm_div, norm_neg, Complex.norm_I]
  have ht := norm_commutator_product h hD hd hr hA i.succ i.castSucc t
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity)) (abs_nonneg (w i))).trans_eq ?_
  norm_num
  ring

end ManyBody.SpinTransfer
