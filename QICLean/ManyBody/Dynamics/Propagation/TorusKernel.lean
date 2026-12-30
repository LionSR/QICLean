/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Kernel
public import QICLean.ManyBody.Sites.Lattice.ExponentialSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial cost of a light cone on a torus

Keep the periods in the finite-volume estimate, or take a
size-independent bound growing only as a power of time. The
interpolation parameter is free, including in high dimension.
-/

@[expose] public section

open Real Finset

namespace ManyBody

/-- One choice of the polynomial bound, for the inverse length
`1/K` and the growth rate `2b`. -/
noncomputable def coneMass (d K : ℕ) (b t : ℝ) : ℝ :=
  exp 1 * (1 + 2 * K * (1 + 2 * b * t)) ^ d

variable {d K : ℕ} {b t a θ : ℝ}

theorem coneMass_pos (d K : ℕ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 < coneMass d K b t := by unfold coneMass; positivity

theorem coneMass_mono (d K : ℕ) (hb : 0 ≤ b) (ht : 0 ≤ t) {b' t' : ℝ}
    (hb' : b ≤ b') (ht' : t ≤ t') : coneMass d K b t ≤ coneMass d K b' t' := by
  have := hb.trans hb'
  have := ht.trans ht'
  unfold coneMass
  gcongr

namespace rectangularTorusGraph

variable {L : Fin d → ℕ} [∀ i, NeZero (L i)]

/-- Exact distance polynomial of each periodic direction before
taking the bound uniform in the lattice periods. -/
theorem sum_pairKernel_le_prod (x : ∀ i, ZMod (L i)) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∑ y, pairKernel (rectangularTorusGraph L) (fun k ↦ exp (a * k)) b t x y ≤
      exp (θ * (2 * b * t)) * ∏ i, cycleSum (L i) (exp (-(θ * a))) := by
  rw [← sum_exp_neg_dist x, mul_sum]
  exact sum_le_sum fun y _ ↦ pairKernel_exp_le hθ hθ' x y

theorem sum_pairKernel_le_pow (x : ∀ i, ZMod (L i)) (ha : 0 < a)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∑ y, pairKernel (rectangularTorusGraph L) (fun k ↦ exp (a * k)) b t x y ≤
      exp (θ * (2 * b * t)) * (1 + 2 / (θ * a)) ^ d := by
  refine (sum_pairKernel_le_prod x hθ.le hθ').trans ?_
  rw [← sum_exp_neg_dist x]
  exact mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le_pow x (mul_pos hθ ha)) (exp_pos _).le

/-- The degree in time is at most the dimension, with no factor
depending on the volume or on the number of terms. -/
theorem sum_pairKernel_le_coneMass (x : ∀ i, ZMod (L i)) (hK : 0 < K)
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∑ y, pairKernel (rectangularTorusGraph L) (fun k ↦ exp ((K : ℝ)⁻¹ * k)) b t x y ≤
      coneMass d K b t := by
  have ht' : 0 ≤ 2 * b * t := by positivity
  have hp : 0 < 1 + 2 * b * t := by positivity
  have he : (1 + 2 * b * t)⁻¹ * (2 * b * t) ≤ 1 := by
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  refine (sum_pairKernel_le_pow (b := b) (t := t) x (inv_pos.mpr (Nat.cast_pos.mpr hK))
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right ht'))).trans ?_
  rw [← mul_inv, div_inv_eq_mul,
    show 2 * ((1 + 2 * b * t) * (K : ℝ)) = 2 * K * (1 + 2 * b * t) by ring]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity)

end rectangularTorusGraph

end ManyBody
