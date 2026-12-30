/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.TorusKernel
public import QICLean.ManyBody.Dynamics.Propagation.KernelIncidence
public import QICLean.ManyBody.Sites.SupportDiameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective volume of an extended target on a torus

Reach a covering ball, then include the distance covered by
propagation. Its radius and the propagation length add before
taking the volume in dimension `d`.
-/

public section

open Finset Real

namespace ManyBody

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x z : V}
  {d r K : ℕ} {a b t θ : ℝ}

theorem coe_supportDiameter_toNat (hG : G.Connected) (S : Finset V) :
    ((supportDiameter G S).toNat : ℕ∞) = supportDiameter G S := by
  apply ENat.natCast_toNat
  let R := S.sup fun u ↦ S.sup fun v ↦ G.dist u v
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top R) (supportDiameter_le_iff.mpr ?_)
  intro u hu v hv
  rw [← (hG u v).coe_dist_eq_edist]
  exact Nat.cast_le.mpr ((le_sup (f := G.dist u) hv).trans
    (le_sup (f := fun w ↦ S.sup (G.dist w)) hu))

theorem regionKernel_le_exp_of_radius (hG : G.Connected) (ha : 0 ≤ a)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hS : ∀ y ∈ S, G.dist y z ≤ r) (x : V) :
    regionKernel G (fun n ↦ exp (a * n)) b t S x ≤
      exp (θ * (2 * b * t + a * r)) * exp (-(θ * a * G.dist z x)) := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [regionKernel, regionWeight, (exp_pos _).le, mul_nonneg]
  obtain ⟨y, hy, he⟩ := exists_regionKernel_eq_pairKernel (G := G)
    (W := fun n ↦ exp (a * n)) (b := b) (t := t) hn x
  refine (he.trans_le (pairKernel_exp_le hθ hθ' _ _)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp, SimpleGraph.dist_comm (u := z) (v := x)]
  have h : (G.dist x z : ℝ) ≤ G.dist x y + (r : ℝ) := by
    exact_mod_cast hG.dist_triangle.trans (Nat.add_le_add_left (hS y hy) _)
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hθ ha)]

namespace rectangularTorusGraph

variable {L : Fin d → ℕ} [∀ i, NeZero (L i)] {D : Finset (∀ i, ZMod (L i))}
  {p : ∀ i, ZMod (L i)}

/-- A bound uniform over the periods, for any enclosing ball and
any interpolation parameter. -/
theorem regionMass_le_pow (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hD : ∀ y ∈ D, (rectangularTorusGraph L).dist y p ≤ r) :
    regionMass (rectangularTorusGraph L) (fun n ↦ exp (a * n)) b t D ≤
      exp (θ * (2 * b * t + a * r)) * (1 + 2 / (θ * a)) ^ d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le_pow p (mul_pos hθ ha))
    (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun x _ ↦ regionKernel_le_exp_of_radius (connected L) ha.le hθ.le hθ' hD x

/-- The propagation distance inflates the radius additively. -/
theorem regionMass_le_of_radius (hK : 0 < K) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hD : ∀ y ∈ D, (rectangularTorusGraph L).dist y p ≤ r) :
    regionMass (rectangularTorusGraph L) (fun n ↦ exp ((K : ℝ)⁻¹ * n)) b t D ≤
      exp 1 * (1 + 2 * K * (1 + 2 * b * t) + 2 * r) ^ d := by
  let u := 2 * b * t + (K : ℝ)⁻¹ * r
  have hu : 0 ≤ u := by unfold u; positivity
  have hp : 0 < 1 + u := by positivity
  have he : (1 + u)⁻¹ * u ≤ 1 := by
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  refine (regionMass_le_pow (b := b) (t := t) (inv_pos.mpr (Nat.cast_pos.mpr hK))
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hu)) hD).trans ?_
  rw [← mul_inv, div_inv_eq_mul,
    show 1 + 2 * ((1 + u) * (K : ℝ)) = 1 + 2 * K * (1 + 2 * b * t) + 2 * r by
      unfold u
      field_simp
      ring]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity)

theorem regionMass_le_of_diameter (hK : 0 < K) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hd : supportDiameter (rectangularTorusGraph L) D ≤ r) :
    regionMass (rectangularTorusGraph L) (fun n ↦ exp ((K : ℝ)⁻¹ * n)) b t D ≤
      exp 1 * (1 + 2 * K * (1 + 2 * b * t) + 2 * r) ^ d := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp only [regionMass, regionKernel, regionWeight, Finset.not_nonempty_empty,
      ite_false, mul_zero, min_eq_right zero_le_one, sum_const_zero]
    positivity
  refine regionMass_le_of_radius (p := p) hK hb ht fun y hy ↦ ?_
  rw [← Nat.cast_le (α := ℕ∞), ((connected L) y p).coe_dist_eq_edist]
  exact (edist_le_supportDiameter hy hp).trans hd

end rectangularTorusGraph

end ManyBody
