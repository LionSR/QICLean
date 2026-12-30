/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DrivenInteraction
public import QICLean.Analysis.Real.PositiveSpeed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Oriented subintervals of a driven interaction

Pull the terms and the path back to the unit interval and restore the
initial condition by right multiplication. The inverse segment needs
no separate existence or uniqueness argument.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.DrivenInteraction

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable (P : DrivenInteraction G X T F) {u v : ℝ}

private theorem segment_deriv (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ P.path ((v - u) * s + u) * (P.path u)ᴴ)
      (Complex.I • (((P.terms ((v - u) * t + u)).rescale (v - u)).hamiltonian *
        (P.path ((v - u) * t + u) * (P.path u)ᴴ))) (Icc 0 1) t := by
  have hd : HasDerivWithinAt (fun s ↦ (v - u) * s + u) (v - u) (Icc 0 1) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (v - u)).add_const u).hasDerivWithinAt (s := Icc 0 1)
  have hm := Real.mapsTo_affine_unit hu hv
  have h := ((P.deriv _ (hm ht)).scomp t hd hm).mul_const (P.path u)ᴴ
  rw [Interaction.hamiltonian_rescale, Matrix.smul_mul, ← Matrix.mul_assoc]
  simpa only [Function.comp_apply, Matrix.smul_mul, smul_comm (v - u) Complex.I] using h

/-- Restrict to the oriented segment from `u` to `v`. Equal endpoints
give the stationary drive. -/
noncomputable def segment (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    DrivenInteraction G X T F where
  terms t := (P.terms ((v - u) * t + u)).rescale (v - u)
  speed t := |v - u| * P.speed ((v - u) * t + u)
  path t := P.path ((v - u) * t + u) * (P.path u)ᴴ
  hermitian t ht := Interaction.isHermitian_rescale
    (P.hermitian _ (Real.mapsTo_affine_unit hu hv ht)) _
  continuous i := by
    have h := (P.continuous i).comp
      (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
      (Real.mapsTo_affine_unit hu hv)
    exact (continuousOn_const (c := ((v - u : ℝ) : ℂ))).smul h
  continuous_speed := continuousOn_const.mul (P.continuous_speed.comp
    (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
    (Real.mapsTo_affine_unit hu hv))
  nonneg _ ht := mul_nonneg (abs_nonneg _) (P.nonneg _ (Real.mapsTo_affine_unit hu hv ht))
  decay _ ht := Interaction.hasDecayBound_rescale
    (P.decay _ (Real.mapsTo_affine_unit hu hv ht)) _
  initial := by
    rw [mul_zero, zero_add, ← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem (P.unitary hu)
  deriv := by exact P.segment_deriv hu hv

/-- Endpoint propagator of an oriented subinterval. -/
theorem path_segment_one (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (P.segment hu hv).path 1 = P.path v * (P.path u)ᴴ := by
  simp [segment]

/-- The segment has precisely the integrated cost of its subinterval. -/
theorem length_segment (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (P.segment hu hv).length = |∫ t in u..v, P.speed t| :=
  Real.integral_speed_affine P.nonneg hu hv

end ManyBody.DrivenInteraction
