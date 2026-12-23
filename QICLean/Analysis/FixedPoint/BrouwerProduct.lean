/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UnitInterval
public import QICLean.Analysis.FixedPoint.BrouwerEuclidean

/-!
# Brouwer fixed points for closed cubes

This file proves Brouwer's fixed-point theorem for the unit cube and for symmetric closed cubes.
A continuous self-map of the cube, composed with the coordinatewise projection of the Euclidean
space onto the cube, is bounded and uniformly continuous, so that
`Brouwer.exists_fixedPoint_of_uniformContinuous` applies.
-/

@[expose] public section

open scoped Topology

/-- The unit cube indexed by `I`. -/
abbrev UnitCube (I : Type*) := I → Set.Icc (0 : ℝ) 1

/-- The symmetric closed cube `[-R,R]^I`. -/
abbrev ClosedCube (I : Type*) (R : ℝ) := I → Set.Icc (-R) R

/-- The affine homeomorphism of `[-R,R]^I` onto the unit cube. -/
noncomputable def closedCubeHomeomorphUnitCube
    (I : Type*) {R : ℝ} [Fintype I] (hR : 0 < R) :
    ClosedCube I R ≃ₜ UnitCube I :=
  Homeomorph.piCongrRight fun _ => iccHomeoI (-R) R (by linarith [hR])

/-- Every continuous self-map of the unit cube has a fixed point. -/
theorem exists_fixedPoint_unitCube
    (I : Type*) [Finite I] [Inhabited I] [LinearOrder I]
    (f : UnitCube I → UnitCube I) (hf : Continuous f) :
    ∃ x : UnitCube I, f x = x := by
  let := Fintype.ofFinite I
  -- extend `f` to the Euclidean space through the coordinatewise projection onto the cube
  let p : EuclideanSpace ℝ I → UnitCube I := fun x i ↦ Set.projIcc 0 1 zero_le_one (x i)
  let q : UnitCube I → EuclideanSpace ℝ I := fun y ↦ WithLp.toLp 2 fun i ↦ (y i : ℝ)
  have hp : UniformContinuous p := uniformContinuous_pi.2 fun i ↦
    (LipschitzWith.projIcc zero_le_one).uniformContinuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).uniformContinuous
  have hq : Continuous q := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i))
  have hqf : Continuous (q ∘ f) := hq.comp hf
  obtain ⟨M, hM⟩ := (isCompact_range hqf).isBounded.exists_norm_le
  obtain ⟨x, hx⟩ := Brouwer.exists_fixedPoint_of_uniformContinuous
    ((CompactSpace.uniformContinuous_of_continuous hqf).comp hp) fun x ↦ hM _ ⟨p x, rfl⟩
  refine ⟨p x, ?_⟩
  have hpq : p (q (f (p x))) = f (p x) := funext fun i ↦ Set.projIcc_val zero_le_one _
  exact hpq.symm.trans (congrArg p hx)

/-- Every continuous self-map of the cube `[-R,R]^I` has a fixed point. -/
theorem exists_fixedPoint_closedCube
    (I : Type*) [Finite I] [Inhabited I] [LinearOrder I] {R : ℝ} (hR : 0 < R)
    (f : ClosedCube I R → ClosedCube I R) (hf : Continuous f) :
    ∃ x : ClosedCube I R, f x = x := by
  let := Fintype.ofFinite I
  let e : ClosedCube I R ≃ₜ UnitCube I := closedCubeHomeomorphUnitCube I hR
  let g : UnitCube I → UnitCube I := e ∘ f ∘ e.symm
  have hg : Continuous g := e.continuous.comp (hf.comp e.symm.continuous)
  obtain ⟨y, hy⟩ := exists_fixedPoint_unitCube I g hg
  refine ⟨e.symm y, ?_⟩
  simpa [g] using congrArg e.symm hy
