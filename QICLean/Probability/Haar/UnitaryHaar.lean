/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import QICLean.Init.EmptyIndex
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Group.Integral

/-!
# Haar probability measure on the unitary group

The unitary group `U(n) ⊆ M_n(ℂ)` is compact (Mathlib's `Matrix.isCompact_unitary`), so it
carries a left-invariant Haar probability
measure. The area-law paper (*A two-dimensional area law from a global spectral gap*,
`05-replicas.tex`, lines 341–345) chooses a Haar-distributed unitary eigenbasis to construct
the integral representation of the replica metrics.

## Main declarations

* `Matrix.unitaryHaar` — the Haar probability measure.
-/

@[expose] public section

open MeasureTheory Topology

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

noncomputable instance : MeasurableSpace (unitaryGroup n ℂ) := borel _

instance : BorelSpace (unitaryGroup n ℂ) := ⟨rfl⟩

/-- The Haar probability measure on the unitary group. -/
noncomputable def unitaryHaar : Measure (unitaryGroup n ℂ) :=
  Measure.haarMeasure ⊤

instance : (unitaryHaar n).IsHaarMeasure := by
  unfold unitaryHaar; infer_instance

instance : IsProbabilityMeasure (unitaryHaar n) :=
  ⟨by simpa [unitaryHaar] using Measure.haarMeasure_self (G := unitaryGroup n ℂ) (K₀ := ⊤)⟩

end Matrix
