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
* `Matrix.specialUnitaryHaar` — the same for the special unitary group.
-/

@[expose] public section

open MeasureTheory Topology

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

instance : SecondCountableTopology (unitaryGroup n ℂ) :=
  haveI : SecondCountableTopology (Matrix n n ℂ) := inferInstanceAs
    (SecondCountableTopology (n → n → ℂ))
  TopologicalSpace.secondCountableTopology_induced _ (Matrix n n ℂ) Subtype.val

noncomputable instance : MeasurableSpace (unitaryGroup n ℂ) := borel _

instance : BorelSpace (unitaryGroup n ℂ) := ⟨rfl⟩

/-- The Haar probability measure on the unitary group. -/
noncomputable def unitaryHaar : Measure (unitaryGroup n ℂ) :=
  Measure.haarMeasure ⊤

instance : (unitaryHaar n).IsHaarMeasure := by
  unfold unitaryHaar; infer_instance

instance : IsProbabilityMeasure (unitaryHaar n) :=
  ⟨by simpa [unitaryHaar] using Measure.haarMeasure_self (G := unitaryGroup n ℂ) (K₀ := ⊤)⟩

/-! ### The special unitary group -/

instance : IsTopologicalGroup (specialUnitaryGroup n ℂ) where
  continuous_mul := continuous_induced_rng.mpr ((continuous_subtypeVal.comp continuous_fst)
    |>.matrix_mul (continuous_subtypeVal.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr continuous_subtypeVal.star

instance : SecondCountableTopology (specialUnitaryGroup n ℂ) :=
  haveI : SecondCountableTopology (Matrix n n ℂ) := inferInstanceAs
    (SecondCountableTopology (n → n → ℂ))
  TopologicalSpace.secondCountableTopology_induced _ (Matrix n n ℂ) Subtype.val

noncomputable instance : MeasurableSpace (specialUnitaryGroup n ℂ) := borel _

instance : BorelSpace (specialUnitaryGroup n ℂ) := ⟨rfl⟩

/-- The Haar probability measure on the special unitary group. -/
noncomputable def specialUnitaryHaar : Measure (specialUnitaryGroup n ℂ) :=
  Measure.haarMeasure ⊤

instance : (specialUnitaryHaar n).IsHaarMeasure := by
  unfold specialUnitaryHaar; infer_instance

instance : IsProbabilityMeasure (specialUnitaryHaar n) :=
  ⟨by simpa [specialUnitaryHaar] using
    Measure.haarMeasure_self (G := specialUnitaryGroup n ℂ) (K₀ := ⊤)⟩

end Matrix
