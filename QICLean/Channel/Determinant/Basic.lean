/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.CornerCompression
public import QICLean.Channel.Basic
public import QICLean.Channel.KrausMap.KrausCPTP
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Determinant interface and unitary channels

This file contains the foundational definitions for the determinant of a quantum
channel acting on $M_d(\mathbb{C})$, together with the basic unitary-channel
interface used in Wolf's determinant-rigidity argument.

## Main definitions

* `ChannelDeterminant.Internal.MatrixBasisIndex`,
  `ChannelDeterminant.Internal.matrixSpaceBasis` — shared internal linear-algebra
  framework for the standard matrix basis.
* `channelMatrix`, `channelDet` — the matrix representation of a channel and its
  determinant.

## Main statements

* `channelDet_eq_linearMap_det` — `channelDet` agrees with `LinearMap.det`.
* `channelDet_ne_zero_iff_injective`, `channelDet_ne_zero_iff_bijective` —
  determinant nonvanishing is equivalent to invertibility.
* `channelDet_eq_zero_iff_not_bijective` — determinant zero iff the channel is
  not bijective as a linear map.
* `unitaryChannel_isPositiveMap`, `unitaryChannel_isCPMap`,
  `unitaryChannel_isTracePreserving`, `unitaryChannel_isChannel` — the basic
  positivity and trace-preservation facts for unitary conjugation.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 6.1.1][Wolf2012QChannels]

## Tags

quantum channel, determinant, unitary channel, matrix algebra
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker Matrix.Norms.Frobenius
open Matrix

variable {d : ℕ}

namespace ChannelDeterminant
namespace Internal

/-- Index type for the standard basis of `M_d(ℂ)`.

We use `Fin d × Fin d × Unit`, which has cardinality $d^2$. -/
abbrev MatrixBasisIndex (d : ℕ) := Fin d × Fin d × Unit

/-- The standard basis of `M_d(ℂ)` coming from matrix units. -/
noncomputable def matrixSpaceBasis (d : ℕ) :
    Module.Basis (MatrixBasisIndex d) ℂ (MatrixAlg d) :=
  Module.Basis.matrix (Fin d) (Fin d) (Module.Basis.singleton Unit ℂ)

end Internal
end ChannelDeterminant

open ChannelDeterminant.Internal

section Determinant

/-- The matrix representation of a channel with respect to `matrixSpaceBasis d`. -/
noncomputable def channelMatrix (T : MatrixEnd d) :
    Matrix (MatrixBasisIndex d) (MatrixBasisIndex d) ℂ :=
  (LinearMap.toMatrix (matrixSpaceBasis d) (matrixSpaceBasis d)) T

/-- The determinant of a channel's matrix representation on `M_d(ℂ)`. -/
noncomputable def channelDet (T : MatrixEnd d) : ℂ :=
  Matrix.det (n := MatrixBasisIndex d) (channelMatrix T)

/-- `channelDet` agrees with the basis-independent `LinearMap.det`. -/
theorem channelDet_eq_linearMap_det (T : MatrixEnd d) :
    channelDet T = LinearMap.det T := by
  rw [channelDet, channelMatrix]
  exact LinearMap.det_toMatrix (matrixSpaceBasis d) T

/-- Nonzero channel determinant iff the map is a unit in `Module.End`. -/
theorem channelDet_ne_zero_iff_isUnit (T : MatrixEnd d) :
    channelDet T ≠ 0 ↔ IsUnit T := by
  simpa only [channelDet_eq_linearMap_det, ne_eq] using
    ((isUnit_iff_ne_zero : IsUnit (LinearMap.det T) ↔ LinearMap.det T ≠ 0).symm.trans
      (LinearMap.isUnit_iff_isUnit_det (f := T)).symm)

/-- A channel determinant is nonzero exactly when the underlying linear map is injective. -/
theorem channelDet_ne_zero_iff_injective (T : MatrixEnd d) :
    channelDet T ≠ 0 ↔ Function.Injective T := by
  simpa only [ne_eq, LinearMap.ker_eq_bot] using
    (channelDet_ne_zero_iff_isUnit (T := T)).trans (LinearMap.isUnit_iff_ker_eq_bot T)

/-- A channel determinant is nonzero exactly when the underlying linear map is bijective. -/
theorem channelDet_ne_zero_iff_bijective (T : MatrixEnd d) :
    channelDet T ≠ 0 ↔ Function.Bijective T := by
  have hbij : Function.Injective T ↔ Function.Bijective T :=
    ⟨fun hT => ⟨hT, (LinearMap.injective_iff_surjective (f := T)).1 hT⟩, (·.1)⟩
  exact (channelDet_ne_zero_iff_injective (T := T)).trans hbij

/-- Wolf Theorem 6.1: `det T = 0` iff `T` is not invertible as a linear map on `M_d(ℂ)`. -/
theorem channelDet_eq_zero_iff_not_bijective (T : MatrixEnd d) :
    channelDet T = 0 ↔ ¬ Function.Bijective T := by
  simpa only [ne_eq, Decidable.not_not] using
    not_congr (channelDet_ne_zero_iff_bijective (d := d) T)

/-- The determinant of the identity channel is `1`. -/
@[simp]
theorem channelDet_id :
    channelDet (1 : MatrixEnd d) = 1 := by
  simp only [channelDet_eq_linearMap_det, map_one]

end Determinant
