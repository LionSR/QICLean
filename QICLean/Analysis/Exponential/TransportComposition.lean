/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.Analysis.Exponential.UnitaryEvolution

/-!
# Integrality of a composed transport

Let `Q` be Hermitian with integer eigenvalues, in the form `e^{2πi Q} = 1`. A unitary matrix `U`
transports `T₋ + T₊` if `Uᴴ Q U - Q` is close to this sum of two commuting parts, and the additive
constant in `T₋` is fixed by `e^{2πi(Q + T₋)} = 1`. If a first unitary matrix transports `T₁`
through the same boundary, then the composition transports `Uᴴ T₁ U + T₋`, and this file shows that
this operator is normalized in the same way.

## Main results

* `Matrix.norm_hermitianUnitaryPath_transport_add_sub_one_le` — the normalization of the composed
  transport.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Proposition `Prop:Additivity`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The normalization of a composed transport.** Let `Q = Q₋ + Q₊` with `e^{2πi Q₊} = 1` and
`e^{2πi Q} = 1`, where `Q₋`, `T₋` and `T₁'` commute with `Q₊` and `T₊`. Let `Uᴴ Q U - Q` be close to
`T₋ + T₊` and `Uᴴ T₁ U` close to `T₁'`. If `e^{2πi(Q + T₋)}` and `e^{2πi(Q + T₁)}` are close to one,
then so is `e^{2πi(Q + T₁' + T₋)}`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458,
Proposition `Prop:Additivity`; there the normalization follows from the index theorem, here it is
derived from the locality of the transported charges alone. -/
theorem norm_hermitianUnitaryPath_transport_add_sub_one_le {U Qm Qp T₁ T₁' Tm Tp : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (hQm : Qm.IsHermitian) (hQp : Qp.IsHermitian)
    (hT₁ : T₁.IsHermitian) (hT₁' : T₁'.IsHermitian) (hTm : Tm.IsHermitian) (hTp : Tp.IsHermitian)
    (hmp : Commute Qm Qp) (hmT : Commute Qm Tp) (hTmQ : Commute Tm Qp) (hTT : Commute Tm Tp)
    (hT₁Q : Commute T₁' Qp) (hT₁T : Commute T₁' Tp)
    (hone : hermitianUnitaryPath (Qm + Qp) (2 * Real.pi) = 1)
    (honep : hermitianUnitaryPath Qp (2 * Real.pi) = 1) {ε θ η η₁ : ℝ}
    (hε : ‖Uᴴ * (Qm + Qp) * U - (Qm + Qp) - Tm - Tp‖ ≤ ε) (hθ : ‖Uᴴ * T₁ * U - T₁'‖ ≤ θ)
    (hη : ‖hermitianUnitaryPath (Qm + Qp + Tm) (2 * Real.pi) - 1‖ ≤ η)
    (hη₁ : ‖hermitianUnitaryPath (Qm + Qp + T₁) (2 * Real.pi) - 1‖ ≤ η₁) :
    ‖hermitianUnitaryPath (Qm + Qp + (T₁' + Tm)) (2 * Real.pi) - 1‖ ≤
      η₁ + η + 2 * Real.pi * (2 * ε + θ) := by
  have hpi : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  -- conjugation by `U`
  have hconj {A : Matrix n n ℂ} : hermitianUnitaryPath (Uᴴ * A * U) (2 * Real.pi) - 1 =
      Uᴴ * (hermitianUnitaryPath A (2 * Real.pi) - 1) * U := by
    have h1 : A * U = U * (Uᴴ * A * U) := by
      rw [← mul_assoc, ← mul_assoc, hUU, one_mul]
    have h2 := hermitianUnitaryPath_mul_of_intertwine h1 (2 * Real.pi)
    rw [mul_sub, sub_mul, mul_one, hUU', mul_assoc Uᴴ (hermitianUnitaryPath A _) U, h2,
      ← mul_assoc, hUU', one_mul]
  have hherm {A : Matrix n n ℂ} (hA : A.IsHermitian) : (Uᴴ * A * U).IsHermitian :=
    isHermitian_conjTranspose_mul_mul U hA
  have hQ : (Qm + Qp).IsHermitian := hQm.add hQp
  set a := hermitianUnitaryPath (Qm + Tm) (2 * Real.pi) with ha
  set b := hermitianUnitaryPath (Qp + Tp) (2 * Real.pi) with hb
  set c := hermitianUnitaryPath (Qm + (T₁' + Tm)) (2 * Real.pi) with hc
  have hbu : b ∈ unitaryGroup n ℂ :=
    SpectralFilter.hermitianUnitaryPath_mem_unitary (hQp.add hTp) _
  have h1 : hermitianUnitaryPath (Qm + Qp + Tm) (2 * Real.pi) = a := by
    rw [show Qm + Qp + Tm = (Qm + Tm) + Qp by abel,
      hermitianUnitaryPath_add_of_commute _ _ (hmp.add_left hTmQ), honep, mul_one]
  have h2 : hermitianUnitaryPath (Qm + Qp + (T₁' + Tm)) (2 * Real.pi) = c := by
    rw [show Qm + Qp + (T₁' + Tm) = (Qm + (T₁' + Tm)) + Qp by abel,
      hermitianUnitaryPath_add_of_commute _ _ (hmp.add_left (hT₁Q.add_left hTmQ)), honep, mul_one]
  have h3 : ‖a * b - 1‖ ≤ 2 * Real.pi * ε := by
    rw [ha, hb, ← hermitianUnitaryPath_add_of_commute _ _
      ((hmp.add_right hmT).add_left (hTmQ.add_right hTT))]
    have h4 : hermitianUnitaryPath (Uᴴ * (Qm + Qp) * U) (2 * Real.pi) = 1 := by
      rw [← sub_eq_zero, hconj, hone, sub_self, mul_zero, zero_mul]
    rw [← h4, norm_sub_rev]
    refine (norm_hermitianUnitaryPath_sub_le (hherm hQ) ((hQm.add hTm).add (hQp.add hTp))
      _).trans ?_
    rw [hpi, mul_comm, show Uᴴ * (Qm + Qp) * U - (Qm + Tm + (Qp + Tp)) =
      Uᴴ * (Qm + Qp) * U - (Qm + Qp) - Tm - Tp by abel]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h5 : ‖c * b - 1‖ ≤ 2 * Real.pi * (ε + θ) + η₁ := by
    rw [hc, hb, ← hermitianUnitaryPath_add_of_commute _ _
      ((hmp.add_right hmT).add_left ((hT₁Q.add_left hTmQ).add_right (hT₁T.add_left hTT)))]
    have h6 : ‖hermitianUnitaryPath (Uᴴ * (Qm + Qp + T₁) * U) (2 * Real.pi) - 1‖ ≤ η₁ := by
      rw [hconj, CStarRing.norm_mul_mem_unitary _ hU,
        ← star_eq_conjTranspose, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
      exact hη₁
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (hermitianUnitaryPath (Uᴴ * (Qm + Qp + T₁) * U) (2 * Real.pi)) _).trans (add_le_add ?_ h6)
    rw [norm_sub_rev]
    refine (norm_hermitianUnitaryPath_sub_le (hherm (hQ.add hT₁))
      ((hQm.add (hT₁'.add hTm)).add (hQp.add hTp)) _).trans ?_
    rw [hpi, mul_comm]
    gcongr
    have h7 : Uᴴ * (Qm + Qp + T₁) * U - (Qm + (T₁' + Tm) + (Qp + Tp)) =
        (Uᴴ * (Qm + Qp) * U - (Qm + Qp) - Tm - Tp) + (Uᴴ * T₁ * U - T₁') := by
      rw [mul_add Uᴴ (Qm + Qp) T₁, add_mul]
      abel
    rw [h7]
    exact (norm_add_le _ _).trans (add_le_add hε hθ)
  rw [h1] at hη
  rw [h2]
  have h8 : ‖c - a‖ ≤ (2 * Real.pi * (ε + θ) + η₁) + 2 * Real.pi * ε := by
    rw [← CStarRing.norm_mul_mem_unitary (c - a) hbu,
      show (c - a) * b = (c * b - 1) - (a * b - 1) by rw [sub_mul]; abel]
    exact (norm_sub_le _ _).trans (add_le_add h5 h3)
  calc _ ≤ ‖c - a‖ + ‖a - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((2 * Real.pi * (ε + θ) + η₁) + 2 * Real.pi * ε) + η := add_le_add h8 hη
    _ = _ := by ring

end Matrix
