/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.FixedPoint.Stationary.StationaryProjection
import QICLean.Channel.FixedPoint.Stationary.SupportInvariance
import QICLean.Channel.KrausMap.KrausCornerCompression

/-!
# Corner compression for finite Kraus maps

This file defines the compressed Kraus family $Q K_i Q$ attached to an orthogonal
projection $Q$ and records its basic corner-compression and support-invariance
identities used by `QICLean.Channel.FixedPoint.Weighted.CornerBlockForm`.

The source-general support-corner fixed-point $*$-subalgebra (Wolf Corollary 6.6)
lives in `QICLean.Channel.FixedPoint.Weighted.AbstractCornerFixedPoints`
(`IsPositiveMap.stationaryCornerAdjointFixedPointsStarSubalgebra`).

## Main declarations

* `Kraus.cornerCompressionKraus`: the compressed Kraus family `Q Kᵢ Q`.
* `Kraus.cornerCompressionKraus_supported`, `Kraus.cornerCompressionKraus_isTP`,
  `Kraus.adjointMap_cornerCompressionKraus_eq`, `Kraus.map_cornerCompressionKraus_eq`:
  support, trace-preservation, and corner action identities for `Q Kᵢ Q`.
* `Kraus.stationaryProj_lowerZero`: the lower-triangular support-invariance identity
  `(1 - Q) Kᵢ Q = 0` for a positive semidefinite fixed point.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Corollary 6.6, Section 6.4]
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset Complex

namespace Kraus

variable {d D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The compressed Kraus family `Q Kᵢ Q` attached to a projection `Q`. -/
noncomputable def cornerCompressionKraus (K : Fin d → Mat) (Q : Mat) : Fin d → Mat :=
  fun i => Q * K i * Q

section Hypotheses

/-- For an orthogonal projection `Q`, the compressed family `Q Kᵢ Q` is supported
on the corner: `Q (Q Kᵢ Q) Q = Q Kᵢ Q`. -/
theorem cornerCompressionKraus_supported
    (K : Fin d → Mat) {Q : Mat} (hQ : IsOrthogonalProjection Q) :
    ∀ i : Fin d, Q * cornerCompressionKraus K Q i * Q = cornerCompressionKraus K Q i := by
  intro i
  have hQidem : Q * Q = Q := hQ.2
  simp only [cornerCompressionKraus]
  rw [show Q * (Q * K i * Q) * Q = (Q * Q) * K i * (Q * Q) by
    simp [Matrix.mul_assoc], hQidem]

/-- Trace-preservation of the compressed family on the corner:
`∑ᵢ (Q Kᵢ Q)† (Q Kᵢ Q) = Q`, using unitality `∑ᵢ Kᵢ† Kᵢ = 1` and the
support-invariance identity `Kᵢ Q = Q Kᵢ Q`. -/
theorem cornerCompressionKraus_isTP
    (K : Fin d → Mat) (h_tp : IsTP K) {Q : Mat} (hQ : IsOrthogonalProjection Q)
    (hInv : ∀ i : Fin d, (1 - Q) * K i * Q = 0) :
    ∑ i : Fin d, (cornerCompressionKraus K Q i)ᴴ * cornerCompressionKraus K Q i = Q := by
  have hQidem : Q * Q = Q := hQ.2
  have hQherm : Qᴴ = Q := hQ.1.eq
  -- `Kᵢ Q = Q Kᵢ Q` from `(1 - Q) Kᵢ Q = 0`.
  have hKQ : ∀ i : Fin d, K i * Q = Q * K i * Q := by
    intro i
    have h := hInv i
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  calc
    ∑ i : Fin d, (cornerCompressionKraus K Q i)ᴴ * cornerCompressionKraus K Q i
        = ∑ i : Fin d, (Q * (K i)ᴴ * Q) * (Q * K i * Q) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [cornerCompressionKraus, Matrix.conjTranspose_mul, hQherm,
            Matrix.mul_assoc]
    _ = ∑ i : Fin d, Q * ((K i)ᴴ * K i) * Q := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hKQ' : Q * K i * Q = K i * Q := (hKQ i).symm
          calc
            (Q * (K i)ᴴ * Q) * (Q * K i * Q)
                = (Q * (K i)ᴴ * Q) * (K i * Q) := by rw [hKQ']
            _ = Q * (K i)ᴴ * (Q * K i) * Q := by simp [Matrix.mul_assoc]
            _ = Q * (K i)ᴴ * (Q * K i * Q) := by simp [Matrix.mul_assoc]
            _ = Q * (K i)ᴴ * (K i * Q) := by rw [hKQ']
            _ = Q * ((K i)ᴴ * K i) * Q := by simp [Matrix.mul_assoc]
    _ = Q * (∑ i : Fin d, (K i)ᴴ * K i) * Q := by
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = Q := by rw [h_tp, Matrix.mul_one, hQidem]

/-- On the corner `Q M_D Q`, the adjoint of the compressed family acts as the
ambient adjoint map sandwiched by `Q`: `adjointMap (Q Kᵢ Q) Z = Q (adjointMap K Z) Q`
for every `Z` with `Q Z Q = Z`. -/
theorem adjointMap_cornerCompressionKraus_eq
    (K : Fin d → Mat) {Q : Mat} (hQ : IsOrthogonalProjection Q)
    {Z : Mat} (hZ : Q * Z * Q = Z) :
    adjointMap (cornerCompressionKraus K Q) Z = Q * adjointMap K Z * Q := by
  have hQherm : Qᴴ = Q := hQ.1.eq
  calc
    adjointMap (cornerCompressionKraus K Q) Z
        = ∑ i : Fin d, (Q * K i * Q)ᴴ * Z * (Q * K i * Q) := by
          simp only [adjointMap, cornerCompressionKraus]
    _ = ∑ i : Fin d, Q * ((K i)ᴴ * (Q * Z * Q) * K i) * Q := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.conjTranspose_mul, hQherm]
          simp [Matrix.mul_assoc]
    _ = ∑ i : Fin d, Q * ((K i)ᴴ * Z * K i) * Q := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hZ]
    _ = Q * (∑ i : Fin d, (K i)ᴴ * Z * K i) * Q := by
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = Q * adjointMap K Z * Q := by rw [adjointMap_apply]

/-- On the corner `Q M_D Q`, the compressed family's Schrödinger map acts as the
ambient map sandwiched by `Q`: `map (Q Kᵢ Q) Z = Q (map K Z) Q` for every `Z` with
`Q Z Q = Z`. -/
theorem map_cornerCompressionKraus_eq
    (K : Fin d → Mat) {Q : Mat} (hQ : IsOrthogonalProjection Q)
    {Z : Mat} (hZ : Q * Z * Q = Z) :
    map (cornerCompressionKraus K Q) Z = Q * map K Z * Q := by
  rw [map_compressed_eq_conj K (cornerCompressionKraus K Q) Q
      (fun i => by simp only [cornerCompressionKraus, hQ.1.eq]) Z,
    hQ.1.eq, hZ]

end Hypotheses

section CornerFixedPoints

/-- The lower-triangular vanishing `(1 - Q) Kᵢ Q = 0`, the support-invariance
identity used to compress the channel. -/
theorem stationaryProj_lowerZero (K : Fin d → Mat) {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    (hρ_fix : map K ρ = ρ) :
    ∀ i : Fin d, (1 - stationaryProj hρ_psd) * K i * stationaryProj hρ_psd = 0 := by
  exact (lowerZero_of_posSemidef_fixedPoint K ρ hρ_psd hρ_fix).2

end CornerFixedPoints

end Kraus
