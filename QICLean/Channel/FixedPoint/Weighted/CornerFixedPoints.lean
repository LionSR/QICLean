/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.FixedPoint.Algebra.Algebra
import QICLean.Channel.FixedPoint.Weighted.CornerAlgebra
import QICLean.Channel.FixedPoint.Stationary.StationaryProjection
import QICLean.Channel.FixedPoint.Stationary.SupportInvariance
import QICLean.Channel.KrausMap.KrausCornerCompression
import QICLean.Analysis.Support.Compression

/-!
# Corner-restricted fixed points for finite Kraus maps

This file proves the completely positive finite-Kraus specialization of Wolf
Corollary 6.6. Wolf assumes an abstract unital Schwarz map, whereas the Kraus
presentation here imposes complete positivity. Write
\(T(X) = ∑ᵢ Kᵢ X Kᵢ†\) and \(T^*(Y) = ∑ᵢ Kᵢ† Y Kᵢ\). Within the finite-Kraus setting,
the result strengthens the maximum-rank-fixed-point case by allowing any positive
semidefinite fixed point \(ρ\) of \(T\). If \(Q\) is the support projection of \(ρ\), then
\(\{Y ∈ Q M_D(ℂ) Q \mid Q T^*(Y) Q = Y\}\)
is a \(*\)-subalgebra of the corner algebra \(Q M_D(ℂ) Q\). At maximum rank this is
the completely positive finite-Kraus specialization of Wolf Corollary 6.6.

The proof follows Wolf's support-compression argument. The stated set is the
fixed-point set of the compressed adjoint map on the support sector. The
compressed Kraus family is trace-preserving on the sector and the compressed
Schrödinger map has a positive-definite fixed point, so Wolf Theorem 6.12
applies. The \(*\)-algebra structure is then carried back to the ambient corner
along the compression isomorphism \(φ : M_n(ℂ) ≃ Q M_D(ℂ) Q\).

## Main declarations

* `Kraus.cornerCompressionKraus`: the compressed Kraus family `Q Kᵢ Q`.
* `Kraus.cornerFixedPointsStarSubalgebra`: the finite-Kraus support-corner fixed
  points form a `StarSubalgebra` of the corner algebra.

The block representation of this corner algebra, in the sense of Equation (1.39) of
*Quantum Channels & Operations* (Wolf 2012) with the zero block on the complement of the
support sector, is `Kraus.cornerFixedPoints_blockDiagonal_iff` below.
* `Kraus.cornerFixedPoints_blockDiagonal_iff`: block form of the corner-restricted fixed points of a
  Kraus map.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Corollary 6.6, Section 6.4]
-/

section CornerFixedPoints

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

/-- `Q * adjointMap K Q * Q = Q`, i.e. the corner unit `Q` is fixed by the
corner-restricted map. -/
theorem cornerFixed_one
    (K : Fin d → Mat) (h_tp : IsTP K) {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    (hρ_fix : map K ρ = ρ) :
    stationaryProj hρ_psd * adjointMap K (stationaryProj hρ_psd) *
      stationaryProj hρ_psd = stationaryProj hρ_psd := by
  set Q : Mat := stationaryProj hρ_psd with hQdef
  have hQproj : IsOrthogonalProjection Q := isOrthogonalProjection_stationaryProj hρ_psd
  have hQidem : Q * Q = Q := hQproj.2
  have hInv : ∀ i : Fin d, (1 - Q) * K i * Q = 0 :=
    stationaryProj_lowerZero K hρ_psd hρ_fix
  -- `adjointMap A Q = ∑ Aᵢ† Aᵢ = Q`, and on the corner `adjointMap A Q = Q (adjointMap K Q) Q`.
  have hAtp : ∑ i : Fin d, (cornerCompressionKraus K Q i)ᴴ * cornerCompressionKraus K Q i = Q :=
    cornerCompressionKraus_isTP K h_tp hQproj hInv
  have hQQQ : Q * Q * Q = Q := by rw [hQidem, hQidem]
  have hcorner := adjointMap_cornerCompressionKraus_eq K hQproj (Z := Q) hQQQ
  have hAQ : adjointMap (cornerCompressionKraus K Q) Q = Q := by
    have hQA : ∀ i : Fin d, Q * cornerCompressionKraus K Q i = cornerCompressionKraus K Q i := by
      intro i
      simp only [cornerCompressionKraus]
      rw [show Q * (Q * K i * Q) = (Q * Q) * K i * Q by simp [Matrix.mul_assoc], hQidem]
    calc
      adjointMap (cornerCompressionKraus K Q) Q
          = ∑ i : Fin d, (cornerCompressionKraus K Q i)ᴴ * (Q * cornerCompressionKraus K Q i) := by
            simp only [adjointMap, Matrix.mul_assoc]
      _ = ∑ i : Fin d, (cornerCompressionKraus K Q i)ᴴ * cornerCompressionKraus K Q i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hQA i]
      _ = Q := hAtp
  rw [← hcorner, hAQ]

/-- Multiplication closure of the corner-restricted fixed-point set: if `Y₁, Y₂`
lie in the corner and satisfy `Q (adjointMap K Yⱼ) Q = Yⱼ`, then so does `Y₁ Y₂`.
This is the load-bearing `*`-algebra step, proved by compressing to the support
sector and invoking Wolf Theorem 6.12 there. -/
theorem cornerFixed_mul
    (K : Fin d → Mat) (h_tp : IsTP K) {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    (hρ_fix : map K ρ = ρ) {Y₁ Y₂ : Mat}
    (hY₁mem : stationaryProj hρ_psd * Y₁ * stationaryProj hρ_psd = Y₁)
    (hY₂mem : stationaryProj hρ_psd * Y₂ * stationaryProj hρ_psd = Y₂)
    (hY₁fix : stationaryProj hρ_psd * adjointMap K Y₁ * stationaryProj hρ_psd = Y₁)
    (hY₂fix : stationaryProj hρ_psd * adjointMap K Y₂ * stationaryProj hρ_psd = Y₂) :
    stationaryProj hρ_psd * adjointMap K (Y₁ * Y₂) * stationaryProj hρ_psd = Y₁ * Y₂ := by
  classical
  set Q : Mat := stationaryProj hρ_psd with hQdef
  have hQproj : IsOrthogonalProjection Q := isOrthogonalProjection_stationaryProj hρ_psd
  have hQidem : Q * Q = Q := hQproj.2
  have hQherm : Qᴴ = Q := hQproj.1.eq
  have hInv : ∀ i : Fin d, (1 - Q) * K i * Q = 0 :=
    stationaryProj_lowerZero K hρ_psd hρ_fix
  have hQρ : Q * ρ = ρ := stationaryProj_mul hρ_psd
  have hρQ : ρ * Q = ρ := mul_stationaryProj hρ_psd
  have hQρQ : Q * ρ * Q = ρ := by rw [hQρ, hρQ]
  set A : Fin d → Mat := cornerCompressionKraus K Q with hAdef
  have hAsupp : ∀ i : Fin d, Q * A i * Q = A i :=
    cornerCompressionKraus_supported K hQproj
  have hAtp : ∑ i : Fin d, (A i)ᴴ * A i = Q :=
    cornerCompressionKraus_isTP K h_tp hQproj hInv
  obtain ⟨n, C, φ, V, _hdim, hCtp, hIntertw, hMul, _hStar, hLetter, hCi,
    hVtV, hVVt, hφV⟩ :=
    exists_corner_compression_of_supported_projection
      A Q hQproj hAsupp hAtp
  have hCtp' : IsTP C := hCtp
  set σ : Matrix (Fin n) (Fin n) ℂ := Vᴴ * ρ * V with hσdef
  have hσpd : σ.PosDef := by
    have := Matrix.PosSemidef.compression_on_support_posDef (D := D) (ρ := ρ) hρ_psd
      (k := n) (V := Vᴴ) (by simpa [Matrix.conjTranspose_conjTranspose] using hVtV)
      (by simpa [hQdef, stationaryProj, Matrix.conjTranspose_conjTranspose] using hVVt)
    simpa [hσdef, Matrix.conjTranspose_conjTranspose] using this
  have hσfix : map C σ = σ := by
    have hmapA : map A ρ = ρ := by
      have heq : map A ρ = Q * map K ρ * Q := by
        rw [hAdef]
        exact map_cornerCompressionKraus_eq K hQproj (Z := ρ) hQρQ
      rw [heq, hρ_fix, hQρQ]
    rw [hσdef]
    exact map_compressed_fixedPoint A C V Q ρ hCi hVVt hQρQ hmapA
  -- Membership equivalence between the compressed and ambient fixed-point conditions.
  have hcorr : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Q * adjointMap K (φ X).1 * Q = (φ X).1 ↔ adjointMap C X = X := by
    intro X
    have hφmem : Q * (φ X).1 * Q = (φ X).1 := (φ X).2
    have hintertw' : (φ (adjointMap C X)).1 = Q * adjointMap K (φ X).1 * Q := by
      rw [hIntertw X]
      rw [hAdef]
      exact adjointMap_cornerCompressionKraus_eq K hQproj hφmem
    constructor
    · intro hfix
      have hval : (φ (adjointMap C X)).1 = (φ X).1 := by rw [hintertw', hfix]
      exact φ.injective (Subtype.ext hval)
    · intro hfix
      rw [← hintertw', hfix]
  -- Pull `Y₁, Y₂` back to the support sector via `φ`.
  set X₁ : Matrix (Fin n) (Fin n) ℂ := φ.symm ⟨Y₁, hY₁mem⟩ with hX₁def
  set X₂ : Matrix (Fin n) (Fin n) ℂ := φ.symm ⟨Y₂, hY₂mem⟩ with hX₂def
  have hφX₁ : (φ X₁).1 = Y₁ := by rw [hX₁def, LinearEquiv.apply_symm_apply]
  have hφX₂ : (φ X₂).1 = Y₂ := by rw [hX₂def, LinearEquiv.apply_symm_apply]
  -- `X₁, X₂` are fixed by `adjointMap C`.
  have hX₁fix : adjointMap C X₁ = X₁ := (hcorr X₁).mp (by rw [hφX₁]; exact hY₁fix)
  have hX₂fix : adjointMap C X₂ = X₂ := (hcorr X₂).mp (by rw [hφX₂]; exact hY₂fix)
  -- The compressed fixed points form a `*`-algebra (Wolf Theorem 6.12), so their
  -- product is again a fixed point.
  let S : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    adjointFixedPointsStarSubalgebra (K := C) hCtp' hσpd hσfix
  have hX₁memS : X₁ ∈ S :=
    (mem_adjointFixedPointsStarSubalgebra (K := C) hCtp' hσpd hσfix X₁).2 hX₁fix
  have hX₂memS : X₂ ∈ S :=
    (mem_adjointFixedPointsStarSubalgebra (K := C) hCtp' hσpd hσfix X₂).2 hX₂fix
  have hX₁₂memS : X₁ * X₂ ∈ S := S.mul_mem hX₁memS hX₂memS
  have hX₁₂fix : adjointMap C (X₁ * X₂) = X₁ * X₂ :=
    (mem_adjointFixedPointsStarSubalgebra (K := C) hCtp' hσpd hσfix (X₁ * X₂)).1 hX₁₂memS
  -- Transport back: `φ (X₁ * X₂) = Y₁ * Y₂` and it is corner-fixed.
  have hφX₁₂ : (φ (X₁ * X₂)).1 = Y₁ * Y₂ := by
    rw [hMul X₁ X₂, hφX₁, hφX₂]
  have hfinal : Q * adjointMap K (φ (X₁ * X₂)).1 * Q = (φ (X₁ * X₂)).1 :=
    (hcorr (X₁ * X₂)).mpr hX₁₂fix
  rw [hφX₁₂] at hfinal
  exact hfinal

/-- **Support-corner fixed points for finite Kraus maps.**

Let \(T^*(Y) = ∑ᵢ Kᵢ† Y Kᵢ\), represented by `adjointMap K`, be the adjoint of a
trace-preserving finite Kraus map. Let \(ρ\) be a PSD fixed point of the
Schrödinger map \(T\), represented by `map K`, with support projection \(Q\),
represented by `stationaryProj`. Then the corner-restricted fixed-point set
\(\{Y ∈ Q M_D(ℂ) Q \mid Q T^*(Y) Q = Y\}\)
is a `StarSubalgebra` of the corner algebra \(Q M_D(ℂ) Q\). Within the
finite-Kraus setting, this strengthens the maximum-rank-fixed-point case by
allowing an arbitrary PSD fixed point. At maximum rank it gives the completely
positive finite-Kraus specialization of Wolf Corollary 6.6.

**Scope restriction (finite Kraus family):** Wolf Corollary 6.6 assumes an
abstract unital Schwarz map, while a finite Kraus representation imposes
complete positivity. See
`docs/paper-gaps/wolf_cor66_kraus_hypothesis_restriction.tex`.

The carrier consists of the corner elements `Y : hQ.Corner` satisfying \(QYQ=Y\) and
\(Q\,T^*(Y)\,Q=Y\). -/
noncomputable def cornerFixedPointsStarSubalgebra
    (K : Fin d → Mat) (h_tp : IsTP K) {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    (hρ_fix : map K ρ = ρ) :
    letI hQ : IsIdempotentElem (stationaryProj hρ_psd) :=
      (isOrthogonalProjection_stationaryProj hρ_psd).2
    letI : Semiring hQ.Corner := instSemiringCorner _ hQ
    letI : Algebra ℂ hQ.Corner := MatrixCorner.instAlgebraComplexCorner hQ
    letI : Star hQ.Corner := MatrixCorner.cornerStar hQ
      (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
    letI : StarRing hQ.Corner := MatrixCorner.cornerStarRing hQ
      (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
    letI : StarModule ℂ hQ.Corner := MatrixCorner.cornerStarModuleComplex hQ
      (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
    StarSubalgebra ℂ hQ.Corner :=
  letI hQ : IsIdempotentElem (stationaryProj hρ_psd) :=
    (isOrthogonalProjection_stationaryProj hρ_psd).2
  letI : Semiring hQ.Corner := instSemiringCorner _ hQ
  letI : Algebra ℂ hQ.Corner := MatrixCorner.instAlgebraComplexCorner hQ
  letI : Star hQ.Corner := MatrixCorner.cornerStar hQ
    (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
  letI : StarRing hQ.Corner := MatrixCorner.cornerStarRing hQ
    (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
  letI : StarModule ℂ hQ.Corner := MatrixCorner.cornerStarModuleComplex hQ
    (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
  let Q : Mat := stationaryProj hρ_psd
  have hQproj : IsOrthogonalProjection Q := isOrthogonalProjection_stationaryProj hρ_psd
  have hQherm : Qᴴ = Q := hQproj.1.eq
  { carrier := {Y : hQ.Corner | Q * adjointMap K Y.1 * Q = Y.1}
    zero_mem' := by
      change Q * adjointMap K (0 : Mat) * Q = (0 : Mat)
      simp [adjointMap]
    add_mem' := by
      intro X Y hX hY
      change Q * adjointMap K (X.1 + Y.1) * Q = X.1 + Y.1
      rw [adjointMap_add, Matrix.mul_add, Matrix.add_mul, hX, hY]
    one_mem' := by
      change Q * adjointMap K Q * Q = Q
      exact cornerFixed_one K h_tp hρ_psd hρ_fix
    mul_mem' := by
      intro X Y hX hY
      change Q * adjointMap K (X.1 * Y.1) * Q = X.1 * Y.1
      have hXmem : Q * X.1 * Q = X.1 := by
        obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hQ).mp X.2
        rw [Matrix.mul_assoc, hR, hL]
      have hYmem : Q * Y.1 * Q = Y.1 := by
        obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hQ).mp Y.2
        rw [Matrix.mul_assoc, hR, hL]
      exact cornerFixed_mul K h_tp hρ_psd hρ_fix hXmem hYmem hX hY
    algebraMap_mem' := by
      intro c
      change Q * adjointMap K (c • Q) * Q = c • Q
      rw [adjointMap_smul, Matrix.mul_smul, Matrix.smul_mul,
        cornerFixed_one K h_tp hρ_psd hρ_fix]
    star_mem' := by
      intro X hX
      change Q * adjointMap K X.1ᴴ * Q = X.1ᴴ
      rw [adjointMap_conjTranspose]
      have h := congrArg Matrix.conjTranspose hX
      simpa [Matrix.conjTranspose_mul, hQherm, Matrix.mul_assoc] using h }

/-- Membership in the corner fixed-point `*`-algebra of Wolf Corollary 6.6: a
corner element `Y` lies in it exactly when `Q (adjointMap K Y) Q = Y`, i.e. `Y`
is fixed by the corner-restricted map. -/
@[simp] theorem mem_cornerFixedPointsStarSubalgebra
    (K : Fin d → Mat) (h_tp : IsTP K) {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    (hρ_fix : map K ρ = ρ)
    (hQ : IsIdempotentElem (stationaryProj hρ_psd) :=
      (isOrthogonalProjection_stationaryProj hρ_psd).2)
    (Y : hQ.Corner) :
    letI : Semiring hQ.Corner := instSemiringCorner _ hQ
    letI : Algebra ℂ hQ.Corner := MatrixCorner.instAlgebraComplexCorner hQ
    letI : Star hQ.Corner := MatrixCorner.cornerStar hQ
      (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
    letI : StarRing hQ.Corner := MatrixCorner.cornerStarRing hQ
      (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
    letI : StarModule ℂ hQ.Corner := MatrixCorner.cornerStarModuleComplex hQ
      (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
    Y ∈ cornerFixedPointsStarSubalgebra K h_tp hρ_psd hρ_fix ↔
      stationaryProj hρ_psd * adjointMap K Y.1 * stationaryProj hρ_psd = Y.1 :=
  Iff.rfl

end CornerFixedPoints

end Kraus

end CornerFixedPoints

section CornerBlockForm

/-!
## Block form of the corner-restricted fixed points of a Kraus map

This file combines the corner-restricted fixed-point star-algebra of Corollary 6.6 of
*Quantum Channels & Operations* (Wolf 2012) with the block representation of Equation (1.39)
of the same reference. For a trace-preserving Kraus map whose Schrödinger picture has a
positive semidefinite fixed point $\rho$ with support projection $Q$, the corner-restricted
fixed-point set carries the block structure
$$\{Y \in Q M_D(\mathbb{C}) Q \mid Q T^{*}(Y) Q = Y\}
  \;=\; W \Bigl(\bigoplus_{k} \mathbf{1}_{m_k} \otimes M_{d_k}(\mathbb{C})\Bigr)
  W^{\dagger},$$
where $W$ is an isometry onto the support sector ($W^{\dagger} W = \mathbf{1}$,
$W W^{\dagger} = Q$) and $\sum_k d_k m_k = r$ for the support-sector dimension
$r \le D$. This is the block form of the
corner-restricted fixed-point star-algebra of Corollary 6.6 of *Quantum Channels &
Operations* (Wolf 2012), the support-sector ingredient of the zero-block representation
invoked by Theorem 6.14 of the same reference. A corner-restricted fixed point extended
by zero on the complement of the support sector need not be a fixed point of the ambient
Heisenberg-picture map (the identity matrix is always an ambient fixed point of the
adjoint of a trace-preserving map, and it is not supported on the sector), so the
identification of the ambient fixed-point space with a zero-block form is not asserted
here. The Kronecker factors are written in the order
identity-times-matrix, as in the block form of the fixed-point algebra of a map with a
positive definite fixed point.

### Main result

* `Kraus.cornerFixedPoints_blockDiagonal_iff` -- a corner element is a corner-restricted
  fixed point exactly when it is carried by the support isometry from a block-diagonal
  matrix with blocks $\mathbf{1}_{m_k} \otimes B_k$.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker
open Matrix Finset Complex

namespace Kraus

variable {d D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- **Block form of the corner-restricted fixed points.** Let $T$ be a trace-preserving
Kraus map on $M_D(\mathbb{C})$, let $\rho$ be a positive semidefinite fixed point of $T$,
and let $Q$ be the support projection of $\rho$. Then there are a sector dimension
$r \le D$, a number $n$ of blocks, positive dimensions $d_k$ and multiplicities $m_k$ with
$\sum_k d_k m_k = r$, and an isometry $W$ onto the support sector, with
$W^{\dagger} W = \mathbf{1}_r$ and $W W^{\dagger} = Q$, such that a matrix $Y$ satisfies
$Q Y Q = Y$ and $Q T^{*}(Y) Q = Y$ exactly when
$$Y \;=\; W \Bigl(\bigoplus_{k} \mathbf{1}_{m_k} \otimes B_k\Bigr) W^{\dagger}$$
for some matrices $B_k \in M_{d_k}(\mathbb{C})$: the corner-restricted fixed-point
star-algebra of Corollary 6.6 of *Quantum Channels & Operations* (Wolf 2012) is carried by
the isometry onto the block algebra, up to reordering the two Kronecker factors of each
block. The right-hand side is the support-sector block representation of
Equation (1.39) of *Quantum Channels & Operations* (Wolf 2012) in the
$\sum_k d_k m_k \le D$ form, without a full-rank hypothesis on the fixed point. The
equivalence characterizes the corner-restricted set only: a corner-restricted fixed
point extended by zero on the complement need not satisfy the ambient fixed-point
equation, so this does not by itself identify the ambient fixed-point space of the
adjoint map with a zero-block form. As in the corner star-algebra of Corollary 6.6, the
map is a Kraus map,
the completely positive case of the Schwarz hypothesis of the reference. The
density-weighted form of Theorem 6.14 for the Schrödinger-picture fixed points is not
asserted here.

The compressed family on the support sector is trace-preserving with a positive definite
fixed point, so the block form of the fixed-point algebra applies there; the compression
isometry transports the equivalence to the corner. -/
theorem cornerFixedPoints_blockDiagonal_iff
    (K : Fin d → Mat) (h_tp : IsTP K) {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    (hρ_fix : map K ρ = ρ) :
    ∃ (r n : ℕ) (dims mult : Fin n → ℕ)
      (e : ((k : Fin n) × (Fin (mult k) × Fin (dims k))) ≃ Fin r)
      (W : Matrix (Fin D) (Fin r) ℂ),
      r ≤ D ∧ Wᴴ * W = 1 ∧ W * Wᴴ = stationaryProj hρ_psd ∧
        (∀ k, 0 < dims k) ∧ (∀ k, 0 < mult k) ∧
        ∀ Y : Mat,
          (stationaryProj hρ_psd * Y * stationaryProj hρ_psd = Y ∧
            stationaryProj hρ_psd * adjointMap K Y * stationaryProj hρ_psd = Y) ↔
          ∃ B : ∀ k, Matrix (Fin (dims k)) (Fin (dims k)) ℂ,
            Y = W * Matrix.reindex e e
              (Matrix.blockDiagonal' fun k =>
                (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * Wᴴ := by
  classical
  set Q : Mat := stationaryProj hρ_psd with hQdef
  have hQproj : IsOrthogonalProjection Q := isOrthogonalProjection_stationaryProj hρ_psd
  have hInv : ∀ i : Fin d, (1 - Q) * K i * Q = 0 :=
    stationaryProj_lowerZero K hρ_psd hρ_fix
  have hQρ : Q * ρ = ρ := stationaryProj_mul hρ_psd
  have hρQ : ρ * Q = ρ := mul_stationaryProj hρ_psd
  have hQρQ : Q * ρ * Q = ρ := by rw [hQρ, hρQ]
  set A : Fin d → Mat := cornerCompressionKraus K Q with hAdef
  have hAsupp : ∀ i : Fin d, Q * A i * Q = A i :=
    cornerCompressionKraus_supported K hQproj
  have hAtp : ∑ i : Fin d, (A i)ᴴ * A i = Q :=
    cornerCompressionKraus_isTP K h_tp hQproj hInv
  -- Compress the corner family to the support sector along the isometry `V`.
  obtain ⟨r, C, φ, V, -, hCtp, hIntertw, -, -, -, hCi, hVtV, hVVt, hφV⟩ :=
    exists_corner_compression_of_supported_projection
      A Q hQproj hAsupp hAtp
  have hCtp' : IsTP C := hCtp
  -- The compressed Schrödinger map has the positive definite fixed point `σ`.
  set σ : Matrix (Fin r) (Fin r) ℂ := Vᴴ * ρ * V with hσdef
  have hσpd : σ.PosDef := by
    have := Matrix.PosSemidef.compression_on_support_posDef (D := D) (ρ := ρ) hρ_psd
      (k := r) (V := Vᴴ) (by simpa [Matrix.conjTranspose_conjTranspose] using hVtV)
      (by simpa [hQdef, stationaryProj, Matrix.conjTranspose_conjTranspose] using hVVt)
    simpa [hσdef, Matrix.conjTranspose_conjTranspose] using this
  have hσfix : map C σ = σ := by
    have hmapA : map A ρ = ρ := by
      have heq : map A ρ = Q * map K ρ * Q := by
        rw [hAdef]
        exact map_cornerCompressionKraus_eq K hQproj (Z := ρ) hQρQ
      rw [heq, hρ_fix, hQρQ]
    rw [hσdef]
    exact map_compressed_fixedPoint A C V Q ρ hCi hVVt hQρQ hmapA
  -- The corner fixed-point condition corresponds to the compressed one along `φ`.
  have hcorr : ∀ X : Matrix (Fin r) (Fin r) ℂ,
      Q * adjointMap K (φ X).1 * Q = (φ X).1 ↔ adjointMap C X = X := by
    intro X
    have hφmem : Q * (φ X).1 * Q = (φ X).1 := (φ X).2
    have hintertw' : (φ (adjointMap C X)).1 = Q * adjointMap K (φ X).1 * Q := by
      rw [hIntertw X]
      rw [hAdef]
      exact adjointMap_cornerCompressionKraus_eq K hQproj hφmem
    constructor
    · intro hfix
      have hval : (φ (adjointMap C X)).1 = (φ X).1 := by rw [hintertw', hfix]
      exact φ.injective (Subtype.ext hval)
    · intro hfix
      rw [← hintertw', hfix]
  -- The block form of the compressed fixed-point algebra.
  obtain ⟨n, dims, mult, e, U, hUmem, hdims, hmult, hUiff⟩ :=
    adjointFixedPoints_blockDiagonal_iff (D := r) C hCtp' hσpd hσfix
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  -- The support isometry composed with the block unitary.
  set W : Matrix (Fin D) (Fin r) ℂ := V * U with hWdef
  have hWH : Wᴴ = star U * Vᴴ := by
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
  have hWtW : Wᴴ * W = 1 := by
    rw [hWH, hWdef]
    calc star U * Vᴴ * (V * U) = star U * (Vᴴ * V) * U := by simp [Matrix.mul_assoc]
      _ = star U * U := by rw [hVtV]; simp
      _ = 1 := hU1
  have hWWt : W * Wᴴ = Q := by
    rw [hWH, hWdef]
    calc V * U * (star U * Vᴴ) = V * (U * star U) * Vᴴ := by simp [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hU2]; simp
      _ = Q := hVVt
  -- The sector dimension is bounded by the ambient dimension.
  have hrD : r ≤ D := by
    have hinj : Function.Injective (Matrix.mulVecLin V) := by
      intro x y hxy
      have hxy' : V.mulVec x = V.mulVec y := hxy
      have h1 : (Vᴴ * V).mulVec x = (Vᴴ * V).mulVec y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact congrArg _ hxy'
      simpa [hVtV] using h1
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  refine ⟨r, n, dims, mult, e, W, hrD, hWtW, hWWt, hdims, hmult, fun Y => ?_⟩
  constructor
  · rintro ⟨hYmem, hYfix⟩
    -- Pull `Y` back to the sector, apply the block form there, and push forward.
    set X : Matrix (Fin r) (Fin r) ℂ := φ.symm ⟨Y, hYmem⟩ with hXdef
    have hφX : (φ X).1 = Y := by rw [hXdef, LinearEquiv.apply_symm_apply]
    have hXfix : adjointMap C X = X := (hcorr X).mp (by rw [hφX]; exact hYfix)
    obtain ⟨B, hB⟩ := (hUiff X).mp hXfix
    refine ⟨B, ?_⟩
    have hXeq : X = U * Matrix.reindex e e
        (Matrix.blockDiagonal' fun k =>
          (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * star U := by
      calc X = (U * star U) * X * (U * star U) := by rw [hU2]; simp
        _ = U * (star U * X * U) * star U := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hB]
    calc Y = V * X * Vᴴ := by rw [← hφX, hφV]
      _ = W * Matrix.reindex e e
            (Matrix.blockDiagonal' fun k =>
              (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * Wᴴ := by
          rw [hXeq, hWdef, hWH]
          simp [Matrix.mul_assoc]
  · rintro ⟨B, hYeq⟩
    -- The block-diagonal matrix on the sector is a compressed fixed point.
    set X : Matrix (Fin r) (Fin r) ℂ := U * Matrix.reindex e e
        (Matrix.blockDiagonal' fun k =>
          (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * star U with hXdef
    have hXBd : star U * X * U = Matrix.reindex e e
        (Matrix.blockDiagonal' fun k =>
          (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) := by
      calc star U * (U * Matrix.reindex e e
            (Matrix.blockDiagonal' fun k =>
              (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * star U) * U
          = (star U * U) * Matrix.reindex e e
              (Matrix.blockDiagonal' fun k =>
                (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * (star U * U) := by
            simp [Matrix.mul_assoc]
        _ = _ := by rw [hU1]; simp
    have hXfix : adjointMap C X = X := (hUiff X).mpr ⟨B, hXBd⟩
    have hYX : Y = V * X * Vᴴ := by
      rw [hYeq, hXdef, hWdef, hWH]
      simp [Matrix.mul_assoc]
    have hYmem : Q * Y * Q = Y := by
      rw [hYX, ← hφV X]
      exact (φ X).2
    refine ⟨hYmem, ?_⟩
    have hfix := (hcorr X).mpr hXfix
    rwa [hφV X, ← hYX] at hfix

end Kraus

end CornerBlockForm
