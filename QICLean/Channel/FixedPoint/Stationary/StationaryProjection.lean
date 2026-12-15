/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.Projection.PosSemidefSupport

/-!
# Support projection of a stationary positive matrix

This file provides the channel-theoretic name for the support projection of a
positive semidefinite matrix.  No fixed-point or Kraus hypothesis is needed for
the definitions and elementary projection identities here.

## Main declarations

* `Kraus.stationaryProj` -- the support projection of a positive semidefinite matrix.
* `Kraus.isOrthogonalProjection_stationaryProj` -- this support projection is
  orthogonal.
* `Kraus.stationaryProj_mul_cfc_sqrt`, `Kraus.cfc_sqrt_mul_stationaryProj`,
  `Kraus.sqrt_conj_supported`, `Kraus.cfc_sqrt_compression` -- interaction of the support
  projection with the matrix square root.
* `Kraus.rank_stationaryProj`, `Kraus.trace_stationaryProj` -- rank and trace of the support
  projection.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The support projection of a positive semidefinite matrix. -/
noncomputable def stationaryProj {ρ : Mat} (hρ : ρ.PosSemidef) : Mat :=
  hρ.supportProj

/-- The support projection of a positive semidefinite matrix is orthogonal. -/
theorem isOrthogonalProjection_stationaryProj {ρ : Mat} (hρ : ρ.PosSemidef) :
    IsOrthogonalProjection (stationaryProj hρ) :=
  hρ.isOrthogonalProjection_supportProj

/-- The support projection absorbs its positive semidefinite matrix on the left. -/
theorem stationaryProj_mul {ρ : Mat} (hρ : ρ.PosSemidef) :
    stationaryProj hρ * ρ = ρ :=
  hρ.supportProj_mul_self

/-- The support projection absorbs its positive semidefinite matrix on the right. -/
theorem mul_stationaryProj {ρ : Mat} (hρ : ρ.PosSemidef) :
    ρ * stationaryProj hρ = ρ :=
  hρ.mul_supportProj_self

/-- The support projection absorbs the square root from the left:
$Q \sqrt{\rho} = \sqrt{\rho}$. -/
theorem stationaryProj_mul_cfc_sqrt {ρ : Mat} (hρ_psd : ρ.PosSemidef) :
    stationaryProj hρ_psd * CFC.sqrt ρ = CFC.sqrt ρ := by
  set Q : Mat := stationaryProj hρ_psd
  set S : Mat := CFC.sqrt ρ
  have hQproj : IsOrthogonalProjection Q := isOrthogonalProjection_stationaryProj hρ_psd
  have hQherm : Qᴴ = Q := hQproj.1.eq
  have hS_herm : Sᴴ = S := by
    simpa [S] using Matrix.conjTranspose_cfc_sqrt ρ
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ_psd.nonneg
  have hQρ : Q * ρ = ρ := stationaryProj_mul hρ_psd
  have h0 : ((1 - Q) * S) * ((1 - Q) * S)ᴴ = 0 := by
    have h1 : (1 - Q)ᴴ = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQherm]
    have h2 : ((1 - Q) * S) * ((1 - Q) * S)ᴴ = (1 - Q) * ρ * (1 - Q) := by
      rw [Matrix.conjTranspose_mul, hS_herm, h1, ← hSS]
      simp [Matrix.mul_assoc]
    have h3 : (1 - Q) * ρ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hQρ, sub_self]
    rw [h2, h3, Matrix.zero_mul]
  have h4 : (1 - Q) * S = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp h0
  rw [Matrix.sub_mul, Matrix.one_mul] at h4
  exact (sub_eq_zero.mp h4).symm

/-- The support projection absorbs the square root from the right:
$\sqrt{\rho}\, Q = \sqrt{\rho}$. -/
theorem cfc_sqrt_mul_stationaryProj {ρ : Mat} (hρ_psd : ρ.PosSemidef) :
    CFC.sqrt ρ * stationaryProj hρ_psd = CFC.sqrt ρ := by
  have hQherm : (stationaryProj hρ_psd)ᴴ = stationaryProj hρ_psd :=
    (isOrthogonalProjection_stationaryProj hρ_psd).1.eq
  have hS_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    Matrix.conjTranspose_cfc_sqrt ρ
  have h := congrArg Matrix.conjTranspose (stationaryProj_mul_cfc_sqrt hρ_psd)
  rwa [Matrix.conjTranspose_mul, hQherm, hS_herm] at h

/-- Conjugation by $\sqrt{\rho}$ lands in the corner: the matrix
$\sqrt{\rho}\, Y \sqrt{\rho}$ is supported on the support of $\rho$. -/
theorem sqrt_conj_supported {ρ : Mat} (hρ_psd : ρ.PosSemidef) (Y : Mat) :
    stationaryProj hρ_psd * (CFC.sqrt ρ * Y * CFC.sqrt ρ) * stationaryProj hρ_psd =
      CFC.sqrt ρ * Y * CFC.sqrt ρ := by
  calc stationaryProj hρ_psd * (CFC.sqrt ρ * Y * CFC.sqrt ρ) * stationaryProj hρ_psd
      = (stationaryProj hρ_psd * CFC.sqrt ρ) * Y *
          (CFC.sqrt ρ * stationaryProj hρ_psd) := by simp [Matrix.mul_assoc]
    _ = CFC.sqrt ρ * Y * CFC.sqrt ρ := by
        rw [stationaryProj_mul_cfc_sqrt hρ_psd, cfc_sqrt_mul_stationaryProj hρ_psd]

/-- The square root compresses along an isometry onto the support:
$\sqrt{V^{\dagger} \rho V} = V^{\dagger} \sqrt{\rho}\, V$ for $V$ with
$V^{\dagger} V = \mathbf{1}$ and $V V^{\dagger} = Q$ the support projection of $\rho$. -/
theorem cfc_sqrt_compression {ρ : Mat} (hρ_psd : ρ.PosSemidef)
    {r : ℕ} {V : Matrix (Fin D) (Fin r) ℂ}
    (hVVt : V * Vᴴ = stationaryProj hρ_psd) :
    CFC.sqrt (Vᴴ * ρ * V) = Vᴴ * CFC.sqrt ρ * V := by
  have hb : (0 : Matrix (Fin r) (Fin r) ℂ) ≤ Vᴴ * CFC.sqrt ρ * V :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).conjTranspose_mul_mul_same V).nonneg
  refine CFC.sqrt_unique ?_ hb
  calc (Vᴴ * CFC.sqrt ρ * V) * (Vᴴ * CFC.sqrt ρ * V)
      = Vᴴ * (CFC.sqrt ρ * (V * Vᴴ) * CFC.sqrt ρ) * V := by simp [Matrix.mul_assoc]
    _ = Vᴴ * (CFC.sqrt ρ * stationaryProj hρ_psd * CFC.sqrt ρ) * V := by rw [hVVt]
    _ = Vᴴ * (CFC.sqrt ρ * CFC.sqrt ρ) * V := by
        rw [cfc_sqrt_mul_stationaryProj hρ_psd]
    _ = Vᴴ * ρ * V := by rw [CFC.sqrt_mul_sqrt_self ρ hρ_psd.nonneg]

/-- **The support projection has the rank of the matrix.** For positive semidefinite
$\rho$, its support projection has the same rank as $\rho$. -/
theorem rank_stationaryProj {ρ : Mat} (hρ_psd : ρ.PosSemidef) :
    (stationaryProj hρ_psd).rank = ρ.rank := by
  have hrank_re :=
    (isOrthogonalProjection_stationaryProj hρ_psd).1.rank_eq_trace_re_of_idem
      (isOrthogonalProjection_stationaryProj hρ_psd).2
  have htrace : (stationaryProj hρ_psd).trace = (ρ.rank : ℂ) := by
    simpa [stationaryProj] using hρ_psd.supportProj_trace
  rw [htrace] at hrank_re
  exact_mod_cast hrank_re

/-- **The trace of the support projection is the rank.** -/
theorem trace_stationaryProj {ρ : Mat} (hρ_psd : ρ.PosSemidef) :
    (stationaryProj hρ_psd).trace = (ρ.rank : ℂ) := by
  simpa [stationaryProj] using hρ_psd.supportProj_trace

end Kraus
