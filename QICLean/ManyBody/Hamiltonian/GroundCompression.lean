/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundPatch
public import QICLean.ManyBody.Hamiltonian.LowEnergyCommutator
import QICLean.ManyBody.Hamiltonian.SpectralFlow.GroundProjection
import QICLean.Spectral.Projection.KernelProjection

/-!
# Matrix form of the ground-space compression estimates

Identify the kernel projection of the shifted Hamiltonian with the orthogonal projection
onto the ground eigenspace. This transfers the Gaussian commutator estimate to the
matrix algebra used by the band selection theorem.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {E γ q : ℝ}
local notation "L" => toEuclideanCLM (n := n) (𝕜 := ℂ)

/-- The matrix projection and the Hilbert space projection at the same energy coincide. -/
theorem toEuclideanCLM_kernelProjection_sub (hH : H.IsHermitian) (E : ℝ) :
    L (kernelProjection (H - (E : ℂ) • 1)) = (groundSpace H E).starProjection := by
  let P := kernelProjection (H - (E : ℂ) • 1)
  have hp : IsStarProjection (L P) :=
    (isStarProjection_kernelProjection _).map (toEuclideanCLM (n := n) (𝕜 := ℂ))
  have hfix (x : EuclideanSpace ℂ n) : L P x = x ↔ x ∈ groundSpace H E := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    exact groundProjection_mulVec_eq_self_iff hH
  have hr : LinearMap.range (L P).toLinearMap = groundSpace H E := by
    ext x
    rw [← hfix, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun hp.isIdempotentElem.eq y
    exact fun hx ↦ ⟨x, hx⟩
  obtain ⟨_, heq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  exact heq.trans (by simp [hr])

/-- The matrix commutator of the two compressions obeys the same bound as Hastings'
ground-space commutator, independently of the degeneracy. -/
theorem IsGapped.norm_compressed_commutator_le (hgap : IsGapped H E γ)
    (hH : H.IsHermitian) (hq : 0 ≤ q) (hγ : 0 < γ) (A B : Matrix n n ℂ) :
    let P := kernelProjection (H - (E : ℂ) • 1)
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤
      ‖gaussianFilteredTerm q γ H A * B - B * gaussianFilteredTerm q γ H A‖ +
        2 * ‖A‖ * ‖B‖ * Real.exp (-q / 2) := by
  intro P
  have hPP : P * P = P := (isStarProjection_kernelProjection _).isIdempotentElem.eq
  have hm (M N : Matrix n n ℂ) : P * M * P * N * P = P * M * P * (P * N * P) := by
    simp only [← mul_assoc]
    rw [mul_assoc (P * M) P P, hPP]
  rw [hm, hm B A, ← l2_opNorm_toEuclideanCLM, map_sub]
  have hE : L P = (groundSpace H E).starProjection := toEuclideanCLM_kernelProjection_sub hH E
  simp only [map_mul, hE]
  exact norm_groundCompression_commutator_le hq hγ hH hgap A B

/-- The filtered observable has exponentially small leakage out of the ground band. -/
theorem IsGapped.norm_gaussian_leakage_le (hgap : IsGapped H E γ)
    (hH : H.IsHermitian) (hq : 0 ≤ q) (hγ : 0 < γ) (A : Matrix n n ℂ) :
    let P := kernelProjection (H - (E : ℂ) • 1)
    ‖(1 - P) * gaussianFilteredTerm q γ H A * P‖ ≤ ‖A‖ * Real.exp (-q / 2) := by
  dsimp only
  rw [← l2_opNorm_toEuclideanCLM]
  simp only [map_mul, map_sub, map_one, toEuclideanCLM_kernelProjection_sub hH]
  exact norm_one_sub_starProjection_mul_gaussianFilteredTerm_mul_le hq hγ hH hgap A

end ManyBody
