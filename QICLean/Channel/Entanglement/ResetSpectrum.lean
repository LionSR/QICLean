/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.DiagonalReset
import QICLean.Channel.Entanglement.CoordinateEmbedding

/-!
# The exact reset threshold in an arbitrary basis

A change of eigenbasis is implemented by local filters and does not
change entanglement breaking. We obtain a test using pairs of eigenvalues
counted with their multiplicities.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- Changing the preparation basis preserves the reset test. -/
theorem isEntanglementBreaking_resetLine_unitary {ρ U : Mat} {p q : ℝ}
    (hv : U * Uᴴ = 1)
    (h : IsEntanglementBreaking (resetLine ρ p q)) :
    IsEntanglementBreaking (resetLine (singleKrausMap U ρ) p q) := by
  have he : resetLine (singleKrausMap U ρ) p q =
      (singleKrausMap U).comp ((resetLine ρ p q).comp (singleKrausMap Uᴴ)) := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply, LinearMap.comp_apply, resetLine_apply, resetLine_apply,
      map_add, map_smul, map_smul, map_smul, singleKrausMap_retract hv,
      trace_singleKrausMap_eq_trace_effect, conjTranspose_conjTranspose, hv, Matrix.one_mul]
  rw [he]
  exact (singleKrausMap_isCPMap U).isPositiveMap.comp_isEntanglementBreaking
    (h.comp_isCPMap (singleKrausMap_isCPMap Uᴴ))

/-- Unitary changes of basis leave the identity part fixed. -/
theorem isEntanglementBreaking_resetLine_unitary_iff {ρ U : Mat} {p q : ℝ}
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    IsEntanglementBreaking (resetLine (singleKrausMap U ρ) p q) ↔
      IsEntanglementBreaking (resetLine ρ p q) := by
  refine ⟨fun h => ?_, isEntanglementBreaking_resetLine_unitary hv⟩
  have he := isEntanglementBreaking_resetLine_unitary
    (U := Uᴴ) (by rw [conjTranspose_conjTranspose, hu]) h
  rwa [singleKrausMap_retract hu] at he

/-- Exact all-pairs criterion for a positive reset, with no invertibility
assumption. The eigenvalue list includes zeros and repeated values. -/
theorem isEntanglementBreaking_resetLine_iff [NeZero d]
    {ρ : Mat} {p q : ℝ} (hρ : ρ.PosSemidef) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsEntanglementBreaking (resetLine ρ p q) ↔
      ∀ i j, i ≠ j → p ^ 2 ≤
        (q * hρ.isHermitian.eigenvalues i) * (q * hρ.isHermitian.eigenvalues j) := by
  let U : Mat := hρ.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.property
  have hv : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hρ.isHermitian.eigenvectorUnitary.property
  have he : ρ = singleKrausMap U (diagonal fun i => (hρ.isHermitian.eigenvalues i : ℂ)) := by
    rw [singleKrausMap_apply]
    exact hρ.isHermitian.spectral_theorem
  conv_lhs => rw [he]
  rw [isEntanglementBreaking_resetLine_unitary_iff hu hv]
  exact isEntanglementBreaking_resetLine_diagonal_iff hρ.eigenvalues_nonneg hp hq

/-- The pairwise test on the ordered list uses the same multiplicities. -/
theorem isEntanglementBreaking_resetLine_ordered_iff [NeZero d]
    {ρ : Mat} {p q : ℝ} (hρ : ρ.PosSemidef) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsEntanglementBreaking (resetLine ρ p q) ↔
      ∀ i j, i ≠ j → p ^ 2 ≤
        (q * hρ.isHermitian.eigenvalues₀ i) * (q * hρ.isHermitian.eigenvalues₀ j) := by
  rw [isEntanglementBreaking_resetLine_iff hρ hp hq]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  constructor
  · intro h i j hij
    simpa only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using
      h (e i) (e j) (e.injective.ne hij)
  · exact fun h i j hij => h _ _ (e.symm.injective.ne hij)

end Matrix
