/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.FilteredPowers
import QICLean.Channel.FixedPoint.Stationary.StationaryStates
import QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Perron normalization without changing any entanglement-breaking time

A faithful eigenmatrix of the trace adjoint gives a similarity that
preserves complete copositivity. We include the strict-positivity
argument needed for maps in the interior.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix

variable {d : ℕ} {T L : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A positive map improving every nonzero positive input has a positive
definite eigenmatrix at a strictly positive eigenvalue. -/
theorem exists_posDef_eigenmatrix_of_strict [NeZero d]
    (hT : IsPositiveMap T) (hs : ∀ X, X.PosSemidef → X ≠ 0 → (T X).PosDef) :
    ∃ (H : Mat) (r : ℝ), H.PosDef ∧ 0 < r ∧ T H = (r : ℂ) • H := by
  obtain ⟨H, r, hH, hn, hr, he⟩ := exists_posSemidef_eigenvector T hT fun {X} hx hx' hz => by
    have hpos := (hs X hx hx').trace_pos
    simp [hz] at hpos
  refine ⟨H, r, ?_, hr, he⟩
  have h := (hs H hH hn).smul (show 0 < (r : ℂ)⁻¹ by positivity)
  rwa [he, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')] at h

/-- Invertible local filtering preserves strict positivity of outputs. -/
theorem posDef_of_filtered {C D : Mat} (hcd : C * D = 1)
    {r : ℝ} (hr : 0 < r) (h : L = (r : ℂ) • (singleKrausMap C).comp (T.comp (singleKrausMap D)))
    (hs : ∀ X, X.PosSemidef → X ≠ 0 → (T X).PosDef) :
    ∀ X, X.PosSemidef → X ≠ 0 → (L X).PosDef := by
  intro X hx hx'
  have hd : singleKrausMap D X ≠ 0 := fun hz => hx' (by
    have h0 := singleKrausMap_retract hcd X
    rw [hz, map_zero] at h0
    exact h0.symm)
  have hi : Function.Injective Cᴴ.mulVec := by
    refine Function.LeftInverse.injective (g := Dᴴ.mulVec) fun v => ?_
    rw [mulVec_mulVec, ← conjTranspose_mul, hcd, conjTranspose_one, one_mulVec]
  have hp := (hs _ ((singleKrausMap_isCPMap D).map_posSemidef hx) hd).conjTranspose_mul_mul_same hi
  rw [conjTranspose_conjTranspose] at hp
  rw [h, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact hp.smul (show 0 < (r : ℂ) by positivity)

/-- The Perron similarity is trace preserving. A transpose-invariant
eigenmatrix allows both inverse filters to be chosen real. -/
theorem exists_perron_filters {H : Mat} {r : ℝ}
    (hH : H.PosDef) (hr : 0 < r) (he : traceAdjointMap T H = (r : ℂ) • H) :
    ∃ C D : Mat, C * D = 1 ∧ D * C = 1 ∧ (Hᵀ = H → Cᴴ = Cᵀ ∧ Dᴴ = Dᵀ) ∧
      IsTracePreservingMap
        (((r⁻¹ : ℝ) : ℂ) • (singleKrausMap C).comp (T.comp (singleKrausMap D))) := by
  let C := CFC.sqrt H
  let D := hH.posSemidef.supportInvSqrt
  have hc : C.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hd : D.IsHermitian := hH.posSemidef.supportInvSqrt_isHermitian
  have hcd : C * D = 1 :=
    hH.posSemidef.sqrt_mul_supportInvSqrt.trans hH.supportProj_eq_one
  have hdc : D * C = 1 :=
    hH.posSemidef.supportInvSqrt_mul_sqrt.trans hH.supportProj_eq_one
  have hcc : C * C = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  let L := ((r⁻¹ : ℝ) : ℂ) • (singleKrausMap C).comp (T.comp (singleKrausMap D))
  have htr : traceAdjointMap L 1 = 1 := by
    dsimp only [L]
    rw [traceAdjointMap_smul, LinearMap.smul_apply, traceAdjointMap_comp,
      LinearMap.comp_apply, traceAdjointMap_singleKrausMap, singleKrausMap_apply,
      conjTranspose_conjTranspose, hc.eq, Matrix.mul_one, hcc, traceAdjointMap_comp,
      LinearMap.comp_apply, he, map_smul, Complex.ofReal_inv,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne'), traceAdjointMap_singleKrausMap,
      singleKrausMap_apply, conjTranspose_conjTranspose, hd.eq, ← hcc, ← Matrix.mul_assoc,
      hdc, Matrix.one_mul, hcd]
  refine ⟨C, D, hcd, hdc, ?_, fun X => ?_⟩
  · intro h
    have hct : Cᵀ = C := hH.posSemidef.sqrt_transpose.symm.trans (congrArg CFC.sqrt h)
    have ht : Dᵀ * C = 1 := by
      rw [← hct, ← transpose_mul, hcd, transpose_one]
    exact ⟨hc.eq.trans hct.symm, hd.eq.trans (left_inv_eq_right_inv ht hcd).symm⟩
  · simpa only [htr, Matrix.one_mul] using (trace_traceAdjointMap_mul L 1 X).symm

/-- A faithful eigenmatrix of the trace adjoint gives a PPT channel of
the same size, preserving the entanglement-breaking status at every power. -/
theorem exists_pptChannel_of_posDef_eigenmatrix (hT : IsCPMap T)
    (hT' : IsCompletelyCopositiveMap T) {H : Mat} {r : ℝ}
    (hH : H.PosDef) (hr : 0 < r) (he : traceAdjointMap T H = (r : ℂ) • H) :
    ∃ L : Module.End ℂ Mat, IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      (∀ k : ℕ, IsEntanglementBreaking (L ^ k) ↔ IsEntanglementBreaking (T ^ k)) ∧
      ((∀ X, X.PosSemidef → X ≠ 0 → (T X).PosDef) →
        ∀ X, X.PosSemidef → X ≠ 0 → (L X).PosDef) := by
  obtain ⟨C, D, hcd, hdc, -, htp⟩ := exists_perron_filters hH hr he
  have hpi := inv_pos.mpr hr
  have hcp := singleKrausMap_isCPMap C
  have hdp := singleKrausMap_isCPMap D
  exact ⟨_, ⟨(hcp.comp (hT.comp hdp)).smul_nonneg hpi.le, htp⟩,
    (hcp.comp_isCompletelyCopositiveMap (hT'.comp_isCPMap hdp)).smul_nonneg hpi.le,
    isEntanglementBreaking_pow_filtered_iff hcd hdc hpi rfl, posDef_of_filtered hcd hpi rfl⟩

end Matrix
