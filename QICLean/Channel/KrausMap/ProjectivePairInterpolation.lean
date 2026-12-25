/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.ProjectivePairCompletion
public import QICLean.Analysis.Optimization.HermitianMatrixCone
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import QICLean.Analysis.Optimization.MatrixProjectiveDistance
import QICLean.Analysis.Support.InverseSandwich
import QICLean.Analysis.Support.ProjectiveUpperScale

/-!
# Completely positive interpolation of two states

Wolf's Theorem 8.22 characterizes when a completely positive matrix map
sends two density matrices to positive multiples of a target pair.
Normalization with a completely positive recovery map reduces the
common-support case to the full-rank unital condition-number lemma.
-/

@[expose] public section

open SemidefiniteProgram
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Matrix

variable {d d' : ℕ}

local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- Extended Hilbert distance of positive semidefinite matrices in the
real Hermitian cone of their ambient matrix space. -/
noncomputable def psdProjectiveEDist (A B : Mat[d])
    (hA : A.PosSemidef) (hB : B.PosSemidef) : ℝ≥0∞ :=
  ProperCone.projectiveEDist (HermitianMatrix.psdCone (Fin d))
    (HermitianMatrix.ofMatrix (Fin d) A hA.isHermitian)
    (HermitianMatrix.ofMatrix (Fin d) B hB.isHermitian)

private theorem ne_zero_of_trace_one {A : Mat[d]} (h : A.trace = 1) : A ≠ 0 :=
  fun hA ↦ by simp [hA] at h

open Classical in
/-- The distance of density matrices is the log condition number of the
completed pair on equal supports, and infinity on unequal supports. -/
theorem psdProjectiveEDist_eq_log_conditionNumber_or_top {A B : Mat[d]}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    psdProjectiveEDist A B hA hB =
      if ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0 then
        ENNReal.ofReal (Real.log (conditionNumber (projectivePairNormalize hA B)))
      else ⊤ := by
  classical
  let X := HermitianMatrix.ofMatrix (Fin d) A hA.isHermitian
  let Y := HermitianMatrix.ofMatrix (Fin d) B hB.isHermitian
  have ex : HermitianMatrix.toMatrix (Fin d) X = A := HermitianMatrix.toMatrix_ofMatrix (Fin d) _ _
  have ey : HermitianMatrix.toMatrix (Fin d) Y = B := HermitianMatrix.toMatrix_ofMatrix (Fin d) _ _
  have hX : (HermitianMatrix.toMatrix (Fin d) X).PosSemidef := by rwa [ex]
  have hY : (HermitianMatrix.toMatrix (Fin d) Y).PosSemidef := by rwa [ey]
  have hnX : HermitianMatrix.toMatrix (Fin d) X ≠ 0 := by rw [ex]; exact ne_zero_of_trace_one ha
  have hnY : HermitianMatrix.toMatrix (Fin d) Y ≠ 0 := by rw [ey]; exact ne_zero_of_trace_one hb
  have hf := HermitianMatrix.projectiveEDist_eq_log_norm_supportInvSqrt_or_top hX hY hnX hnY
  change ProperCone.projectiveEDist (HermitianMatrix.psdCone (Fin d)) X Y = _
  by_cases hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0
  · have hkXY : ∀ v, HermitianMatrix.toMatrix (Fin d) X *ᵥ v = 0 ↔
        HermitianMatrix.toMatrix (Fin d) Y *ᵥ v = 0 := by simpa only [ex, ey] using hk
    rw [ite_eq_left hkXY] at hf
    rw [ite_eq_left hk]
    have hprod {C D : Mat[d]} (hC : C.PosSemidef) (hD : D.PosSemidef)
        (eC : C = A) (eD : D = B) :
        ‖hC.supportInvSqrt * D * hC.supportInvSqrt‖ *
          ‖hD.supportInvSqrt * C * hD.supportInvSqrt‖ =
        ‖hA.supportInvSqrt * B * hA.supportInvSqrt‖ *
          ‖hB.supportInvSqrt * A * hB.supportInvSqrt‖ := by
      subst C
      subst D
      rfl
    rw [hprod hX hY ex ey] at hf
    rw [(projectivePairNormalize_posDef_and_conditionNumber hA hB ha hk).2]
    exact hf
  · have hkXY : ¬ ∀ v, HermitianMatrix.toMatrix (Fin d) X *ᵥ v = 0 ↔
        HermitianMatrix.toMatrix (Fin d) Y *ᵥ v = 0 := by simpa only [ex, ey] using hk
    rw [ite_eq_right hkXY] at hf
    rwa [ite_eq_right hk]

private theorem distance_eq_log_conditionNumber {A B : Mat[d]}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1)
    (hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0) :
    psdProjectiveEDist A B hA hB =
      ENNReal.ofReal (Real.log (conditionNumber (projectivePairNormalize hA B))) ∧
    1 ≤ conditionNumber (projectivePairNormalize hA B) := by
  let _ : NeZero d := ⟨fun hd ↦ by subst d; simp [trace] at ha⟩
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  have hf := psdProjectiveEDist_eq_log_conditionNumber_or_top hA hB ha hb
  rw [ite_eq_left hk] at hf
  refine ⟨hf, ?_⟩
  let E := projectivePairNormalize hA B
  have hE : E.PosDef := (projectivePairNormalize_posDef_and_conditionNumber hA hB ha hk).1
  have hm := norm_mul_le E E⁻¹
  rw [mul_nonsing_inv E ((isUnit_iff_isUnit_det _).1 hE.isUnit), norm_one] at hm
  exact hm

private theorem kernel_eq_of_distance_ne_top {A B : Mat[d]}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1)
    (hfin : psdProjectiveEDist A B hA hB ≠ ⊤) :
    ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0 := by
  classical
  by_contra hk
  apply hfin
  have hf := psdProjectiveEDist_eq_log_conditionNumber_or_top hA hB ha hb
  rwa [ite_eq_right hk] at hf

private theorem kernel_le_of_cp_maps {T : Mat[d] →ₗ[ℂ] Mat[d']} (hT : IsCPMap T)
    {A B : Mat[d]} {A' B' : Mat[d']} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB' : B'.PosSemidef) (hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0)
    {a b : ℝ} (hb : 0 < b) (hTA : T A = a • A') (hTB : T B = b • B') :
    ∀ v : Fin d' → ℂ, A' *ᵥ v = 0 → B' *ᵥ v = 0 := by
  intro v hv
  have hord := hT.map_le_map (hB.isLeast_upperScale_norm_supportInvSqrt hA hk).1.2
  rw [hTB, LinearMap.map_smul_of_tower, hTA] at hord
  have hz := (hB'.smul hb.le).mulVec_eq_zero_of_le hord v (by simp only [smul_mulVec, hv,
    smul_zero])
  rw [smul_mulVec, smul_eq_zero] at hz
  exact hz.resolve_left hb.ne'

/-- Wolf's Theorem 8.22, Eq. (8.96). For trace-one positive semidefinite
input matrices on a common support, there is a completely positive map
sending them to positive multiples of two target density matrices exactly
when the target pair has no greater projective distance. Input and output
dimensions may differ; no trace-preserving hypothesis is imposed. -/
theorem exists_isCPMap_map_pair_smul_iff_projectiveEDist_le
    {A B : Mat[d]} {A' B' : Mat[d']}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA' : A'.PosSemidef) (hB' : B'.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) (ha' : A'.trace = 1) (hb' : B'.trace = 1)
    (hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0) :
    (∃ T : Mat[d] →ₗ[ℂ] Mat[d'], IsCPMap T ∧
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ T A = a • A' ∧ T B = b • B') ↔
      psdProjectiveEDist A' B' hA' hB' ≤ psdProjectiveEDist A B hA hB := by
  let E := projectivePairNormalize hA B
  let E' := projectivePairNormalize hA' B'
  let G := singleKrausMap (hA.isHermitian.cfc Real.sqrt)
  let G' := singleKrausMap (hA'.isHermitian.cfc Real.sqrt)
  have hG1 : G 1 = A := singleKrausMap_cfc_sqrt_apply_one hA
  have hGE : G E = B := singleKrausMap_cfc_sqrt_projectivePairNormalize hA hB
    (fun v ↦ (hk v).1)
  have hG'1 : G' 1 = A' := singleKrausMap_cfc_sqrt_apply_one hA'
  have hE := (projectivePairNormalize_posDef_and_conditionNumber hA hB ha hk).1
  obtain ⟨hD, hκ⟩ := distance_eq_log_conditionNumber hA hB ha hb hk
  constructor
  · rintro ⟨T, hT, a, b, ha₀, hb₀, hTA, hTB⟩
    have hk' v := Iff.intro
      (kernel_le_of_cp_maps hT hA hB hB' (fun w ↦ (hk w).1) hb₀ hTA hTB v)
      (kernel_le_of_cp_maps hT hB hA hA' (fun w ↦ (hk w).2) ha₀ hTB hTA v)
    have hE' := (projectivePairNormalize_posDef_and_conditionNumber hA' hB' ha' hk').1
    obtain ⟨hD', hκ'⟩ := distance_eq_log_conditionNumber hA' hB' ha' hb' hk'
    let F := projectivePairNormalize hA'
    let U : Mat[d] →ₗ[ℂ] Mat[d'] := ((a⁻¹ : ℝ) : ℂ) • (F.comp (T.comp G))
    have hU X : U X = (a⁻¹ : ℝ) • F (T (G X)) := by
      simp only [U, LinearMap.smul_apply, LinearMap.comp_apply, Complex.coe_smul]
    have hUpos X (hX : X.PosSemidef) : (U X).PosSemidef := by
      rw [hU]
      exact ((projectivePairNormalize_isCPMap hA').map_posSemidef
        (hT.map_posSemidef ((singleKrausMap_isCPMap _).map_posSemidef hX))).smul
          (inv_nonneg.mpr ha₀.le)
    have hF1 : F A' = 1 := projectivePairNormalize_apply_reference hA' ha'
    have hU1 : U 1 = 1 := by
      rw [hU, hG1, hTA, LinearMap.map_smul_of_tower, hF1, smul_smul,
        inv_mul_cancel₀ ha₀.ne', one_smul]
    have hUE : U E = (a⁻¹ * b : ℝ) • E' := by
      rw [hU, hGE, hTB, LinearMap.map_smul_of_tower, smul_smul]
    have hle := conditionNumber_le_of_positive_unital_map_smul hE hE' hUpos hU1
      (mul_pos (inv_pos.mpr ha₀) hb₀) hUE
    rw [hD, hD']
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (zero_lt_one.trans_le hκ') hle)
  · intro hle
    have hfin : psdProjectiveEDist A B hA hB ≠ ⊤ := by rw [hD]; exact ENNReal.ofReal_ne_top
    have hk' := kernel_eq_of_distance_ne_top hA' hB' ha' hb' (ne_top_of_le_ne_top hfin hle)
    have hE' := (projectivePairNormalize_posDef_and_conditionNumber hA' hB' ha' hk').1
    obtain ⟨hD', hκ'⟩ := distance_eq_log_conditionNumber hA' hB' ha' hb' hk'
    rw [hD, hD'] at hle
    have hκle : conditionNumber E' ≤ conditionNumber E :=
      (Real.log_le_log_iff (zero_lt_one.trans_le hκ') (zero_lt_one.trans_le hκ)).1
        ((ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hκ)).1 hle)
    obtain ⟨U, hU, hU1, b, hb₀, hUE⟩ :=
      (exists_isCPMap_unital_map_smul_iff_conditionNumber_le hE hE').2 hκle
    have hG'E' : G' E' = B' := singleKrausMap_cfc_sqrt_projectivePairNormalize hA' hB'
      (fun v ↦ (hk' v).1)
    let T := G'.comp (U.comp (projectivePairNormalize hA))
    refine ⟨T, (singleKrausMap_isCPMap _).comp (hU.comp (projectivePairNormalize_isCPMap hA)),
      1, b, one_pos, hb₀, ?_, ?_⟩
    · change G' (U (projectivePairNormalize hA A)) = (1 : ℝ) • A'
      rw [projectivePairNormalize_apply_reference hA ha, hU1, hG'1, one_smul]
    · change G' (U E) = b • B'
      rw [hUE, LinearMap.map_smul_of_tower, hG'E']

end Matrix
