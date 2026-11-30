/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Support.ProjectiveUpperScale
import QICLean.Channel.KrausMap.ConditionNumberInterpolation

/-!
# Full-rank completion of a pair on a common support

A trace-one pair on a common support can be sent by a completely positive
map to the identity and a positive-definite matrix. A second completely
positive map recovers the pair. The normalization therefore preserves
both Löwner scale comparisons. This permits the use of Wolf's full-rank
condition-number lemma (8.93) without changing the ambient index type.
-/

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Whiten on the support of the reference state and fill its complement
with a multiple of the input trace. -/
noncomputable def projectivePairNormalize {A : Mat} (hA : A.PosSemidef) :
    Mat →ₗ[ℂ] Mat :=
  singleKrausMap hA.supportInvSqrt + tracePrepareMap (1 - hA.supportProj)

/-- Both summands of the normalization are completely positive. -/
theorem projectivePairNormalize_isKrausCP {A : Mat} (hA : A.PosSemidef) :
    IsKrausCP (projectivePairNormalize hA) :=
  (singleKrausMap_isKrausCP _).add
    (tracePrepareMap_isKrausCP _ hA.one_sub_supportProj_posSemidef)

/-- The reference state is sent to the ambient identity. -/
@[simp] theorem projectivePairNormalize_apply_reference {A : Mat} (hA : A.PosSemidef)
    (htA : A.trace = 1) : projectivePairNormalize hA A = 1 := by
  simp only [projectivePairNormalize, LinearMap.add_apply, singleKrausMap_apply,
    hA.supportInvSqrt_isHermitian.eq, hA.supportInvSqrt_mul_self_mul_supportInvSqrt,
    tracePrepareMap_apply, htA, one_smul]
  change hA.supportProj + (1 - hA.supportProj) = 1
  abel

/-- The recovery congruence sends the identity to the reference matrix. -/
theorem singleKrausMap_cfc_sqrt_apply_one {A : Mat} (hA : A.PosSemidef) :
    singleKrausMap (hA.isHermitian.cfc Real.sqrt) 1 = A := by
  simp [singleKrausMap_apply, hA.cfc_sqrt_isHermitian.eq, hA.cfc_sqrt_mul_self]

/-- Compressing the completed normalization by the square root recovers
any numerator supported within the reference support. -/
theorem singleKrausMap_cfc_sqrt_projectivePairNormalize {A B : Mat}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0) :
    singleKrausMap (hA.isHermitian.cfc Real.sqrt) (projectivePairNormalize hA B) = B := by
  let K := hA.supportInvSqrt
  let S := hA.isHermitian.cfc Real.sqrt
  let P := hA.supportProj
  have hBP : B * P = B := hA.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le hk
  have hPB : P * B = B := by
    simpa only [conjTranspose_mul, hA.supportProj_isHermitian.eq, hB.isHermitian.eq, P]
      using congrArg conjTranspose hBP
  have hSK : S * K = P := hA.cfc_sqrt_mul_supportInvSqrt
  have hKS : K * S = P := hA.supportInvSqrt_mul_cfc_sqrt
  have hSP : S * P = S := hA.cfc_sqrt_mul_supportProj
  have hzero : S * (1 - P) = 0 := by rw [mul_sub, mul_one, hSP, sub_self]
  simp only [projectivePairNormalize, LinearMap.add_apply, map_add, map_smul, tracePrepareMap_apply]
  simp only [singleKrausMap_apply, hA.cfc_sqrt_isHermitian.eq, hA.supportInvSqrt_isHermitian.eq]
  change S * (K * B * K) * S + B.trace • (S * (1 - P) * S) = B
  have hreg : S * (K * B * K) * S = (S * K) * B * (K * S) := by
    simp only [mul_assoc]
  rw [hreg, hSK, hKS, hPB, hBP, hzero, zero_mul, smul_zero, add_zero]

/-- Completely positive maps preserve Löwner order, including between
different matrix dimensions. -/
theorem _root_.IsKrausCP.monotone {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hF : IsKrausCP F) : Monotone F := by
  intro X Y hXY
  apply Matrix.le_iff.mpr
  rw [← map_sub]
  exact hF.map_posSemidef (Matrix.le_iff.mp hXY)

/-- Both order comparisons transfer in both directions under normalization,
so the admissible upper and lower scales are unchanged. -/
theorem projectivePairNormalize_order_iff {A B : Mat}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htA : A.trace = 1)
    (hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0) (r : ℝ) :
    (r • (1 : Mat) ≤ projectivePairNormalize hA B ↔ r • A ≤ B) ∧
      (projectivePairNormalize hA B ≤ r • (1 : Mat) ↔ B ≤ r • A) := by
  let F := projectivePairNormalize hA
  let G := singleKrausMap (hA.isHermitian.cfc Real.sqrt)
  have hF : Monotone F := IsKrausCP.monotone (projectivePairNormalize_isKrausCP hA)
  have hG : Monotone G :=
    IsKrausCP.monotone (singleKrausMap_isKrausCP (hA.isHermitian.cfc Real.sqrt))
  have hFA : F A = 1 := projectivePairNormalize_apply_reference hA htA
  have hG1 : G 1 = A := singleKrausMap_cfc_sqrt_apply_one hA
  have hGFB : G (F B) = B := singleKrausMap_cfc_sqrt_projectivePairNormalize hA hB hk
  change (r • (1 : Mat) ≤ F B ↔ r • A ≤ B) ∧ (F B ≤ r • (1 : Mat) ↔ B ≤ r • A)
  constructor
  · constructor
    · intro h
      simpa only [LinearMap.map_smul_of_tower, hG1, hGFB] using hG h
    · intro h
      simpa only [LinearMap.map_smul_of_tower, hFA] using hF h
  · constructor
    · intro h
      simpa only [LinearMap.map_smul_of_tower, hG1, hGFB] using hG h
    · intro h
      simpa only [LinearMap.map_smul_of_tower, hFA] using hF h

/-- With equal supports the completion is positive definite, and its
condition number is the product of the two support-normalized norms. -/
theorem projectivePairNormalize_posDef_and_conditionNumber {A B : Mat}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htA : A.trace = 1)
    (hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0) :
    (projectivePairNormalize hA B).PosDef ∧
    conditionNumber (projectivePairNormalize hA B) =
      ‖hA.supportInvSqrt * B * hA.supportInvSqrt‖ *
        ‖hB.supportInvSqrt * A * hB.supportInvSqrt‖ := by
  classical
  have : NeZero d := ⟨fun hd ↦ by subst d; simp [trace] at htA⟩
  let E := projectivePairNormalize hA B
  let M := ‖hA.supportInvSqrt * B * hA.supportInvSqrt‖
  let N := ‖hB.supportInvSqrt * A * hB.supportInvSqrt‖
  have hab v := (hk v).1
  have hba v := (hk v).2
  have hM : IsLeast {r : ℝ | 0 ≤ r ∧ B ≤ r • A} M :=
    hB.isLeast_upperScale_norm_supportInvSqrt hA hab
  have hm : IsGreatest {r : ℝ | 0 ≤ r ∧ r • A ≤ B} N⁻¹ := by
    simpa only [ite_eq_left hba, N] using
      hB.isGreatest_lowerScale_inv_norm_or_zero hA
        (fun hz ↦ by simp [hz] at htA)
  have hN : 0 < N := by
    have hmin := hA.isLeast_upperScale_norm_supportInvSqrt hB hba
    by_contra! hn
    have heq : N = 0 := le_antisymm hn (norm_nonneg _)
    have hle := hmin.1.2
    change A ≤ N • B at hle
    have hz : A = 0 := le_antisymm (by simpa only [heq, zero_smul] using hle) hA.nonneg
    simp [hz] at htA
  have horder r := projectivePairNormalize_order_iff hA hB htA hab r
  have hmE : N⁻¹ • (1 : Mat) ≤ E := (horder _).1.2 hm.1.2
  have hEpd : E.PosDef := by
    have h := (PosDef.one.smul (inv_pos.mpr hN)).add_posSemidef (Matrix.le_iff.mp hmE)
    simpa only [add_sub_cancel] using h
  refine ⟨hEpd, ?_⟩
  have hE_M : ‖E‖ = M := by
    apply le_antisymm
    · apply (CStarAlgebra.norm_le_iff_le_algebraMap E hM.1.1 hEpd.posSemidef.nonneg).2
      rw [Algebra.algebraMap_eq_smul_one]
      exact (horder _).2.2 hM.1.2
    · exact hM.2 ⟨norm_nonneg _, (horder _).2.1 hEpd.isHermitian.le_norm_smul_one⟩
  obtain ⟨hq, hqE, ψ, hψ, hψeq⟩ := hEpd.inv_norm_inv_spec
  have hq_le : ‖E⁻¹‖⁻¹ ≤ N⁻¹ :=
    hm.2 ⟨hq.le, (horder _).1.1 hqE⟩
  have hm_le : N⁻¹ ≤ ‖E⁻¹‖⁻¹ := by
    have h := dotProduct_mulVec_le_of_le hmE ψ
    rw [dotProduct_mulVec_smul_one hψ, dotProduct_mulVec_of_mulVec_eq hψ hψeq,
      Complex.real_le_real] at h
    exact h
  have hE_N : ‖E⁻¹‖ = N := by
    simpa only [inv_inv] using congrArg Inv.inv (le_antisymm hq_le hm_le)
  change ‖E‖ * ‖E⁻¹‖ = M * N
  rw [hE_M, hE_N]

end Matrix
