/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.ProjectivePairInterpolation
import QICLean.Analysis.Support.ProjectiveUpperScale
import QICLean.Channel.KrausMap.SupportCompletion

/-!
# Interpolation of two states with different supports

The converse of Birkhoff's theorem of Reeb, Kastoryano and Wolf, arXiv:1102.5170, Theorem 21,
with the supports allowed by the source: whenever the support of one input state lies in that of
the other, the same inclusion is required of the outputs. For inputs of different supports the
Hilbert distance is infinite and the interpolating map is measure-and-prepare.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Matrix

variable {d d' : ℕ}

local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- Measuring the vector \(\varphi\) and preparing \(P\) is completely positive. -/
private theorem exists_quadraticPrepare (φ : Fin d → ℂ) {P : Mat[d']} (hP : P.PosSemidef) :
    ∃ T : Mat[d] →ₗ[ℂ] Mat[d'], IsCPMap T ∧ ∀ X, T X = (star φ ⬝ᵥ X *ᵥ φ) • P := by
  refine ⟨(tracePrepareMap P).comp (singleKrausMap (replicateRow (Fin 1) (star φ))),
    (tracePrepareMap_isCPMap _ hP).comp (singleKrausMap_isCPMap _), fun X ↦ ?_⟩
  rw [LinearMap.comp_apply, tracePrepareMap_apply, singleKrausMap_apply]
  congr 1
  rw [trace_fin_one, Matrix.mul_assoc]
  simp [Matrix.mul_apply, dotProduct, mulVec]

private theorem exists_quadratic_pos {A : Mat[d]} (hA : A.PosSemidef) {φ : Fin d → ℂ}
    (hφ : A *ᵥ φ ≠ 0) : ∃ r : ℝ, 0 < r ∧ star φ ⬝ᵥ A *ᵥ φ = r := by
  have h := hA.dotProduct_mulVec_nonneg φ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, star φ ⬝ᵥ A *ᵥ φ = r :=
    ⟨_, (Complex.ext rfl (Complex.nonneg_iff.1 h).2.symm)⟩
  refine ⟨r, lt_of_le_of_ne (by rw [hr] at h; exact_mod_cast h) ?_, hr⟩
  rintro rfl
  exact hφ (hA.dotProduct_mulVec_zero_iff.1 (by simpa using hr))

/-- Inputs with \(\ker B\subsetneq\ker A\). -/
private theorem exists_map_of_kernel_lt {A B : Mat[d]} {A' B' : Mat[d']}
    (hB : B.PosSemidef) (hA' : A'.PosSemidef) (hB' : B'.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1)
    (hk' : ∀ v : Fin d' → ℂ, B' *ᵥ v = 0 → A' *ᵥ v = 0)
    {ψ : Fin d → ℂ} (hAψ : A *ᵥ ψ = 0) (hBψ : B *ᵥ ψ ≠ 0) :
    ∃ T : Mat[d] →ₗ[ℂ] Mat[d'], IsCPMap T ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ T A = a • A' ∧ T B = b • B' := by
  obtain ⟨⟨hr, hle⟩, -⟩ := hA'.isLeast_upperScale_norm_supportInvSqrt hB' hk'
  set r := ‖hB'.supportInvSqrt * A' * hB'.supportInvSqrt‖
  have hs : 0 < (r + 1)⁻¹ := by positivity
  have hR : (B' - (r + 1)⁻¹ • A').PosSemidef := by
    have h₁ : ((r + 1) • B' - A').PosSemidef := by
      have h := (le_iff.1 hle).add hB'
      convert h using 1
      module
    have h₂ := h₁.smul hs.le
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h₂
  obtain ⟨q, hq, hqe⟩ := exists_quadratic_pos hB hBψ
  obtain ⟨T₂, hT₂, hT₂e⟩ := exists_quadraticPrepare ψ (hR.smul (inv_nonneg.2 hq.le))
  refine ⟨tracePrepareMap ((r + 1)⁻¹ • A') + T₂,
    (tracePrepareMap_isCPMap _ (hA'.smul hs.le)).add hT₂,
    (r + 1)⁻¹, 1, hs, one_pos, ?_, ?_⟩
  · rw [LinearMap.add_apply, tracePrepareMap_apply, ha, one_smul, hT₂e, hAψ,
      dotProduct_zero, zero_smul, add_zero]
  · rw [LinearMap.add_apply, tracePrepareMap_apply, hb, one_smul, hT₂e, hqe,
      Complex.coe_smul, smul_smul, mul_inv_cancel₀ hq.ne', one_smul, one_smul]
    abel

/-- **Converse of Birkhoff's theorem**, arXiv:1102.5170, Theorem 21. Let two pairs of density
matrices be given such that an inclusion between the supports of the inputs forces the same
inclusion between the supports of the outputs. A completely positive map sends the inputs to
positive multiples of the outputs exactly when the outputs are at no larger Hilbert distance. -/
theorem exists_isCPMap_map_pair_smul_iff_of_supports {A B : Mat[d]} {A' B' : Mat[d']}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA' : A'.PosSemidef) (hB' : B'.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) (ha' : A'.trace = 1) (hb' : B'.trace = 1)
    (hAB : (∀ v : Fin d → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) →
      ∀ v : Fin d' → ℂ, B' *ᵥ v = 0 → A' *ᵥ v = 0)
    (hBA : (∀ v : Fin d → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0) →
      ∀ v : Fin d' → ℂ, A' *ᵥ v = 0 → B' *ᵥ v = 0) :
    (∃ T : Mat[d] →ₗ[ℂ] Mat[d'], IsCPMap T ∧
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ T A = a • A' ∧ T B = b • B') ↔
      psdProjectiveEDist A' B' hA' hB' ≤ psdProjectiveEDist A B hA hB := by
  classical
  by_cases hk : ∀ v : Fin d → ℂ, A *ᵥ v = 0 ↔ B *ᵥ v = 0
  · exact exists_isCPMap_map_pair_smul_iff_projectiveEDist_le hA hB hA' hB' ha hb ha' hb' hk
  have htop : psdProjectiveEDist A B hA hB = ⊤ :=
    (psdProjectiveEDist_eq_log_conditionNumber_or_top hA hB ha hb).trans (ite_eq_right hk)
  rw [htop]
  refine iff_of_true ?_ le_top
  by_cases h₁ : ∀ v : Fin d → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0
  · obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ, A *ᵥ ψ = 0 ∧ B *ᵥ ψ ≠ 0 := by
      by_contra! h
      exact hk fun v ↦ ⟨h v, h₁ v⟩
    exact exists_map_of_kernel_lt hB hA' hB' ha hb (hAB h₁) hψ hψ'
  push Not at h₁
  obtain ⟨φ, hφ, hφ'⟩ := h₁
  by_cases h₂ : ∀ v : Fin d → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0
  · obtain ⟨T, hT, b, a, hb₀, ha₀, hTB, hTA⟩ :=
      exists_map_of_kernel_lt hA hB' hA' hb ha (hBA h₂) hφ hφ'
    exact ⟨T, hT, a, b, ha₀, hb₀, hTA, hTB⟩
  push Not at h₂
  obtain ⟨ψ, hψ, hψ'⟩ := h₂
  obtain ⟨p, hp, hpe⟩ := exists_quadratic_pos hA hφ'
  obtain ⟨q, hq, hqe⟩ := exists_quadratic_pos hB hψ'
  obtain ⟨T₁, hT₁, hT₁e⟩ := exists_quadraticPrepare φ hA'
  obtain ⟨T₂, hT₂, hT₂e⟩ := exists_quadraticPrepare ψ hB'
  refine ⟨T₁ + T₂, hT₁.add hT₂, p, q, hp, hq, ?_, ?_⟩
  · rw [LinearMap.add_apply, hT₁e, hT₂e]
    rw [hψ, dotProduct_zero, zero_smul, add_zero, hpe, Complex.coe_smul]
  · rw [LinearMap.add_apply, hT₁e, hT₂e]
    rw [hφ, dotProduct_zero, zero_smul, zero_add, hqe, Complex.coe_smul]

/-- **Success with a flag** (arXiv:1102.5170, after Theorem 21). Every completely positive map
\(T\) is, up to a positive factor \(c\), the successful branch of a trace-preserving operation:
some completely positive \(R\) satisfies \(\operatorname{tr}(cT(X))+\operatorname{tr}R(X)
=\operatorname{tr}X\) for all \(X\). -/
theorem exists_isCPMap_trace_smul_add_eq [NeZero d'] {T : Mat[d] →ₗ[ℂ] Mat[d']}
    (hT : IsCPMap T) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : Mat[d] →ₗ[ℂ] Mat[d'], IsCPMap R ∧
      ∀ X, (c • T X).trace + (R X).trace = X.trace := by
  set P := traceAdjointMap T 1
  have hP : P.PosSemidef := hT.traceAdjointMap.isPositiveMap _ PosSemidef.one
  have hPT X : (P * X).trace = (T X).trace := by
    rw [trace_traceAdjointMap_mul, Matrix.one_mul]
  set c := (‖P‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  have hQ : (1 - c • P).PosSemidef := by
    refine le_iff.1 ((smul_le_smul_of_nonneg_left hP.isHermitian.le_norm_smul_one hc.le).trans ?_)
    rw [smul_smul]
    refine (smul_le_smul_of_nonneg_right ?_ PosSemidef.one.nonneg).trans_eq (one_smul ℝ _)
    exact (inv_mul_le_one₀ (by positivity)).2 (by linarith)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.nonneg
  rw [star_eq_conjTranspose] at hB
  let τ : Mat[d'] := single 0 0 1
  have hτ : τ.PosSemidef := by
    rw [show τ = diagonal (Pi.single 0 1) from (diagonal_single 0 1).symm]
    exact PosSemidef.diagonal fun i ↦ by
      by_cases h : i = 0 <;> simp [h]
  have hτ₁ : τ.trace = 1 := by simp [τ]
  refine ⟨c, hc, (tracePrepareMap τ).comp (singleKrausMap B),
    (tracePrepareMap_isCPMap _ hτ).comp (singleKrausMap_isCPMap _), fun X ↦ ?_⟩
  rw [LinearMap.comp_apply, tracePrepareMap_apply, singleKrausMap_apply, trace_smul, trace_smul,
    hτ₁, Matrix.trace_mul_cycle, ← hB, Matrix.sub_mul, Matrix.one_mul, trace_sub,
    Matrix.smul_mul, trace_smul, hPT, smul_eq_mul, mul_one, add_sub_cancel]

end Matrix
