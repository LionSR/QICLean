/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Channel.Positive.AntisymmetricTransposeDepolarizing
import QICLean.Channel.Positive.TransposeDepolarizing

/-!
# Optimal reference-extended replacement of the transpose-depolarizing endpoints

A reference of input dimension distinguishes either endpoint from any
replacement with trace-norm error at least `1 ∓ 1/d`. The maximally mixed
replacement attains the corresponding upper bound for every finite
reference. This is a channel-versus-replacement test on the same input.

See Watrous, *The Theory of Quantum Information*, Example 3.36, and
Pathirana (arXiv:2605.00157), Appendix A.3.
-/

open Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "BiMat " n:max r:max => Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ
local notation "T₊" => symmetricTransposeDepolarizing d
local notation "T₋" => antisymmetricTransposeDepolarizing d
local notation "D₀" => tracePrepareMap (α := Fin d) (maximallyMixedOn (dA := d))
private def endpointWeight (d : ℕ) : ℝ := ((d : ℝ) + 1) / (2 * d)

local notation "p" => endpointWeight d

/-- The maximally mixed replacement is a convex combination of the
symmetric and antisymmetric transpose-depolarizing endpoints. -/
theorem tracePrepareMap_maximallyMixed_eq_transposeDepolarizing_combo (hd : 2 ≤ d) :
    D₀ = (p : ℂ) • T₊ + ((1 - p : ℝ) : ℂ) • T₋ := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdMinus : (d : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  have hdPlus : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hp : (p : ℂ) * ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) = (2 * (d : ℂ))⁻¹ := by
    simp only [endpointWeight, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_inv]
    field_simp
  have hm : ((1 - p : ℝ) : ℂ) * ((((d : ℝ) - 1)⁻¹ : ℝ) : ℂ) = (2 * (d : ℂ))⁻¹ := by
    simp only [endpointWeight, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_sub]
    field_simp
    ring
  apply LinearMap.ext
  intro A
  simp only [tracePrepareMap_apply, maximallyMixedOn, LinearMap.add_apply, LinearMap.smul_apply,
    symmetricTransposeDepolarizing_apply, antisymmetricTransposeDepolarizing_apply,
    smul_smul, hp, hm]
  rw [← smul_add]
  have hcancel : (A.trace • (1 : Mat d) + Aᵀ) + (A.trace • (1 : Mat d) - Aᵀ) =
      (2 : ℂ) • (A.trace • (1 : Mat d)) := by module
  rw [hcancel, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem tensorMapId_combo {r : ℕ} (a b : ℂ) (S T : Mat d →ₗ[ℂ] Mat d)
    (ρ : BiMat d r) :
    tensorMapId (a • S + b • T) ρ = a • tensorMapId S ρ + b • tensorMapId T ρ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [tensorMapId_apply]

private theorem rectangularTraceNorm_sub_le_two_of_density {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAt : A.trace = 1) (hBt : B.trace = 1) :
    rectangularTraceNorm (A - B) ≤ 2 := by
  calc
    _ ≤ rectangularTraceNorm A + rectangularTraceNorm (-B) := by
      simpa only [sub_eq_add_neg] using rectangularTraceNorm_add_le A (-B)
    _ = 2 := by
      rw [show -B = (-1 : ℂ) • B by simp, rectangularTraceNorm_smul, norm_neg, norm_one,
        one_mul, rectangularTraceNorm_eq_re_trace_of_posSemidef hA,
        rectangularTraceNorm_eq_re_trace_of_posSemidef hB, hAt, hBt]
      norm_num

private theorem endpoint_reference_difference_le_two (hd : 2 ≤ d) {r : ℕ}
    (ρ : BiMat d r) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    rectangularTraceNorm (tensorMapId T₊ ρ - tensorMapId T₋ ρ) ≤ 2 ∧
    rectangularTraceNorm (tensorMapId T₋ ρ - tensorMapId T₊ ρ) ≤ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hp := tensorMapIdLM_isKrausCPTP (δ := Fin r)
    (symmetricTransposeDepolarizing_isKrausCPTP (d := d))
  have hm := tensorMapIdLM_isKrausCPTP (δ := Fin r)
    (antisymmetricTransposeDepolarizing_isKrausCPTP hd)
  have htPlus := (hp.trace_map ρ).trans htr
  have htMinus := (hm.trace_map ρ).trans htr
  exact ⟨rectangularTraceNorm_sub_le_two_of_density (hp.map_posSemidef hρ) (hm.map_posSemidef hρ)
      htPlus htMinus,
    rectangularTraceNorm_sub_le_two_of_density (hm.map_posSemidef hρ) (hp.map_posSemidef hρ)
      htMinus htPlus⟩

private theorem endpoint_weights (hd : 2 ≤ d) :
    0 ≤ p ∧ 0 ≤ 1 - p ∧ 2 * p = 1 + 1 / (d : ℝ) ∧
      2 * (1 - p) = 1 - 1 / (d : ℝ) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hz : (d : ℝ) ≠ 0 := by positivity
  have hp : 2 * p = 1 + 1 / (d : ℝ) := by
    unfold endpointWeight
    field_simp
  refine ⟨by unfold endpointWeight; positivity, ?_, hp, by linarith⟩
  rw [sub_nonneg, endpointWeight]
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

/-- Against the maximally mixed replacement, both endpoint upper bounds
hold on every bipartite density input, with any finite reference dimension. -/
theorem transposeDepolarizing_reference_replacement_upper (hd : 2 ≤ d) {r : ℕ}
    (ρ : BiMat d r) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    rectangularTraceNorm (tensorMapId T₊ ρ - tensorMapId D₀ ρ) ≤ 1 - 1 / (d : ℝ) ∧
    rectangularTraceNorm (tensorMapId T₋ ρ - tensorMapId D₀ ρ) ≤ 1 + 1 / (d : ℝ) := by
  obtain ⟨hp, hm, hp₂, hm₂⟩ := endpoint_weights hd
  obtain ⟨hplus, hminus⟩ := endpoint_reference_difference_le_two hd ρ hρ htr
  rw [tracePrepareMap_maximallyMixed_eq_transposeDepolarizing_combo hd, tensorMapId_combo]
  have ePlus : tensorMapId T₊ ρ - ((p : ℂ) • tensorMapId T₊ ρ +
      ((1 - p : ℝ) : ℂ) • tensorMapId T₋ ρ) =
        ((1 - p : ℝ) : ℂ) • (tensorMapId T₊ ρ - tensorMapId T₋ ρ) := by
    push_cast
    module
  have eMinus : tensorMapId T₋ ρ - ((p : ℂ) • tensorMapId T₊ ρ +
      ((1 - p : ℝ) : ℂ) • tensorMapId T₋ ρ) =
        (p : ℂ) • (tensorMapId T₋ ρ - tensorMapId T₊ ρ) := by
    push_cast
    module
  constructor
  · rw [ePlus, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm,
      ← hm₂, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hplus hm
  · rw [eMinus, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
      ← hp₂, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hminus hp

private def swapExpectation (A : BiMat d d) : ℝ :=
  (swapMatrix d * A).trace.re

private theorem swapExpectation_sub (A B : BiMat d d) :
    swapExpectation (A - B) = swapExpectation A - swapExpectation B := by
  simp [swapExpectation, mul_sub, trace_sub]

private theorem abs_swapExpectation_le_rectangularTraceNorm {A : BiMat d d}
    (hA : A.IsHermitian) : |swapExpectation A| ≤ rectangularTraceNorm A := by
  apply (Complex.abs_re_le_norm _).trans
  rw [trace_mul_comm]
  simpa only [hA.eq] using norm_trace_conjTranspose_mul_le_rectangularTraceNorm A
    (swapMatrix d) (l2_opNorm_unitary_le_one swapMatrix_mem_unitaryGroup)

private theorem swapExpectation_replacement_choi (σ : Mat d) (hσ : σ.trace = 1) :
    swapExpectation (ChoiRectangular.choiMatrix (tracePrepareMap (α := Fin d) σ)) =
      1 / (d : ℝ) := by
  rw [swapExpectation, choiMatrix_tracePrepareMap, Matrix.mul_smul, trace_smul,
    trace_swapMatrix_mul_kronecker, mul_one, hσ, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem choi_endpoint_density (T : Mat d →ₗ[ℂ] Mat d) (hd : 0 < d)
    (hT : IsKrausCPTP T) :
    (ChoiRectangular.choiMatrix T).PosSemidef ∧ (ChoiRectangular.choiMatrix T).trace = 1 := by
  have h := tensorMapIdLM_isKrausCPTP (δ := Fin d) hT
  exact ⟨h.map_posSemidef (posSemidef_vecMulVec_self_star (omegaVec d)),
    (h.trace_map _).trans (trace_omegaProj hd)⟩

private theorem swapExpectation_symmetric_choi (hd : 2 ≤ d) :
    swapExpectation (ChoiRectangular.choiMatrix T₊) = 1 := by
  have : NeZero d := ⟨by omega⟩
  have ht := (choi_endpoint_density T₊ (by omega)
    symmetricTransposeDepolarizing_isKrausCPTP).2
  have hmul : swapMatrix d * ChoiRectangular.choiMatrix T₊ =
      ChoiRectangular.choiMatrix T₊ := by
    rw [choiMatrix_symmetricTransposeDepolarizing, Matrix.mul_smul, mul_add, mul_one,
      swapMatrix_mul_self]
    congr 1
    exact add_comm _ _
  simp [swapExpectation, hmul, ht]

private theorem swapExpectation_antisymmetric_choi (hd : 2 ≤ d) :
    swapExpectation (ChoiRectangular.choiMatrix T₋) = -1 := by
  have : NeZero d := ⟨by omega⟩
  have h := swapExpectation_replacement_choi (d := d) maximallyMixedOn maximallyMixedOn_trace
  change swapExpectation (ChoiRectangular.choiMatrix D₀) = 1 / (d : ℝ) at h
  have e (a b : ℝ) (A B : BiMat d d) :
      swapExpectation ((a : ℂ) • A + (b : ℂ) • B) =
        a * swapExpectation A + b * swapExpectation B := by
    simp [swapExpectation, mul_add, trace_add, trace_smul]
  rw [tracePrepareMap_maximallyMixed_eq_transposeDepolarizing_combo hd,
    ChoiRectangular.choiMatrix_add, ChoiRectangular.choiMatrix_smul,
    ChoiRectangular.choiMatrix_smul, e, swapExpectation_symmetric_choi hd, mul_one] at h
  have h₀ : (1 - p : ℝ) ≠ 0 := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    unfold endpointWeight
    exact ne_of_gt (sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith)))
  apply (mul_left_cancel₀ h₀)
  obtain ⟨_, _, h₂, _⟩ := endpoint_weights hd
  linarith

/-- On the maximally entangled input, each endpoint is at least the
claimed distance from every replacement state, not just the mixed one. -/
theorem transposeDepolarizing_reference_replacement_lower (hd : 2 ≤ d)
    (σ : Mat d) (hσ : σ ∈ densityMatrices d) :
    1 - 1 / (d : ℝ) ≤ rectangularTraceNorm (tensorMapId T₊ (omegaProj d) -
      tensorMapId (tracePrepareMap (α := Fin d) σ) (omegaProj d)) ∧
    1 + 1 / (d : ℝ) ≤ rectangularTraceNorm (tensorMapId T₋ (omegaProj d) -
      tensorMapId (tracePrepareMap (α := Fin d) σ) (omegaProj d)) := by
  have : NeZero d := ⟨by omega⟩
  let C := ChoiRectangular.choiMatrix (tracePrepareMap (α := Fin d) σ)
  have hC : C.IsHermitian := by
    have hpos : C.PosSemidef := by
      change (ChoiRectangular.choiMatrix (tracePrepareMap (α := Fin d) σ)).PosSemidef
      rw [choiMatrix_tracePrepareMap, one_div]
      exact (hσ.1.kronecker PosSemidef.one).smul (by positivity)
    exact hpos.isHermitian
  have hσF := swapExpectation_replacement_choi σ hσ.2
  have hp := (choi_endpoint_density T₊ (by omega)
    symmetricTransposeDepolarizing_isKrausCPTP).1.isHermitian
  have hm := (choi_endpoint_density T₋ (by omega)
    (antisymmetricTransposeDepolarizing_isKrausCPTP hd)).1.isHermitian
  change _ ≤ rectangularTraceNorm (ChoiRectangular.choiMatrix T₊ - C) ∧
    _ ≤ rectangularTraceNorm (ChoiRectangular.choiMatrix T₋ - C)
  constructor
  · have h := abs_swapExpectation_le_rectangularTraceNorm (hp.sub hC)
    rw [swapExpectation_sub, swapExpectation_symmetric_choi hd, show swapExpectation C = _ from hσF]
      at h
    exact (le_abs_self _).trans h
  · have h := abs_swapExpectation_le_rectangularTraceNorm (hm.sub hC)
    rw [swapExpectation_sub, swapExpectation_antisymmetric_choi hd,
      show swapExpectation C = _ from hσF] at h
    linarith [(neg_le_abs (-1 - 1 / (d : ℝ))).trans h]

/-- A number is a reference-extended replacement bound if one replacement
state achieves that bound on all density inputs with any finite reference. -/
def IsReferenceReplacementBound (T : Mat d →ₗ[ℂ] Mat d) (c : ℝ) : Prop :=
  ∃ σ ∈ densityMatrices d, ∀ (r : ℕ) (ρ : BiMat d r), ρ.PosSemidef → ρ.trace = 1 →
    rectangularTraceNorm (tensorMapId T ρ - tensorMapId (tracePrepareMap (α := Fin d) σ) ρ) ≤ c

/-- The exact optimal replacement bounds, in trace-norm units. The lower
bound uses only a reference of dimension `d`; the upper bound works for
every finite reference. -/
theorem transposeDepolarizing_isLeast_referenceReplacementBound (hd : 2 ≤ d) :
    IsLeast {c | IsReferenceReplacementBound T₊ c} (1 - 1 / (d : ℝ)) ∧
    IsLeast {c | IsReferenceReplacementBound T₋ c} (1 + 1 / (d : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hD : maximallyMixedOn ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  have hpos := posSemidef_vecMulVec_self_star (omegaVec d)
  have htr := trace_omegaProj (d := d) (by omega)
  constructor
  · refine ⟨⟨maximallyMixedOn, hD, fun _ ρ hρ ht =>
      (transposeDepolarizing_reference_replacement_upper hd ρ hρ ht).1⟩, ?_⟩
    rintro c ⟨σ, hσ, hc⟩
    exact (transposeDepolarizing_reference_replacement_lower hd σ hσ).1.trans
      (hc d (omegaProj d) hpos htr)
  · refine ⟨⟨maximallyMixedOn, hD, fun _ ρ hρ ht =>
      (transposeDepolarizing_reference_replacement_upper hd ρ hρ ht).2⟩, ?_⟩
    rintro c ⟨σ, hσ, hc⟩
    exact (transposeDepolarizing_reference_replacement_lower hd σ hσ).2.trans
      (hc d (omegaProj d) hpos htr)

/-- There is no dimension-uniform bound on reference-extended replacement
that tends to zero with the ordinary trace-memory coefficient. The
symmetric endpoint alone already obstructs every such bound. -/
theorem not_exists_referenceReplacementBound_modulus :
    ¬ ∃ f : ℝ → ℝ, Tendsto f (𝓝 0) (𝓝 0) ∧
      ∀ d : ℕ, 2 ≤ d → IsReferenceReplacementBound (symmetricTransposeDepolarizing d)
        (f (traceMemoryCoefficient (symmetricTransposeDepolarizing d))) := by
  rintro ⟨f, hf, hbound⟩
  have hc : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have he := (hf.comp hc).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  let k := max n 2
  have hk : 2 ≤ k := le_max_right _ _
  have hsmall : f (((k : ℝ) + 1)⁻¹) < 1 / 2 := hn k (le_max_left _ _)
  have hlarge := (transposeDepolarizing_isLeast_referenceReplacementBound hk).1.2
    (hbound k hk)
  rw [traceMemoryCoefficient_symmetricTransposeDepolarizing hk] at hlarge
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : 1 / (k : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  linarith

end Matrix
