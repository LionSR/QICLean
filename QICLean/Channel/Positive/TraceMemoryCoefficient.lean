/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, QICLean contributors
-/
module

public import QICLean.Channel.Positive.TraceNormContractionCoefficient
public import QICLean.Channel.Basic
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Channel.TraceNormContractivity
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Trace-memory coefficient

The trace-norm contraction coefficient is the least uniform bound on
traceless Hermitian inputs, and twice it is the diameter of the set of output
states. The same coefficient controls a composition of positive
trace-preserving maps.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*
(arXiv:2605.00157), Section 2.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {a b c : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-- The trace-memory coefficient: the supremum of trace-distance ratios for
distinct input states. It is zero when there is no such pair. -/
def traceMemoryCoefficient (T : Mat a →ₗ[ℂ] Mat b) : ℝ :=
  sSup (traceNormContractionRatios T)

private theorem traceNormContractionRatios_bddAbove (T : Mat a →ₗ[ℂ] Mat b) :
    BddAbove (traceNormContractionRatios T) := by
  refine ⟨(1 / 2 : ℝ) * sSup (orthogonalPureStateTraceNorms T), ?_⟩
  rintro r ⟨P, hP, Q, hQ, hne, rfl⟩
  exact traceNorm_map_sub_div_traceNorm_le_half_sSup_orthogonal T hP hQ hne

/-- The trace-memory coefficient is nonnegative, including when the ratio set
is empty. -/
theorem traceMemoryCoefficient_nonneg (T : Mat a →ₗ[ℂ] Mat b) :
    0 ≤ traceMemoryCoefficient T := by
  by_cases h : (traceNormContractionRatios T).Nonempty
  · obtain ⟨r, hr⟩ := h
    apply le_trans _ (le_csSup (traceNormContractionRatios_bddAbove T) hr)
    obtain ⟨P, _, Q, _, _, rfl⟩ := hr
    exact div_nonneg (traceNorm_nonneg _) (traceNorm_nonneg _)
  · rw [traceMemoryCoefficient, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

private theorem traceMemoryCoefficient_le_of_ratios (T : Mat a →ₗ[ℂ] Mat b)
    {k : ℝ} (hk : 0 ≤ k) (hle : ∀ r ∈ traceNormContractionRatios T, r ≤ k) :
    traceMemoryCoefficient T ≤ k := by
  by_cases h : (traceNormContractionRatios T).Nonempty
  · exact csSup_le h hle
  · rwa [traceMemoryCoefficient, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

/-- Every pair of density matrices obeys the trace-memory bound, with no
positivity assumption on the map. -/
theorem traceNorm_map_sub_le_traceMemoryCoefficient (T : Mat a →ₗ[ℂ] Mat b)
    {P Q : Mat a} (hP : P ∈ densityMatrices a) (hQ : Q ∈ densityMatrices a) :
    traceNorm (T P - T Q) ≤ traceMemoryCoefficient T * traceNorm (P - Q) := by
  by_cases h : P = Q
  · subst Q
    simp [traceNorm_zero]
  · have hpos := (traceNorm_pos_iff _).2 (sub_ne_zero.mpr h)
    apply (div_le_iff₀ hpos).1
    exact le_csSup (traceNormContractionRatios_bddAbove T) ⟨P, hP, Q, hQ, h, rfl⟩

/-- A nonnegative uniform bound on density pairs bounds the coefficient. -/
theorem traceMemoryCoefficient_le_of_density (T : Mat a →ₗ[ℂ] Mat b) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ P ∈ densityMatrices a, ∀ Q ∈ densityMatrices a,
      traceNorm (T P - T Q) ≤ k * traceNorm (P - Q)) :
    traceMemoryCoefficient T ≤ k := by
  apply traceMemoryCoefficient_le_of_ratios T hk
  rintro r ⟨P, hP, Q, hQ, hne, rfl⟩
  exact (div_le_iff₀ ((traceNorm_pos_iff _).2 (sub_ne_zero.mpr hne))).2 (h P hP Q hQ)

/-- A density matrix has unit trace norm. -/
theorem traceNorm_eq_one_of_density {P : Mat a} (hP : P ∈ densityMatrices a) :
    traceNorm P = 1 := by
  rw [traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg P (nonneg_iff_posSemidef.mpr hP.1), hP.2]
  rfl

/-- The subadditivity bound for a matrix difference. -/
theorem traceNorm_sub_le_add (A B : Mat a) :
    traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  have h := traceNorm_add_le A (-B)
  rw [← neg_one_smul ℂ B, traceNorm_smul, norm_neg, norm_one, one_mul] at h
  simpa only [sub_eq_add_neg, neg_one_smul] using h

/-- Two input states are at most two trace-norm units apart. -/
theorem traceNorm_sub_le_two_of_density {P Q : Mat a}
    (hP : P ∈ densityMatrices a) (hQ : Q ∈ densityMatrices a) :
    traceNorm (P - Q) ≤ 2 := by
  have h := traceDistance_le_one hP.1 hQ.1 hP.2 hQ.2
  rw [traceDistance_eq_traceNorm] at h
  linarith

/-- Jordan normalization extends the same coefficient to every traceless
Hermitian matrix, without any loss in the bound. -/
theorem traceNorm_map_le_traceMemoryCoefficient (T : Mat a →ₗ[ℂ] Mat b)
    {H : Mat a} (hH : H.IsHermitian) (htr : H.trace = 0) :
    traceNorm (T H) ≤ traceMemoryCoefficient T * traceNorm H := by
  by_cases hne : H = 0
  · simp [hne, traceNorm_zero]
  · obtain ⟨t, ht, P, Q, hP, hPtr, hQ, hQtr, _, hscale, hnorm⟩ :=
      exists_orthogonal_density_jordan_normalization hH htr hne
    have hbound := (traceNorm_map_sub_le_traceMemoryCoefficient T ⟨hP, hPtr⟩ ⟨hQ, hQtr⟩).trans
      (mul_le_mul_of_nonneg_left (traceNorm_sub_le_two_of_density ⟨hP, hPtr⟩ ⟨hQ, hQtr⟩)
        (traceMemoryCoefficient_nonneg T))
    rw [hnorm, hscale, map_smul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      map_sub]
    calc
      _ ≤ t * (traceMemoryCoefficient T * 2) := mul_le_mul_of_nonneg_left hbound ht.le
      _ = _ := by ring

/-- The state-pair coefficient is the least uniform bound on the traceless
Hermitian subspace among nonnegative real constants. -/
theorem traceMemoryCoefficient_isLeast (T : Mat a →ₗ[ℂ] Mat b) :
    IsLeast {k : ℝ | 0 ≤ k ∧ ∀ H : Mat a, H.IsHermitian → H.trace = 0 →
      traceNorm (T H) ≤ k * traceNorm H} (traceMemoryCoefficient T) := by
  refine ⟨⟨traceMemoryCoefficient_nonneg T, ?_⟩, ?_⟩
  · intro H hH htr
    exact traceNorm_map_le_traceMemoryCoefficient T hH htr
  · rintro k ⟨hk, h⟩
    apply traceMemoryCoefficient_le_of_density T hk
    intro P hP Q hQ
    rw [← map_sub]
    apply h (P - Q) (hP.1.isHermitian.sub hQ.1.isHermitian)
    rw [trace_sub, hP.2, hQ.2, sub_self]

/-- Trace-norm values on all differences of output states. No distinctness
restriction is imposed, so the set contains zero when an input state exists. -/
def outputStateTraceNorms (T : Mat a →ₗ[ℂ] Mat b) : Set ℝ :=
  {v | ∃ P ∈ densityMatrices a, ∃ Q ∈ densityMatrices a, v = traceNorm (T P - T Q)}

/-- Every output pair is at most twice the trace-memory coefficient apart. -/
theorem traceNorm_map_sub_le_two_mul_traceMemoryCoefficient (T : Mat a →ₗ[ℂ] Mat b)
    {P Q : Mat a} (hP : P ∈ densityMatrices a) (hQ : Q ∈ densityMatrices a) :
    traceNorm (T P - T Q) ≤ 2 * traceMemoryCoefficient T := by
  rw [mul_comm]
  exact (traceNorm_map_sub_le_traceMemoryCoefficient T hP hQ).trans
    (mul_le_mul_of_nonneg_left (traceNorm_sub_le_two_of_density hP hQ)
      (traceMemoryCoefficient_nonneg T))

/-- The output trace diameter is exactly twice the trace-memory coefficient
(Pathirana, Proposition 2.2). -/
theorem sSup_outputStateTraceNorms (T : Mat a →ₗ[ℂ] Mat b) :
    sSup (outputStateTraceNorms T) = 2 * traceMemoryCoefficient T := by
  let V := outputStateTraceNorms T
  have hb (v : ℝ) (hv : v ∈ V) : v ≤ 2 * traceMemoryCoefficient T := by
    obtain ⟨P, hP, Q, hQ, rfl⟩ := hv
    exact traceNorm_map_sub_le_two_mul_traceMemoryCoefficient T hP hQ
  have hv₀ : 0 ≤ sSup V := by
    by_cases hV : V.Nonempty
    · obtain ⟨v, hv⟩ := hV
      apply le_trans _ (le_csSup ⟨_, hb⟩ hv)
      obtain ⟨P, _, Q, _, rfl⟩ := hv
      exact traceNorm_nonneg _
    · rw [Set.not_nonempty_iff_eq_empty.mp hV, Real.sSup_empty]
  apply le_antisymm
  · by_cases hV : V.Nonempty
    · exact csSup_le hV hb
    · rw [show outputStateTraceNorms T = V from rfl, Set.not_nonempty_iff_eq_empty.mp hV,
        Real.sSup_empty]
      exact mul_nonneg (by norm_num) (traceMemoryCoefficient_nonneg T)
  · rw [traceMemoryCoefficient, traceNorm_contraction_coefficient_eq_half_sSup_orthogonal,
      ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    by_cases hO : (orthogonalPureStateTraceNorms T).Nonempty
    · apply csSup_le hO
      rintro v ⟨ψ, φ, hψ, hφ, _, rfl⟩
      apply le_csSup (show BddAbove V from ⟨_, hb⟩)
      exact ⟨_, pureStateProj_mem_densityMatrices hψ, _, pureStateProj_mem_densityMatrices hφ,
        congrArg traceNorm (T.map_sub _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hO, Real.sSup_empty]
      exact hv₀

/-- A positive trace-preserving matrix map cannot increase trace distance. -/
theorem traceMemoryCoefficient_le_one {T : Mat a →ₗ[ℂ] Mat b}
    (hpos : IsPositiveMap T) (htr : IsTracePreservingMap T) :
    traceMemoryCoefficient T ≤ 1 := by
  apply traceMemoryCoefficient_le_of_density T zero_le_one
  intro P hP Q hQ
  rw [one_mul]
  exact traceNorm_map_sub_map_le_of_positive_of_tracePreserving hpos htr hP.1 hQ.1 hP.2 hQ.2

/-- Composition multiplies the available trace-memory bounds, including
rectangular input/output dimensions. The inner map must take density matrices
to density matrices; the outer map may be an arbitrary complex-linear map. -/
theorem traceMemoryCoefficient_comp_le (T : Mat b →ₗ[ℂ] Mat c)
    (S : Mat a →ₗ[ℂ] Mat b) (hS : Set.MapsTo S (densityMatrices a) (densityMatrices b)) :
    traceMemoryCoefficient (T.comp S) ≤ traceMemoryCoefficient T * traceMemoryCoefficient S := by
  apply traceMemoryCoefficient_le_of_density _
    (mul_nonneg (traceMemoryCoefficient_nonneg T) (traceMemoryCoefficient_nonneg S))
  intro P hP Q hQ
  simp only [LinearMap.comp_apply]
  calc
    _ ≤ traceMemoryCoefficient T * traceNorm (S P - S Q) :=
      traceNorm_map_sub_le_traceMemoryCoefficient T (hS hP) (hS hQ)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (traceNorm_map_sub_le_traceMemoryCoefficient S hP hQ)
        (traceMemoryCoefficient_nonneg T)

/-- Iteration multiplies trace-memory coefficients without taking a root
or assuming strict contraction. -/
theorem traceMemoryCoefficient_pow_le (T : Module.End ℂ (Mat a))
    (hT : Set.MapsTo T (densityMatrices a) (densityMatrices a)) (n : ℕ) :
    traceMemoryCoefficient (T ^ n) ≤ traceMemoryCoefficient T ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    apply traceMemoryCoefficient_le_of_density _ zero_le_one
    intro P hP Q hQ
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change traceMemoryCoefficient ((T ^ n).comp T) ≤ _
    exact (traceMemoryCoefficient_comp_le _ T hT).trans
      (mul_le_mul_of_nonneg_right ih (traceMemoryCoefficient_nonneg T))

/-- The state-pair coefficient of a finite list product is bounded by the
product of the individual coefficients. -/
theorem traceMemoryCoefficient_list_prod_le (L : List (Module.End ℂ (Mat a)))
    (hL : ∀ T ∈ L, Set.MapsTo T (densityMatrices a) (densityMatrices a)) :
    traceMemoryCoefficient L.prod ≤ (L.map traceMemoryCoefficient).prod := by
  have maps_prod (R : List (Module.End ℂ (Mat a)))
      (hR : ∀ T ∈ R, Set.MapsTo T (densityMatrices a) (densityMatrices a)) :
      Set.MapsTo R.prod (densityMatrices a) (densityMatrices a) := by
    induction R with
    | nil =>
      intro P hP
      simpa using hP
    | cons T R ih =>
      have hT := hR T (by simp)
      have htail := ih (fun S hS => hR S (by simp [hS]))
      intro P hP
      rw [List.prod_cons, mul_apply_eq_comp]
      exact hT (htail hP)
  induction L with
  | nil =>
    simpa using traceMemoryCoefficient_pow_le (LinearMap.id : Module.End ℂ (Mat a))
      (fun _ hx => hx) 0
  | cons T L ih =>
    have htail : ∀ S ∈ L, Set.MapsTo S (densityMatrices a) (densityMatrices a) :=
      fun S hS => hL S (by simp [hS])
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    change traceMemoryCoefficient (T.comp L.prod) ≤ _
    exact (traceMemoryCoefficient_comp_le T L.prod (maps_prod L htail)).trans
      (mul_le_mul_of_nonneg_left (ih htail) (traceMemoryCoefficient_nonneg T))

end Matrix
