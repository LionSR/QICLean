/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order
public import QICLean.Analysis.TraceNorm.JordanSupport
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Optimization.SemidefiniteProgram

/-!
# Trace payoffs of independent effects

An effect is a matrix between zero and the identity in the positive-semidefinite
order. For a Hermitian matrix, the greatest trace payoff over effects is the
trace of the positive part. An effect is optimal exactly when it fixes the
positive part and kills the negative part, with no restriction on the kernel
besides being an effect. This is the optimization in the proof of Wolf's
quantum Neyman–Pearson theorem, Chapter 8, Equation (8.42).

For a finite family of Hermitian matrices with one independent effect per
matrix, the trace payoffs fill an interval. Its width is the sum of the
nuclear norms and its midpoint is half the total trace. In particular, a
single total trace-zero condition suffices for the greatest payoff to be half
the sum of the norms. Individual traces need not vanish.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The gap to the positive-part trace splits into a loss on the positive part
and the payoff against the negative part. -/
theorem IsHermitian.re_trace_posPart_sub_effect_eq {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (H⁺).trace.re - (E * H).trace.re =
      ((1 - E) * H⁺).trace.re + (E * H⁻).trace.re := by
  have h := congrArg (fun X : Matrix n n ℂ ↦ (E * X).trace.re)
    (CFC.posPart_sub_negPart H hH)
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
  linarith

/-- An effect cannot obtain more than the positive-part trace. -/
theorem IsHermitian.re_trace_effect_le_posPart {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    (E * H).trace.re ≤ (H⁺).trace.re := by
  rw [← sub_nonneg, hH.re_trace_posPart_sub_effect_eq]
  exact add_nonneg
    ((Matrix.le_iff.mp hE1).re_trace_mul_nonneg
      (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)))
    ((nonneg_iff_posSemidef.mp hE0).re_trace_mul_nonneg
      (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)))

/-- An optimal effect fixes the positive part and annihilates the negative
part, including when there is a nontrivial kernel. -/
theorem IsHermitian.re_trace_effect_eq_posPart_iff {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    (E * H).trace.re = (H⁺).trace.re ↔ E * H⁺ = H⁺ ∧ E * H⁻ = 0 := by
  have hQ : (1 - E).PosSemidef := Matrix.le_iff.mp hE1
  have hP := nonneg_iff_posSemidef.mp hE0
  have hp := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)
  have hn := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)
  have h₁ := hQ.re_trace_mul_nonneg hp
  have h₂ := hP.re_trace_mul_nonneg hn
  have hgap := hH.re_trace_posPart_sub_effect_eq (E := E)
  constructor
  · intro heq
    have hz₁ : ((1 - E) * H⁺).trace.re = 0 := by linarith
    have hz₂ : (E * H⁻).trace.re = 0 := by linarith
    have hzero := hQ.mul_eq_zero_of_re_trace_mul_eq_zero hp hz₁
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
    exact ⟨hzero.symm, hP.mul_eq_zero_of_re_trace_mul_eq_zero hn hz₂⟩
  · rintro ⟨hfix, hkill⟩
    rw [Matrix.sub_mul, Matrix.one_mul, hfix, sub_self, hkill, trace_zero,
      Complex.zero_re, add_zero] at hgap
    exact (sub_eq_zero.mp hgap).symm

/-- The positive support projection attains the single-effect trace payoff `tr H⁺`. -/
theorem IsHermitian.re_trace_posPartSupportProj_eq_posPart {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (hH.posPartSupportProj * H).trace.re = (H⁺).trace.re := by
  rw [hH.posPartSupportProj_mul_self]

/-- The single-effect trace payoff over `0 ≤ E ≤ 1` attains its greatest value `tr H⁺`
at the positive support projection. -/
theorem IsHermitian.isGreatest_re_trace_effect_posPart {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    IsGreatest ((fun E : Matrix n n ℂ ↦ (E * H).trace.re) '' Set.Icc 0 1) (H⁺).trace.re := by
  refine ⟨⟨hH.posPartSupportProj,
      ⟨nonneg_iff_posSemidef.mpr hH.posPartSupportProj_posSemidef, hH.posPartSupportProj_le_one⟩,
      hH.re_trace_posPartSupportProj_eq_posPart⟩, ?_⟩
  rintro _ ⟨E, ⟨hE0, hE1⟩, rfl⟩
  exact hH.re_trace_effect_le_posPart hE0 hE1

/-- The positive-part trace is half the nuclear norm plus half the trace. -/
theorem IsHermitian.re_trace_posPart_eq_half_traceNorm_add_trace {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (H⁺).trace.re = (H.traceNorm + H.trace.re) / 2 := by
  have h := congrArg (fun X : Matrix n n ℂ ↦ X.trace.re) (CFC.posPart_sub_negPart H hH)
  simp only [trace_sub, Complex.sub_re] at h
  rw [hH.traceNorm_eq_re_trace_posPart_add_negPart]
  linarith

/-- The attainable total trace payoffs of a finite family of independent
binary effects, one for each Hermitian block. -/
def traceEffectPayoffs (H : ι → Matrix n n ℂ) : Set ℝ :=
  {x | ∃ E : ι → Matrix n n ℂ, (∀ i, E i ∈ Set.Icc 0 1) ∧
    ∑ i, (E i * H i).trace.re = x}

/-- Joint attainment of the upper endpoint by positive support projections.
There is one binary effect per block, not a single POVM summing to one. -/
theorem isGreatest_sum_trace_effect {H : ι → Matrix n n ℂ}
    (hH : ∀ i, (H i).IsHermitian) :
    IsGreatest (traceEffectPayoffs H) (∑ i, ((H i)⁺).trace.re) := by
  constructor
  · refine ⟨fun i ↦ (hH i).posPartSupportProj, ?_, ?_⟩
    · exact fun i ↦ ⟨nonneg_iff_posSemidef.mpr (hH i).posPartSupportProj_posSemidef,
        (hH i).posPartSupportProj_le_one⟩
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [(hH i).posPartSupportProj_mul_self]
  · rintro x ⟨E, hE, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦ (hH i).re_trace_effect_le_posPart (hE i).1 (hE i).2

/-- A family reaches the greatest total payoff exactly when each effect is
optimal for its own block. The equality allows arbitrary effect values on
each kernel. -/
theorem sum_trace_effect_eq_sum_posPart_iff {H E : ι → Matrix n n ℂ}
    (hH : ∀ i, (H i).IsHermitian) (hE : ∀ i, E i ∈ Set.Icc 0 1) :
    (∑ i, (E i * H i).trace.re) = (∑ i, ((H i)⁺).trace.re) ↔
      ∀ i, E i * (H i)⁺ = (H i)⁺ ∧ E i * (H i)⁻ = 0 := by
  constructor
  · intro h i
    have hsum : (∑ j, (((H j)⁺).trace.re - (E j * H j).trace.re)) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    have hgap := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) ↦
        sub_nonneg.mpr ((hH j).re_trace_effect_le_posPart (hE j).1 (hE j).2))).mp
      hsum i (Finset.mem_univ i)
    exact ((hH i).re_trace_effect_eq_posPart_iff (hE i).1 (hE i).2).mp
      (sub_eq_zero.mp hgap).symm
  · intro h
    exact Finset.sum_congr rfl fun i _ ↦
      ((hH i).re_trace_effect_eq_posPart_iff (hE i).1 (hE i).2).mpr (h i)

/-- The upper endpoint for independent effects in terms of nuclear norms and
the sum of traces. This includes the case of vanishing total trace without
requiring each block to be traceless. -/
theorem isGreatest_sum_trace_effect_traceNorm {H : ι → Matrix n n ℂ}
    (hH : ∀ i, (H i).IsHermitian) :
    IsGreatest (traceEffectPayoffs H)
      (((∑ i, (H i).traceNorm) + ∑ i, (H i).trace.re) / 2) := by
  have heq : (∑ i, ((H i)⁺).trace.re) =
      (((∑ i, (H i).traceNorm) + ∑ i, (H i).trace.re) / 2) := by
    simp_rw [(fun i ↦ (hH i).re_trace_posPart_eq_half_traceNorm_add_trace),
      ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← heq]
  exact isGreatest_sum_trace_effect hH

/-- The least total payoff is attained by projections onto the negative
supports. This is the upper-endpoint theorem applied to the negated family. -/
theorem isLeast_sum_trace_effect {H : ι → Matrix n n ℂ}
    (hH : ∀ i, (H i).IsHermitian) :
    IsLeast (traceEffectPayoffs H) (-(∑ i, ((H i)⁻).trace.re)) := by
  have h := isGreatest_sum_trace_effect (fun i ↦ (hH i).neg)
  obtain ⟨⟨E, hE, hval⟩, hmax⟩ := h
  simp only [Matrix.mul_neg, trace_neg, Complex.neg_re, Finset.sum_neg_distrib,
    CFC.posPart_neg] at hval
  constructor
  · exact ⟨E, hE, by linarith⟩
  · rintro x ⟨P, hP, rfl⟩
    have hmem : -(∑ i, (P i * H i).trace.re) ∈ traceEffectPayoffs (fun i ↦ -H i) := by
      exact ⟨P, hP, by simp only [Matrix.mul_neg, trace_neg, Complex.neg_re,
        Finset.sum_neg_distrib]⟩
    have hb := hmax hmem
    simp only [CFC.posPart_neg] at hb
    linarith

/-- Effects can be mixed with shared real weights, so every interpolation
between two attainable trace payoffs is again attainable. -/
theorem convex_traceEffectPayoffs (H : ι → Matrix n n ℂ) :
    Convex ℝ (traceEffectPayoffs H) := by
  rintro x ⟨E, hE, rfl⟩ y ⟨P, hP, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a • E i + b • P i, ?_, ?_⟩
  · intro i
    refine ⟨add_nonneg (smul_nonneg ha (hE i).1) (smul_nonneg hb (hP i).1), ?_⟩
    calc
      a • E i + b • P i ≤ a • (1 : Matrix n n ℂ) + b • 1 :=
        add_le_add (smul_le_smul_of_nonneg_left (hE i).2 ha)
          (smul_le_smul_of_nonneg_left (hP i).2 hb)
      _ = 1 := by rw [← add_smul, hab, one_smul]
  · simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
      Complex.smul_re, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Every payoff between minus the total negative-part trace and the total
positive-part trace is realized by a family of effects. -/
theorem traceEffectPayoffs_eq_Icc_parts {H : ι → Matrix n n ℂ}
    (hH : ∀ i, (H i).IsHermitian) :
    traceEffectPayoffs H = Set.Icc (-(∑ i, ((H i)⁻).trace.re))
      (∑ i, ((H i)⁺).trace.re) := by
  have hlo := isLeast_sum_trace_effect hH
  have hhi := isGreatest_sum_trace_effect hH
  refine Set.Subset.antisymm (fun _ hx ↦ ⟨hlo.2 hx, hhi.2 hx⟩) ?_
  exact (convex_iff_ordConnected.mp (convex_traceEffectPayoffs H)).out hlo.1 hhi.1

/-- The interval of effect payoffs has midpoint half the total trace and
width the sum of nuclear norms. This applies to empty families as well. -/
theorem traceEffectPayoffs_eq_Icc_traceNorm {H : ι → Matrix n n ℂ}
    (hH : ∀ i, (H i).IsHermitian) :
    traceEffectPayoffs H =
      Set.Icc (((∑ i, (H i).trace.re) - ∑ i, (H i).traceNorm) / 2)
        (((∑ i, (H i).trace.re) + ∑ i, (H i).traceNorm) / 2) := by
  have hneg (i) : -((H i)⁻).trace.re =
      ((H i).trace.re - (H i).traceNorm) / 2 := by
    have hp := (hH i).re_trace_posPart_eq_half_traceNorm_add_trace
    have hn := (hH i).traceNorm_eq_re_trace_posPart_add_negPart
    linarith
  have hmin : -(∑ i, ((H i)⁻).trace.re) =
      (((∑ i, (H i).trace.re) - ∑ i, (H i).traceNorm) / 2) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ hneg i
  have hmax : (∑ i, ((H i)⁺).trace.re) =
      (((∑ i, (H i).trace.re) + ∑ i, (H i).traceNorm) / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(hH i).re_trace_posPart_eq_half_traceNorm_add_trace, add_comm]
  rw [traceEffectPayoffs_eq_Icc_parts hH, hmin, hmax]

end Matrix
