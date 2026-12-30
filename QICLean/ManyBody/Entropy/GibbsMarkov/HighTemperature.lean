/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.MomentLimits
import QICLean.Analysis.Exponential.AnalyticTail
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Leading high-temperature coefficients of quantum conditional information

For a general Hamiltonian the quadratic coefficient measures precisely
the part missed by both marginals. Its vanishing is equivalent to a
split into supported summands. In that case the fourth-order law only
sees their centered commutator. Both statements are two-sided limits
in the inverse temperature for a fixed finite system.
-/

@[expose] public section

open Matrix Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D E S : Finset V} {H K : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem expect_neg (D : Finset V) (M : Op) :
    regionExpectation D (-M) = -regionExpectation D M :=
  map_neg (regionExpectationLM D) M

private theorem joint_neg (D E : Finset V) (M : Op) :
    jointFluctuation D E (-M) = -jointFluctuation D E M := by
  simp only [jointFluctuation, expect_neg]
  abel

private theorem centered_neg (D E : Finset V) (M : Op) :
    centeredCommutator D E (-M) = centeredCommutator D E M := by
  simp only [centeredCommutator, expect_neg]
  noncomm_ring

omit [∀ v, DecidableEq (X v)] in
private theorem real_norm_zero_iff (M : Op) :
    (Mᴴ * M).trace.re = 0 ↔ M = 0 := by
  classical
  refine ⟨fun h ↦ trace_conjTranspose_mul_self_eq_zero_iff.mp ?_, by rintro rfl; simp⟩
  rw [(posSemidef_conjTranspose_mul_self M).isHermitian.trace_eq_ofReal_re, h,
    Complex.ofReal_zero]

variable [∀ v, Nonempty (X v)] {A B C : Finset V}

omit [∀ v, Nonempty (X v)] in
private theorem tendsto_partition (H : Op) :
    Tendsto (fun t : ℝ ↦ (exp ((-t) • H)).trace.re) (𝓝[≠] 0)
      (𝓝 (Fintype.card (Config X) : ℝ)) := by
  let _ : NormedAlgebra ℚ (Matrix (Config X) (Config X) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Continuous (fun t : ℝ ↦ (exp ((-t) • H)).trace.re) :=
    Complex.continuous_re.comp (Continuous.matrix_trace (by fun_prop))
  simpa only [neg_zero, zero_smul, exp_zero, trace_one, Complex.natCast_re] using
    hc.continuousWithinAt (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto

variable (hp : IsTripartition A B C) (hH : H.IsHermitian)
include hp

/-- **Exact quadratic law for thermal conditional information.** This includes
mutual information as the case of an empty middle region. -/
theorem tendsto_gibbsState_mixedCMI_div_sq :
    Tendsto (fun β : ℝ ↦ mixedCMI (gibbsState β H) (gibbsState_isHermitian β hH)
        A B C / β ^ 2) (𝓝[≠] 0)
      (𝓝 (((jointFluctuation (A ∪ B) (B ∪ C) H) ^ 2).trace.re /
        (2 * Fintype.card (Config X)))) := by
  obtain ⟨W, hw, _, he⟩ := exists_exp_second_order (-H)
  have he' (t : ℝ) : exp ((-t) • H) = 1 + t • (-H + t • W t) := by
    rw [neg_smul, ← smul_neg, he]
  have h := tendsto_entropyDifference_div_sq
    (fun t : ℝ ↦ (hH.smul (IsSelfAdjoint.all (-t))).posDef_exp.posSemidef)
    he' (by fun_prop) (A ∪ B) (B ∪ C)
  simp only [zero_smul, add_zero, joint_neg, neg_sq] at h
  have hu := h.div (tendsto_partition H) (by positivity)
  rw [← div_div]
  exact hu.congr fun β ↦ by
    rw [Pi.div_apply, gibbsState_mixedCMI_eq_entropyDifference hp hH, div_right_comm]

/-- A vanishing quadratic coefficient detects exactly the absence of a
direct interaction between the outer regions, independently of the
chosen interaction presentation. -/
theorem tendsto_gibbsState_mixedCMI_div_sq_zero_iff :
    Tendsto (fun β : ℝ ↦ mixedCMI (gibbsState β H) (gibbsState_isHermitian β hH)
        A B C / β ^ 2) (𝓝[≠] 0) (𝓝 0) ↔
      ∃ L ∈ supportedOperators X (A ∪ B), ∃ R ∈ supportedOperators X (B ∪ C),
        H = L + R := by
  have hs := tendsto_gibbsState_mixedCMI_div_sq hp hH
  rw [← jointFluctuation_eq_zero_iff]
  constructor
  · intro h
    have he := tendsto_nhds_unique hs h
    rw [div_eq_zero_iff] at he
    rw [← real_norm_zero_iff, (isHermitian_jointFluctuation _ _ hH).eq, ← sq]
    exact he.resolve_right (by positivity)
  · intro h
    simpa [h] using hs

variable (h : jointFluctuation (A ∪ B) (B ∪ C) H = 0)
include h

/-- **Exact quartic law for every split Hamiltonian.** Only the terms
centered off the opposite region occur. The central field can be arbitrary. -/
theorem tendsto_gibbsState_mixedCMI_div_fourth :
    let K := centeredCommutator (A ∪ B) (B ∪ C) H
    Tendsto (fun β : ℝ ↦ mixedCMI (gibbsState β H) (gibbsState_isHermitian β hH)
        A B C / β ^ 4) (𝓝[≠] 0) (𝓝 ((Kᴴ * K).trace.re / (24 * Fintype.card (Config X)))) := by
  obtain ⟨W, hw, h0, he⟩ := exists_exp_second_order (-H)
  have he' (t : ℝ) : exp ((-t) • H) = 1 + t • (-H + t • W t) := by
    rw [neg_smul, ← smul_neg, he]
  have hs := tendsto_entropyDifference_div_fourth hH.neg
    (D := A ∪ B) (E := B ∪ C) (by rw [joint_neg, h, neg_zero])
    (fun t : ℝ ↦ (hH.smul (IsSelfAdjoint.all (-t))).posDef_exp.posSemidef) he' hw
  have hz (D E : Finset V) : jointMoment D E (0 : Op) 2 = 0 := by
    simp [jointMoment, regionExpectation_zero]
  rw [h0, sub_self, hz, zero_div, zero_add, centered_neg] at hs
  have hu := hs.div (tendsto_partition H) (by positivity)
  dsimp only
  rw [← div_div]
  exact hu.congr fun β ↦ by
    rw [Pi.div_apply, gibbsState_mixedCMI_eq_entropyDifference hp hH, div_right_comm]

/-- The fourth-order term vanishes exactly when the centered
interactions commute. -/
theorem tendsto_gibbsState_mixedCMI_div_fourth_zero_iff :
    Tendsto (fun β : ℝ ↦ mixedCMI (gibbsState β H) (gibbsState_isHermitian β hH)
        A B C / β ^ 4) (𝓝[≠] 0) (𝓝 0) ↔
      Commute (H - regionExpectation (B ∪ C) H) (H - regionExpectation (A ∪ B) H) := by
  have hs := tendsto_gibbsState_mixedCMI_div_fourth hp hH h
  change _ ↔ _ * _ = _ * _
  rw [← sub_eq_zero]
  change _ ↔ centeredCommutator (A ∪ B) (B ∪ C) H = 0
  constructor
  · intro ht
    have he := tendsto_nhds_unique hs ht
    rw [div_eq_zero_iff] at he
    exact (real_norm_zero_iff _).mp (he.resolve_right (by positivity))
  · intro ht
    simpa [ht] using hs

end ManyBody.GlobalMarkov
