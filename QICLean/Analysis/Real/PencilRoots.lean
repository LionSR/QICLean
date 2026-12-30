/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.ParameterRoots
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Twenty distinct real roots for the matrix pencil

Integer sign tests, with the coordinate multiplied by one hundred,
isolate a different real root in each of twenty open intervals.
The degree bound excludes any further root.
-/

@[expose] public section

open Polynomial

namespace MatrixPencil

open IntHorner

/-- Successive cutting points in hundredths. -/
def parameterCuts : Fin 21 → ℤ :=
  ![-600, -300, -100, -10, -5, 0, 7, 14, 21, 27, 38, 49, 70, 93, 97, 100, 104, 115, 200, 450, 500]

private def scaledEquation {R : Type*} [CommRing R] (x : R) : R :=
  (leading : R) * x ^ 20 - 100 * value x (scale 100 lowerTerms)

private theorem increasing : StrictMono parameterCuts := by
  rw [Fin.strictMono_iff_lt_succ]
  decide +kernel

private theorem sign_check :
    ∀ i : Fin 20, scaledEquation (parameterCuts i.castSucc) *
      scaledEquation (parameterCuts i.succ) < 0 := by decide +kernel

private theorem continuous_scaled : Continuous (scaledEquation (R := ℝ)) := by
  have hv : Continuous (fun z : ℝ => value z (scale 100 lowerTerms)) := by
    simpa only [eval_value_X] using
      (value (X : ℝ[X]) (scale 100 lowerTerms)).continuous
  exact (continuous_const.mul (continuous_id.pow 20)).sub (continuous_const.mul hv)

private theorem real_scaled (x : ℤ) : scaledEquation (x : ℝ) = (scaledEquation x : ℤ) := by
  have he := map_value (Int.castRingHom ℝ) x (scale 100 lowerTerms)
  simp only [Int.coe_castRingHom] at he
  simp only [scaledEquation, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, he,
    Int.cast_id]

private theorem parameter_of_scaled {s : ℝ} (hs : scaledEquation s = 0) :
    IsParameter (s / 100) := by
  have hv := value_scale 100 lowerTerms (s / 100)
  rw [Int.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
    show lowerTerms.length = 20 by decide] at hv
  rw [scaledEquation, sub_eq_zero, hv] at hs
  unfold IsParameter
  rw [div_pow, ← mul_div_assoc, div_eq_iff (by norm_num), hs, mul_comm]

/-- Each open interval has a solution of the parameter equation. -/
theorem exists_parameter_between (i : Fin 20) :
    ∃ t : ℝ, t ∈ Set.Ioo ((parameterCuts i.castSucc : ℝ) / 100)
      ((parameterCuts i.succ : ℝ) / 100) ∧ IsParameter t := by
  have hm : (parameterCuts i.castSucc : ℝ) < parameterCuts i.succ :=
    Int.cast_lt.mpr (increasing Fin.castSucc_lt_succ)
  have he : scaledEquation (parameterCuts i.castSucc : ℝ) *
      scaledEquation (parameterCuts i.succ : ℝ) < 0 := by
    rw [real_scaled, real_scaled, ← Int.cast_mul, Int.cast_lt_zero]
    exact sign_check i
  have hr : (0 : ℝ) ∈ scaledEquation ''
      Set.Ioo (parameterCuts i.castSucc : ℝ) (parameterCuts i.succ : ℝ) := by
    rcases (mul_neg_iff.mp he) with h | h
    · exact intermediate_value_Ioo' hm.le continuous_scaled.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hm.le continuous_scaled.continuousOn h
  obtain ⟨s, hs, hf⟩ := hr
  exact ⟨s / 100, ⟨div_lt_div_of_pos_right hs.1 (by norm_num),
    div_lt_div_of_pos_right hs.2 (by norm_num)⟩, parameter_of_scaled hf⟩

/-- Enumeration in increasing order, with disjoint rational isolating intervals. -/
theorem exists_real_parameters :
    ∃ t : Fin 20 → ℝ, StrictMono t ∧ (∀ i, IsParameter (t i)) ∧
      ∀ i, t i ∈ Set.Ioo ((parameterCuts i.castSucc : ℝ) / 100)
        ((parameterCuts i.succ : ℝ) / 100) := by
  choose t ht he using exists_parameter_between
  refine ⟨t, ?_, he, ht⟩
  intro i j hij
  have hl := increasing.monotone (show i.succ ≤ j.castSucc from hij)
  exact (ht i).2.trans_le ((div_le_div_of_nonneg_right (Int.cast_le.mpr hl)
    (by norm_num : (0 : ℝ) ≤ 100)).trans (ht j).1.le)

end MatrixPencil
