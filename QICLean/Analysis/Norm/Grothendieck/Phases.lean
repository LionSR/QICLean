/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Tactic.FinCases

/-!
# Independent fourth roots of unity

Only the second and fourth moments of independent complex phases
are needed for the finite-dimensional noncommutative Grothendieck
inequality. Both follow by shifting one coordinate.
-/

@[expose] public section

open Finset Complex
open scoped ComplexConjugate

namespace Matrix.Grothendieck

variable {ι Ω : Type*} [Fintype Ω] [DecidableEq ι]

/-- Moment identities for independent fourth roots of unity, without
normalizing the sums by the cardinality of the sample space. -/
structure PhaseMoments (z : Ω → ι → ℂ) : Prop where
  second : ∀ i j, ∑ ω, conj (z ω i) * z ω j = if i = j then (Fintype.card Ω : ℂ) else 0
  fourth : ∀ i j k l, ∑ ω, conj (z ω i) * z ω j * (conj (z ω k) * z ω l) =
    if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card Ω : ℂ) else 0

/-- The same identities apply to the conjugates. -/
theorem PhaseMoments.star {z : Ω → ι → ℂ} (hz : PhaseMoments z) :
    PhaseMoments (fun ω i ↦ conj (z ω i)) where
  second i j := by
    simpa only [map_sum, map_mul, apply_ite (⇑(conj : ℂ →+* ℂ)), map_natCast, map_zero]
      using congrArg (conj : ℂ →+* ℂ) (hz.second i j)
  fourth i j k l := by
    simpa only [map_sum, map_mul, apply_ite (⇑(conj : ℂ →+* ℂ)), map_natCast, map_zero]
      using congrArg (conj : ℂ →+* ℂ) (hz.fourth i j k l)

/-- One independent fourth root of unity per coordinate. -/
noncomputable def phase (ω : ι → Fin 4) (i : ι) : ℂ := I ^ (ω i).val

omit [DecidableEq ι] in
private theorem cancel (ω : ι → Fin 4) (i : ι) : conj (phase ω i) * phase ω i = 1 := by
  unfold phase
  rw [map_pow, ← mul_pow, conj_I, neg_mul, I_mul_I, neg_neg, one_pow]

private def shift (i : ι) : (ι → Fin 4) ≃ (ι → Fin 4) :=
  Equiv.addRight (fun j ↦ if j = i then 1 else 0)

private theorem phase_shift (i : ι) (ω : ι → Fin 4) : phase (shift i ω) i = I * phase ω i := by
  simp only [phase, shift, Equiv.coe_addRight, Pi.add_apply, ite_true]
  generalize ω i = a
  fin_cases a <;> norm_num [pow_succ, ← mul_assoc, I_mul_I]

private theorem phase_shift_ne {i j : ι} (h : j ≠ i) (ω : ι → Fin 4) :
    phase (shift i ω) j = phase ω j := by simp [phase, shift, h]

variable [Fintype ι]

private theorem vanish {a : ℂ} (ha : a ≠ 1) (i : ι) (f : (ι → Fin 4) → ℂ)
    (hf : ∀ ω, f (shift i ω) = a * f ω) : ∑ ω, f ω = 0 := by
  have he := (shift i).sum_comp f
  simp_rw [hf, ← mul_sum] at he
  by_contra hn
  exact ha ((mul_eq_right₀ hn).mp he)

private theorem second (i j : ι) :
    ∑ ω, conj (phase ω i) * phase ω j =
      if i = j then (Fintype.card (ι → Fin 4) : ℂ) else 0 := by
  split
  · subst j
    simp [cancel]
  · rename_i h
    refine vanish (a := -I) (by intro he; simpa using congrArg Complex.re he) i _ fun ω ↦ ?_
    rw [phase_shift, map_mul, conj_I, phase_shift_ne (Ne.symm h), mul_assoc]

/-- Exact second and fourth moments on the finite phase space. -/
theorem phaseMoments : PhaseMoments (phase (ι := ι)) where
  second := second
  fourth i j k l := by
    by_cases hij : i = j
    · subst j
      simp only [cancel, one_mul]
      rw [second]
      simp only [true_and, or_iff_left_of_imp (show (i = l ∧ k = i) → k = l from
        fun h ↦ h.2.trans h.1)]
    by_cases hil : i = l
    · subst l
      have he (ω : ι → Fin 4) :
          conj (phase ω i) * phase ω j * (conj (phase ω k) * phase ω i) =
            conj (phase ω k) * phase ω j := by
        conv_rhs => rw [← one_mul (conj _ * _), ← cancel ω i]
        ring
      simp only [he, hij, false_and, false_or, true_and, second]
    simp only [hij, hil, false_and, or_self, ite_false]
    by_cases hki : k = i
    · subst k
      refine vanish (a := -1) (by norm_num) i _ fun ω ↦ ?_
      simp only [phase_shift, phase_shift_ne (Ne.symm hij), phase_shift_ne (Ne.symm hil),
        map_mul, conj_I]
      linear_combination (conj (phase ω i) ^ 2 * phase ω j * phase ω l) * I_mul_I
    refine vanish (a := -I) (by intro he; simpa using congrArg Complex.re he) i _ fun ω ↦ ?_
    rw [phase_shift, phase_shift_ne (Ne.symm hij), phase_shift_ne (Ne.symm hil), phase_shift_ne hki,
      map_mul, conj_I]
    simp only [mul_assoc]

end Matrix.Grothendieck
