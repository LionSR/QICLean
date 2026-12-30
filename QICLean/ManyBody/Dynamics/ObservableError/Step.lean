/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.Generator
import QICLean.Analysis.Exponential.MatrixFilter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A sweep of Heisenberg conjugations

List order is the order in which the gates act on the observable. The
Schrödinger propagator is therefore a product with the first list element
on the left. The instantaneous generator is in the input frame. In the
comparison path, the errors act on an exactly evolved test operator.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalTerm

variable {V n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}

/-- Unitary of a single sweep, in observable order. -/
noncomputable def unitaryStep (l : List (LocalTerm 𝓡)) (t : ℝ) : Matrix n n ℂ :=
  (l.map fun p ↦ hermitianUnitaryPath p.op (-t)).prod

/-- Apply a list of Heisenberg evolutions starting with its head. -/
noncomputable def sweep : List (LocalTerm 𝓡) → ℝ → Matrix n n ℂ → Matrix n n ℂ
  | [], _, A => A
  | p :: l, t, A => sweep l t (heisenbergEvolution p.op t A)

@[simp] theorem sweep_zero (l : List (LocalTerm 𝓡)) (A : Matrix n n ℂ) : sweep l 0 A = A := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [sweep, heisenbergEvolution_zero, ih]

theorem sweep_sub (l : List (LocalTerm 𝓡)) (t : ℝ) (A B : Matrix n n ℂ) :
    sweep l t (A - B) = sweep l t A - sweep l t B := by
  induction l generalizing A B with
  | nil => rfl
  | cons p l ih => rw [sweep, heisenbergEvolution_sub, ih, sweep, sweep]

variable {l : List (LocalTerm 𝓡)} (hHerm : ∀ p ∈ l, p.op.IsHermitian)

include hHerm in
/-- A sweep is conjugation by the corresponding product. -/
theorem sweep_eq_conj (t : ℝ) (A : Matrix n n ℂ) :
    sweep l t A = (unitaryStep l t)ᴴ * A * unitaryStep l t := by
  induction l generalizing A with
  | nil => simp [sweep, unitaryStep]
  | cons p l ih =>
    have hp := hHerm p List.mem_cons_self
    rw [sweep, ih (fun q hq ↦ hHerm q (List.mem_cons_of_mem _ hq))]
    simp only [unitaryStep, List.map_cons, List.prod_cons, conjTranspose_mul,
      SpectralFilter.hermitianUnitaryPath_conjTranspose hp, neg_neg, heisenbergEvolution,
      mul_assoc]

include hHerm in
theorem norm_sweep (t : ℝ) (A : Matrix n n ℂ) : ‖sweep l t A‖ = ‖A‖ := by
  induction l generalizing A with
  | nil => rfl
  | cons p l ih =>
    rw [sweep, ih (fun q hq ↦ hHerm q (List.mem_cons_of_mem _ hq)),
      norm_heisenbergEvolution (hHerm p List.mem_cons_self)]

private theorem transport_generator (H G A : Matrix n n ℂ) (t : ℝ) :
    heisenbergEvolution H t ((H + heisenbergEvolution H (-t) G) * A -
        A * (H + heisenbergEvolution H (-t) G)) =
      heisenbergEvolution H t (H * A - A * H) +
        (G * heisenbergEvolution H t A - heisenbergEvolution H t A * G) := by
  rw [add_mul, mul_add, add_sub_add_comm]
  rw [heisenbergEvolution_add, heisenbergEvolution_sub H t (heisenbergEvolution _ _ _ * _),
    heisenbergEvolution_mul, heisenbergEvolution_mul H t A,
    ← heisenbergEvolution_time_add, add_neg_cancel, heisenbergEvolution_zero]

/-- Product rule in the input frame of the full sweep. No Hermiticity
assumption is needed. -/
theorem hasDerivAt_sweep (l : List (LocalTerm 𝓡)) {A : ℝ → Matrix n n ℂ}
    {A' : Matrix n n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ sweep l s (A s))
      (sweep l t (A' + Complex.I • (generator l t * A t - A t * generator l t))) t := by
  induction l generalizing A A' with
  | nil => simpa only [sweep, generator, zero_mul, mul_zero, sub_self, smul_zero, add_zero]
  | cons p l ih =>
    refine (ih (hasDerivAt_heisenbergEvolution_variable p.op hA)).congr_deriv ?_
    rw [sweep, generator]
    congr 1
    simp only [heisenbergEvolution_add, heisenbergEvolution_smul_right, transport_generator,
      smul_add, add_assoc]

private theorem exact_backward (H A : Matrix n n ℂ) (T s : ℝ) :
    HasDerivAt (fun r ↦ heisenbergEvolution H (T - r) A)
      (-(Complex.I • (H * heisenbergEvolution H (T - s) A -
        heisenbergEvolution H (T - s) A * H))) s := by
  have h := (hasDerivAt_heisenbergEvolution_commutator H A (T - s)).scomp s
    ((hasDerivAt_id' s).const_sub T)
  simpa only [Function.comp_def, neg_one_smul, heisenbergEvolution_smul_right,
    heisenbergEvolution_sub, heisenbergEvolution_mul,
    heisenbergEvolution_of_commute (Commute.refl H)] using h

/-- Varying a sweep and the exact evolution in opposite directions leaves
just a commutator with the error in the instantaneous generator. -/
theorem hasDerivAt_sweep_comparison (l : List (LocalTerm 𝓡)) (A : Matrix n n ℂ) (T s : ℝ) :
    let B := heisenbergEvolution (total l) (T - s) A
    let E := generator l s - total l
    HasDerivAt (fun r ↦ sweep l r (heisenbergEvolution (total l) (T - r) A))
      (sweep l s (Complex.I • (E * B - B * E))) s := by
  refine (hasDerivAt_sweep l (exact_backward (total l) A T s)).congr_deriv ?_
  congr 1
  simp only [sub_mul, mul_sub, smul_sub]
  abel

variable [DecidableEq V] [IsLocalNet 𝓡]

include hHerm in
/-- The error of a sweep against the identity, uniform in its length. -/
theorem norm_sweep_sub_self_le {S : Finset V} {A : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (t : ℝ) :
    ‖sweep l t A - A‖ ≤ 2 * ‖A‖ * |t| * cost l S := by
  induction l with
  | nil => simp [sweep]
  | cons p l ih =>
    have hp := hHerm p List.mem_cons_self
    have hl (q : LocalTerm 𝓡) (hq : q ∈ l) := hHerm q (List.mem_cons_of_mem _ hq)
    have hc := commBound_total [p] hA
    rw [total_cons, total_nil, add_zero, cost_cons, cost_nil, add_zero] at hc
    rw [sweep, cost_cons]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sweep l t A) _).trans ?_
    rw [← sweep_sub, norm_sweep hl]
    exact (add_le_add ((norm_heisenbergEvolution_sub_self_le hp A t).trans
      (mul_le_mul_of_nonneg_left hc (abs_nonneg _))) (ih hl)).trans_eq (by ring)

end ManyBody.LocalTerm
