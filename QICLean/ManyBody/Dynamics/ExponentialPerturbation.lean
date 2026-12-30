/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.TruncatedEvolution
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Time integration of an exponential commutator bound

A comparison with an exponential derivative gives the exact integrated
factor `exp(c |t|) - 1` for signed times. In particular there is no
additional factor of time outside a linear propagation cone.
-/

@[expose] public section

open Matrix Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

private theorem exp_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : ∀ t, HasDerivAt f (f' t) t) {ε c : ℝ}
    (h : ∀ t, ‖f' t‖ ≤ ε * c * exp (c * |t|)) (t : ℝ) :
    ‖f t - f 0‖ ≤ ε * (exp (c * |t|) - 1) := by
  obtain ⟨a, ha, hat⟩ : ∃ a : ℝ, |a| = 1 ∧ a * |t| = t := by
    rcases le_total 0 t with ht | ht
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg ht]⟩
    exact ⟨-1, by simp, by rw [abs_of_nonpos ht]; ring⟩
  let g (x : ℝ) := f (a * x) - f 0
  have hg (x : ℝ) : HasDerivAt g (a • f' (a * x)) x := by
    refine (((hf (a * x)).scomp x ((hasDerivAt_id' x).const_mul a)).sub_const _).congr_deriv ?_
    simp
  have hB (x : ℝ) : HasDerivAt (fun z ↦ ε * (exp (c * z) - 1))
      (ε * c * exp (c * x)) x := by
    refine ((((hasDerivAt_id' x).const_mul c).exp.sub_const 1).const_mul ε).congr_deriv ?_
    ring
  suffices hb : ‖g |t|‖ ≤ ε * (exp (c * |t|) - 1) by simpa [g, hat] using hb
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg x).hasDerivWithinAt) (by simp [g]) hB ?_ (Set.right_mem_Icc.mpr (abs_nonneg t))
  intro x hx
  rw [norm_smul, Real.norm_eq_abs, ha, one_mul]
  simpa only [abs_mul, ha, one_mul, abs_of_nonneg hx.1] using h (a * x)

variable {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℂ}

/-- An exponentially growing perturbative commutator with prefactor
`εc` gives comparison error at most `ε (exp (c |t|) - 1)`. -/
theorem norm_heisenbergEvolution_sub_le_exp (hH : H.IsHermitian) (A : Matrix n n ℂ) {ε c : ℝ}
    (h : ∀ s : ℝ, ‖(K - H) * heisenbergEvolution K s A -
        heisenbergEvolution K s A * (K - H)‖ ≤ ε * c * exp (c * |s|)) (t : ℝ) :
    ‖heisenbergEvolution K t A - heisenbergEvolution H t A‖ ≤ ε * (exp (c * |t|) - 1) := by
  have hh := exp_comparison (hasDerivAt_relative_heisenberg H K A) (ε := ε) (c := c)
    (fun s ↦ by
      rw [norm_heisenbergEvolution hH, norm_smul, Complex.norm_I, one_mul]
      exact h s) t
  rw [neg_zero, heisenbergEvolution_zero, heisenbergEvolution_zero] at hh
  rw [← norm_heisenbergEvolution hH (-t), heisenbergEvolution_sub,
    ← heisenbergEvolution_time_add, neg_add_cancel, heisenbergEvolution_zero]
  exact hh

end ManyBody
