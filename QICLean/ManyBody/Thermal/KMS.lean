/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basis

/-!
# The KMS condition for finite systems

The Heisenberg evolution `τ_z(B) = e^{izH} B e^{-izH}` of a matrix extends to complex times `z`.
The Gibbs state `ρ` at inverse temperature `β` satisfies `tr(ρ A τ_{iβ}(B)) = tr(ρ B A)` for all
`A` and `B`, and it is the only matrix of trace one with this property.

## Main results

* `ManyBody.trace_gibbsState_mul_kms`: the Gibbs state satisfies the KMS condition.
* `ManyBody.exists_differentiable_kms`: the condition at real times, through an entire function.
* `ManyBody.eq_gibbsState_of_kms`: a matrix of trace one with the KMS condition is the Gibbs state.

## References

* R. Haag, N. M. Hugenholtz, M. Winnink, *On the equilibrium states in quantum statistical
  mechanics*, Commun. Math. Phys. 5 (1967).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open ManyBody.GlobalMarkov

namespace ManyBody

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem exp_smul_mul_exp_smul (H : Matrix α α ℂ) (z w : ℂ) :
    NormedSpace.exp (z • H) * NormedSpace.exp (w • H) = NormedSpace.exp ((z + w) • H) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left z).smul_right w)]

private theorem exp_smul_mul_exp_neg_smul (H : Matrix α α ℂ) (β : ℝ) :
    NormedSpace.exp (β • H) * NormedSpace.exp (-β • H) = 1 := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, exp_smul_mul_exp_smul, Complex.ofReal_neg,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- **The KMS condition.** The Gibbs state `ρ` of `H` at inverse temperature `β` satisfies
`tr(ρ A (e^{-βH} B e^{βH})) = tr(ρ B A)` for all matrices `A` and `B`. The matrix
`e^{-βH} B e^{βH}` is the Heisenberg evolution of `B` at the complex time `iβ`. -/
theorem trace_gibbsState_mul_kms (β : ℝ) (H A B : Matrix α α ℂ) :
    (gibbsState β H * (A * (NormedSpace.exp (-β • H) * B * NormedSpace.exp (β • H)))).trace =
      (gibbsState β H * (B * A)).trace := by
  dsimp only [gibbsState]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  calc _ = (NormedSpace.exp (β • H) * NormedSpace.exp (-β • H) *
        (A * NormedSpace.exp (-β • H) * B)).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [exp_smul_mul_exp_neg_smul, Matrix.one_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
          Matrix.mul_assoc]

/-- **The KMS condition at real times.** For the Gibbs state `ρ` of `H` at inverse temperature `β`
and matrices `A` and `B` there is an entire function `F` with `F(t) = tr(ρ A τ_t(B))` and
`F(t + iβ) = tr(ρ τ_t(B) A)` for every real `t`, where `τ_t` is the Heisenberg evolution. -/
theorem exists_differentiable_kms (β : ℝ) (H A B : Matrix α α ℂ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ t : ℝ, F t = (gibbsState β H * (A * heisenbergEvolution H t B)).trace) ∧
      ∀ t : ℝ, F (t + β * Complex.I) =
        (gibbsState β H * (heisenbergEvolution H t B * A)).trace := by
  have hd (c : ℂ) : Differentiable ℂ fun z : ℂ ↦ NormedSpace.exp ((c * z) • H) := by
    have h1 : Differentiable ℂ fun z : ℂ ↦ NormedSpace.exp (z • H) := fun z ↦
      (hasDerivAt_exp_smul_const H z).differentiableAt
    exact h1.comp (differentiable_id.const_mul c)
  refine ⟨fun z ↦ (gibbsState β H * (A * (NormedSpace.exp ((Complex.I * z) • H) * B *
    NormedSpace.exp ((-Complex.I * z) • H)))).trace, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (Matrix.traceLinearMap α ℂ ℂ).toContinuousLinearMap.differentiable.comp
      ((((hd _).mul_const B).mul (hd _)).const_mul A |>.const_mul _)
  · have e1 : (Complex.I * t) • H = t • (Complex.I • H) := by
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    have e2 : (-Complex.I * t) • H = (-t) • (Complex.I • H) := by
      rw [← Complex.coe_smul, smul_smul, Complex.ofReal_neg, neg_mul_comm, mul_comm]
    simp only [heisenbergEvolution_def, e1, e2]
  · rw [← trace_gibbsState_mul_kms, heisenbergEvolution_def]
    have e1 : NormedSpace.exp ((Complex.I * (t + β * Complex.I)) • H) =
        NormedSpace.exp (-β • H) * NormedSpace.exp (t • (Complex.I • H)) := by
      rw [← Complex.coe_smul (-β), ← Complex.coe_smul t, smul_smul, exp_smul_mul_exp_smul]
      congr 2
      push_cast
      linear_combination (β : ℂ) * Complex.I_mul_I
    have e2 : NormedSpace.exp ((-Complex.I * (t + β * Complex.I)) • H) =
        NormedSpace.exp ((-t) • (Complex.I • H)) * NormedSpace.exp (β • H) := by
      rw [← Complex.coe_smul β, ← Complex.coe_smul (-t), smul_smul, exp_smul_mul_exp_smul]
      congr 2
      push_cast
      linear_combination -(β : ℂ) * Complex.I_mul_I
    simp only [e1, e2, Matrix.mul_assoc]

/-- **The KMS condition determines the state.** A matrix `ρ` of trace one with
`tr(ρ A (e^{-βH} B e^{βH})) = tr(ρ B A)` for all `A` and `B` is the Gibbs state of the Hermitian
matrix `H` at inverse temperature `β`. -/
theorem eq_gibbsState_of_kms {β : ℝ} {H ρ : Matrix α α ℂ} (hH : H.IsHermitian) (hρ : ρ.trace = 1)
    (h : ∀ A B : Matrix α α ℂ,
      (ρ * (A * (NormedSpace.exp (-β • H) * B * NormedSpace.exp (β • H)))).trace =
        (ρ * (B * A)).trace) :
    ρ = gibbsState β H := by
  have hne : Nonempty α := by
    by_contra hα
    rw [not_nonempty_iff] at hα
    simp [Matrix.trace] at hρ
  have h1 : NormedSpace.exp (β • H) * NormedSpace.exp (-β • H) = 1 :=
    exp_smul_mul_exp_neg_smul H β
  have h2 := mul_eq_one_comm.1 h1
  have key (B : Matrix α α ℂ) :
      NormedSpace.exp (-β • H) * B * NormedSpace.exp (β • H) * ρ = ρ * B := by
    refine Matrix.ext_iff_trace_mul_left.2 fun A ↦ ?_
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, h, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hcomm (B : Matrix α α ℂ) :
      B * (NormedSpace.exp (β • H) * ρ) = NormedSpace.exp (β • H) * ρ * B := by
    rw [Matrix.mul_assoc _ ρ B, ← key B]
    simp only [← Matrix.mul_assoc]
    rw [h1, Matrix.one_mul]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := NormedSpace.exp (β • H) * ρ) fun i j _ ↦ hcomm _
  have hρc : ρ = c • NormedSpace.exp (-β • H) := by
    calc ρ = NormedSpace.exp (-β • H) * (NormedSpace.exp (β • H) * ρ) := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = _ := by rw [← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
          Matrix.mul_one]
  have hg := gibbsState_trace β hH
  dsimp only [gibbsState] at hg ⊢
  rw [Matrix.trace_smul, Complex.real_smul] at hg
  rw [hρc, Matrix.trace_smul, smul_eq_mul] at hρ
  have hZ : (NormedSpace.exp (-β • H)).trace ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hρ
    exact zero_ne_one hρ
  rw [hρc, mul_right_cancel₀ hZ (hρ.trans hg.symm), Complex.coe_smul]

end ManyBody
