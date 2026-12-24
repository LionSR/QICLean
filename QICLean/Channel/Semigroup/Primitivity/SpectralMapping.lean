/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import QICLean.Channel.Semigroup.Basic
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
import QICLean.Spectral.Eigenvalue.EigenspaceMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral mapping for exponential semigroups

This file supplies the reverse spectral information needed in Wolf Proposition
7.5.  Forward spectral mapping alone does not control the multiplicity of the
fixed eigenvalue of an exponential.

## Main results

* `exists_generator_eigenvalue_of_expSemigroup_hasEigenvalue`: every
  eigenvalue of `exp(tL)` is the exponential of an eigenvalue of `L`.
* `exists_nonzero_generator_eigenvalue_of_expSemigroup_fixed_not_generator_fixed`:
  a fixed vector of `exp(tL)` which does not belong to `ker L` produces a
  nonzero eigenvalue `μ` of `L` satisfying `exp(tμ) = 1`.

The second statement records the multiplicity information used in Wolf
Chapter 7, Proposition 7.5, lines 279--280.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator
open Matrix

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A common eigenvector of `L` and `exp(tL)` relates the two eigenvalues by the exponential. -/
private theorem exp_eq_of_apply_eq_smul {L : Mat →ₗ[ℂ] Mat} {t : ℝ} {μ ν : ℂ} {Y : Mat}
    (hY : Y ≠ 0) (hLY : L Y = μ • Y) (hEY : expSemigroup L t Y = ν • Y) :
    Complex.exp ((t : ℂ) * μ) = ν :=
  smul_left_injective ℂ hY ((expSemigroup_apply_eigenvector L Y μ hLY t).symm.trans hEY)

/-- **Reverse spectral mapping for eigenvalues.** Every eigenvalue `λ` of
`exp(tL)` is `exp(tμ)` for an eigenvalue `μ` of the generator `L`.

The `λ`-eigenspace of `exp(tL)` is invariant under `L`.  Restricting `L` to
that nonzero finite-dimensional space gives an eigenvector common to both
operators, and forward spectral mapping on this vector identifies `λ`. -/
theorem exists_generator_eigenvalue_of_expSemigroup_hasEigenvalue
    (L : Mat →ₗ[ℂ] Mat) (t : ℝ) (ν : ℂ)
    (hν : Module.End.HasEigenvalue (expSemigroup L t) ν) :
    ∃ μ : ℂ, Module.End.HasEigenvalue L μ ∧
      Complex.exp ((t : ℂ) * μ) = ν := by
  obtain ⟨X, hX⟩ := hν.exists_hasEigenvector
  obtain ⟨μ, Y, hY_ne, hqY, hLY⟩ :=
    Module.End.exists_eigenvector_mem_ker_of_commute L (expSemigroup L t - ν • 1)
      (((Commute.refl L).expSemigroup_right t).sub_right ((Commute.one_right L).smul_right ν))
      hX.2 (sub_eq_zero.2 hX.apply_eq_smul)
  exact ⟨μ, hasEigenvalue_of_eigenvector_eq L μ Y hLY hY_ne,
    exp_eq_of_apply_eq_smul hY_ne hLY (sub_eq_zero.1 hqY)⟩

/-- **Reverse fixed-space resonance.** Let `t ≠ 0`. If `X` is fixed by
`exp(tL)` but `L X ≠ 0`, then `L` has a nonzero eigenvalue `μ` satisfying
`exp(tμ) = 1`.

Write `P_t = ∫₀ᵗ exp(sL) ds`.  The factorization
`exp(tL)-1 = P_t L` places `L X` in `ker P_t`.  Since `P_t` commutes with `L`,
this kernel contains an eigenvector of `L`.  Its eigenvalue cannot vanish,
because `P_t` acts as multiplication by `t` on `ker L`. -/
theorem exists_nonzero_generator_eigenvalue_of_expSemigroup_fixed_not_generator_fixed
    (L : Mat →ₗ[ℂ] Mat) (t : ℝ) (ht : t ≠ 0) {X : Mat}
    (hX_fix : expSemigroup L t X = X) (hLX_ne : L X ≠ 0) :
    ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.HasEigenvalue L μ ∧
      Complex.exp ((t : ℂ) * μ) = 1 := by
  let P : MatrixCLM (Fin D) := ∫ s in (0 : ℝ)..t, expSemigroupCLM (endEquiv L) s
  have hfactor (Y : Mat) : expSemigroup L t Y - Y = P (L Y) := by
    have h := expSemigroupCLM_sub_one_eq_intervalIntegral_mul (endEquiv L) t
    rw [← expSemigroup_toCLM] at h
    exact DFunLike.congr_fun h Y
  have hLP : Commute L P.toLinearMap := LinearMap.ext fun Y ↦
    (DFunLike.congr_fun (intervalIntegral_expSemigroupCLM_mul_generator_comm (endEquiv L) t) Y).symm
  obtain ⟨μ, Y, hY_ne, hPY, hLY⟩ :=
    Module.End.exists_eigenvector_mem_ker_of_commute L P.toLinearMap hLP hLX_ne
      ((hfactor X).symm.trans (sub_eq_zero.2 hX_fix))
  refine ⟨μ, ?_, hasEigenvalue_of_eigenvector_eq L μ Y hLY hY_ne,
    exp_eq_of_apply_eq_smul hY_ne hLY ?_⟩
  · rintro rfl
    have hPY' : P Y = (t : ℂ) • Y := by
      have hfix (s : ℝ) : expSemigroupCLM (endEquiv L) s Y = Y := by
        rw [← expSemigroup_toCLM]
        exact (expSemigroup_apply_eigenvector L Y 0 hLY s).trans (by simp)
      refine (ContinuousLinearMap.intervalIntegral_apply
        ((expSemigroupCLM_continuous (endEquiv L)).intervalIntegrable 0 t) Y).trans ?_
      exact (intervalIntegral.integral_congr fun s _ ↦ hfix s).trans (by simp)
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 ht) hY_ne (hPY'.symm.trans hPY)
  · rw [one_smul]
    refine sub_eq_zero.1 ((hfactor Y).trans ?_)
    rw [hLY, map_smul]
    exact (congrArg (μ • ·) hPY).trans (smul_zero μ)

end -- noncomputable section
