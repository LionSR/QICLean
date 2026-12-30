/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.ApproximateProjector
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Norm control by scalar expectations for normal matrices

A normal matrix attains its operator norm as the modulus of a single
expectation. This allows estimates for commuting observables without
choosing an entire simultaneous eigenbasis.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.L2Operator
open Module

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

local notation "T" => toEuclideanCLM (𝕜 := ℂ)

theorem exists_norm_inner_eq_of_normal [Nonempty n] (h : Commute A Aᴴ) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ‖⟪x, T A x⟫_ℂ‖ = ‖A‖ := by
  have : IsStarNormal A := ⟨h.symm⟩
  obtain ⟨z, hz, he⟩ := spectrum.exists_eNorm_eq_spectralRadius A
  rw [IsStarNormal.spectralRadius_eq_nnNorm] at he
  have hn : ‖z‖ = ‖A‖ := congrArg NNReal.toReal (ENNReal.coe_injective he)
  rw [← spectrum_mulVecLin, ← End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  let y := WithLp.toLp 2 v
  have hy : y ≠ 0 := by simpa [y] using hv.2
  have hay : T A y = z • y := by
    apply WithLp.ofLp_injective
    exact hv.apply_eq_smul
  let x := (‖y‖ : ℂ)⁻¹ • y
  have hx : ‖x‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hy
  have hax : T A x = z • x := by
    unfold x; rw [map_smul, hay, smul_comm]
  exact ⟨x, hx, by rw [hax, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]; simpa⟩

/-- The empty matrix case only requires nonnegativity of the majorant. -/
theorem norm_le_of_normal_of_inner (h : Commute A Aᴴ) {b : ℝ} (hb : 0 ≤ b)
    (hB : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ‖⟪x, T A x⟫_ℂ‖ ≤ b) :
    ‖A‖ ≤ b := by
  cases isEmpty_or_nonempty n with
  | inl hn => rwa [Subsingleton.elim A 0, norm_zero]
  | inr hn =>
    obtain ⟨x, hx, he⟩ := exists_norm_inner_eq_of_normal h
    exact he ▸ hB x hx

end Matrix
