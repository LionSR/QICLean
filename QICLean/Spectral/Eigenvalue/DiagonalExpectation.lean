/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Expectations and scalar shifts in a unitary diagonalization

A density matrix defines a probability distribution on the diagonal entries of an operator in
an eigenbasis. Every such distribution already comes from a pure state, by taking square
roots of its weights. We prove both statements directly, without choosing an ordering of
eigenvalues or assuming a nondegenerate spectrum.

The scalar-shift operator norm in the same basis is the maximum distance between a diagonal
entry and the scalar. Thus optimal scalar approximation is the smallest enclosing disk
problem for the finite spectrum; the unique optimal scalar of an arbitrary matrix is
`Matrix.existsUnique_min_l2_opNorm_sub_scalar`.

The spectral reduction for unitary discrimination is described in
[Watrous, *The Theory of Quantum Information*, Theorem 3.57][Watrous2018TheoryQuantumInformation].
-/

@[expose] public section

namespace Matrix

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_mul_star_eq_one (U : unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
  (Unitary.mem_iff.mp U.property).2

private lemma unitary_star_mul_eq_one (U : unitaryGroup ι ℂ) :
    star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
  (Unitary.mem_iff.mp U.property).1

private lemma trace_star_mul_unitary_mul (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    (star (U : Matrix ι ι ℂ) * ρ * U).trace = ρ.trace := by
  rw [trace_mul_cycle, unitary_mul_star_eq_one, one_mul]

private lemma trace_conj_diagonal_mul (U : unitaryGroup ι ℂ) (ev : ι → ℂ) (ρ : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * diagonal ev * star (U : Matrix ι ι ℂ) * ρ).trace =
      ∑ i, ev i * (star (U : Matrix ι ι ℂ) * ρ * U) i i := by
  rw [mul_assoc (U : Matrix ι ι ℂ) (diagonal ev) _, mul_assoc,
    trace_mul_comm (U : Matrix ι ι ℂ)]
  rw [mul_assoc (diagonal ev * star (U : Matrix ι ι ℂ)), mul_assoc (diagonal ev),
    ← mul_assoc (star (U : Matrix ι ι ℂ))]
  simp [trace, diag, diagonal_mul]

/-- A trace-one positive semidefinite matrix has nonnegative eigenbasis weights of sum one.
The statement keeps the weights indexed by the chosen basis, even for repeated entries. -/
theorem diagonalWeights_unitary_conjugate (U : unitaryGroup ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ i, 0 ≤ ((star (U : Matrix ι ι ℂ) * ρ * U) i i).re) ∧
      ∑ i, ((star (U : Matrix ι ι ℂ) * ρ * U) i i).re = 1 := by
  have hB : (star (U : Matrix ι ι ℂ) * ρ * U).PosSemidef := by
    simpa [star_eq_conjTranspose] using hρ.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
  refine ⟨fun i => (RCLike.nonneg_iff.mp (hB.diag_nonneg (i := i))).1, ?_⟩
  have h := congrArg Complex.re ((trace_star_mul_unitary_mul U ρ).trans htr)
  simpa [trace, diag, Complex.re_sum] using h

/-- The trace pairing of a unitarily diagonalized matrix with a density operator is the
probability average determined by the diagonal of the state in that basis. -/
theorem trace_mul_eq_sum_diagonalWeights_of_unitary (U : unitaryGroup ι ℂ)
    (ev : ι → ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ((U : Matrix ι ι ℂ) * diagonal ev * star (U : Matrix ι ι ℂ) * ρ).trace =
      ∑ i, (((star (U : Matrix ι ι ℂ) * ρ * U) i i).re : ℂ) * ev i := by
  rw [trace_conj_diagonal_mul]
  have hB : (star (U : Matrix ι ι ℂ) * ρ * U).PosSemidef := by
    simpa [star_eq_conjTranspose] using hρ.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (ev i)]
  congr 1
  apply Complex.ext
  · simp
  · have hi := (RCLike.nonneg_iff.mp (hB.diag_nonneg (i := i))).2
    simpa using hi

private lemma star_dotProduct_mulVec_unitary (U : unitaryGroup ι ℂ) (v w : ι → ℂ) :
    star ((U : Matrix ι ι ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    unitary_star_mul_eq_one, one_mulVec]

/-- Every probability distribution in a chosen unitary basis is realized by one unit
vector in that basis, including distributions with zero weights. -/
theorem exists_unit_vector_with_unitary_diagonalWeights (U : unitaryGroup ι ℂ)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧
      ∀ i, (star (U : Matrix ι ι ℂ) * vecMulVec v (star v) * U) i i = (p i : ℂ) := by
  let w : ι → ℂ := fun i => (Real.sqrt (p i) : ℂ)
  have hw (i : ι) : star (w i) * w i = (p i : ℂ) := by
    simp [w, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  have huw : star w ⬝ᵥ w = 1 := by
    simp only [dotProduct, Pi.star_apply, hw]
    exact_mod_cast hs
  refine ⟨(U : Matrix ι ι ℂ) *ᵥ w, by rw [star_dotProduct_mulVec_unitary, huw], fun i => ?_⟩
  rw [mul_vecMulVec, mulVec_mulVec, unitary_star_mul_eq_one, one_mulVec,
    vecMulVec_mul, star_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
    unitary_star_mul_eq_one, vecMul_one, vecMulVec_apply]
  exact (mul_comm _ _).trans (hw i)

/-- The set of trace pairings with density matrices is exactly the set of probability
averages of the entries in a unitary diagonalization. -/
theorem exists_density_trace_mul_eq_iff_exists_diagonalAverage (U : unitaryGroup ι ℂ)
    (ev : ι → ℂ) (z : ℂ) :
    (∃ ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ((U : Matrix ι ι ℂ) * diagonal ev * star (U : Matrix ι ι ℂ) * ρ).trace = z) ↔
      ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∑ i, (p i : ℂ) * ev i = z := by
  constructor
  · rintro ⟨ρ, hρ, htr, hz⟩
    obtain ⟨hp, hs⟩ := diagonalWeights_unitary_conjugate U hρ htr
    exact ⟨_, hp, hs, (trace_mul_eq_sum_diagonalWeights_of_unitary U ev hρ).symm.trans hz⟩
  · rintro ⟨p, hp, hs, hz⟩
    obtain ⟨v, hv, hdiag⟩ := exists_unit_vector_with_unitary_diagonalWeights U hp hs
    refine ⟨vecMulVec v (star v), posSemidef_vecMulVec_self_star v, ?_, ?_⟩
    · rwa [trace_vecMulVec, dotProduct_comm]
    · simpa only [trace_conj_diagonal_mul, hdiag, mul_comm (ev _)] using hz

/-- Unit-vector expectations have the same set of values as the density trace pairing.
No auxiliary system is needed to attain any of these values. -/
theorem exists_unit_expectation_eq_iff_exists_diagonalAverage (U : unitaryGroup ι ℂ)
    (ev : ι → ℂ) (z : ℂ) :
    (∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧
      star v ⬝ᵥ (((U : Matrix ι ι ℂ) * diagonal ev * star (U : Matrix ι ι ℂ)) *ᵥ v) = z) ↔
      ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∑ i, (p i : ℂ) * ev i = z := by
  constructor
  · rintro ⟨v, hv, hz⟩
    apply (exists_density_trace_mul_eq_iff_exists_diagonalAverage U ev z).mp
    exact ⟨vecMulVec v (star v), posSemidef_vecMulVec_self_star v,
      by rwa [trace_vecMulVec, dotProduct_comm], by rwa [trace_mul_vecMulVec_star]⟩
  · rintro ⟨p, hp, hs, hz⟩
    obtain ⟨v, hv, hdiag⟩ := exists_unit_vector_with_unitary_diagonalWeights U hp hs
    refine ⟨v, hv, ?_⟩
    rw [← trace_mul_vecMulVec_star, trace_conj_diagonal_mul]
    simpa only [hdiag, mul_comm (ev _)] using hz

/-- For an operator given in a unitary diagonal basis, its distance to a scalar multiple
of the identity is the sup norm of the shifted diagonal. -/
theorem l2_opNorm_unitary_diagonal_sub_scalar (U : unitaryGroup ι ℂ)
    (ev : ι → ℂ) (c : ℂ) :
    ‖(U : Matrix ι ι ℂ) * diagonal ev * star (U : Matrix ι ι ℂ) - c • 1‖ =
      ‖fun i => ev i - c‖ := by
  have hd : diagonal (fun _ : ι => c) = c • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hc : (U : Matrix ι ι ℂ) * diagonal (fun _ => c) * star (U : Matrix ι ι ℂ) = c • 1 := by
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, mul_one, unitary_mul_star_eq_one]
  rw [← hc, ← sub_mul, ← mul_sub, diagonal_sub ev (fun _ => c), ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

/-- The operator-norm bound for a scalar shift is exactly containment of the diagonal
entries in a closed disk. The radius is required to be nonnegative so the result also
applies to the empty spectrum. -/
theorem l2_opNorm_unitary_diagonal_sub_scalar_le_iff (U : unitaryGroup ι ℂ)
    (ev : ι → ℂ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ‖(U : Matrix ι ι ℂ) * diagonal ev * star (U : Matrix ι ι ℂ) - c • 1‖ ≤ R ↔
      ∀ i, ‖ev i - c‖ ≤ R := by
  rw [l2_opNorm_unitary_diagonal_sub_scalar]
  exact pi_norm_le_iff_of_nonneg (x := fun i => ev i - c) hR

end Matrix
