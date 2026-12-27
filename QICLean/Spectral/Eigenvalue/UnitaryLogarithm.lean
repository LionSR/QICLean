/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Every unitary matrix is an exponential

A unitary matrix is `exp X` for a skew-Hermitian `X`, and a unitary matrix of determinant one is
`exp X` for a skew-Hermitian `X` of trace zero. So the exponential maps the Lie algebras of
`U(N)` and `SU(N)` onto the groups. This is used to show that a functional annihilating every
left-invariant derivative is invariant under translations
(`docs/conjectures/lattice_bootstrap.md`).

## Main results

* `Matrix.exists_skewHermitian_exp_eq`: `U ∈ U(N)` is `exp X` with `Xᴴ = -X`.
* `Matrix.exists_skewHermitian_trace_zero_exp_eq`: if moreover `det U = 1`, `X` can be chosen
  with trace zero.
-/

@[expose] public section

open NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A unitary matrix is a unitary conjugate of the diagonal matrix of the exponentials of a
purely imaginary vector. -/
theorem exists_unitary_diagonal_exp {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ∃ (W : Matrix n n ℂ) (θ : n → ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∀ i, (θ i).re = 0) ∧
      U = W * diagonal (fun i ↦ Complex.exp (θ i)) * Wᴴ := by
  have h1 : Uᴴ * U = 1 := by
    have := mem_unitaryGroup_iff'.mp hU; rwa [star_eq_conjTranspose] at this
  have h2 : U * Uᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hU; rwa [star_eq_conjTranspose] at this
  obtain ⟨W, c, hW1, hW2, hc⟩ := exists_unitary_diagonal_of_commute_conjTranspose
    (fun _ : Unit ↦ U) (fun _ _ ↦ Commute.refl U)
    (fun _ _ ↦ (h1.trans h2.symm).symm)
  have hUc := hc ()
  have hdiag : diagonal (fun i ↦ star (c () i) * c () i) = 1 := by
    have : Wᴴ * (Uᴴ * U) * W = diagonal (fun i ↦ star (c () i) * c () i) := by
      rw [hUc]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
      calc Wᴴ * ((W * (diagonal (star (c ())) * Wᴴ)) * (W * diagonal (c ()) * Wᴴ)) * W
          = (Wᴴ * W) * diagonal (star (c ())) * (Wᴴ * W) * diagonal (c ()) * (Wᴴ * W) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ star (c () i) * c () i) := by
            rw [hW1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal]
            rfl
    rw [← this, h1, Matrix.mul_one, hW1]
  have hnorm (i : n) : ‖c () i‖ = 1 := by
    have := congrFun (congrFun hdiag i) i
    simp only [diagonal_apply_eq, one_apply_eq] at this
    have h : (‖c () i‖ : ℂ) ^ 2 = 1 := by
      rw [← Complex.conj_mul', ← this]; rfl
    have h' : ‖c () i‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (c () i)]
  have hne (i : n) : c () i ≠ 0 := fun h ↦ by simpa [h] using hnorm i
  refine ⟨W, fun i ↦ Complex.log (c () i), hW1, hW2, fun i ↦ ?_, ?_⟩
  · rw [Complex.log_re, hnorm i, Real.log_one]
  · simp only [Complex.exp_log (hne _)]
    exact hUc

theorem exp_unitary_conj_diagonal {W : Matrix n n ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (θ : n → ℂ) :
    exp (W * diagonal θ * Wᴴ) = W * diagonal (fun i ↦ Complex.exp (θ i)) * Wᴴ := by
  have hinv : W⁻¹ = Wᴴ := inv_eq_left_inv hW1
  have hunit : IsUnit W := ⟨⟨W, Wᴴ, hW2, hW1⟩, rfl⟩
  rw [← hinv, exp_conj W _ hunit, exp_diagonal]
  congr 2
  funext i
  simp [Complex.exp_eq_exp_ℂ, Pi.exp_def]

theorem conjTranspose_unitary_conj_diagonal (W : Matrix n n ℂ) {θ : n → ℂ}
    (hθ : ∀ i, (θ i).re = 0) :
    (W * diagonal θ * Wᴴ)ᴴ = -(W * diagonal θ * Wᴴ) := by
  have hstar : star θ = -θ := by
    funext i
    apply Complex.ext <;> simp [hθ i]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    hstar]
  have : diagonal (-θ) = -diagonal θ := by ext i j; by_cases h : i = j <;> simp [h]
  rw [this, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- **The exponential maps the skew-Hermitian matrices onto the unitary group.** -/
theorem exists_skewHermitian_exp_eq {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ exp X = U := by
  obtain ⟨W, θ, hW1, hW2, hθ, rfl⟩ := exists_unitary_diagonal_exp hU
  exact ⟨W * diagonal θ * Wᴴ, conjTranspose_unitary_conj_diagonal W hθ,
    exp_unitary_conj_diagonal hW1 hW2 θ⟩

/-- **The exponential maps the skew-Hermitian matrices of trace zero onto `SU(N)`.** -/
theorem exists_skewHermitian_trace_zero_exp_eq [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (hdet : U.det = 1) :
    ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ X.trace = 0 ∧ exp X = U := by
  obtain ⟨W, θ, hW1, hW2, hθ, rfl⟩ := exists_unitary_diagonal_exp hU
  have hdet' : Complex.exp (∑ i, θ i) = 1 := by
    have hWdet : W.det * Wᴴ.det = 1 := by rw [← det_mul, hW2, det_one]
    rw [det_mul, det_mul, det_diagonal, mul_comm (W.det), mul_assoc, hWdet, mul_one] at hdet
    rw [Complex.exp_sum]; exact hdet
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdet'
  obtain ⟨i₀⟩ := ‹Nonempty n›
  set θ' : n → ℂ := Function.update θ i₀ (θ i₀ - k * (2 * Real.pi * Complex.I)) with hθ'
  have hexp : (fun i ↦ Complex.exp (θ' i)) = fun i ↦ Complex.exp (θ i) := by
    funext i
    by_cases h : i = i₀
    · subst h
      simp only [hθ', Function.update_self, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,
        div_one]
    · simp [hθ', Function.update_of_ne h]
  have hre (i : n) : (θ' i).re = 0 := by
    by_cases h : i = i₀
    · subst h; simp [hθ', hθ]
    · simp [hθ', Function.update_of_ne h, hθ i]
  refine ⟨W * diagonal θ' * Wᴴ, conjTranspose_unitary_conj_diagonal W hre, ?_, ?_⟩
  · rw [trace_mul_cycle, hW1, Matrix.one_mul, trace_diagonal]
    have hsum : ∑ i, θ' i = (∑ i, θ i) - k * (2 * Real.pi * Complex.I) := by
      rw [hθ', Finset.sum_update_of_mem (Finset.mem_univ _), ← Finset.add_sum_erase _ _
        (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      ring
    rw [hsum, hk, sub_self]
  · rw [exp_unitary_conj_diagonal hW1 hW2, hexp]

/-- `det e^X = e^{tr X}` for a skew-Hermitian matrix. -/
theorem det_exp_of_conjTranspose_eq_neg {X : Matrix n n ℂ} (hX : Xᴴ = -X) :
    (exp X).det = Complex.exp X.trace := by
  obtain ⟨W, c, hW1, hW2, hc⟩ := exists_unitary_diagonal_of_commute_conjTranspose
    (fun _ : Unit ↦ X) (fun _ _ ↦ Commute.refl X)
    (fun _ _ ↦ by rw [hX]; exact (Commute.refl X).neg_right)
  have hXd : X = W * diagonal (c ()) * Wᴴ := hc ()
  have hWdet : W.det * Wᴴ.det = 1 := by rw [← det_mul, hW2, det_one]
  rw [hXd, exp_unitary_conj_diagonal hW1 hW2, det_mul, det_mul, det_diagonal, mul_comm W.det,
    mul_assoc, hWdet, mul_one, trace_mul_cycle, hW1, Matrix.one_mul, trace_diagonal,
    Complex.exp_sum]

/-- A traceless skew-Hermitian matrix exponentiates into the special unitary group. -/
theorem exp_smul_mem_specialUnitaryGroup {X : Matrix n n ℂ} (hX : Xᴴ = -X) (htr : X.trace = 0)
    (t : ℝ) : exp (t • X) ∈ specialUnitaryGroup n ℂ := by
  have hX' : (t • X)ᴴ = -(t • X) := by rw [conjTranspose_smul, hX, star_trivial, smul_neg]
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← exp_conjTranspose, hX',
      ← exp_add_of_commute (t • X) (-(t • X)) ((Commute.refl (t • X)).neg_right),
      add_neg_cancel, exp_zero]
  · rw [det_exp_of_conjTranspose_eq_neg hX', trace_smul, htr, smul_zero, Complex.exp_zero]

end Matrix
