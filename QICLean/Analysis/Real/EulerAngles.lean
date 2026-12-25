/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.SpinCover.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import QICLean.Analysis.Order.ComplexPhasePositivity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The spin-`½` double cover `SU(2) → SO(3)` — Euler-angle surjectivity

This module proves that the spin-`½` real-rotation cover defined in
`QICLean.Algebra.SpinCover.Basic` is surjective onto `SO(3)` via an explicit
Euler-angle (`ZXZ`) factorization.

## Main results

* `SpinCover.so3_euler_decomp` : every `SO(3)` matrix factors as a `ZXZ` product
  of coordinate rotations
* `SpinCover.spinHalfCover_surjective_onto_SO3` : every `SO(3)` rotation is a
  Pauli conjugation by some `SU(2)` element

The algebraic definitions and results about Pauli matrices, `spinHalfCover`,
orthogonality, and `spinHalfCoverSO3` are proved in
`QICLean.Algebra.SpinCover.Basic`.

## References

* RMP review (arXiv:2011.12127) around line 1159 (`A^i = σ^i`, on-site `SO(3)`)
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix Finset

noncomputable section

namespace SpinCover

/-! ### Generators of `SU(2)` and `SO(3)`

The surjectivity of the spin-`½` cover is proved through an explicit
Euler-angle factorization.  Every rotation of three-space is a product of a
rotation about the `z`-axis, a rotation about the `x`-axis, and a further
rotation about the `z`-axis, and each of these one-parameter families is the
image under the cover of a one-parameter family in `SU(2)`. -/

/-- The diagonal `SU(2)` matrix `diag(e^{-iθ/2}, e^{iθ/2})` covering a rotation by
`θ` about the `z`-axis. -/
def su2Diag (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(θ / 2) * Complex.I), 0; 0, Complex.exp (θ / 2 * Complex.I)]

/-- The `SU(2)` matrix covering a rotation by `β` about the `x`-axis. -/
def su2Xrot (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos (β / 2), -Complex.I * Real.sin (β / 2);
    -Complex.I * Real.sin (β / 2), Real.cos (β / 2)]

/-- The rotation by `θ` about the `z`-axis. -/
def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The rotation by `β` about the `x`-axis. -/
def rotX (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos β, -Real.sin β; 0, Real.sin β, Real.cos β]

lemma su2Diag_mem_specialUnitaryGroup (θ : ℝ) :
    su2Diag θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [su2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.one_apply, Complex.star_def, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, ← Complex.exp_conj, ← Complex.exp_add, map_zero, mul_zero,
        zero_mul, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
      (rw [← Complex.exp_zero]; congr 1
       simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀,
         map_neg, map_ofNat]
       ring)
  · rw [su2Diag, Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add]
    rw [show -(θ / 2) * Complex.I + θ / 2 * Complex.I = 0 by ring, Complex.exp_zero]

lemma su2Xrot_mem_specialUnitaryGroup (β : ℝ) :
    su2Xrot β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hp : ((Real.cos (β / 2) : ℂ)) ^ 2 + ((Real.sin (β / 2) : ℂ)) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [su2Xrot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Complex.star_def, map_neg, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false] <;>
      first
        | linear_combination hp - (Real.sin (β / 2) : ℂ) ^ 2 * Complex.I_sq
        | ring
  · rw [su2Xrot, Matrix.det_fin_two_of]
    linear_combination hp - (Real.sin (β / 2) : ℂ) ^ 2 * Complex.I_sq

/-! ### The cover sends the chosen generators to the coordinate rotations -/

/-- The double-angle formulas for `θ / 2`, over the complex numbers. -/
private lemma halfAngle (θ : ℝ) :
    (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 ∧
      (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) ∧
      (Real.cos (θ * (1 / 2)) : ℂ) ^ 2 + (Real.sin (θ * (1 / 2)) : ℂ) ^ 2 = 1 := by
  refine ⟨?_, ?_, by exact_mod_cast Real.cos_sq_add_sin_sq _⟩
  · exact_mod_cast (show Real.cos θ = _ by rw [← Real.cos_two_mul', mul_div_cancel₀ _ two_ne_zero])
  · exact_mod_cast (show Real.sin θ = _ by rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero])

/-- Conjugating the Pauli vector by the diagonal cover `su2Diag θ` realizes the
rotation by `θ` about the `z`-axis. -/
lemma R_su2Diag_eq_rotZ (θ : ℝ) :
    pauliConjAd (su2ToGL (su2Diag θ) (su2Diag_mem_specialUnitaryGroup θ))
      = (rotZ θ).map Complex.ofReal := by
  have hexpP : Complex.exp ((θ : ℂ) / 2 * Complex.I)
      = (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [show (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hexpN : Complex.exp (-((θ : ℂ) / 2 * Complex.I))
      = (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    have harg : -((θ : ℂ) / 2 * Complex.I) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    ring
  obtain ⟨hcos, hsin, hpyth⟩ := halfAngle θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliConjAd, su2ToGL_coe, su2ToGL_inv_coe, pauli, su2Diag, rotZ,
      Matrix.adjugate_fin_two_of, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const,
      Matrix.map_apply, Matrix.cons_val_two, Matrix.tail_cons, Fin.reduceFinMk, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
      neg_mul, mul_neg, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      hexpP, hexpN, hcos, hsin] <;>
    ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_four]
  all_goals ring_nf
  linear_combination hpyth

/-- Conjugating the Pauli vector by the cover `su2Xrot β` realizes the rotation by
`β` about the `x`-axis. -/
lemma R_su2Xrot_eq_rotX (β : ℝ) :
    pauliConjAd (su2ToGL (su2Xrot β) (su2Xrot_mem_specialUnitaryGroup β))
      = (rotX β).map Complex.ofReal := by
  obtain ⟨hcos, hsin, hpyth⟩ := halfAngle β
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliConjAd, su2ToGL_coe, su2ToGL_inv_coe, pauli, su2Xrot, rotX,
      Matrix.adjugate_fin_two_of, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const,
      Matrix.map_apply, Matrix.cons_val_two, Matrix.tail_cons, Fin.reduceFinMk, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
      neg_mul, mul_neg, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      hcos, hsin] <;>
    ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_four]
  all_goals ring_nf
  linear_combination hpyth

/-! ### Surjectivity of the cover via the Euler-angle factorization -/

/-- A point on the unit circle is the cosine-sine pair of an angle.  Existence of
the angle comes from the argument of the corresponding unit complex number. -/
lemma exists_cos_sin {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hn : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk,
      show c * c + s * s = 1 by linarith only [h]]
    simp
  have hz : (⟨c, s⟩ : ℂ) ≠ 0 := Complex.ne_zero_of_norm_eq_one hn
  exact ⟨Complex.arg (⟨c, s⟩ : ℂ), by rw [Complex.cos_arg hz, hn]; simp,
    by rw [Complex.sin_arg, hn]; simp⟩

/-- A rotation about the `z`-axis is a rotation. -/
private lemma rotZ_mem (θ : ℝ) : rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by simp [rotZ, Matrix.det_fin_three, ← sq]⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, ← sq] <;> ring

/-- A rotation about the `x`-axis is a rotation. -/
private lemma rotX_mem (β : ℝ) : rotX β ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by simp [rotX, Matrix.det_fin_three, ← sq]⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, Matrix.mul_apply, Fin.sum_univ_three, ← sq] <;> ring

/-- A rotation that fixes the third basis vector is a rotation about the `z`-axis. -/
private lemma exists_eq_rotZ {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : A 0 2 = 0) (h1 : A 1 2 = 0) (h2 : A 2 2 = 1) : ∃ γ, A = rotZ γ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hA
  have hr : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA.1
  have hc : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA.1
  have hadj : Aᵀ = A.adjugate := by
    rw [← Matrix.inv_eq_right_inv hr, Matrix.inv_def, hA.2]; simp
  have hrow : A 2 0 * A 2 0 + A 2 1 * A 2 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h2] using congrFun (congrFun hr 2) 2
  have hcol : A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hc 0) 0
  have h01 : A 0 1 = -A 1 0 := by
    simpa [Matrix.adjugate_fin_three, h1, h2] using congrFun (congrFun hadj 1) 0
  have h11 : A 1 1 = A 0 0 := by
    simpa [Matrix.adjugate_fin_three, h0, h2] using congrFun (congrFun hadj 1) 1
  have h20 : A 2 0 = 0 := by nlinarith only [hrow, sq_nonneg (A 2 0), sq_nonneg (A 2 1)]
  have h21 : A 2 1 = 0 := by nlinarith only [hrow, sq_nonneg (A 2 0), sq_nonneg (A 2 1)]
  obtain ⟨γ, hcos, hsin⟩ := exists_cos_sin (c := A 0 0) (s := A 1 0) (by
    linear_combination hcol - A 2 0 * h20)
  refine ⟨γ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ, hcos, hsin, h0, h1, h2, h20, h21, h01, h11]

/-- **Euler angles.** Every rotation of three-space is a product of a rotation about the `z`-axis,
one about the `x`-axis, and one about the `z`-axis. In polar coordinates the third column of `M` is
`(r sin α, -r cos α, cos β)` with `r = sin β`, which is the image of the third basis vector under
`rotZ α * rotX β`; the remaining factor fixes that vector. -/
lemma so3_euler_decomp (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α β γ : ℝ, M = rotZ α * rotX β * rotZ γ := by
  have hc : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM.1
  have hcol := congrFun (congrFun hc 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq]
    at hcol
  let z : ℂ := ⟨-M 1 2, M 0 2⟩
  have hcosα : ‖z‖ * Real.cos z.arg = -M 1 2 := Complex.norm_mul_cos_arg z
  have hsinα : ‖z‖ * Real.sin z.arg = M 0 2 := Complex.norm_mul_sin_arg z
  obtain ⟨β, hcosβ, hsinβ⟩ := exists_cos_sin (c := M 2 2) (s := ‖z‖) (by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linear_combination hcol)
  let R := rotZ z.arg * rotX β
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mul_mem (rotZ_mem _) (rotX_mem _)
  have hRc : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  have hRr : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have hthird (i : Fin 3) : M i 2 = R i 2 := by
    fin_cases i <;> simp [R, rotZ, rotX, hcosβ, hsinβ]
    · linear_combination -hsinα
    · linear_combination hcosα
  have h (i : Fin 3) : (Rᵀ * M) i 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    rw [← hRc, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hthird]
  have hRT : Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.det_transpose, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simpa using hRc, hR.2⟩
  obtain ⟨γ, hγ⟩ := exists_eq_rotZ (mul_mem hRT hM) (h 0) (h 1) (h 2)
  exact ⟨z.arg, β, γ, by rw [← hγ, ← Matrix.mul_assoc, hRr, Matrix.one_mul]⟩

/-! ### The spin-½ cover is onto `SO(3)` -/

/-- The spin-`½` cover is surjective onto `SO(3)`: every rotation of three-space
is the adjoint action of some `SU(2)` matrix on the Pauli vector.  The witness is
read off the Euler-angle factorization of the rotation. -/
theorem spinHalfCover_surjective_onto_SO3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      pauliConjAd (su2ToGL U hU) = M.map Complex.ofReal := by
  obtain ⟨α, β, γ, hαβγ⟩ := so3_euler_decomp M hM
  have hd : ∀ θ, su2Diag θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    su2Diag_mem_specialUnitaryGroup
  have hx : ∀ b, su2Xrot b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    su2Xrot_mem_specialUnitaryGroup
  have hU1 : su2Diag α * su2Xrot β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (hd α) (hx β)
  have hU : su2Diag α * su2Xrot β * su2Diag γ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ hU1 (hd γ)
  refine ⟨su2Diag α * su2Xrot β * su2Diag γ, hU, ?_⟩
  rw [pauliConjAd_su2ToGL_mul _ _ hU1 (hd γ), pauliConjAd_su2ToGL_mul _ _ (hd α) (hx β),
    R_su2Diag_eq_rotZ, R_su2Xrot_eq_rotX, R_su2Diag_eq_rotZ, hαβγ,
    show (Complex.ofReal : ℝ → ℂ) = ⇑Complex.ofRealHom from rfl, ← Matrix.map_mul,
    ← Matrix.map_mul]

/-- The corestricted spin-`½` cover `SU(2) → SO(3)` is surjective: every
rotation of three-space is `spinHalfCoverSO3` of some special unitary.  This is
the bundled form of `spinHalfCover_surjective_onto_SO3`. -/
theorem spinHalfCoverSO3_surjective : Function.Surjective spinHalfCoverSO3 := by
  intro M
  obtain ⟨U, hU, hUM⟩ := spinHalfCover_surjective_onto_SO3 M.val M.property
  refine ⟨⟨U, hU⟩, ?_⟩
  apply Subtype.ext
  apply Matrix.map_injective Complex.ofReal_injective
  change (pauliConjAdReal U hU).map Complex.ofReal = (M : Matrix (Fin 3) (Fin 3) ℝ).map
    Complex.ofReal
  rw [show (pauliConjAdReal U hU).map Complex.ofReal =
      ((spinHalfCoverSO3 ⟨U, hU⟩ : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal from rfl,
    spinHalfCoverSO3_coe_map]
  exact hUM

end SpinCover
