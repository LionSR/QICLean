/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Finite Sylvester inverse for shifted nilpotent coefficients

Left multiplication by one matrix commutes with right multiplication by
the other. Consequently the difference of the two actions is nilpotent
when both coefficients are nilpotent, with a bound on the exponent given
by the two coefficient exponents. A nonzero scalar separation gives an
explicit finite-series inverse. The Frobenius bound exposes its dependence
on the size of the nilpotent parts, in contrast to bounds that depend only
on the distance between the spectra in the normal case.

## Main results

* `Matrix.sylvesterNilpotentPart_pow_eq_zero`: exponent at most the sum of exponents minus one.
* `Matrix.shiftedNilpotentSylvesterEquiv`: finite-series solution for every datum.
* `Matrix.norm_shiftedNilpotentSylvesterEquiv_symm_le`: finite Frobenius solution bound.
* `Matrix.exists_square_zero_sylvesterPart_cubic`: the exponent three is attained for two
  square-zero coefficients.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Multiplication by `L` from the left, as a linear map on matrices. -/
def leftAction (L : Matrix m m ℂ) : Module.End ℂ (Matrix m n ℂ) where
  toFun X := L * X
  map_add' X Y := Matrix.mul_add L X Y
  map_smul' c X := Matrix.mul_smul L c X

/-- Multiplication by `R` from the right, as a linear map on matrices. -/
def rightAction (R : Matrix n n ℂ) : Module.End ℂ (Matrix m n ℂ) where
  toFun X := X * R
  map_add' X Y := Matrix.add_mul X Y R
  map_smul' c X := Matrix.smul_mul c X R

/-- The non-scalar part of the shifted Sylvester equation, with sign chosen
so that the equation is (dX-TX=Y). -/
def sylvesterNilpotentPart (L : Matrix m m ℂ) (R : Matrix n n ℂ) :
    Module.End ℂ (Matrix m n ℂ) :=
  rightAction R - leftAction L

@[simp]
theorem sylvesterNilpotentPart_apply
    (L : Matrix m m ℂ) (R : Matrix n n ℂ) (X : Matrix m n ℂ) :
    sylvesterNilpotentPart L R X = X * R - L * X :=
  rfl

variable [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem leftAction_pow_apply (L : Matrix m m ℂ) (k : ℕ) (X : Matrix m n ℂ) :
    ((leftAction L : Module.End ℂ (Matrix m n ℂ)) ^ k) X = L ^ k * X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', Matrix.mul_assoc]
      rfl

omit [Fintype m] [DecidableEq m] in
private theorem rightAction_pow_apply (R : Matrix n n ℂ) (k : ℕ) (X : Matrix m n ℂ) :
    ((rightAction R : Module.End ℂ (Matrix m n ℂ)) ^ k) X = X * R ^ k := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ', ← Matrix.mul_assoc]
      rfl

omit [DecidableEq m] [DecidableEq n] in
private theorem commute_right_left_action (L : Matrix m m ℂ) (R : Matrix n n ℂ) :
    Commute (rightAction R : Module.End ℂ (Matrix m n ℂ)) (leftAction L) := by
  ext X i j
  change ((L * X) * R) i j = (L * (X * R)) i j
  rw [Matrix.mul_assoc]

/-- The nilpotent Sylvester part vanishes at exponent (p+q-1) if
the left and right coefficient powers vanish at (p) and (q). -/
theorem sylvesterNilpotentPart_pow_eq_zero
    {L : Matrix m m ℂ} {R : Matrix n n ℂ} {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0) :
    sylvesterNilpotentPart L R ^ (p + q - 1) = 0 := by
  have hp : (leftAction L : Module.End ℂ (Matrix m n ℂ)) ^ p = 0 := by
    ext X i j
    rw [leftAction_pow_apply, hL, Matrix.zero_mul]
    rfl
  have hq : (rightAction R : Module.End ℂ (Matrix m n ℂ)) ^ q = 0 := by
    ext X i j
    rw [rightAction_pow_apply, hR, Matrix.mul_zero]
    rfl
  have hneg : (-(leftAction L : Module.End ℂ (Matrix m n ℂ))) ^ p = 0 := by
    rw [neg_pow, hp, mul_zero]
  rw [sylvesterNilpotentPart, sub_eq_add_neg, Nat.add_comm p q]
  exact (commute_right_left_action L R).neg_right.add_pow_add_eq_zero_of_pow_eq_zero hq hneg

/-- The nilpotency exponent is unchanged as an upper bound after scaling. -/
theorem smul_sylvesterNilpotentPart_pow_eq_zero
    {L : Matrix m m ℂ} {R : Matrix n n ℂ} {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0)
    (c : ℂ) :
    (c • sylvesterNilpotentPart L R) ^ (p + q - 1) = 0 := by
  rw [smul_pow, sylvesterNilpotentPart_pow_eq_zero hL hR, smul_zero]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The finite Neumann polynomial with its scalar prefactor. -/
noncomputable def sylvesterNeumann
    (d : ℂ) (T : Module.End ℂ (Matrix m n ℂ)) (k : ℕ) : Module.End ℂ (Matrix m n ℂ) :=
  d⁻¹ • ∑ j ∈ Finset.range k, (d⁻¹ • T) ^ j

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem scalarSub_factor (d : ℂ) (hd : d ≠ 0) (T : Module.End ℂ (Matrix m n ℂ)) :
    d • (1 : Module.End ℂ (Matrix m n ℂ)) - T = d • (1 - d⁻¹ • T) := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hd, one_smul]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The finite series is a right inverse with residual equal to the first omitted power. -/
theorem scalarSub_mul_sylvesterNeumann
    (d : ℂ) (hd : d ≠ 0) (T : Module.End ℂ (Matrix m n ℂ)) (k : ℕ) :
    (d • (1 : Module.End ℂ (Matrix m n ℂ)) - T) * sylvesterNeumann d T k =
      1 - (d⁻¹ • T) ^ k := by
  rw [scalarSub_factor d hd T, sylvesterNeumann, smul_mul_smul_comm,
    mul_inv_cancel₀ hd, one_smul, mul_neg_geom_sum]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The finite series is also a left inverse with the same residual. -/
theorem sylvesterNeumann_mul_scalarSub
    (d : ℂ) (hd : d ≠ 0) (T : Module.End ℂ (Matrix m n ℂ)) (k : ℕ) :
    sylvesterNeumann d T k * (d • (1 : Module.End ℂ (Matrix m n ℂ)) - T) =
      1 - (d⁻¹ • T) ^ k := by
  rw [scalarSub_factor d hd T, sylvesterNeumann, smul_mul_smul_comm,
    inv_mul_cancel₀ hd, one_smul, geom_sum_mul_neg]

/-- The Sylvester linear equivalence for scalar shifts of nilpotents. -/
noncomputable def shiftedNilpotentSylvesterEquiv
    {a b : ℂ} (hab : a ≠ b) {L : Matrix m m ℂ} {R : Matrix n n ℂ}
    {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0) :
    Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ := by
  let T := sylvesterNilpotentPart L R
  let S : Module.End ℂ (Matrix m n ℂ) := (a-b) • 1 - T
  let G := sylvesterNeumann (a-b) T (p+q-1)
  have hz : ((a-b)⁻¹ • T) ^ (p+q-1) = 0 :=
    smul_sylvesterNilpotentPart_pow_eq_zero hL hR _
  have hs : S * G = 1 := by
    dsimp only [S, G]
    rw [scalarSub_mul_sylvesterNeumann _ (sub_ne_zero.mpr hab), hz, sub_zero]
  have hg : G * S = 1 := by
    dsimp only [S, G]
    rw [sylvesterNeumann_mul_scalarSub _ (sub_ne_zero.mpr hab), hz, sub_zero]
  exact
    { S with
      invFun := G
      left_inv := fun X ↦ congrArg (fun M : Module.End ℂ (Matrix m n ℂ) ↦ M X) hg
      right_inv := fun Y ↦ congrArg (fun M : Module.End ℂ (Matrix m n ℂ) ↦ M Y) hs }

/-- The forward action is exactly the Sylvester equation with the two shifted coefficients. -/
theorem shiftedNilpotentSylvesterEquiv_apply
    {a b : ℂ} (hab : a ≠ b) {L : Matrix m m ℂ} {R : Matrix n n ℂ}
    {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0) (X : Matrix m n ℂ) :
    shiftedNilpotentSylvesterEquiv hab hL hR X =
      (a • (1 : Matrix m m ℂ) + L) * X - X * (b • (1 : Matrix n n ℂ) + R) := by
  change (a-b) • X - (X * R - L * X) = _
  rw [sub_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  abel

/-- The inverse is the truncated polynomial applied to the datum. -/
theorem shiftedNilpotentSylvesterEquiv_symm_apply
    {a b : ℂ} (hab : a ≠ b) {L : Matrix m m ℂ} {R : Matrix n n ℂ}
    {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0) (Y : Matrix m n ℂ) :
    (shiftedNilpotentSylvesterEquiv hab hL hR).symm Y =
      sylvesterNeumann (a-b) (sylvesterNilpotentPart L R) (p+q-1) Y :=
  rfl

/-- Every right-hand side has a unique rectangular solution. -/
theorem existsUnique_shiftedNilpotent_sylvester
    {a b : ℂ} (hab : a ≠ b) {L : Matrix m m ℂ} {R : Matrix n n ℂ}
    {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0) (Y : Matrix m n ℂ) :
    ∃! X : Matrix m n ℂ,
      (a • (1 : Matrix m m ℂ) + L) * X - X * (b • (1 : Matrix n n ℂ) + R) = Y := by
  let E := shiftedNilpotentSylvesterEquiv hab hL hR
  refine ⟨E.symm Y, ?_, ?_⟩
  · exact (shiftedNilpotentSylvesterEquiv_apply hab hL hR (E.symm Y)).symm.trans
      (E.apply_symm_apply Y)
  · intro X hX
    apply E.injective
    rw [E.apply_symm_apply]
    exact (shiftedNilpotentSylvesterEquiv_apply hab hL hR X).trans hX

private theorem norm_sylvesterNilpotentPart_apply_le
    (L : Matrix m m ℂ) (R : Matrix n n ℂ) (X : Matrix m n ℂ) :
    ‖sylvesterNilpotentPart L R X‖ ≤ (‖L‖ + ‖R‖) * ‖X‖ := by
  classical
  calc
    ‖sylvesterNilpotentPart L R X‖ ≤ ‖X * R‖ + ‖L * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖R‖ + ‖L‖ * ‖X‖ :=
      add_le_add (frobenius_norm_mul X R) (frobenius_norm_mul L X)
    _ = _ := by ring

omit [DecidableEq m] [DecidableEq n] in
private theorem norm_end_pow_apply_le
    (T : Module.End ℂ (Matrix m n ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ X, ‖T X‖ ≤ M * ‖X‖) (j : ℕ) (X : Matrix m n ℂ) :
    ‖(T ^ j) X‖ ≤ M ^ j * ‖X‖ := by
  induction j with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (hT _).trans (mul_le_mul_of_nonneg_left ih hM)

omit [DecidableEq m] [DecidableEq n] in
/-- Bound the finite Neumann polynomial using any Frobenius bound on the non-scalar part. -/
theorem norm_sylvesterNeumann_apply_le
    (d : ℂ) (T : Module.End ℂ (Matrix m n ℂ)) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hT : ∀ X, ‖T X‖ ≤ M * ‖X‖) (Y : Matrix m n ℂ) :
    ‖sylvesterNeumann d T k Y‖ ≤
      ‖d‖⁻¹ * (∑ j ∈ Finset.range k, (‖d‖⁻¹ * M) ^ j) * ‖Y‖ := by
  have hd : 0 ≤ ‖d‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hb (X : Matrix m n ℂ) :
      ‖(d⁻¹ • T) X‖ ≤ (‖d‖⁻¹ * M) * ‖X‖ := by
    change ‖d⁻¹ • T X‖ ≤ _
    rw [norm_smul, norm_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT X) hd
  rw [sylvesterNeumann, LinearMap.smul_apply, norm_smul, norm_inv, LinearMap.sum_apply,
    mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hd
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
    norm_end_pow_apply_le _ (mul_nonneg hd hM) hb j Y)

/-- An explicit finite Frobenius bound for the inverse, depending on the
size of the nilpotent parts as well as the nonzero scalar separation. -/
theorem norm_shiftedNilpotentSylvesterEquiv_symm_le
    {a b : ℂ} (hab : a ≠ b) {L : Matrix m m ℂ} {R : Matrix n n ℂ}
    {p q : ℕ} (hL : L ^ p = 0) (hR : R ^ q = 0) (Y : Matrix m n ℂ) :
    ‖(shiftedNilpotentSylvesterEquiv hab hL hR).symm Y‖ ≤
      ‖a-b‖⁻¹ * (∑ j ∈ Finset.range (p+q-1), (‖a-b‖⁻¹ * (‖L‖ + ‖R‖)) ^ j) * ‖Y‖ := by
  rw [shiftedNilpotentSylvesterEquiv_symm_apply]
  exact norm_sylvesterNeumann_apply_le _ _ _
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_sylvesterNilpotentPart_apply_le L R) Y

/-- When `L^2 = 0` and `R^2 = 0`, the square of the Sylvester part is
`T^2(X) = -(2 : ℂ) • (L * X * R)`, which need not vanish. -/
theorem sylvesterNilpotentPart_sq_apply_of_sq_eq_zero
    {L : Matrix m m ℂ} {R : Matrix n n ℂ} (hL : L ^ 2 = 0) (hR : R ^ 2 = 0)
    (X : Matrix m n ℂ) :
    (sylvesterNilpotentPart L R ^ 2) X = -(2 : ℂ) • (L * X * R) := by
  rw [pow_two, mul_apply_eq_comp, sylvesterNilpotentPart_apply,
    sylvesterNilpotentPart_apply, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc L L,
    Matrix.mul_assoc X R R, ← pow_two, ← pow_two, hL, hR, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_assoc L X R]
  rw [show -(2 : ℂ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
  abel

/-- Two square-zero coefficients can give a Sylvester part of nilpotency
index three, so the sum-minus-one exponent cannot generally be lowered. -/
theorem exists_square_zero_sylvesterPart_cubic :
    ∃ L R : Matrix (Fin 2) (Fin 2) ℂ, L ^ 2 = 0 ∧ R ^ 2 = 0 ∧
      sylvesterNilpotentPart L R ^ 2 ≠ 0 ∧ sylvesterNilpotentPart L R ^ 3 = 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have hL : L ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hLXL : L * X * L = L := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, X, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨L, L, hL, hL, ?_, ?_⟩
  · intro h
    have he := congrArg (fun T : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) ↦ T X 1 0) h
    change ((sylvesterNilpotentPart L L ^ 2) X) 1 0 = 0 at he
    rw [sylvesterNilpotentPart_sq_apply_of_sq_eq_zero hL hL, hLXL] at he
    norm_num [L] at he
  · simpa only using sylvesterNilpotentPart_pow_eq_zero hL hL

end Matrix
