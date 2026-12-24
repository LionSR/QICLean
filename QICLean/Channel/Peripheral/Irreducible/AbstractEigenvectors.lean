/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import QICLean.Algebra.Hermitian.CornerCompression
public import QICLean.Channel.Irreducible.Basic
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Schwarz.PositiveMapProperties

/-!
# Peripheral eigenvectors of irreducible positive unital Schwarz maps

The invariant faithful weight is derived from positivity, unitality and
irreducibility using the abstract left Perron theorem. The weighted Schwarz
equality then places every peripheral eigenvector in the multiplicative domain.
No Kraus representation or trace-preservation hypothesis on the original map
is used.

It also contains the following results.

* `exists_cyclic_projections_of_peripheral_unitary`: the Fourier spectral
  projection family associated with a finite-order peripheral unitary.
* `SchwarzMap.exists_normalized_peripheral_unitary`, `SchwarzMap.wolf_theorem_6_6`,
  `SchwarzMap.peripheral_isRootOfUnity`, `SchwarzMap.exists_cyclic_decomposition`: Wolf's
  peripheral spectrum theorem and its root-of-unity and cyclic-decomposition consequences
  for irreducible Schwarz maps.

## References

* Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.6, local source
  `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 756--803.
-/

@[expose] public section

section CyclicProjections

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset

variable {D m : ℕ} [NeZero m]

omit [NeZero m] in
private lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {x : M}
    (hx : x ^ m = 1) (n : ℕ) : x ^ (n % m) = x ^ n := by
  have h := congrArg (x ^ ·) (Nat.div_add_mod n m)
  rw [pow_add, pow_mul, hx, one_pow, one_mul] at h
  exact h

omit [NeZero m] in
private lemma pow_val_add_of_pow_eq_one {M : Type*} [Monoid M] {x : M}
    (hx : x ^ m = 1) (a b : Fin m) :
    x ^ ((a + b : Fin m) : ℕ) = x ^ (a : ℕ) * x ^ (b : ℕ) := by
  rw [Fin.val_add, pow_mod_eq_of_pow_eq_one hx, pow_add]

private lemma pow_val_mul_neg_of_pow_eq_one {M : Type*} [Monoid M] {x : M}
    (hx : x ^ m = 1) (a : Fin m) :
    x ^ (a : ℕ) * x ^ ((-a : Fin m) : ℕ) = 1 := by
  rw [← pow_val_add_of_pow_eq_one hx, add_neg_cancel, Fin.val_zero, pow_zero]

private lemma star_eq_inv_of_primitiveRoot {γ : ℂ} (hγprim : IsPrimitiveRoot γ m) :
    star γ = γ⁻¹ := by
  have hnorm : ‖γ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hγprim.pow_eq_one (NeZero.ne m)
  have hmul : γ * star γ = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', hnorm]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

private lemma sum_pow_fin_of_primitiveRoot {γ : ℂ} (hγprim : IsPrimitiveRoot γ m) (r : Fin m) :
    (∑ j : Fin m, (γ ^ (r : ℕ)) ^ (j : ℕ)) = if r = 0 then (m : ℂ) else 0 := by
  split_ifs with hr
  · simp [hr]
  · have hne : γ ^ (r : ℕ) ≠ 1 :=
      hγprim.pow_ne_one_of_pos_of_lt (Fin.val_ne_zero_iff.mpr hr) r.isLt
    have hmul : (∑ j : Fin m, (γ ^ (r : ℕ)) ^ (j : ℕ)) * (γ ^ (r : ℕ) - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (γ ^ (r : ℕ)) ^ j), geom_sum_mul,
        ← pow_mul, mul_comm (r : ℕ) m, pow_mul, hγprim.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

/-- The Fourier spectral projection associated with the `k`-th peripheral phase. -/
private noncomputable def cyclicProjection {γ : ℂ}
    (U : Matrix.unitaryGroup (Fin D) ℂ) (k : Fin m) : MatrixAlg D :=
  ((m : ℂ)⁻¹) • ∑ j : Fin m, (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) • ((U : MatrixAlg D) ^ (j : ℕ))

private lemma mul_cyclicProjection {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (hUm : (U : MatrixAlg D) ^ m = 1) (k : Fin m) :
    (U : MatrixAlg D) * cyclicProjection (m := m) (γ := γ) U k =
      γ ^ (k : ℕ) • cyclicProjection (m := m) (γ := γ) U k := by
  have hγinv : γ⁻¹ ^ m = 1 := by rw [inv_pow, hγprim.pow_eq_one, inv_one]
  have hγ0 : γ ≠ 0 := hγprim.ne_zero (NeZero.ne m)
  rw [cyclicProjection, Matrix.mul_smul, smul_comm (γ ^ (k : ℕ)) ((m : ℂ)⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.addRight (1 : Fin m))
      (fun j : Fin m ↦ γ ^ (k : ℕ) • (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) •
        (U : MatrixAlg D) ^ (j : ℕ)))
  have hU1 : (U : MatrixAlg D) ^ ((1 : Fin m) : ℕ) = (U : MatrixAlg D) := by
    simpa [Fin.val_one'] using pow_mod_eq_of_pow_eq_one hUm 1
  have hγpow : (γ⁻¹ ^ (k : ℕ)) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hγinv, one_pow]
  have hγ1 : (γ⁻¹ ^ (k : ℕ)) ^ ((1 : Fin m) : ℕ) = γ⁻¹ ^ (k : ℕ) := by
    simpa [Fin.val_one'] using pow_mod_eq_of_pow_eq_one hγpow 1
  have hpowU : (U : MatrixAlg D) ^ ((j + 1 : Fin m) : ℕ) =
      (U : MatrixAlg D) * (U : MatrixAlg D) ^ (j : ℕ) := by
    rw [pow_val_add_of_pow_eq_one hUm, hU1, ← pow_succ, pow_succ']
  have hpowγ : (γ⁻¹ ^ (k : ℕ)) ^ ((j + 1 : Fin m) : ℕ) =
      (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) * γ⁻¹ ^ (k : ℕ) := by
    rw [pow_val_add_of_pow_eq_one hγpow, hγ1]
  rw [Matrix.mul_smul, Equiv.coe_addRight, hpowU, hpowγ, smul_smul,
    show γ ^ (k : ℕ) * ((γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) * γ⁻¹ ^ (k : ℕ)) =
      (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) by
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hγ0, one_pow, mul_one]]

private lemma conjTranspose_cyclicProjection {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (hUm : (U : MatrixAlg D) ^ m = 1) (k : Fin m) :
    (cyclicProjection (m := m) (γ := γ) U k)ᴴ = cyclicProjection (m := m) (γ := γ) U k := by
  have hγinv : γ⁻¹ ^ m = 1 := by rw [inv_pow, hγprim.pow_eq_one, inv_one]
  have hstar : star γ = γ⁻¹ := star_eq_inv_of_primitiveRoot hγprim
  have hstar_inv : star γ⁻¹ = γ := by rw [star_inv₀, hstar, inv_inv]
  have hUstar : (U : MatrixAlg D)ᴴ * (U : MatrixAlg D) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  have hU_pow_H : ∀ j : Fin m,
      ((U : MatrixAlg D) ^ (j : ℕ))ᴴ = (U : MatrixAlg D) ^ ((-j : Fin m) : ℕ) := by
    intro j
    have hmul : ((U : MatrixAlg D) ^ (j : ℕ))ᴴ * (U : MatrixAlg D) ^ (j : ℕ) = 1 := by
      rw [Matrix.conjTranspose_pow]
      induction (j : ℕ) with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (U : MatrixAlg D)ᴴ,
          hUstar, Matrix.one_mul, ih]
    calc ((U : MatrixAlg D) ^ (j : ℕ))ᴴ
        = ((U : MatrixAlg D) ^ (j : ℕ))ᴴ *
            ((U : MatrixAlg D) ^ (j : ℕ) * (U : MatrixAlg D) ^ ((-j : Fin m) : ℕ)) := by
          rw [pow_val_mul_neg_of_pow_eq_one hUm, Matrix.mul_one]
      _ = (U : MatrixAlg D) ^ ((-j : Fin m) : ℕ) := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have hγ_pow_star : ∀ j : Fin m,
      star ((γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ)) = (γ⁻¹ ^ (k : ℕ)) ^ ((-j : Fin m) : ℕ) := by
    intro j
    have hγ0 : γ ≠ 0 := hγprim.ne_zero (NeZero.ne m)
    have hpow : (γ⁻¹ ^ (k : ℕ)) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hγinv, one_pow]
    have hmul : (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) * (γ ^ (k : ℕ)) ^ (j : ℕ) = 1 := by
      rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hγ0, one_pow, one_pow]
    rw [star_pow, star_pow, hstar_inv]
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hγ0)))
      (hmul.trans (pow_val_mul_neg_of_pow_eq_one hpow j).symm)
  simp only [cyclicProjection, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    star_inv₀, Complex.star_def, Complex.conj_natCast]
  congr 1
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.neg (Fin m))
      (fun j : Fin m ↦ (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) • (U : MatrixAlg D) ^ (j : ℕ)))
  rw [← Complex.star_def, hγ_pow_star j, hU_pow_H j, Equiv.neg_apply]

private lemma mul_self_cyclicProjection {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (hUm : (U : MatrixAlg D) ^ m = 1) (k : Fin m) :
    cyclicProjection (m := m) (γ := γ) U k * cyclicProjection (m := m) (γ := γ) U k =
      cyclicProjection (m := m) (γ := γ) U k := by
  have hpow_mul : ∀ n : ℕ, (U : MatrixAlg D) ^ n * cyclicProjection (m := m) (γ := γ) U k =
      (γ ^ (k : ℕ)) ^ n • cyclicProjection (m := m) (γ := γ) U k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul,
        mul_cyclicProjection hγprim U hUm k, smul_smul, mul_comm, ← pow_succ']
  have hγ0 : γ ≠ 0 := hγprim.ne_zero (NeZero.ne m)
  conv_lhs => arg 1; rw [cyclicProjection]
  rw [Matrix.smul_mul, Finset.sum_mul]
  have hterm : ∀ j : Fin m,
      ((γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) • (U : MatrixAlg D) ^ (j : ℕ)) *
        cyclicProjection (m := m) (γ := γ) U k = cyclicProjection (m := m) (γ := γ) U k := by
    intro j
    rw [Matrix.smul_mul, hpow_mul, smul_smul, ← mul_pow, ← mul_pow,
      inv_mul_cancel₀ hγ0, one_pow, one_pow, one_smul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_smul]

private lemma sum_pow_smul_cyclicProjection {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (a : Fin m) :
    ∑ k : Fin m, (γ ^ (a : ℕ)) ^ (k : ℕ) • cyclicProjection (m := m) (γ := γ) U k =
      (U : MatrixAlg D) ^ (a : ℕ) := by
  have hγ0 : γ ≠ 0 := hγprim.ne_zero (NeZero.ne m)
  simp only [cyclicProjection, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin m,
      ∑ k : Fin m, ((γ ^ (a : ℕ)) ^ (k : ℕ) * (m : ℂ)⁻¹ * (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ)) •
        (U : MatrixAlg D) ^ (j : ℕ) =
      (if a - j = 0 then (1 : ℂ) else 0) • (U : MatrixAlg D) ^ (j : ℕ) := by
    intro j
    rw [← Finset.sum_smul]
    congr 1
    have hcoeff : ∀ k : Fin m,
        (γ ^ (a : ℕ)) ^ (k : ℕ) * (m : ℂ)⁻¹ * (γ⁻¹ ^ (k : ℕ)) ^ (j : ℕ) =
          (m : ℂ)⁻¹ * (γ ^ ((a - j : Fin m) : ℕ)) ^ (k : ℕ) := by
      intro k
      have hpow : γ ^ ((a - j : Fin m) : ℕ) = γ ^ (a : ℕ) * γ⁻¹ ^ (j : ℕ) := by
        rw [sub_eq_add_neg, pow_val_add_of_pow_eq_one hγprim.pow_eq_one]
        congr 1
        have hmul : γ ^ (j : ℕ) * γ⁻¹ ^ (j : ℕ) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hγ0, one_pow]
        exact mul_left_cancel₀ (pow_ne_zero _ hγ0)
          ((pow_val_mul_neg_of_pow_eq_one hγprim.pow_eq_one j).trans hmul.symm)
      rw [hpow, mul_pow, ← pow_mul (γ⁻¹), ← pow_mul (γ⁻¹), mul_comm (k : ℕ) (j : ℕ)]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hcoeff k, ← Finset.mul_sum,
      sum_pow_fin_of_primitiveRoot hγprim (a - j)]
    split_ifs <;> simp [NeZero.ne m]
  simp only [← mul_assoc]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_eq_single a]
  · simp
  · intro j _ hne
    have : a - j ≠ 0 := sub_ne_zero.mpr hne.symm
    simp [this]
  · simp

/-- Spectral projections of a finite-order peripheral unitary.

Here `γ` should be thought of as the canonical phase `exp(2π i / m)`, represented in Lean by
an abstract primitive root `hγprim : IsPrimitiveRoot γ m`. -/
theorem exists_cyclic_projections_of_peripheral_unitary
    (T : MatrixEnd D) {γ : ℂ}
    (hγprim : IsPrimitiveRoot γ m)
    (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hUm : ((U : MatrixAlg D) ^ m) = 1)
    (hPow : ∀ k : ℕ, T ((U : MatrixAlg D) ^ k) = γ ^ k • ((U : MatrixAlg D) ^ k)) :
    ∃ P : Fin m → MatrixAlg D,
      (∀ k : Fin m, IsOrthogonalProjection (P k)) ∧
      (∑ k : Fin m, P k = 1) ∧
      ((U : MatrixAlg D) = ∑ k : Fin m, γ ^ (k : ℕ) • P k) ∧
      (∀ k : Fin m, T (P (k + 1)) = P k) := by
  let P : Fin m → MatrixAlg D := cyclicProjection (m := m) (γ := γ) U
  have hγinv : γ⁻¹ ^ m = 1 := by rw [inv_pow, hγprim.pow_eq_one, inv_one]
  have hγ0 : γ ≠ 0 := hγprim.ne_zero (NeZero.ne m)
  refine ⟨P, fun k ↦ ⟨conjTranspose_cyclicProjection hγprim U hUm k,
      mul_self_cyclicProjection hγprim U hUm k⟩, ?_, ?_, ?_⟩
  · simpa [P] using sum_pow_smul_cyclicProjection hγprim U 0
  · have h1 := sum_pow_smul_cyclicProjection hγprim U 1
    have hU1 : (U : MatrixAlg D) ^ ((1 : Fin m) : ℕ) = (U : MatrixAlg D) := by
      simpa [Fin.val_one'] using pow_mod_eq_of_pow_eq_one hUm 1
    have hγ1 : γ ^ ((1 : Fin m) : ℕ) = γ := by
      simpa [Fin.val_one'] using pow_mod_eq_of_pow_eq_one hγprim.pow_eq_one 1
    rw [hU1, hγ1] at h1
    exact h1.symm
  · intro k
    simp only [P, cyclicProjection, map_smul, map_sum, hPow, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hγinv1 : γ⁻¹ ^ ((1 : Fin m) : ℕ) = γ⁻¹ := by
      simpa [Fin.val_one'] using pow_mod_eq_of_pow_eq_one hγinv 1
    rw [pow_val_add_of_pow_eq_one hγinv, hγinv1, mul_pow, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hγ0, one_pow, mul_one]

end CyclicProjections

section AbstractEigenvectors

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace SchwarzMap

variable {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- An irreducible positive unital map has a faithful stationary weight for its
trace adjoint. This is the left Perron argument used in Wolf Theorem 6.6;
unitality fixes the Perron value at one. -/
theorem exists_posDef_traceAdjoint_fixedPoint [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    (hOne : T 1 = 1) (hIrr : IsIrreducibleMap T) :
    ∃ ρ : Mat, ρ.PosDef ∧ Matrix.traceAdjointMap T ρ = ρ := by
  simpa using exists_posDef_traceAdjointMap_eigenvector_at_perron
    T hT hIrr (r := 1) (X := 1) (by norm_num) Matrix.PosDef.one (by simpa using hOne)

/-- The trace adjoint of an irreducible positive unital map has a faithful
stationary density matrix. Trace normalization is derived rather than supplied
as an additional hypothesis in Wolf Theorem 6.6. -/
theorem exists_posDef_traceAdjoint_stationaryState [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    (hOne : T 1 = 1) (hIrr : IsIrreducibleMap T) :
    ∃ ρ : Mat, ρ.PosDef ∧ ρ.trace = 1 ∧ Matrix.traceAdjointMap T ρ = ρ := by
  obtain ⟨ρ, hρ, hfix⟩ := exists_posDef_traceAdjoint_fixedPoint T hT hOne hIrr
  have htr : 0 < ρ.trace := hρ.trace_pos
  refine ⟨ρ.trace⁻¹ • ρ, hρ.smul (inv_pos.mpr htr), ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  · rw [map_smul, hfix]

/-- Every fixed point of an irreducible positive unital map is scalar.
This is the eigenvalue-one simplicity step in Wolf Theorem 6.6. -/
theorem fixed_eq_scalar_of_irreducible_unital [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T)
    (hOne : T 1 = 1) (hIrr : IsIrreducibleMap T)
    {X : Mat} (hX : T X = X) : ∃ c : ℂ, X = c • 1 := by
  exact eigenvector_eq_smul_of_irreducible_positive T hT hIrr
    (r := 1) (X := 1) (by norm_num) Matrix.PosDef.one
    (by simpa using hOne) (by simpa using hX)

/-- A peripheral eigenvector attains equality in the Schwarz inequality in the
presence of a faithful adjoint stationary weight. This is the weighted-trace
step of Wolf Theorem 6.6, preceding Equation (6.36). -/
theorem schwarz_equality_of_peripheral_eigenvector
    {n : Type*} [Fintype n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hT : IsPositiveMap T) (hS : IsSchwarzMap T)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (hρfix : Matrix.traceAdjointMap T ρ = ρ)
    {X : Matrix n n ℂ} {γ : ℂ} (hX : T X = γ • X) (hγ : ‖γ‖ = 1) :
    T (Xᴴ * X) = T Xᴴ * T X := by
  have hphase : star γ * γ = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hγ]
    simp
  have hprod : T Xᴴ * T X = Xᴴ * X := by
    rw [hT.map_conjTranspose, hX, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, hphase, one_smul]
  have htrace : Matrix.trace (ρ * (T (Xᴴ * X) - T Xᴴ * T X)) = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub,
      ← Matrix.trace_traceAdjointMap_mul, hρfix, hprod, sub_self]
  exact sub_eq_zero.mp
    (Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero (hS X) hρ htrace)

/-- Both one-sided multiplicative identities hold at a peripheral eigenvector.
This is Wolf Equation (6.36) and its adjoint form. -/
theorem mem_multiplicativeDomain_of_peripheral_eigenvector
    {n : Type*} [Fintype n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hT : IsPositiveMap T) (hS : IsSchwarzMap T)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (hρfix : Matrix.traceAdjointMap T ρ = ρ)
    {X : Matrix n n ℂ} {γ : ℂ} (hX : T X = γ • X) (hγ : ‖γ‖ = 1) :
    X ∈ multiplicativeDomain T := by
  rw [mem_multiplicativeDomain_iff T hS X]
  refine ⟨schwarz_equality_of_peripheral_eigenvector T hT hS hρ hρfix hX hγ, ?_⟩
  have hXstar : T Xᴴ = star γ • Xᴴ := by
    rw [hT.map_conjTranspose, hX, Matrix.conjTranspose_smul]
  simpa using schwarz_equality_of_peripheral_eigenvector
    T hT hS hρ hρfix hXstar (by simpa using hγ)

/-- Every peripheral eigenvalue of an irreducible positive unital Schwarz map
has a unitary eigenvector (Wolf Theorem 6.6). -/
theorem exists_peripheral_unitary [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T)
    {γ : ℂ} (hγ : γ ∈ peripheralEigenvalues T) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ, T (U : Mat) = γ • (U : Mat) := by
  classical
  obtain ⟨ρ, hρ, hρfix⟩ := exists_posDef_traceAdjoint_fixedPoint T hT hOne hIrr
  obtain ⟨X, hXvec⟩ := hγ.1.exists_hasEigenvector
  obtain ⟨hXmem, hXne⟩ := Module.End.hasEigenvector_iff.mp hXvec
  have hX : T X = γ • X := Module.End.mem_eigenspace_iff.mp hXmem
  have hphase : star γ * γ = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hγ.2]
    simp
  have hXXfix : T (Xᴴ * X) = Xᴴ * X := by
    rw [schwarz_equality_of_peripheral_eigenvector T hT hS hρ hρfix hX hγ.2,
      hT.map_conjTranspose, hX, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, hphase, one_smul]
  obtain ⟨c, hc⟩ := fixed_eq_scalar_of_irreducible_unital T hT hOne hIrr hXXfix
  have hXXne : Xᴴ * X ≠ 0 := fun h => hXne (Matrix.conjTranspose_mul_self_eq_zero.mp h)
  have hcne : c ≠ 0 := by
    intro h
    apply hXXne
    rw [hc, h, zero_smul]
  have hcpos : 0 ≤ c := by
    have hpsd : (c • (1 : Mat)).PosSemidef := hc ▸ Matrix.posSemidef_conjTranspose_mul_self X
    have hdiag : (Matrix.diagonal (fun _ : Fin D => c)).PosSemidef := by
      simpa [Matrix.smul_one_eq_diagonal] using hpsd
    exact Matrix.posSemidef_diagonal_iff.mp hdiag (0 : Fin D)
  have hcreal : c = (c.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hcpos).2.symm
  have hcrpos : 0 < c.re := by
    have hcrnonneg := (Complex.nonneg_iff.mp hcpos).1
    have hcrne : c.re ≠ 0 := fun h => hcne (by simpa [h] using hcreal)
    exact lt_of_le_of_ne hcrnonneg hcrne.symm
  let a : ℂ := (Real.sqrt c.re : ℂ)
  have hane : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast Real.sqrt_ne_zero'.mpr hcrpos
  have hastar : star a⁻¹ = a⁻¹ := by simp [a]
  have hcsq : c = a * a := by
    calc
      c = (c.re : ℂ) := hcreal
      _ = (((Real.sqrt c.re) ^ 2 : ℝ) : ℂ) := by rw [Real.sq_sqrt hcrpos.le]
      _ = a * a := by simp only [a, pow_two, Complex.ofReal_mul]
  refine ⟨⟨a⁻¹ • X, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩, ?_⟩
  · change (a⁻¹ • X)ᴴ * (a⁻¹ • X) = 1
    rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, hc, smul_smul, hastar]
    have hscalar : (a⁻¹ * a⁻¹) * c = 1 := by rw [hcsq]; field_simp
    rw [hscalar, one_smul]
  · change T (a⁻¹ • X) = γ • (a⁻¹ • X)
    rw [map_smul, hX, smul_comm]

/-- All powers of a peripheral unitary satisfy the corresponding eigenvector
identity (Wolf Theorem 6.6(3)). -/
theorem map_powers_of_peripheral_unitary
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T)
    {γ : ℂ} (hγ : ‖γ‖ = 1) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hU : T (U : Mat) = γ • (U : Mat)) :
    ∀ k : ℕ, T ((U : Mat) ^ k) = γ ^ k • ((U : Mat) ^ k) := by
  have hphase : star γ * γ = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hγ]
    simp
  have hmd : (U : Mat) ∈ rightMultiplicativeDomain T := by
    rw [mem_rightMultiplicativeDomain_iff T hS]
    rw [show (U : Mat)ᴴ * (U : Mat) = 1 from Matrix.UnitaryGroup.star_mul_self U,
      hOne, hT.map_conjTranspose, hU, Matrix.conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, hphase, one_smul]
    exact (Matrix.UnitaryGroup.star_mul_self U).symm
  intro k
  induction k with
  | zero => simpa using hOne
  | succ k ih =>
    rw [pow_succ, hmd, ih, hU, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

/-- Peripheral eigenvalues are closed under products (Wolf Theorem 6.6(1)). -/
theorem peripheralEigenvalues_mul_mem [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T)
    {μ ν : ℂ} (hμ : μ ∈ peripheralEigenvalues T) (hν : ν ∈ peripheralEigenvalues T) :
    μ * ν ∈ peripheralEigenvalues T := by
  obtain ⟨ρ, hρ, hρfix⟩ := exists_posDef_traceAdjoint_fixedPoint T hT hOne hIrr
  obtain ⟨U, hU⟩ := exists_peripheral_unitary T hT hOne hS hIrr hμ
  obtain ⟨V, hV⟩ := exists_peripheral_unitary T hT hOne hS hIrr hν
  have hmd := mem_multiplicativeDomain_of_peripheral_eigenvector T hT hS hρ hρfix hU hμ.2
  refine ⟨hasEigenvalue_of_eigenvector_eq T (μ * ν)
    ((U * V : Matrix.unitaryGroup (Fin D) ℂ) : Mat) ?_ ?_, ?_⟩
  · change T ((U : Mat) * (V : Mat)) = (μ * ν) • ((U : Mat) * (V : Mat))
    rw [hmd.2, hU, hV, smul_mul_assoc, mul_smul_comm, smul_smul]
  · exact (Unitary.isUnit_coe (U := U * V)).ne_zero
  · rw [norm_mul, hμ.2, hν.2, one_mul]

/-- Every peripheral eigenspace has complex dimension one
(Wolf Theorem 6.6(2)). -/
theorem peripheral_eigenspace_finrank_eq_one [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T)
    {γ : ℂ} (hγ : γ ∈ peripheralEigenvalues T) :
    Module.finrank ℂ (Module.End.eigenspace T γ) = 1 := by
  classical
  obtain ⟨ρ, hρ, hρfix⟩ := exists_posDef_traceAdjoint_fixedPoint T hT hOne hIrr
  obtain ⟨U, hU⟩ := exists_peripheral_unitary T hT hOne hS hIrr hγ
  have hmd := mem_multiplicativeDomain_of_peripheral_eigenvector T hT hS hρ hρfix
    (show T (U : Mat)ᴴ = star γ • (U : Mat)ᴴ by
      rw [hT.map_conjTranspose, hU, Matrix.conjTranspose_smul])
    (show ‖star γ‖ = 1 by simpa using hγ.2)
  have hphase : γ * star γ = 1 := by
    rw [mul_comm, ← starRingEnd_apply, Complex.conj_mul', hγ.2]
    simp
  have heq : Module.End.eigenspace T γ = ℂ ∙ (U : Mat) := by
    apply le_antisymm
    · intro X hX
      have hXeq := Module.End.mem_eigenspace_iff.mp hX
      have hfix : T (X * (U : Mat)ᴴ) = X * (U : Mat)ᴴ := by
        rw [hmd.1, hXeq, hT.map_conjTranspose, hU, Matrix.conjTranspose_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul, hphase, one_smul]
      obtain ⟨c, hc⟩ := fixed_eq_scalar_of_irreducible_unital T hT hOne hIrr hfix
      have hXscalar : X = c • (U : Mat) := by
        calc
          X = (X * (U : Mat)ᴴ) * (U : Mat) := by
            rw [Matrix.mul_assoc, show (U : Mat)ᴴ * (U : Mat) = 1 from
              Matrix.UnitaryGroup.star_mul_self U, mul_one]
          _ = c • (U : Mat) := by rw [hc, smul_mul_assoc, one_mul]
      exact Submodule.mem_span_singleton.mpr ⟨c, hXscalar.symm⟩
    · apply Submodule.span_le.mpr
      rintro X rfl
      exact Module.End.mem_eigenspace_iff.mpr hU
  rw [heq]
  exact finrank_span_singleton (Unitary.isUnit_coe (U := U)).ne_zero

end SchwarzMap

end AbstractEigenvectors

section IrreducibleSchwarz

/-!
## Wolf's peripheral spectrum theorem for irreducible Schwarz maps

All four clauses are proved for positive unital irreducible complex-linear
Schwarz maps, including the order bound and the canonical phase. The adjoint
stationary weight is derived internally. The cyclic projections are the
Fourier projections of the normalized peripheral unitary.

### References

* Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.6, local source
  `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 756--803.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Complex

namespace SchwarzMap

variable {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A peripheral unitary for a primitive `m`-th root can be multiplied by a
scalar phase so that its `m`-th power is exactly the identity. This supplies
the phase normalization required by Wolf Theorem 6.6(4). -/
theorem exists_normalized_peripheral_unitary [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T)
    {m : ℕ} [NeZero m] {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (hγ : γ ∈ peripheralEigenvalues T) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      T (U : Mat) = γ • (U : Mat) ∧ (U : Mat) ^ m = 1 := by
  classical
  obtain ⟨U, hU⟩ := exists_peripheral_unitary T hT hOne hS hIrr hγ
  have hPow := map_powers_of_peripheral_unitary T hT hOne hS hγ.2 U hU
  have hUmfix : T ((U : Mat) ^ m) = (U : Mat) ^ m := by
    rw [hPow, hγprim.pow_eq_one, one_smul]
  obtain ⟨α, hUm_scalar⟩ := fixed_eq_scalar_of_irreducible_unital T hT hOne hIrr hUmfix
  have hUm_unitary : (((U : Mat) ^ m)ᴴ * ((U : Mat) ^ m)) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self (U ^ m)
  have hα_unit_mul : α * (starRingEnd ℂ) α = 1 := by
    let i0 : Fin D := ⟨0, NeZero.pos D⟩
    have hscalar_mat : ((α • (1 : Mat))ᴴ * (α • (1 : Mat)) : Mat) = 1 := by
      simpa [hUm_scalar] using hUm_unitary
    have hentry := congrFun (congrFun hscalar_mat i0) i0
    simpa using hentry
  have hα_unit : star α * α = 1 := by
    simpa [Complex.star_def, mul_comm] using hα_unit_mul
  have hα_sq : ‖α‖ ^ 2 = 1 := by
    have h : (starRingEnd ℂ) α * α = 1 := by rwa [starRingEnd_apply]
    exact_mod_cast Complex.conj_mul' α ▸ h
  have hα_norm : ‖α‖ = 1 := by
    nlinarith only [hα_sq, norm_nonneg α]
  set β : ℂ := α⁻¹ ^ (m⁻¹ : ℂ)
  have hβm : β ^ m = α⁻¹ := by
    simpa [β] using (Complex.cpow_nat_inv_pow (α⁻¹) (NeZero.ne m))
  have hβ_norm_pow : ‖β‖ ^ m = 1 := by
    calc
      ‖β‖ ^ m = ‖β ^ m‖ := by rw [norm_pow]
      _ = ‖α⁻¹‖ := by simp only [hβm, norm_inv]
      _ = 1 := by simp only [norm_inv, hα_norm, inv_one]
  have hβ_norm : ‖β‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg β) (NeZero.ne m)).1 hβ_norm_pow
  have hβ_unit : star β * β = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hβ_norm]; simp
  have hβ_starRing_mul : (starRingEnd ℂ) β * β = 1 := by
    rwa [starRingEnd_apply]
  have hU_star_mul : ((U : Mat)ᴴ * (U : Mat)) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  refine ⟨⟨β • (U : Mat), by
    rw [Matrix.mem_unitaryGroup_iff']
    calc
      (β • (U : Mat))ᴴ * (β • (U : Mat)) =
          ((starRingEnd ℂ) β * β) • ((U : Mat)ᴴ * (U : Mat)) := by
            simp only [
              conjTranspose_smul, RCLike.star_def, Algebra.mul_smul_comm,
              Algebra.smul_mul_assoc, smul_smul, mul_comm
            ]
      _ = 1 := by rw [hβ_starRing_mul, hU_star_mul]; simp only [one_smul]⟩, ?_, ?_⟩
  · calc
      T (β • (U : Mat))
          = β • T (U : Mat) := by
              simp only [map_smul]
      _ = β • (γ • (U : Mat)) := by rw [hU]
      _ = γ • (β • (U : Mat)) := by simp only [smul_smul, mul_comm]
  · calc
      (β • (U : Mat)) ^ m = β ^ m • ((U : Mat) ^ m) := by
            simpa using smul_pow β (U : Mat) m
      _ = β ^ m • (α • (1 : Mat)) := by rw [hUm_scalar]
      _ = ((β ^ m) * α) • (1 : Mat) := by rw [smul_smul]
      _ = 1 := by
            have hα_ne0 : α ≠ 0 := by
              intro h0
              simp only [h0, star_zero, mul_zero, zero_ne_one] at hα_unit
            simp only [hβm, ne_eq, hα_ne0, not_false_eq_true, inv_mul_cancel₀, one_smul]

/-- **Wolf Theorem 6.6: peripheral spectrum of irreducible Schwarz maps.**

For a positive unital irreducible Schwarz map on `M_D(ℂ)`, the peripheral
spectrum is the cyclic group generated by the canonical phase `exp(2πi/m)`,
with `1 ≤ m ≤ D²`; every peripheral eigenspace is one-dimensional. A unitary
has the corresponding eigenvector identity for every natural power and a
spectral decomposition into orthogonal projections cyclically permuted by `T`.

No complete positivity, Kraus representation, supplied stationary weight, or
trace-preservation assumption on `T` is required. Source: Wolf Theorem 6.6,
local source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines
756--769. -/
theorem wolf_theorem_6_6 [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T) :
    ∃ m : ℕ, ∃ hm : 0 < m,
      let : NeZero m := ⟨hm.ne'⟩
      let γ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
      m ≤ D ^ 2 ∧
      peripheralEigenvalues T = Set.range (fun j : Fin m => γ ^ (j : ℕ)) ∧
      (∀ μ ∈ peripheralEigenvalues T,
        Module.finrank ℂ (Module.End.eigenspace T μ) = 1) ∧
      ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
        ∃ P : Fin m → Mat,
          (∀ k : ℕ, T ((U : Mat) ^ k) = γ ^ k • ((U : Mat) ^ k)) ∧
          (U : Mat) ^ m = 1 ∧
          (∀ k : Fin m, IsOrthogonalProjection (P k)) ∧
          (∀ k l : Fin m, k ≠ l → P k * P l = 0) ∧
          (∑ k : Fin m, P k = 1) ∧
          ((U : Mat) = ∑ k : Fin m, γ ^ (k : ℕ) • P k) ∧
          (∀ k : Fin m, T (P (k + 1)) = P k) := by
  classical
  let m := (peripheralEigenvalues_finite T).toFinset.card
  let γ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  obtain ⟨hm, hbound, hγprim, hperiph⟩ :=
    peripheralEigenvalues_eq_range_exp_of_mul_mem T
      (one_mem_peripheralEigenvalues T 1 hOne one_ne_zero)
      (fun _ _ hμ hν => peripheralEigenvalues_mul_mem T hT hOne hS hIrr hμ hν)
  have : NeZero m := ⟨hm.ne'⟩
  change IsPrimitiveRoot γ m at hγprim
  change peripheralEigenvalues T = Set.range (fun j : Fin m => γ ^ (j : ℕ)) at hperiph
  have hγ : γ ∈ peripheralEigenvalues T := by
    rw [hperiph]
    by_cases hm1 : m = 1
    · have hγone : γ = 1 := by simpa only [hm1, pow_one] using hγprim.pow_eq_one
      exact ⟨⟨0, hm⟩, by simp [hγone]⟩
    · exact ⟨⟨1, by omega⟩, pow_one γ⟩
  obtain ⟨U, hU, hUm⟩ := exists_normalized_peripheral_unitary T hT hOne hS hIrr hγprim hγ
  have hPow := map_powers_of_peripheral_unitary T hT hOne hS hγ.2 U hU
  obtain ⟨P, hPproj, hPsum, hUspec, hcyclic⟩ :=
    exists_cyclic_projections_of_peripheral_unitary T hγprim U hUm hPow
  refine ⟨m, hm, ?_, hperiph,
    fun _ hμ => peripheral_eigenspace_finrank_eq_one T hT hOne hS hIrr hμ,
    U, P, hPow, hUm, hPproj,
    fun _ _ hkl => orthogonalProjection_mul_eq_zero_of_sum_eq_one P hPproj hPsum hkl,
    hPsum, hUspec, hcyclic⟩
  simpa [Module.finrank_matrix, pow_two] using hbound

/-- Every peripheral eigenvalue of a positive unital irreducible Schwarz map
is a root of unity (Wolf Theorem 6.6(1)). -/
theorem peripheral_isRootOfUnity [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T)
    {μ : ℂ} (hμ : μ ∈ peripheralEigenvalues T) :
    ∃ p : ℕ, 0 < p ∧ μ ^ p = 1 := by
  obtain ⟨m, hm, -, hperiph, -⟩ := wolf_theorem_6_6 T hT hOne hS hIrr
  rw [hperiph] at hμ
  obtain ⟨j, rfl⟩ := hμ
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul, mul_comm (j : ℕ) m, pow_mul, ← Complex.exp_natCast_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), Complex.exp_two_pi_mul_I, one_pow]

/-- A cyclic decomposition for a positive unital irreducible Schwarz map,
assuming that its peripheral spectrum is generated by a primitive `m`-th root `γ`
(Wolf Theorem 6.6(3)--(4)). -/
theorem exists_cyclic_decomposition [NeZero D]
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hOne : T 1 = 1)
    (hS : IsSchwarzMap T) (hIrr : IsIrreducibleMap T)
    {m : ℕ} [NeZero m] {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (hperiph : peripheralEigenvalues T = Set.range (fun j : Fin m ↦ γ ^ (j : ℕ))) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      ∃ P : Fin m → Mat,
        T (U : Mat) = γ • (U : Mat) ∧
        (∀ k : ℕ, T ((U : Mat) ^ k) = γ ^ k • ((U : Mat) ^ k)) ∧
        ((U : Mat) ^ m = 1) ∧
        (∀ k : Fin m, IsOrthogonalProjection (P k)) ∧
        (∑ k : Fin m, P k = 1) ∧
        ((U : Mat) = ∑ k : Fin m, γ ^ (k : ℕ) • P k) ∧
        (∀ k : Fin m, T (P (k + 1)) = P k) := by
  have hγ : γ ∈ peripheralEigenvalues T := by
    rw [hperiph]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [IsPrimitiveRoot.one_right_iff.mp hγprim, Fin.val_eq_zero, pow_zero,
        Set.range_const, Set.mem_singleton_iff]
    · have hm_gt : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne m, hm1⟩
      exact ⟨⟨1, hm_gt⟩, by simp only [pow_one]⟩
  obtain ⟨U, hU, hUm⟩ := exists_normalized_peripheral_unitary T hT hOne hS hIrr hγprim hγ
  have hPow := map_powers_of_peripheral_unitary T hT hOne hS hγ.2 U hU
  obtain ⟨P, hPproj, hPsum, hUspec, hcyclic⟩ :=
    exists_cyclic_projections_of_peripheral_unitary T hγprim U hUm hPow
  exact ⟨U, P, hU, hPow, hUm, hPproj, hPsum, hUspec, hcyclic⟩

end SchwarzMap

end IrreducibleSchwarz
