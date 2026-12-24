/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import QICLean.Channel.Basic
public import QICLean.Channel.Schwarz.PositiveMapProperties
import QICLean.Analysis.TraceInequality.TracePurity
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Multiplicative domains of abstract Schwarz maps

This file proves Wolf's multiplicative-domain characterization for an arbitrary
complex-linear map satisfying the Schwarz inequality.  In particular, no Kraus
representation or complete-positivity hypothesis is imposed.

## Main definitions

* `IsSchwarzMap`: the one-variable inequality in
  Wolf, Equation (5.2).
* `SchwarzMap.rightMultiplicativeDomain` and
  `SchwarzMap.leftMultiplicativeDomain`: the domains in Wolf, Equations
  (5.11)--(5.12).

## Main results

* `SchwarzMap.mem_rightMultiplicativeDomain_iff`: Wolf, Equation (5.13).
* `SchwarzMap.mem_leftMultiplicativeDomain_iff`: Wolf, Equation (5.14).
* `SchwarzMap.eq_zero_of_forall_quadratic_posSemidef`: a matrix quadratic
  `c L + c̄ R + |c|² Q` that is positive semidefinite for every `c : ℂ` has `L = R = 0`.
* `IsPositiveMap.map_one_eq_one_of_tracePreserving_of_isSchwarzMap`: trace-preserving Schwarz maps
  are unital.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5,
  Equations (5.2) and (5.11)--(5.14); local source
  `Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 156--164 and
  383--410.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

section AbstractMultiplicativeDomain

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A complex-linear matrix map satisfies the Schwarz inequality when

\(E(A^\dagger A)-E(A^\dagger)E(A)\)

is positive semidefinite for every \(A\).

This is Wolf, Equation (5.2), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 156--164. -/
def IsSchwarzMap (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ A, (E (Aᴴ * A) - E Aᴴ * E A).PosSemidef

namespace SchwarzMap

/-- The right multiplicative domain of \(E\), following Wolf's convention:
it consists of those \(A\) for which right multiplication by \(A\) is preserved.

Source: Wolf, Equation (5.11), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--386. -/
def rightMultiplicativeDomain (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Set (Matrix m m ℂ) :=
  {A | ∀ X, E (X * A) = E X * E A}

/-- The left multiplicative domain of \(E\), following Wolf's convention:
it consists of those \(A\) for which left multiplication by \(A\) is preserved.

Source: Wolf, Equation (5.12), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 387--389. -/
def leftMultiplicativeDomain (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Set (Matrix m m ℂ) :=
  {A | ∀ X, E (A * X) = E A * E X}

/-- The multiplicative domain is the intersection of the right and left domains.

Source: Wolf, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 391--392. -/
def multiplicativeDomain (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Set (Matrix m m ℂ) :=
  rightMultiplicativeDomain E ∩ leftMultiplicativeDomain E

omit [Fintype n] in
/-- A matrix-valued quadratic which is positive semidefinite for every complex parameter and
has zero constant term has zero linear coefficients. -/
theorem eq_zero_of_forall_quadratic_posSemidef [Finite n] {L R Q : Matrix n n ℂ}
    (h : ∀ c : ℂ, (c • L + star c • R + (star c * c) • Q).PosSemidef) :
    L = 0 ∧ R = 0 := by
  classical
  have := Fintype.ofFinite n
  -- For each vector, the scalar quadratics at `c = t` and `c = t i` are nonnegative for real `t`.
  have key : ∀ x, star x ⬝ᵥ L *ᵥ x = 0 ∧ star x ⬝ᵥ R *ᵥ x = 0 := by
    intro x
    have hq (c : ℂ) : 0 ≤ c * (star x ⬝ᵥ L *ᵥ x) + star c * (star x ⬝ᵥ R *ᵥ x) +
        star c * c * (star x ⬝ᵥ Q *ᵥ x) := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul] using (h c).dotProduct_mulVec_nonneg x
    generalize star x ⬝ᵥ L *ᵥ x = l at hq
    generalize star x ⬝ᵥ R *ᵥ x = r at hq
    generalize star x ⬝ᵥ Q *ᵥ x = q at hq
    have h1 : l.re + r.re = 0 := linear_eq_zero_of_quadratic_nonneg _ q.re fun t ↦ by
      have := (Complex.nonneg_iff.mp (hq t)).1
      simp at this
      linarith
    have h2 : r.im - l.im = 0 := linear_eq_zero_of_quadratic_nonneg _ q.re fun t ↦ by
      have := (Complex.nonneg_iff.mp (hq (t * Complex.I))).1
      simp at this
      linarith
    have h3 := (Complex.nonneg_iff.mp (hq 1)).2
    have h4 := (Complex.nonneg_iff.mp (hq (-1))).2
    have h5 := (Complex.nonneg_iff.mp (hq Complex.I)).2
    have h6 := (Complex.nonneg_iff.mp (hq (-Complex.I))).2
    simp at h3 h4 h5 h6
    constructor <;> apply Complex.ext <;> simp <;> linarith
  exact ⟨Matrix.eq_zero_of_forall_star_dotProduct_mulVec_eq_zero fun x ↦ (key x).1,
    Matrix.eq_zero_of_forall_star_dotProduct_mulVec_eq_zero fun x ↦ (key x).2⟩

private theorem schwarz_cross_terms
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE : IsSchwarzMap E) (A : Matrix m m ℂ)
    (hA : E (Aᴴ * A) = E Aᴴ * E A) (Y : Matrix m m ℂ) :
    E (Aᴴ * Y) = E Aᴴ * E Y ∧ E (Yᴴ * A) = E Yᴴ * E A := by
  have h := eq_zero_of_forall_quadratic_posSemidef (L := E (Aᴴ * Y) - E Aᴴ * E Y)
    (R := E (Yᴴ * A) - E Yᴴ * E A) (Q := E (Yᴴ * Y) - E Yᴴ * E Y) fun c ↦ by
      convert hE (A + c • Y) using 1
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, map_add, map_smul, hA]
      module
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩

/-- Wolf's right multiplicative-domain characterization.

For an arbitrary complex-linear map satisfying the Schwarz inequality,
equality at \(A^\dagger A\) is equivalent to preservation of every product
\(XA\).

Source: Wolf, Equation (5.13), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 399--410. -/
theorem mem_rightMultiplicativeDomain_iff
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE : IsSchwarzMap E) (A : Matrix m m ℂ) :
    A ∈ rightMultiplicativeDomain E ↔
      E (Aᴴ * A) = E Aᴴ * E A := by
  constructor
  · intro hA
    exact hA Aᴴ
  · intro hA X
    simpa using (schwarz_cross_terms E hE A hA Xᴴ).2

/-- Wolf's left multiplicative-domain characterization.

For an arbitrary complex-linear map satisfying the Schwarz inequality,
equality at \(AA^\dagger\) is equivalent to preservation of every product
\(AX\).

Source: Wolf, Equation (5.14), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 399--410. -/
theorem mem_leftMultiplicativeDomain_iff
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE : IsSchwarzMap E) (A : Matrix m m ℂ) :
    A ∈ leftMultiplicativeDomain E ↔
      E (A * Aᴴ) = E A * E Aᴴ := by
  constructor
  · intro hA
    exact hA Aᴴ
  · intro hA X
    simpa using (schwarz_cross_terms E hE Aᴴ (by simpa) X).1

/-- The full multiplicative domain consists exactly of the matrices attaining
equality in both one-sided Schwarz inequalities.

Source: Wolf, Equations (5.13)--(5.14), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 399--410. -/
theorem mem_multiplicativeDomain_iff
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE : IsSchwarzMap E) (A : Matrix m m ℂ) :
    A ∈ multiplicativeDomain E ↔
      E (Aᴴ * A) = E Aᴴ * E A ∧
        E (A * Aᴴ) = E A * E Aᴴ := by
  rw [multiplicativeDomain, Set.mem_inter_iff,
    mem_rightMultiplicativeDomain_iff E hE A,
    mem_leftMultiplicativeDomain_iff E hE A]

section AlgebraicStructure

variable [DecidableEq m] [DecidableEq n]

/-- For a unital complex-linear map `E`, the right multiplicative domain
$\mathcal{A}_R(E) = \{A \mid \forall X,\, E(XA) = E(X)E(A)\}$ is a unital subalgebra.

Source: Wolf, Theorem 5.7, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--410. -/
noncomputable def rightMultiplicativeDomainSubalgebra
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE1 : E 1 = 1) : Subalgebra ℂ (Matrix m m ℂ) where
  carrier := rightMultiplicativeDomain E
  zero_mem' X := by simp
  add_mem' {A B} hA hB X := by
    rw [mul_add, map_add, hA X, hB X, map_add, mul_add]
  one_mem' X := by simp [hE1]
  mul_mem' {A B} hA hB X := by
    rw [← Matrix.mul_assoc, hB (X * A), hA X, Matrix.mul_assoc, ← hB A]
  algebraMap_mem' μ X := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, map_smul, hE1]

/-- For a unital complex-linear map `E`, the left multiplicative domain
$\mathcal{A}_L(E) = \{A \mid \forall X,\, E(AX) = E(A)E(X)\}$ is a unital subalgebra.

Source: Wolf, Theorem 5.7, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--410. -/
noncomputable def leftMultiplicativeDomainSubalgebra
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE1 : E 1 = 1) : Subalgebra ℂ (Matrix m m ℂ) where
  carrier := leftMultiplicativeDomain E
  zero_mem' X := by simp
  add_mem' {A B} hA hB X := by
    rw [add_mul, map_add, hA X, hB X, map_add, add_mul]
  one_mem' X := by simp [hE1]
  mul_mem' {A B} hA hB X := by
    rw [Matrix.mul_assoc, hA (B * X), hB X, ← Matrix.mul_assoc, ← hA B]
  algebraMap_mem' μ X := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, map_smul, hE1]

/-- For a unital positive linear map `E`, the full multiplicative domain
$\mathcal{A}(E) = \mathcal{A}_R(E) \cap \mathcal{A}_L(E)$ is a `*`-subalgebra.

Source: Wolf, Theorem 5.7, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--410. -/
noncomputable def multiplicativeDomainStarSubalgebra
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1) :
    StarSubalgebra ℂ (Matrix m m ℂ) where
  toSubalgebra :=
    rightMultiplicativeDomainSubalgebra E hE1 ⊓
      leftMultiplicativeDomainSubalgebra E hE1
  star_mem' {A} hA := by
    refine ⟨fun X => ?_, fun X => ?_⟩
    · have h := congrArg Matrix.conjTranspose (hA.2 Xᴴ)
      simpa only [Matrix.star_eq_conjTranspose, ← hEpos.map_conjTranspose,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
    · have h := congrArg Matrix.conjTranspose (hA.1 Xᴴ)
      simpa only [Matrix.star_eq_conjTranspose, ← hEpos.map_conjTranspose,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h

@[simp] theorem mem_rightMultiplicativeDomainSubalgebra
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE1 : E 1 = 1) (A : Matrix m m ℂ) :
    A ∈ rightMultiplicativeDomainSubalgebra E hE1 ↔ A ∈ rightMultiplicativeDomain E :=
  Iff.rfl

@[simp] theorem mem_leftMultiplicativeDomainSubalgebra
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hE1 : E 1 = 1) (A : Matrix m m ℂ) :
    A ∈ leftMultiplicativeDomainSubalgebra E hE1 ↔ A ∈ leftMultiplicativeDomain E :=
  Iff.rfl

@[simp] theorem mem_multiplicativeDomainStarSubalgebra
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1)
    (A : Matrix m m ℂ) :
    A ∈ multiplicativeDomainStarSubalgebra E hEpos hE1 ↔ A ∈ multiplicativeDomain E :=
  Iff.rfl

/-- The restriction of a unital positive linear map `E` to its multiplicative domain
is a `*`-algebra homomorphism.

Source: Wolf, Theorem 5.7, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--410. -/
noncomputable def multiplicativeDomainStarAlgHom
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1) :
    ↥(multiplicativeDomainStarSubalgebra E hEpos hE1) →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun A := E (A : Matrix m m ℂ)
  map_one' := hE1
  map_mul' A B := A.property.2 (B : Matrix m m ℂ)
  map_zero' := map_zero E
  map_add' A B := map_add E (A : Matrix m m ℂ) (B : Matrix m m ℂ)
  commutes' μ := by
    simp only [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one, map_smul,
      hE1]
  map_star' A := by
    change E (A : Matrix m m ℂ)ᴴ = (E (A : Matrix m m ℂ))ᴴ
    exact hEpos.map_conjTranspose (A : Matrix m m ℂ)

@[simp] theorem multiplicativeDomainStarAlgHom_apply
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1)
    (A : ↥(multiplicativeDomainStarSubalgebra E hEpos hE1)) :
    multiplicativeDomainStarAlgHom E hEpos hE1 A = E (A : Matrix m m ℂ) :=
  rfl

end AlgebraicStructure

end SchwarzMap

namespace Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
/-- The Schwarz inequality is invariant under a simultaneous change of the
matrix index set. -/
theorem IsSchwarzMap.reindexEndomorphism
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hT : IsSchwarzMap T)
    (e : α ≃ β) : IsSchwarzMap (reindexEndomorphism e T) := by
  intro A
  let Φ := Matrix.reindexLinearEquiv ℂ ℂ e e
  have h := hT (Φ.symm A)
  have h' : (Φ (T ((Φ.symm A)ᴴ * Φ.symm A) -
      T (Φ.symm A)ᴴ * T (Φ.symm A))).PosSemidef := by
    exact h.submatrix e.symm
  have hstar : Φ.symm Aᴴ = (Φ.symm A)ᴴ := by
    simp only [Φ, Matrix.symm_reindexLinearEquiv,
      Matrix.coe_reindexLinearEquiv, Matrix.conjTranspose_reindex]
  have hmul : Φ.symm (Aᴴ * A) = (Φ.symm A)ᴴ * Φ.symm A := by
    calc
      Φ.symm (Aᴴ * A) = Φ.symm Aᴴ * Φ.symm A := by
        exact (Matrix.reindexLinearEquiv_mul ℂ ℂ
          e.symm e.symm e.symm Aᴴ A).symm
      _ = (Φ.symm A)ᴴ * Φ.symm A := by rw [hstar]
  change (Φ (T (Φ.symm (Aᴴ * A))) -
    Φ (T (Φ.symm Aᴴ)) * Φ (T (Φ.symm A))).PosSemidef
  rw [hmul, hstar]
  have hprod : Φ (T (Φ.symm A)ᴴ * T (Φ.symm A)) =
      Φ (T (Φ.symm A)ᴴ) * Φ (T (Φ.symm A)) := by
    exact (Matrix.reindexLinearEquiv_mul ℂ ℂ e e e _ _).symm
  rw [map_sub, hprod] at h'
  exact h'

end Matrix

end AbstractMultiplicativeDomain

section TracePreserving

/-!
## Trace-preserving Schwarz maps are unital

A positive trace-preserving endomorphism of a nonzero complex matrix algebra
that satisfies the Schwarz inequality fixes the identity. This supplies one
scalar-normalization prerequisite for Wolf's use of Schwarz maps at the end
of the proof of Theorem 6.16.

The proof uses no complete-positivity hypothesis.  Schwarz at the identity
bounds the trace of `T(1) ^ 2` above by the dimension, while the Hermitian
trace-square inequality bounds it below by the same value.  Its equality case
then forces `T(1)` to be the identity.
-/

variable {D : ℕ}

local notation "MatD" => Matrix (Fin D) (Fin D) ℂ

/-- A positive trace-preserving Schwarz endomorphism of a nonzero complex
matrix algebra is unital.

This auxiliary fact supports the omitted scalar step in Wolf Theorem 6.16 and
is not separately stated there. Source:
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1660--1663. -/
theorem IsPositiveMap.map_one_eq_one_of_tracePreserving_of_isSchwarzMap
    [NeZero D] {T : MatD →ₗ[ℂ] MatD}
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap T) : T 1 = 1 := by
  let B : MatD := T 1
  have hB : B.PosSemidef := hPos 1 Matrix.PosSemidef.one
  have hDef : (B - B ^ 2).PosSemidef := by
    simpa only [B, Matrix.conjTranspose_one, Matrix.one_mul, pow_two] using
      hSchwarz (1 : MatD)
  have hTraceB : B.trace = D := by
    simpa only [B, Matrix.trace_one, Fintype.card_fin] using hTP (1 : MatD)
  have hDefTrace : 0 ≤ (B - B ^ 2).trace.re :=
    (Complex.nonneg_iff.mp hDef.trace_nonneg).1
  have hTraceSqLe : (B ^ 2).trace.re ≤ D := by
    simpa only [Matrix.trace_sub, Complex.sub_re, hTraceB, Complex.natCast_re,
      sub_nonneg] using hDefTrace
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hPurity := hB.isHermitian.trace_re_sq_le_card_mul_trace_sq_re
  have hTraceSqGe : (D : ℝ) ≤ (B ^ 2).trace.re := by
    rw [hTraceB, Complex.natCast_re] at hPurity
    nlinarith
  have hTraceSq : (B ^ 2).trace.re = D := le_antisymm hTraceSqLe hTraceSqGe
  have hPurityEq : B.trace.re ^ 2 = D * (B ^ 2).trace.re := by
    rw [hTraceB, Complex.natCast_re, hTraceSq]
    rw [pow_two]
  obtain ⟨r, hBr⟩ :=
    hB.isHermitian.trace_re_sq_eq_card_mul_trace_sq_re_iff.mp hPurityEq
  have hTraceScalar := hTraceB
  rw [hBr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at hTraceScalar
  have hTraceScalarRe := congrArg Complex.re hTraceScalar
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero,
    sub_zero] at hTraceScalarRe
  have hr : r = 1 := by
    nlinarith only [hDpos, hTraceScalarRe]
  change B = 1
  simp only [hBr, hr, Complex.ofReal_one, one_smul]

end TracePreserving
