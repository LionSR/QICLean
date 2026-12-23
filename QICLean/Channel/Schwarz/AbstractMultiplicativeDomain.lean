/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Analysis.TraceInequality.TracePurity
public import Mathlib.Algebra.Star.Subalgebra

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
* `SchwarzMap.eq_zero_of_forall_quadratic_posSemidef`: a matrix-valued
  quadratic in a real parameter, positive semidefinite for every value of
  the parameter and with zero constant term, has zero linear coefficient;
  the completing-the-square step reused by the Wolf Ch5 line-198 equality
  criterion for the two-variable operator Schwarz inequality.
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

variable {n : Type*} [Fintype n]

local notation "Mat" => Matrix n n ℂ

/-- A complex-linear matrix map satisfies the Schwarz inequality when

\(E(A^\dagger A)-E(A^\dagger)E(A)\)

is positive semidefinite for every \(A\).

This is Wolf, Equation (5.2), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 156--164. -/
def IsSchwarzMap (E : Mat →ₗ[ℂ] Mat) : Prop :=
  ∀ A, (E (Aᴴ * A) - E Aᴴ * E A).PosSemidef

namespace SchwarzMap

/-- The right multiplicative domain of \(E\), following Wolf's convention:
it consists of those \(A\) for which right multiplication by \(A\) is preserved.

Source: Wolf, Equation (5.11), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--386. -/
def rightMultiplicativeDomain (E : Mat →ₗ[ℂ] Mat) : Set Mat :=
  {A | ∀ X, E (X * A) = E X * E A}

/-- The left multiplicative domain of \(E\), following Wolf's convention:
it consists of those \(A\) for which left multiplication by \(A\) is preserved.

Source: Wolf, Equation (5.12), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 387--389. -/
def leftMultiplicativeDomain (E : Mat →ₗ[ℂ] Mat) : Set Mat :=
  {A | ∀ X, E (A * X) = E A * E X}

/-- The multiplicative domain is the intersection of the right and left domains.

Source: Wolf, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 391--392. -/
def multiplicativeDomain (E : Mat →ₗ[ℂ] Mat) : Set Mat :=
  rightMultiplicativeDomain E ∩ leftMultiplicativeDomain E

/-- If a real quadratic form `t ↦ t * b + t ^ 2 * d` is nonnegative for every
`t : ℝ`, then its linear coefficient `b` vanishes (evaluate at small positive
and negative `t`).

Source: Wolf, *Quantum Channels & Operations*, Chapter 5, the quadratic-form
step of the multiplicative-domain argument, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 391--392. -/
theorem linear_eq_zero_of_quadratic_nonneg
    (b d : ℝ) (h : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * d) :
    b = 0 := by
  have hd : 0 ≤ d := by
    have hpos := h 1
    have hneg := h (-1)
    norm_num at hpos hneg
    linarith
  have hd1 : 0 < d + 1 := by linarith
  have hspecial := h (-b / (d + 1))
  field_simp [ne_of_gt hd1] at hspecial
  nlinarith [sq_nonneg b]

/-- A matrix-valued quadratic which is positive semidefinite for every real
parameter and has zero constant term must have zero linear coefficient. -/
theorem eq_zero_of_forall_quadratic_posSemidef
    {m : Type*} [Finite m] {B D : Matrix m m ℂ}
    (h : ∀ t : ℝ,
      (((t : ℂ) • B) + ((t ^ 2 : ℝ) : ℂ) • D).PosSemidef) :
    B = 0 := by
  classical
  let := Fintype.ofFinite m
  apply Matrix.eq_zero_of_forall_star_dotProduct_mulVec_eq_zero
  intro x
  let b : ℂ := star x ⬝ᵥ B *ᵥ x
  let d : ℂ := star x ⬝ᵥ D *ᵥ x
  have hq (t : ℝ) : 0 ≤ (t : ℂ) * b + ((t ^ 2 : ℝ) : ℂ) * d := by
    have ht := (h t).dotProduct_mulVec_nonneg x
    simpa [b, d, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] using ht
  have hbre : b.re = 0 := by
    apply linear_eq_zero_of_quadratic_nonneg b.re d.re
    intro t
    have ht := (Complex.nonneg_iff.mp (hq t)).1
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using ht
  have hbim : b.im = 0 := by
    have hplus := (Complex.nonneg_iff.mp (hq 1)).2
    have hminus := (Complex.nonneg_iff.mp (hq (-1))).2
    norm_num [Complex.mul_im] at hplus hminus
    linarith
  exact Complex.ext hbre hbim

private theorem schwarz_cross_terms
    (E : Mat →ₗ[ℂ] Mat) (hE : IsSchwarzMap E)
    (A : Mat)
    (hA : E (Aᴴ * A) = E Aᴴ * E A) (Y : Mat) :
    E (Aᴴ * Y) = E Aᴴ * E Y ∧
      E (Yᴴ * A) = E Yᴴ * E A := by
  let L : Mat := E (Aᴴ * Y) - E Aᴴ * E Y
  let R : Mat := E (Yᴴ * A) - E Yᴴ * E A
  let Q : Mat := E (Yᴴ * Y) - E Yᴴ * E Y
  have hreal (t : ℝ) :
      (((t : ℂ) • (L + R)) + ((t ^ 2 : ℝ) : ℂ) • Q).PosSemidef := by
    have hexpand :
        E ((A + (t : ℂ) • Y)ᴴ * (A + (t : ℂ) • Y)) -
            E (A + (t : ℂ) • Y)ᴴ * E (A + (t : ℂ) • Y) =
          ((t : ℂ) • (L + R)) + ((t ^ 2 : ℝ) : ℂ) • Q := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      rw [show star (t : ℂ) = (t : ℂ) by simp]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.smul_mul, map_add, map_smul]
      rw [hA]
      simp only [smul_add, Complex.coe_smul, Complex.ofReal_pow]
      module
    rw [← hexpand]
    exact hE (A + (t : ℂ) • Y)
  have hsum : L + R = 0 := eq_zero_of_forall_quadratic_posSemidef hreal
  have himag (t : ℝ) :
      (((t : ℂ) • ((Complex.I : ℂ) • L - (Complex.I : ℂ) • R)) +
        ((t ^ 2 : ℝ) : ℂ) • Q).PosSemidef := by
    have hexpand :
        E ((A + ((t : ℂ) * Complex.I) • Y)ᴴ *
              (A + ((t : ℂ) * Complex.I) • Y)) -
            E (A + ((t : ℂ) * Complex.I) • Y)ᴴ *
              E (A + ((t : ℂ) * Complex.I) • Y) =
          ((t : ℂ) • ((Complex.I : ℂ) • L - (Complex.I : ℂ) • R)) +
            ((t ^ 2 : ℝ) : ℂ) • Q := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      rw [show star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) by simp]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.smul_mul, map_add, map_smul]
      rw [hA]
      simp only [neg_smul, smul_add, smul_neg, Complex.coe_smul,
        Complex.ofReal_pow]
      have hz :
          -(((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) =
            ((t ^ 2 : ℝ) : ℂ) := by
        calc
          -(((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) =
              -((t : ℂ) ^ 2 * Complex.I ^ 2) := by ring
          _ = ((t ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; norm_num
      simp only [smul_smul]
      simp_rw [← neg_smul]
      rw [hz]
      module
    rw [← hexpand]
    exact hE (A + ((t : ℂ) * Complex.I) • Y)
  have hdiff : (Complex.I : ℂ) • L - (Complex.I : ℂ) • R = 0 :=
    eq_zero_of_forall_quadratic_posSemidef himag
  have hL : L = 0 := by
    have hR : R = -L := eq_neg_of_add_eq_zero_right hsum
    rw [hR, smul_neg, sub_neg_eq_add, ← add_smul] at hdiff
    exact (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have hR : R = 0 := by
    rw [hL, zero_add] at hsum
    exact hsum
  exact ⟨sub_eq_zero.mp hL, sub_eq_zero.mp hR⟩

/-- Wolf's right multiplicative-domain characterization.

For an arbitrary complex-linear map satisfying the Schwarz inequality,
equality at \(A^\dagger A\) is equivalent to preservation of every product
\(XA\).

Source: Wolf, Equation (5.13), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 399--410. -/
theorem mem_rightMultiplicativeDomain_iff
    (E : Mat →ₗ[ℂ] Mat) (hE : IsSchwarzMap E) (A : Mat) :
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
    (E : Mat →ₗ[ℂ] Mat) (hE : IsSchwarzMap E) (A : Mat) :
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
    (E : Mat →ₗ[ℂ] Mat) (hE : IsSchwarzMap E) (A : Mat) :
    A ∈ multiplicativeDomain E ↔
      E (Aᴴ * A) = E Aᴴ * E A ∧
        E (A * Aᴴ) = E A * E Aᴴ := by
  rw [multiplicativeDomain, Set.mem_inter_iff,
    mem_rightMultiplicativeDomain_iff E hE A,
    mem_leftMultiplicativeDomain_iff E hE A]

section AlgebraicStructure

variable [DecidableEq n]

/-- For a unital complex-linear map `E`, the right multiplicative domain
$\mathcal{A}_R(E) = \{A \mid \forall X,\, E(XA) = E(X)E(A)\}$ is a unital subalgebra.

Source: Wolf, Theorem 5.7, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--410. -/
noncomputable def rightMultiplicativeDomainSubalgebra
    (E : Mat →ₗ[ℂ] Mat) (hE1 : E 1 = 1) : Subalgebra ℂ Mat where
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
    (E : Mat →ₗ[ℂ] Mat) (hE1 : E 1 = 1) : Subalgebra ℂ Mat where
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
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1) :
    StarSubalgebra ℂ Mat where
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
    (E : Mat →ₗ[ℂ] Mat) (hE1 : E 1 = 1) (A : Mat) :
    A ∈ rightMultiplicativeDomainSubalgebra E hE1 ↔ A ∈ rightMultiplicativeDomain E :=
  Iff.rfl

@[simp] theorem mem_leftMultiplicativeDomainSubalgebra
    (E : Mat →ₗ[ℂ] Mat) (hE1 : E 1 = 1) (A : Mat) :
    A ∈ leftMultiplicativeDomainSubalgebra E hE1 ↔ A ∈ leftMultiplicativeDomain E :=
  Iff.rfl

@[simp] theorem mem_multiplicativeDomainStarSubalgebra
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1) (A : Mat) :
    A ∈ multiplicativeDomainStarSubalgebra E hEpos hE1 ↔ A ∈ multiplicativeDomain E :=
  Iff.rfl

/-- The restriction of a unital positive linear map `E` to its multiplicative domain
is a `*`-algebra homomorphism.

Source: Wolf, Theorem 5.7, local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 383--410. -/
noncomputable def multiplicativeDomainStarAlgHom
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1) :
    ↥(multiplicativeDomainStarSubalgebra E hEpos hE1) →⋆ₐ[ℂ] Mat where
  toFun A := E (A : Mat)
  map_one' := hE1
  map_mul' A B := A.property.2 (B : Mat)
  map_zero' := map_zero E
  map_add' A B := map_add E (A : Mat) (B : Mat)
  commutes' μ := by
    simp only [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one, map_smul,
      hE1]
  map_star' A := by
    change E (A : Mat)ᴴ = (E (A : Mat))ᴴ
    exact hEpos.map_conjTranspose (A : Mat)

@[simp] theorem multiplicativeDomainStarAlgHom_apply
    (E : Mat →ₗ[ℂ] Mat) (hEpos : IsPositiveMap E) (hE1 : E 1 = 1)
    (A : ↥(multiplicativeDomainStarSubalgebra E hEpos hE1)) :
    multiplicativeDomainStarAlgHom E hEpos hE1 A = E (A : Mat) :=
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
    nlinarith
  change B = 1
  simp only [hBr, hr, Complex.ofReal_one, one_smul]

end TracePreserving
