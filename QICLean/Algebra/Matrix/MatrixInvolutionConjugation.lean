/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Continuity
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Conjugation by an involution

For an involution \(Q\) and an operation \(\mathrm{op}\) on square matrices
with \(\mathrm{op}(QX)=\mathrm{op}(X)Q\), the equation
\(Q\mathrm{op}(X)Q=X\) is equivalent to \(\mathrm{op}(QX)=QX\).

## Main result

* `Matrix.swapCombined_fixed_iff_leftMul`: the equivalence above.

Source: arXiv:1703.09188, Section `othersymmetries`, lines 1295--1322.

Moved from TNLean, `TNLean/Algebra/MatrixInvolutionConjugation.lean`
at commit `49b78ed821` (Apache-2.0).

Also includes the merged declarations for: Entrywise conjugation of matrices.
-/

@[expose] public section

section MatrixInvolutionConjugationSection

namespace Matrix

/-- For an involution \(Q\), an operation satisfying
\(\mathrm{op}(QX)=\mathrm{op}(X)Q\) converts the equation
\(Q\mathrm{op}(X)Q=X\) into \(\mathrm{op}(QX)=QX\).
This is the matrix argument in arXiv:1703.09188, Section `othersymmetries`,
lines 1295--1322, and Lemma `lemma:sym-trafo-swap`. -/
theorem swapCombined_fixed_iff_leftMul {n : Type*} [Fintype n] [DecidableEq n]
    (Q X : Matrix n n ℂ) (hQ : Q * Q = 1)
    (op : Matrix n n ℂ → Matrix n n ℂ) (hop : op (Q * X) = op X * Q) :
    Q * op X * Q = X ↔ op (Q * X) = Q * X := by
  rw [hop]
  constructor
  · intro h
    simpa only [← Matrix.mul_assoc, hQ, Matrix.one_mul] using
      congrArg (fun Y ↦ Q * Y) h
  · intro h
    calc
      Q * op X * Q = Q * (op X * Q) := Matrix.mul_assoc ..
      _ = Q * (Q * X) := congrArg (fun Y ↦ Q * Y) h
      _ = X := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]

end Matrix

end MatrixInvolutionConjugationSection

section EntrywiseConjugationSection

variable {D : ℕ}

namespace Matrix

/-- Entrywise conjugation of a matrix is an involution. -/
@[simp] theorem map_starRingEnd_map_starRingEnd {m n : Type*} (X : Matrix m n ℂ) :
    (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by
  ext i j
  simp [Matrix.map_apply]

/-- Entrywise conjugation of a matrix is an involution, composed-function form. -/
@[simp] theorem map_starRingEnd_comp_starRingEnd {m n : Type*} (X : Matrix m n ℂ) :
    X.map (⇑(starRingEnd ℂ) ∘ ⇑(starRingEnd ℂ)) = X := by
  ext i j
  simp [Matrix.map_apply]

/-- Entrywise conjugation is anti-linear: it conjugates scalars. -/
theorem map_smul_starRingEnd {m n : Type*} (c : ℂ) (X : Matrix m n ℂ) :
    (c • X).map (starRingEnd ℂ) = star c • X.map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.map_apply]

end Matrix

/-- Transport of a matrix endomorphism along entrywise complex conjugation:
`Φ ↦ σ ∘ Φ ∘ σ`, where `σ X = X.map (starRingEnd ℂ)` is the anti-linear
involution given by entrywise conjugation. Both anti-linear factors conjugate
the scalars, so the composite is again linear.

This is the anti-linear conjugacy through which entrywise conjugation of a
tensor acts on its transfer map (arXiv:1606.00608, lines 219--225). -/
noncomputable def entrywiseConjTransport
    (Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun X := (Φ (X.map (starRingEnd ℂ))).map (starRingEnd ℂ)
  map_add' X Y := by
    rw [Matrix.map_add (starRingEnd ℂ) (map_add (starRingEnd ℂ)) X Y, map_add,
      Matrix.map_add (starRingEnd ℂ) (map_add (starRingEnd ℂ))]
  map_smul' c X := by
    rw [Matrix.map_smul_starRingEnd, map_smul, Matrix.map_smul_starRingEnd, star_star]
    rfl

@[simp] theorem entrywiseConjTransport_apply
    (Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    entrywiseConjTransport Φ X = (Φ (X.map (starRingEnd ℂ))).map (starRingEnd ℂ) := rfl

/-- Transport along entrywise conjugation is an involution on endomorphisms. -/
@[simp] theorem entrywiseConjTransport_entrywiseConjTransport
    (Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    entrywiseConjTransport (entrywiseConjTransport Φ) = Φ := by
  apply LinearMap.ext
  intro X
  simp

/-- Transport along entrywise conjugation is multiplicative for composition. -/
theorem entrywiseConjTransport_mul
    (Φ Ψ : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    entrywiseConjTransport (Φ * Ψ) =
      entrywiseConjTransport Φ * entrywiseConjTransport Ψ := by
  apply LinearMap.ext
  intro X
  simp [mul_apply_eq_comp]

/-- Transport along entrywise conjugation sends the scalar `μ` to `conj μ`. -/
theorem entrywiseConjTransport_algebraMap (μ : ℂ) :
    entrywiseConjTransport
        (algebraMap ℂ (Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) μ) =
      algebraMap ℂ (Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (star μ) := by
  apply LinearMap.ext
  intro X
  rw [entrywiseConjTransport_apply, Module.algebraMap_end_apply,
    Module.algebraMap_end_apply, Matrix.map_smul_starRingEnd,
    Matrix.map_starRingEnd_map_starRingEnd]

/-- Transport along entrywise conjugation as a ring automorphism of the
endomorphism ring of the matrix space. On scalars it acts by complex
conjugation (`entrywiseConjTransport_algebraMap`), so it is a ring
automorphism but not an algebra automorphism. -/
noncomputable def entrywiseConjTransportRingEquiv (D : ℕ) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) ≃+*
      Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) where
  toFun := entrywiseConjTransport
  invFun := entrywiseConjTransport
  left_inv := entrywiseConjTransport_entrywiseConjTransport
  right_inv := entrywiseConjTransport_entrywiseConjTransport
  map_mul' := entrywiseConjTransport_mul
  map_add' Φ Ψ := by
    apply LinearMap.ext
    intro X
    simp [Matrix.map_add (starRingEnd ℂ) (map_add (starRingEnd ℂ))]

end EntrywiseConjugationSection
