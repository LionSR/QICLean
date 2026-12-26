/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.FixedPoint.Algebra.AbstractAlgebra
public import QICLean.Channel.FixedPoint.Algebra.Algebra
public import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Channel.Schwarz.TwoPositive
import QICLean.Channel.Choi.Rectangular

/-!
# Conditional expectations onto fixed-point algebras

This file formalizes positive projections onto fixed-point *-subalgebras of
Heisenberg-picture maps, following Wolf Proposition 1.5, Equation (1.40), and
the conditional-expectation step in the proof of Theorem 6.14.

When the fixed-point *-subalgebra is the scalar algebra `ℂ · 1` (as for
primitive channels), the conditional expectation takes the explicit form
`E_σ(X) = (tr(σ X) / tr(σ)) • 1`, where `σ` is the unique positive-definite
stationary state. The explicit density-block formula for the general
irreducible case requires the Wedderburn block decomposition from Wolf
Theorem 6.14.

## Main results

* `IsConditionalExpectation`: predicate stating that a matrix map is positive,
  idempotent, unital, maps into a `StarSubalgebra`, and fixes it pointwise.
* `scalarConditionalExpectation`: the linear map `X ↦ (tr(σX)/tr(σ)) • 1`.
* `scalarConditionalExpectation_idempotent`: `E_σ² = E_σ`.
* `scalarConditionalExpectation_unital`: `E_σ(1) = 1`.
* `scalarConditionalExpectation_absorbs_adjointMap`:
  `E_σ(T*(X)) = E_σ(X)` when `T(σ) = σ`.
* `adjointMap_absorbs_scalarConditionalExpectation`:
  `T*(E_σ(X)) = E_σ(X)` when `T` is trace-preserving.
* `scalarConditionalExpectation_isConditionalExpectation`:
  the scalar fixed-point algebra case.
* `meanErgodicAdjoint_isConditionalExpectation`:
  the mean-ergodic adjoint projection onto the full fixed-point algebra.

## Cross-references

* Wolf Proposition 6.6 (Similarity preserving irreducibility):
  `QICLean.Channel.Irreducible.Similarity`.
* Wolf Proposition 6.8 (Hermitian fixed-point decomposition):
  `QICLean.Channel.FixedPoint.MeanErgodic.Cesaro`,
  `IsPositiveMap.posSemidef_parts_of_hermitian_fixedPoint`.
* Wolf Theorems 6.12-6.13 (fixed-point *-algebra and Kraus commutant):
  `QICLean.Channel.FixedPoint.Algebra.Algebra`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 1.5,
  Equation (1.40), and the proof of Theorem 6.14]
-/

@[expose] public section

open scoped Kronecker Matrix ComplexOrder MatrixOrder Matrix.Norms.Frobenius BigOperators
open Matrix Finset Complex

namespace Kraus

variable {d D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ## Abstract conditional expectation -/

/-- A **conditional expectation** onto a matrix `StarSubalgebra` `S` is a
positive complex-linear map that is idempotent, unital, maps into `S`, and
fixes every element of `S`.

Source: Wolf, Proposition 1.5 and Equation (1.40), local source
`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 545--570. -/
structure IsConditionalExpectation {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (S : StarSubalgebra ℂ (Matrix n n ℂ)) : Prop where
  /-- Positivity: positive semidefinite matrices have positive semidefinite images. -/
  positive : IsPositiveMap E
  /-- Idempotent: `E(E(X)) = E(X)`. -/
  idempotent : ∀ X, E (E X) = E X
  /-- Unital: `E(1) = 1`. -/
  unital : E 1 = 1
  /-- Range contained in `S`. -/
  range_subset : ∀ X, E X ∈ S
  /-- Fixes `S` pointwise. -/
  fixes : ∀ X, X ∈ S → E X = X

/-! ## Scalar conditional expectation -/

/-- The **scalar conditional expectation** weighted by `σ`:

`E_σ(X) = (tr(σ X) / tr(σ)) • 1`.

This is the scalar-algebra specialization of Wolf Equation (1.40), where the
fixed-point *-subalgebra of the adjoint map is `ℂ · 1`.

The definition does not require `trace σ ≠ 0`; when `trace σ = 0` the map
sends everything to zero. The nonzero-trace hypothesis is instead required
by the theorems that use this map (idempotence, unitality, etc.). -/
noncomputable def scalarConditionalExpectation
    (σ : Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := (trace (σ * X) / trace σ) • (1 : Mat)
  map_add' X Y := by
    change (trace (σ * (X + Y)) / trace σ) • (1 : Mat) =
      (trace (σ * X) / trace σ) • 1 + (trace (σ * Y) / trace σ) • 1
    rw [mul_add, trace_add, add_div, add_smul]
  map_smul' c X := by
    simp only [RingHom.id_apply, smul_smul]
    congr 1
    rw [Algebra.mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]

@[simp]
theorem scalarConditionalExpectation_apply
    (σ : Mat) (X : Mat) :
    scalarConditionalExpectation σ X =
      (trace (σ * X) / trace σ) • (1 : Mat) := rfl

/-- `E_σ(1) = 1`: the scalar conditional expectation is unital. -/
@[simp]
theorem scalarConditionalExpectation_unital
    (σ : Mat) (hσ_tr : trace σ ≠ 0) :
    scalarConditionalExpectation σ 1 = (1 : Mat) := by
  simp [scalarConditionalExpectation_apply, mul_one, div_self hσ_tr]

/-- `E_σ(E_σ(X)) = E_σ(X)`: the scalar conditional expectation is
idempotent. -/
theorem scalarConditionalExpectation_idempotent
    (σ : Mat) (hσ_tr : trace σ ≠ 0) (X : Mat) :
    scalarConditionalExpectation σ
      (scalarConditionalExpectation σ X) =
      scalarConditionalExpectation σ X := by
  simp only [scalarConditionalExpectation_apply]
  congr 1
  rw [Algebra.mul_smul_comm, mul_one, trace_smul, smul_eq_mul,
    div_mul_cancel₀ (trace (σ * X)) hσ_tr]

/-- `E_σ` maps every matrix to a scalar multiple of `1`. -/
theorem scalarConditionalExpectation_range_scalar
    (σ : Mat) (X : Mat) :
    ∃ c : ℂ, scalarConditionalExpectation σ X = c • (1 : Mat) :=
  ⟨trace (σ * X) / trace σ, rfl⟩

/-- `E_σ(c • 1) = c • 1`: the scalar conditional expectation fixes scalar
matrices. -/
theorem scalarConditionalExpectation_fixes_scalar
    (σ : Mat) (hσ_tr : trace σ ≠ 0) (c : ℂ) :
    scalarConditionalExpectation σ (c • (1 : Mat)) =
      c • (1 : Mat) := by
  simp only [scalarConditionalExpectation_apply, Algebra.mul_smul_comm, mul_one,
    trace_smul, smul_eq_mul, mul_div_cancel_right₀ c hσ_tr]

/-! ## Commutation with the adjoint map -/

/-- `E_σ` absorbs the adjoint map: `E_σ(adjointMap K X) = E_σ(X)`,
provided `σ` is a fixed point of `map K`.

This uses the Kraus adjointness identity
`tr(ρ · map K X) = tr(adjointMap K ρ · X)`. -/
theorem scalarConditionalExpectation_absorbs_adjointMap
    (σ : Mat)
    (K : Fin d → Mat) (hσ_fix : map K σ = σ) (X : Mat) :
    scalarConditionalExpectation σ (adjointMap K X) =
      scalarConditionalExpectation σ X := by
  simp only [scalarConditionalExpectation_apply]
  congr 1
  have : trace (σ * adjointMap K X) = trace (σ * X) :=
    calc trace (σ * adjointMap K X)
        = trace (adjointMap K X * σ) := trace_mul_comm σ (adjointMap K X)
      _ = trace (X * map K σ) := by
          rw [← trace_mul_map_eq_trace_adjointMap_mul K X σ]
      _ = trace (X * σ) := by rw [hσ_fix]
      _ = trace (σ * X) := trace_mul_comm X σ
  rw [this]

/-- The adjoint map absorbs `E_σ`: `adjointMap K (E_σ(X)) = E_σ(X)`,
provided `K` is trace-preserving (equivalently, `adjointMap K` is unital). -/
theorem adjointMap_absorbs_scalarConditionalExpectation
    (σ : Mat)
    (K : Fin d → Mat) (h_tp : IsTP K) (X : Mat) :
    adjointMap K (scalarConditionalExpectation σ X) =
      scalarConditionalExpectation σ X := by
  simp only [scalarConditionalExpectation_apply, adjointMap_smul,
    adjointMap_one_of_isTP K h_tp]

/-! ## Complete positivity and weighted trace preservation -/

/-- **Wolf Corollary 6.6, CP part.**

The scalar conditional expectation `E_σ` is completely positive whenever `σ`
is positive semidefinite.

The normalized Choi matrix of `E_σ` is `(D tr σ)⁻¹ • (1 ⊗ₖ σᵀ)`, which is positive
semidefinite. When `σ = 0` the scale factor is `0`, by the convention `0⁻¹ = 0`. -/
theorem scalarConditionalExpectation_isCPMap
    (σ : Mat) (hσ : σ.PosSemidef) :
    IsCPMap (scalarConditionalExpectation σ) := by
  rw [ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef]
  have h : ChoiRectangular.choiMatrix (scalarConditionalExpectation σ) =
      ((D : ℂ)⁻¹ * σ.trace⁻¹) • ((1 : Mat) ⊗ₖ σᵀ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [ChoiRectangular.choiMatrix_apply_single, scalarConditionalExpectation_apply,
      trace_mul_single]
    simp
    ring
  rw [h]
  exact (PosSemidef.one.kronecker hσ.transpose).smul
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg D)) (inv_nonneg.2 hσ.trace_nonneg))

/-- **Wolf Corollary 6.6, trace-preservation part.**

The scalar conditional expectation `E_σ` preserves the σ-weighted trace:
`tr(σ · E_σ(X)) = tr(σ · X)` for every `X`, provided `tr σ ≠ 0`.

This is the Heisenberg-picture analogue of trace preservation relative to
the stationary state `σ`. -/
theorem scalarConditionalExpectation_preserves_weighted_trace
    (σ : Mat) (hσ_tr : Matrix.trace σ ≠ 0) (X : Mat) :
    Matrix.trace (σ * scalarConditionalExpectation σ X) =
      Matrix.trace (σ * X) := by
  rw [scalarConditionalExpectation_apply, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ hσ_tr]

/-! ## Conditional expectation onto the adjoint fixed-point *-subalgebra -/

/-- Scalar fixed-point algebra conditional expectation.

When a TP Kraus family has `ρ` as a positive-definite fixed point of the
Schrödinger map, and the adjoint fixed-point set consists only of scalar
matrices, the scalar conditional expectation `E_ρ` is a conditional
expectation onto the adjoint fixed-point `StarSubalgebra`.

Source: Wolf, Equation (1.40), specialized to the scalar algebra. -/
theorem scalarConditionalExpectation_isConditionalExpectation
    [NeZero D]
    (K : Fin d → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ)
    (h_scalar : ∀ X : Mat, X ∈ adjointFixedPoints K →
      ∃ c : ℂ, X = c • (1 : Mat)) :
    IsConditionalExpectation (n := Fin D)
      (scalarConditionalExpectation ρ)
      (adjointFixedPointsStarSubalgebra K h_tp hρ hρ_fix) where
  positive := (scalarConditionalExpectation_isCPMap ρ hρ.posSemidef).isPositiveMap
  idempotent := scalarConditionalExpectation_idempotent ρ
    (ne_of_gt hρ.trace_pos)
  unital := scalarConditionalExpectation_unital ρ
    (ne_of_gt hρ.trace_pos)
  range_subset X := by
    rw [mem_adjointFixedPointsStarSubalgebra]
    exact adjointMap_absorbs_scalarConditionalExpectation ρ K h_tp X
  fixes X hX := by
    rw [mem_adjointFixedPointsStarSubalgebra] at hX
    obtain ⟨c, hc⟩ := h_scalar X hX
    rw [hc]
    exact scalarConditionalExpectation_fixes_scalar ρ
      (ne_of_gt hρ.trace_pos) c

/-! ## General conditional expectation via the mean-ergodic projection

When the Heisenberg-picture map (the trace adjoint) is unital and Schwarz, and
the Schrödinger-picture map has a positive definite fixed point, the trace
adjoint of the mean-ergodic projection is a conditional expectation onto the
fixed-point star-subalgebra of the Heisenberg map.  This is the general case
used in the proof of Wolf Theorem 6.14.

The formula follows from the finite-dimensional mean-ergodic theorem: the
projection `P*` is idempotent, unital, and fixes exactly the fixed points of
`T*`.  The star-algebra structure of those fixed points is supplied by the
abstract Schwarz-map algebra theorem (Wolf Theorem 6.12), so the target is a
bona fide `StarSubalgebra`. -/

/-- Conditional expectation from the adjoint mean-ergodic projection.

Let `T : M_D(ℂ) → M_D(ℂ)` be a positive trace-preserving linear map whose
trace adjoint `T*` satisfies the Schwarz inequality.  If `T` has a positive
definite fixed point `ρ`, then the adjoint of the mean-ergodic projection of
`T` is a conditional expectation onto the fixed-point star-subalgebra of
`T*`.  The construction is uniform in the period `h` of `T`.

This generalizes `Kraus.scalarConditionalExpectation` from the scalar (h = 1)
case to arbitrary dimension of the fixed-point algebra.

Reference: Wolf, *Quantum Channels & Operations*, Equation (6.14) and the
proof of Theorem 6.14; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`,
lines 226–269 and 1488–1492. -/
theorem meanErgodicAdjoint_isConditionalExpectation
    (T : Mat →ₗ[ℂ] Mat) (hT_pos : IsPositiveMap T) (hT_tp : IsTracePreservingMap T)
    (hTstar_schwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : T ρ = ρ) :
    IsConditionalExpectation (n := Fin D)
      (Matrix.traceAdjointMap
        (LinearMap.meanErgodicProjection T
          (hT_pos.hasBoundedOrbits_of_tracePreserving hT_tp)
          (𝕜 := ℂ) (E := Mat)))
      (SchwarzMap.fixedPointsStarSubalgebra (Matrix.traceAdjointMap T)
        hT_pos.traceAdjointMap
        (isTracePreservingMap_iff_traceAdjointMap_one.mp hT_tp)
        hTstar_schwarz hρ (by
          simpa [Matrix.traceAdjointMap_traceAdjointMap] using hρ_fix)) := by
  set Pstar := Matrix.traceAdjointMap
    (LinearMap.meanErgodicProjection T
      (hT_pos.hasBoundedOrbits_of_tracePreserving hT_tp)
      (𝕜 := ℂ) (E := Mat))
  obtain ⟨hPstar_pos, hPstar_one, hPstar_idemp, _, hPstar_fixed⟩ :=
    hT_pos.traceAdjoint_meanErgodicProjection_isPositiveUnitalRetraction hT_tp
  exact
  { positive := hPstar_pos
    idempotent := hPstar_idemp
    unital := hPstar_one
    range_subset := fun Y ↦ by
      have hfix : Matrix.traceAdjointMap T (Pstar Y) = Pstar Y :=
        ((hPstar_fixed (Pstar Y)).mp (hPstar_idemp Y))
      rw [SchwarzMap.mem_fixedPointsStarSubalgebra]
      exact hfix
    fixes := fun Y hY ↦ by
      rw [SchwarzMap.mem_fixedPointsStarSubalgebra] at hY
      exact (hPstar_fixed Y).mpr hY }

end Kraus
