/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Analysis.TraceNorm.RectangularTraceNormContinuity
import QICLean.Channel.Schmidt.Decomposition
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Stabilization of trace-norm tests on density inputs

For a complex-linear matrix map acting on the first factor, testing the
output trace norm on joint density matrices needs only a reference as
large as the system input. A pure input attains the largest value when the
input dimension is nonzero. The output need not be Hermitian. This is a
statement about tests on states, not about tests on arbitrary matrices in
the unit ball of the trace norm.

The pure-state and Schmidt-frame argument is the density-input part of
Watrous, *The Theory of Quantum Information*, Section 3.3.2 and
Theorem 3.51.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators InnerProductSpace ComplexOrder

noncomputable section

namespace Matrix

section ReferenceSandwich

variable {a b r s : Type*} [Fintype a] [Fintype b] [Fintype r]
  [DecidableEq a] [DecidableEq b]

/-- On the reference factor, a matrix sandwich takes linear combinations of
the input slices, with coefficients from the two reference matrices. -/
theorem bipartiteSlice_reference_sandwich (V W : Matrix s r ℂ)
    (X : Matrix (a × r) (a × r) ℂ) (i j : s) :
    bipartiteSlice (((1 : Matrix a a ℂ) ⊗ₖ V) * X *
      ((1 : Matrix a a ℂ) ⊗ₖ W)ᴴ) i j =
      ∑ u, ∑ v, (V i u * star (W j v)) • bipartiteSlice X u v := by
  ext x y
  have hleft (v : r) :
      (((1 : Matrix a a ℂ) ⊗ₖ V) * X) (x, i) (y, v) =
        ∑ u, V i u * X (x, u) (y, v) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.one_apply]
  have hright (Z : Matrix (a × s) (a × r) ℂ) :
      (Z * ((1 : Matrix a a ℂ) ⊗ₖ W)ᴴ) (x, i) (y, j) =
        ∑ v, Z (x, i) (y, v) * star (W j v) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.one_apply, conjTranspose_apply,
      apply_ite (starRingEnd ℂ)]
  simp only [bipartiteSlice_apply, hright, hleft, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Acting on the system commutes with an arbitrary sandwich on the
reference. The two reference matrices need not be equal or isometric. -/
theorem tensorMapId_reference_sandwich
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V W : Matrix s r ℂ)
    (X : Matrix (a × r) (a × r) ℂ) :
    tensorMapId T (((1 : Matrix a a ℂ) ⊗ₖ V) * X * ((1 : Matrix a a ℂ) ⊗ₖ W)ᴴ) =
      ((1 : Matrix b b ℂ) ⊗ₖ V) * tensorMapId T X * ((1 : Matrix b b ℂ) ⊗ₖ W)ᴴ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [tensorMapId_apply, bipartiteSlice_reference_sandwich]
  change _ = bipartiteSlice
    (((1 : Matrix b b ℂ) ⊗ₖ V) * tensorMapId T X * ((1 : Matrix b b ℂ) ⊗ₖ W)ᴴ) i j x y
  rw [bipartiteSlice_reference_sandwich]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    bipartiteSlice_apply, tensorMapId_apply]

variable [Fintype s] [DecidableEq r] [DecidableEq s]

omit [Fintype r] [DecidableEq s] in
/-- Tensoring an isometry with the identity on the system gives an isometry. -/
theorem one_kronecker_reference_isometry (V : Matrix s r ℂ) (hV : Vᴴ * V = 1) :
    ((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
    hV, one_kronecker_one]

/-- Embedding the reference by an isometry preserves the amplified output
trace norm, on any matrix input. -/
theorem traceNorm_tensorMapId_reference_isometry
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : Matrix s r ℂ)
    (hV : Vᴴ * V = 1) (X : Matrix (a × r) (a × r) ℂ) :
    traceNorm (tensorMapId T
      (((1 : Matrix a a ℂ) ⊗ₖ V) * X * ((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ)) =
      traceNorm (tensorMapId T X) := by
  rw [tensorMapId_reference_sandwich]
  exact traceNorm_isometry_sandwich _ _ _
    (one_kronecker_reference_isometry V hV) (one_kronecker_reference_isometry V hV)

end ReferenceSandwich

section PureReduction

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]

/-- A bound for the trace norm of a linear map on every unit-vector projector
implies the same bound on all density matrices. No positivity or adjoint
preservation is imposed on the map. -/
theorem traceNorm_density_le_iff_unit_outerProduct
    (S : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (c : ℝ) :
    (∀ X : Matrix a a ℂ, X.PosSemidef → X.trace = 1 →
      traceNorm (S X) ≤ c) ↔
    (∀ v : a → ℂ, star v ⬝ᵥ v = 1 →
      traceNorm (S (vecMulVec v (star v))) ≤ c) := by
  classical
  constructor
  · intro h v hv
    exact h _ (posSemidef_vecMulVec_self_star v) (by rwa [trace_vecMulVec, dotProduct_comm])
  · intro h X hX ht
    let l := hX.isHermitian.eigenvalues
    let w : a → a → ℂ := fun i j ↦ hX.isHermitian.eigenvectorUnitary j i
    have hl : ∑ i, l i = 1 := by
      simpa [ht, Complex.re_sum, l] using
        (congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues).symm
    have hw : ∀ i, star (w i) ⬝ᵥ w i = 1 := by
      intro i
      have hU := (Unitary.mem_iff.mp hX.isHermitian.eigenvectorUnitary.property).1
      have hi := congr_fun (congr_fun hU i) i
      simpa [w, Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
        dotProduct] using hi
    have hdecomp : X = ∑ i, (l i : ℂ) • vecMulVec (w i) (star (w i)) :=
      hX.eq_sum_eigenvalue_smul_eigenprojector
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
    calc
      _ ≤ ∑ i, ‖(l i : ℂ)‖ * traceNorm (S (vecMulVec (w i) (star (w i)))) :=
        traceNorm_sum_smul_le _ _ _
      _ ≤ ∑ i, l i * c := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.norm_real, Real.norm_of_nonneg (hX.eigenvalues_nonneg i)]
        exact mul_le_mul_of_nonneg_left (h _ (hw i)) (hX.eigenvalues_nonneg i)
      _ = c := by rw [← Finset.sum_mul, hl, one_mul]

end PureReduction

section ReferenceCompression

variable {a r : Type*} [Fintype a] [Fintype r] [DecidableEq a]

/-- Every pure input has an isometric realization on a reference of dimension
at most the input dimension. The smaller vector remains normalized. -/
theorem exists_unit_outerProduct_reference_schmidt (v : a × r → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    ∃ (V : Matrix r (Fin (min (Fintype.card a) (Fintype.card r))) ℂ)
      (w : a × Fin (min (Fintype.card a) (Fintype.card r)) → ℂ),
      Vᴴ * V = 1 ∧ star w ⬝ᵥ w = 1 ∧
        vecMulVec v (star v) =
          ((1 : Matrix a a ℂ) ⊗ₖ V) * vecMulVec w (star w) * ((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ := by
  classical
  obtain ⟨l, E, V, _, _, hV, hrepr, _⟩ :=
    exists_schmidtFrames (WithLp.toLp 2 v : EuclideanSpace ℂ (a × r))
  let w : a × Fin (min (Fintype.card a) (Fintype.card r)) → ℂ :=
    fun p ↦ (Real.sqrt (l p.2) : ℂ) * E p.1 p.2
  let K := ((1 : Matrix a a ℂ) ⊗ₖ V)
  have hK : Kᴴ * K = 1 := one_kronecker_reference_isometry V hV
  change schmidtFrameVector l E V = v at hrepr
  have heq : K *ᵥ w = v := by
    ext ⟨x, i⟩
    rw [← hrepr]
    simp only [K, mulVec, dotProduct, Fintype.sum_prod_type_right,
      kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, schmidtFrameVector, w]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hout : K * vecMulVec w (star w) * Kᴴ = vecMulVec v (star v) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star, heq]
  have htr := congrArg Matrix.trace hout
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hK, Matrix.one_mul,
    trace_vecMulVec, trace_vecMulVec, dotProduct_comm w, dotProduct_comm v, hv] at htr
  exact ⟨V, w, hV, htr, hout.symm⟩

private theorem exists_reference_isometry {r s : ℕ} (hrs : r ≤ s) :
    ∃ V : Matrix (Fin s) (Fin r) ℂ, Vᴴ * V = 1 := by
  let V : Matrix (Fin s) (Fin r) ℂ :=
    Matrix.of fun i j ↦ if i = j.castLE hrs then 1 else 0
  refine ⟨V, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp [conjTranspose_apply, V, apply_ite (starRingEnd ℂ), Fin.castLE_inj, eq_comm]

variable {d b k : ℕ}

/-- On joint states, worst-case trace-norm bounds are monotone under enlarging
the reference. This uses isometric embedding, not arbitrary zero extension
of the matrix map. -/
theorem tensorMapId_density_bound_of_le
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ)
    {r s : ℕ} (hrs : r ≤ s) {c : ℝ}
    (h : ∀ X : Matrix (Fin d × Fin s) (Fin d × Fin s) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapId T X) ≤ c) :
    ∀ X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapId T X) ≤ c := by
  intro X hX ht
  obtain ⟨V, hV⟩ := exists_reference_isometry hrs
  let K := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V
  have hK : Kᴴ * K = 1 := one_kronecker_reference_isometry V hV
  have hp : (K * X * Kᴴ).PosSemidef := hX.mul_mul_conjTranspose_same K
  have htrace : (K * X * Kᴴ).trace = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hK, one_mul, ht]
  rw [← traceNorm_tensorMapId_reference_isometry T V hV X]
  exact h _ hp htrace

/-- A reference of dimension `min d k` suffices to test the output trace-norm
bound at reference dimension `k` for any complex-linear map on `d`-dimensional
system inputs. No Hermiticity-preserving assumption is required. -/
theorem tensorMapId_density_bound_iff_min
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ) (c : ℝ) :
    (∀ X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapId T X) ≤ c) ↔
    (∀ X : Matrix (Fin d × Fin (min d k)) (Fin d × Fin (min d k)) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapId T X) ≤ c) := by
  refine ⟨tensorMapId_density_bound_of_le T (min_le_right _ _), ?_⟩
  intro h
  change ∀ X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ, X.PosSemidef → X.trace = 1 →
    traceNorm (tensorMapIdLM T X) ≤ c
  rw [traceNorm_density_le_iff_unit_outerProduct]
  intro v hv
  have hex : ∃ (V : Matrix (Fin k) (Fin (min d k)) ℂ) (w : Fin d × Fin (min d k) → ℂ),
      Vᴴ * V = 1 ∧ star w ⬝ᵥ w = 1 ∧
        vecMulVec v (star v) =
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) * vecMulVec w (star w) *
            ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V)ᴴ := by
    have hc : min (Fintype.card (Fin d)) (Fintype.card (Fin k)) = min d k := by simp
    rw [← hc]
    exact exists_unit_outerProduct_reference_schmidt v hv
  obtain ⟨V, w, hV, hw, hrepr⟩ := hex
  rw [tensorMapIdLM_apply, hrepr, traceNorm_tensorMapId_reference_isometry T V hV]
  exact h _ (posSemidef_vecMulVec_self_star w) (by rwa [trace_vecMulVec, dotProduct_comm])

/-- Tests on density matrices with arbitrary finite reference dimension are
equivalent to tests at the input dimension. This statement does not compare
the result with the diamond norm of a map that is not Hermitian-preserving. -/
theorem tensorMapId_density_bound_iff_input_dimension
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ) (c : ℝ) :
    (∀ r : ℕ, ∀ X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapId T X) ≤ c) ↔
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapId T X) ≤ c) := by
  refine ⟨fun h ↦ h d, fun h r ↦ ?_⟩
  exact (tensorMapId_density_bound_iff_min (k := r) T c).2
    (tensorMapId_density_bound_of_le T (min_le_left _ _) h)

/-- For nonzero system dimension, a unit-vector projector at reference
dimension `d` attains a bound valid at every finite reference dimension. -/
theorem exists_pure_tensorMapId_density_max [NeZero d]
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ) :
    ∃ v : Fin d × Fin d → ℂ, star v ⬝ᵥ v = 1 ∧
      ∀ (r : ℕ) (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ),
        X.PosSemidef → X.trace = 1 →
          traceNorm (tensorMapId T X) ≤
            traceNorm (tensorMapId T (vecMulVec v (star v))) := by
  let P (v : EuclideanSpace ℂ (Fin d × Fin d)) := vecMulVec v.ofLp (star v.ofLp)
  let f : EuclideanSpace ℂ (Fin d × Fin d) → ℝ :=
    fun v ↦ traceNorm (tensorMapIdLM T (P v))
  have hP : Continuous P := by
    refine continuous_matrix fun i j ↦ ?_
    exact (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j).star
  have hf : Continuous f := continuous_traceNorm.comp
    ((tensorMapIdLM T).continuous_of_finiteDimensional.comp hP)
  have he (v : EuclideanSpace ℂ (Fin d × Fin d)) : (P v).trace = 1 ↔ ‖v‖ = 1 := by
    change (vecMulVec v.ofLp (star v.ofLp)).trace = 1 ↔ ‖v‖ = 1
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    constructor
    · intro h
      change ((‖v‖ : ℝ) : ℂ) ^ 2 = 1 at h
      have hh' : ‖v‖ ^ 2 = 1 := by exact_mod_cast h
      nlinarith only [hh', norm_nonneg v]
    · intro h
      simp [h]
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  have hvtrace := (he v).2 (by simpa [Metric.mem_sphere, dist_zero_right] using hv)
  refine ⟨v.ofLp, ?_, ?_⟩
  · simpa only [P, trace_vecMulVec, dotProduct_comm v.ofLp] using hvtrace
  · apply (tensorMapId_density_bound_iff_input_dimension T (f v)).2
    change ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.PosSemidef → X.trace = 1 → traceNorm (tensorMapIdLM T X) ≤ f v
    rw [traceNorm_density_le_iff_unit_outerProduct]
    intro w hw
    let w₂ : EuclideanSpace ℂ (Fin d × Fin d) := WithLp.toLp 2 w
    have hwtrace : (P w₂).trace = 1 := by
      change (vecMulVec w (star w)).trace = 1
      rwa [trace_vecMulVec, dotProduct_comm]
    have hwsphere : w₂ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (he w₂).1 hwtrace
    exact hmax hwsphere

/-- In particular, comparison of two linear maps on the same joint density
input needs only an input-sized reference, even if the second map prepares a
non-Hermitian replacement matrix. -/
theorem tensorMapId_density_difference_bound_iff_input_dimension
    (T S : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ) (c : ℝ) :
    (∀ (r : ℕ) (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ), X.PosSemidef →
      X.trace = 1 → traceNorm (tensorMapId T X - tensorMapId S X) ≤ c) ↔
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, X.PosSemidef →
      X.trace = 1 → traceNorm (tensorMapId T X - tensorMapId S X) ≤ c) := by
  have h {r : ℕ} (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
      tensorMapId (T - S) X = tensorMapId T X - tensorMapId S X := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp [tensorMapId_apply]
  simpa only [h] using tensorMapId_density_bound_iff_input_dimension (T - S) c

end ReferenceCompression

end Matrix
