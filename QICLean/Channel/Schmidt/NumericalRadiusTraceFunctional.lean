/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization
import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Algebra.PartialTrace
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Amplified scalar trace functionals

The amplification of the functional `P ↦ tr(A P)` has no reference advantage
on density inputs, even when the observable is not Hermitian. Its trace norm
can be tested by a unitary on the reference space. After diagonalizing that
unitary, only the positive diagonal reference blocks of the input contribute.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Finset

noncomputable section

namespace Matrix

variable {a r : Type*} [Fintype a] [Fintype r] [DecidableEq r]

/-- The trace pairing with a fixed, not necessarily Hermitian matrix, viewed
as a map into a one-dimensional matrix algebra. -/
def scalarTraceFunctional (A : Matrix a a ℂ) : Matrix a a ℂ →ₗ[ℂ] Matrix Unit Unit ℂ where
  toFun P := fun _ _ ↦ (A * P).trace
  map_add' P Q := by
    ext i j
    change (A * (P + Q)).trace = (A * P).trace + (A * Q).trace
    rw [Matrix.mul_add, trace_add]
  map_smul' c P := by
    ext i j
    change (A * (c • P)).trace = c • (A * P).trace
    rw [Matrix.mul_smul, trace_smul]

@[simp]
theorem scalarTraceFunctional_apply (A P : Matrix a a ℂ) (i j : Unit) :
    scalarTraceFunctional A P i j = (A * P).trace := rfl

/-- After dropping the singleton output index, the amplified trace pairing is
the partial trace weighted by the observable on the physical system. -/
theorem reindex_tensorMapId_scalarTraceFunctional (A : Matrix a a ℂ)
    (P : Matrix (a × r) (a × r) ℂ) :
    reindex (Equiv.uniqueProd r Unit) (Equiv.uniqueProd r Unit)
        (tensorMapId (scalarTraceFunctional A) P) =
      partialTraceLeft ((A ⊗ₖ (1 : Matrix r r ℂ)) * P) := by
  classical
  ext i j
  change (A * bipartiteSlice P i j).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bipartiteSlice_apply,
    partialTraceLeft_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp [mul_ite, ite_mul]

/-- A trace test on the retained reference is the tensor product of the
observable and the reference test. -/
theorem trace_mul_partialTraceLeft_weighted (A : Matrix a a ℂ) (V : Matrix r r ℂ)
    (P : Matrix (a × r) (a × r) ℂ) :
    (V * partialTraceLeft ((A ⊗ₖ (1 : Matrix r r ℂ)) * P)).trace =
      ((A ⊗ₖ V) * P).trace := by
  classical
  rw [trace_mul_comm V, trace_partialTraceLeft_mul, trace_mul_comm _ (1 ⊗ₖ V),
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A diagonal reference test produces a weighted sum of traces on the
principal reference blocks of the joint input. -/
theorem trace_kronecker_diagonal_mul_eq_sum_slices (A : Matrix a a ℂ) (v : r → ℂ)
    (P : Matrix (a × r) (a × r) ℂ) :
    ((A ⊗ₖ diagonal v) * P).trace = ∑ i, v i * (A * bipartiteSlice P i i).trace := by
  rw [← trace_mul_partialTraceLeft_weighted, ← reindex_tensorMapId_scalarTraceFunctional]
  simp only [trace, Matrix.diag, diagonal_mul]
  rfl

/-- The trace norm of a square matrix is attained by a left unitary test,
even when the matrix is singular. -/
theorem exists_unitary_norm_trace_mul_eq_rectangularTraceNorm (B : Matrix r r ℂ) :
    ∃ V ∈ unitaryGroup r ℂ, ‖(V * B).trace‖ = rectangularTraceNorm B := by
  obtain ⟨U, hU, h⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq_trace_sqrt B
  refine ⟨Uᴴ, Unitary.star_mem hU, ?_⟩
  have heq : (Uᴴ * B).trace = star ((Bᴴ * U).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [heq, norm_star, h, rectangularTraceNorm_eq_re_trace_sqrt_gram]
  exact congrArg Complex.re (Complex.norm_of_nonneg'
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))).trace_nonneg)


/-- A unitary has a diagonalization whose diagonal entries are phases.
Use simultaneous diagonalization of its commuting real and imaginary parts. -/
theorem exists_unitary_diagonal_phases {V : Matrix r r ℂ} (hV : V ∈ unitaryGroup r ℂ) :
    ∃ (W : Matrix r r ℂ) (z : r → ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      V = W * diagonal z * Wᴴ ∧ ∀ i, ‖z i‖ = 1 := by
  classical
  let H := matrixHermitianPart V
  let K := matrixHermitianPart (-Complex.I • V)
  have hc : Commute V Vᴴ := (Unitary.mul_star_self_of_mem hV).trans
    (Unitary.star_mul_self_of_mem hV).symm
  have hcomm : Commute H K := by
    simp only [H, K, matrixHermitianPart, conjTranspose_smul]
    exact ((Commute.refl V).smul_right (-Complex.I) |>.add_right
      (hc.smul_right (star (-Complex.I)))).add_left
      ((hc.symm.smul_right (-Complex.I)).add_right
        ((Commute.refl Vᴴ).smul_right (star (-Complex.I)))) |>.smul_left (1 / 2 : ℂ)
          |>.smul_right (1 / 2 : ℂ)
  obtain ⟨W, x, y, hW, hW', hx, hy⟩ := exists_unitary_diagonal_of_commute
    (matrixHermitianPart_isHermitian V) (matrixHermitianPart_isHermitian _) hcomm.eq
  let z (i : r) : ℂ := (x i : ℂ) + Complex.I * (y i : ℂ)
  have heq : V = W * diagonal z * Wᴴ := by
    calc
      V = H + Complex.I • K := eq_matrixHermitianPart_add_I_smul V
      _ = W * diagonal z * Wᴴ := by
        change V.matrixHermitianPart + Complex.I • (-Complex.I • V).matrixHermitianPart = _
        have hdiag : diagonal z =
            diagonal (fun i ↦ (x i : ℂ)) + Complex.I • diagonal (fun i ↦ (y i : ℂ)) := by
          ext i j
          by_cases hij : i = j <;> simp [z, hij]
        rw [hx, hy, hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hD : diagonal z = Wᴴ * V * W := by
    rw [heq]
    simp only [← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hVV : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have hD' : (diagonal z)ᴴ * diagonal z = 1 := by
    rw [hD, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc
      _ = Wᴴ * Vᴴ * (W * Wᴴ) * V * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hW', Matrix.mul_one, Matrix.mul_assoc Wᴴ Vᴴ V, hVV,
          Matrix.mul_one, hW]
  refine ⟨W, z, hW, hW', heq, fun i ↦ ?_⟩
  have hii := congrFun (congrFun hD' i) i
  simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq,
    Pi.star_apply] at hii
  have hn := congrArg norm hii
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg (z i)]

omit [DecidableEq r] in
/-- The principal reference slices are positive and their traces sum to
the trace of the joint positive input. -/
theorem posSemidef_bipartiteSlice_diagonal_and_sum_trace
    {P : Matrix (a × r) (a × r) ℂ} (hP : P.PosSemidef) :
    (∀ i, (bipartiteSlice P i i).PosSemidef) ∧
      ∑ i, (bipartiteSlice P i i).trace.re = P.trace.re := by
  refine ⟨fun i ↦ hP.submatrix (fun j ↦ (j, i)), ?_⟩
  simp only [trace, Matrix.diag, bipartiteSlice_apply, Complex.re_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Uniform testing of an observable on ordinary density matrices bounds
all positive inputs homogeneously. -/
theorem norm_trace_mul_le_mul_trace_of_density_bound [Nonempty a]
    (A : Matrix a a ℂ) {c : ℝ} (h : ∀ Q : Matrix a a ℂ, Q.PosSemidef →
      Q.trace = 1 → ‖(A * Q).trace‖ ≤ c) {P : Matrix a a ℂ} (hp : P.PosSemidef) :
    ‖(A * P).trace‖ ≤ c * P.trace.re := by
  let i : a := Classical.choice inferInstance
  let Q := normalizePosSemidef i P
  have hQ := h Q (normalizePosSemidef_posSemidef i hp) (normalizePosSemidef_trace i hp)
  have heq : P = (P.trace.re : ℂ) • Q := (trace_re_smul_normalizePosSemidef i hp).symm
  conv_lhs => rw [heq]
  rw [Matrix.mul_smul, trace_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Complex.nonneg_iff.mp hp.trace_nonneg).1, mul_comm]
  exact mul_le_mul_of_nonneg_right hQ (Complex.nonneg_iff.mp hp.trace_nonneg).1

/-- Any ordinary density-input bound for a scalar functional holds at every
finite reference, without an adjoint-preserving hypothesis. -/
theorem rectangularTraceNorm_tensorMapId_scalarTraceFunctional_le_of_density_bound
    [Nonempty a] (A : Matrix a a ℂ) {c : ℝ}
    (h : ∀ Q : Matrix a a ℂ, Q.PosSemidef → Q.trace = 1 → ‖(A * Q).trace‖ ≤ c)
    {P : Matrix (a × r) (a × r) ℂ} (hp : P.PosSemidef) :
    rectangularTraceNorm (tensorMapId (scalarTraceFunctional A) P) ≤ c * P.trace.re := by
  classical
  let B := partialTraceLeft ((A ⊗ₖ (1 : Matrix r r ℂ)) * P)
  have hB : rectangularTraceNorm (tensorMapId (scalarTraceFunctional A) P) =
      rectangularTraceNorm B := by
    change _ = rectangularTraceNorm (partialTraceLeft ((A ⊗ₖ (1 : Matrix r r ℂ)) * P))
    rw [← reindex_tensorMapId_scalarTraceFunctional, rectangularTraceNorm_reindex]
  obtain ⟨V, hV, hVmax⟩ := exists_unitary_norm_trace_mul_eq_rectangularTraceNorm B
  obtain ⟨W, z, hW, hW', hVz, hz⟩ := exists_unitary_diagonal_phases hV
  let L : Matrix (a × r) (a × r) ℂ := (1 : Matrix a a ℂ) ⊗ₖ W
  let P' := Lᴴ * P * L
  have hp' : P'.PosSemidef := by
    simpa only [P', conjTranspose_conjTranspose] using hp.mul_mul_conjTranspose_same Lᴴ
  have hLL : L * Lᴴ = 1 := by
    simp only [L, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      hW', one_kronecker_one]
  have htrace : P'.trace = P.trace := by
    change (Lᴴ * P * L).trace = _
    rw [trace_mul_comm _ L, ← Matrix.mul_assoc, hLL, Matrix.one_mul]
  have hD : (A ⊗ₖ V) = L * (A ⊗ₖ diagonal z) * Lᴴ := by
    simp only [L, hVz, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have htest : ((A ⊗ₖ V) * P).trace = ((A ⊗ₖ diagonal z) * P').trace := by
    change ((A ⊗ₖ V) * P).trace = ((A ⊗ₖ diagonal z) * (Lᴴ * P * L)).trace
    rw [hD]
    rw [Matrix.mul_assoc L, Matrix.mul_assoc L, trace_mul_comm L]
    simp only [Matrix.mul_assoc]
  have hs := posSemidef_bipartiteSlice_diagonal_and_sum_trace hp'
  rw [hB, ← hVmax]
  change ‖(V * partialTraceLeft ((A ⊗ₖ (1 : Matrix r r ℂ)) * P)).trace‖ ≤ _
  rw [trace_mul_partialTraceLeft_weighted, htest,
    trace_kronecker_diagonal_mul_eq_sum_slices]
  calc
    _ ≤ ∑ i, ‖z i * (A * bipartiteSlice P' i i).trace‖ := norm_sum_le _ _
    _ ≤ ∑ i, c * (bipartiteSlice P' i i).trace.re := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, hz i, one_mul]
      exact norm_trace_mul_le_mul_trace_of_density_bound A h (hs.1 i)
    _ = _ := by rw [← mul_sum, hs.2, htrace]

/-- A product input consisting of an ordinary system input and one fixed
reference basis state preserves the modulus of the ordinary trace pairing. -/
theorem exists_scalarTraceFunctional_product_witness [Nonempty r]
    (A Q : Matrix a a ℂ) (hQ : Q.PosSemidef) (ht : Q.trace = 1) :
    ∃ P : Matrix (a × r) (a × r) ℂ, P.PosSemidef ∧ P.trace = 1 ∧
      rectangularTraceNorm (tensorMapId (scalarTraceFunctional A) P) = ‖(A * Q).trace‖ := by
  classical
  let i : r := Classical.choice inferInstance
  let R : Matrix r r ℂ := diagonal (fun j ↦ if j = i then 1 else 0)
  have hR : R.PosSemidef := PosSemidef.diagonal (fun j ↦ by
    by_cases h : j = i <;> simp [h])
  have htR : R.trace = 1 := by simp [R, trace_diagonal]
  refine ⟨Q ⊗ₖ R, hQ.kronecker hR, by simp [trace_kronecker, ht, htR], ?_⟩
  rw [← rectangularTraceNorm_reindex (Equiv.uniqueProd r Unit) (Equiv.uniqueProd r Unit),
    reindex_tensorMapId_scalarTraceFunctional, ← mul_kronecker_mul, Matrix.one_mul,
    partialTraceLeft_kronecker, rectangularTraceNorm_smul,
    rectangularTraceNorm_eq_re_trace_of_posSemidef hR, htR, Complex.one_re, mul_one]

/-- At each nonempty finite reference, the optimal density bound is
exactly the unamplified one. -/
theorem tensorMapId_scalarTraceFunctional_density_bound_iff
    [Nonempty a] [Nonempty r] (A : Matrix a a ℂ) (c : ℝ) :
    (∀ P : Matrix (a × r) (a × r) ℂ, P.PosSemidef → P.trace = 1 →
      rectangularTraceNorm (tensorMapId (scalarTraceFunctional A) P) ≤ c) ↔
      ∀ Q : Matrix a a ℂ, Q.PosSemidef → Q.trace = 1 → ‖(A * Q).trace‖ ≤ c := by
  constructor
  · intro h Q hQ ht
    obtain ⟨P, hp, hpt, hv⟩ := exists_scalarTraceFunctional_product_witness (r := r) A Q hQ ht
    simpa only [hv] using h P hp hpt
  · intro h P hp ht
    simpa only [ht, Complex.one_re, mul_one] using
      rectangularTraceNorm_tensorMapId_scalarTraceFunctional_le_of_density_bound A h hp

/-- Pairing an observable with a pure-state projector is its vector
expectation value, without any Hermiticity assumption. -/
theorem trace_mul_pureStateProj_eq_dotProduct {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    (A * pureStateProj ψ).trace = (fun i ↦ star (ψ i)) ⬝ᵥ (A *ᵥ ψ) := by
  rw [pureStateProj, Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- The ordinary density bound is attained by a pure state, so it equals the
numerical radius rather than merely an upper bound defined using mixed states. -/
theorem exists_pure_max_norm_trace_mul {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ ψ : Fin d → ℂ, IsUnitVector ψ ∧ ∀ P ∈ densityMatrices d,
      ‖(A * P).trace‖ ≤ ‖(A * pureStateProj ψ).trace‖ := by
  let f (P : Matrix (Fin d) (Fin d) ℂ) : ℝ := ‖(A * P).trace‖
  have hf : Continuous f := (continuous_const.matrix_mul continuous_id).matrix_trace.norm
  obtain ⟨Q, hQ, hmax⟩ :=
    densityMatrices_isCompact.exists_isMaxOn (densityMatrices_nonempty hd) hf.continuousOn
  rw [isMaxOn_iff] at hmax
  let hQp := (mem_densityMatrices.mp hQ).1
  let u (j : Fin d) : Fin d → ℂ := fun i ↦ hQp.isHermitian.eigenvectorUnitary i j
  let lam := hQp.isHermitian.eigenvalues
  have hsum : ∑ i, lam i = 1 := by
    have hc : ∑ i, (lam i : ℂ) = 1 :=
      hQp.isHermitian.trace_eq_sum_eigenvalues.symm.trans ((mem_densityMatrices.mp hQ).2)
    exact_mod_cast hc
  have hn : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j ↦ f (pureStateProj (u j))) hn
  refine ⟨u j, eigenvectorUnitary_isUnitVector hQp.isHermitian j, fun P hP ↦
    (hmax P hP).trans ?_⟩
  have hsumQ : Q = ∑ i, (lam i : ℂ) • pureStateProj (u i) := by
    simp only [pureStateProj, u, lam]
    convert hQp.eq_sum_eigenvalue_smul_eigenprojector using 0
  change ‖(A * Q).trace‖ ≤ f (pureStateProj (u j))
  rw [hsumQ, Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, lam i * f (pureStateProj (u j)) := by
      apply sum_le_sum
      intro i hi
      have hli : 0 ≤ lam i := hQp.eigenvalues_nonneg i
      rw [norm_smul, Complex.norm_of_nonneg hli]
      exact mul_le_mul_of_nonneg_left (hj i hi) hli
    _ = _ := by rw [← sum_mul, hsum, one_mul]

/-- A single pure system state gives the maximum at every nonempty finite
reference dimension, by tensoring with a fixed basis state of that reference. -/
theorem exists_pure_isGreatest_tensorMapId_scalarTraceFunctional {d : ℕ}
    (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ ψ : Fin d → ℂ, IsUnitVector ψ ∧
      ∀ (k : ℕ), 0 < k →
        IsGreatest {x : ℝ | ∃ P : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ,
          P.PosSemidef ∧ P.trace = 1 ∧
            x = rectangularTraceNorm (tensorMapId (scalarTraceFunctional A) P)}
          ‖(A * pureStateProj ψ).trace‖ := by
  obtain ⟨ψ, hψ, hmax⟩ := exists_pure_max_norm_trace_mul hd A
  refine ⟨ψ, hψ, fun k hk ↦ ?_⟩
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have ht : (pureStateProj ψ).trace = 1 := by rw [trace_pureStateProj, dotProduct_comm]; exact hψ
  obtain ⟨P, hp, hp', hv⟩ := exists_scalarTraceFunctional_product_witness (r := Fin k)
    A (pureStateProj ψ) (pureStateProj_posSemidef ψ) ht
  refine ⟨⟨P, hp, hp', hv.symm⟩, ?_⟩
  rintro _ ⟨Q, hQ, htr, rfl⟩
  exact (tensorMapId_scalarTraceFunctional_density_bound_iff (r := Fin k) A _).mpr
    (fun X hX htrX ↦ hmax X (mem_densityMatrices.mpr ⟨hX, htrX⟩)) Q hQ htr

end Matrix
