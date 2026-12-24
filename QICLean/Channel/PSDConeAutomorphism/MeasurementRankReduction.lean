/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Init.EmptyIndex
import QICLean.Channel.PSDConeAutomorphism.PositivePencilBoundary
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.LowEnergy.Basis.Construction

/-!
# Rank reduction under real-linear measurement constraints

On the spectral support of a positive semidefinite matrix, the trace and a real-linear
measurement map constrain the real space of Hermitian matrices on that support. Whenever the
squared rank exceeds one plus the real dimension of the measurement space, a nonzero Hermitian
kernel direction meets the boundary of the positive cone at a feasible matrix of strictly smaller
rank. Minimizing the rank over the feasible slice therefore bounds the squared rank by one plus
the real dimension of the measurement space.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

/-- The real dimension of the space of Hermitian matrices on a finite index set. -/
theorem finrank_selfAdjoint_matrix (n : Type*) [Fintype n] :
    Module.finrank ℝ (selfAdjoint (Matrix n n ℂ)) = Fintype.card n ^ 2 := by
  classical
  let φ := toEuclideanCLM (n := n) (𝕜 := ℂ)
  let e : selfAdjoint (Matrix n n ℂ) ≃ₗ[ℝ]
      selfAdjoint (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := fun A ↦ ⟨φ A.val, (φ.map_star' A.val).symm.trans (congrArg φ A.property)⟩
      invFun := fun T ↦ ⟨φ.symm T.val, (φ.symm.map_star' T.val).symm.trans (congrArg φ.symm T.prop)⟩
      left_inv := fun A ↦ Subtype.ext (φ.symm_apply_apply A.val)
      right_inv := fun T ↦ Subtype.ext (φ.apply_symm_apply T.val)
      map_add' := fun A B ↦ Subtype.ext (map_add φ A.val B.val)
      map_smul' := fun c A ↦ Subtype.ext (by
        change φ ((c : ℂ) • A.val) = (c : ℂ) • φ A.val
        exact map_smul φ (c : ℂ) A.val) }
  rw [e.finrank_eq, LowEnergyBasis.finrank_selfAdjoint_continuousLinearMap, finrank_euclideanSpace]

section MeasurementConstraints

variable {n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [Fintype n] [FiniteDimensional ℝ E] in
private noncomputable def supportConstraints {r : ℕ} (U : Matrix n (Fin r) ℂ)
    (F : Matrix n n ℂ →ₗ[ℝ] E) :
    selfAdjoint (Matrix (Fin r) (Fin r) ℂ) →ₗ[ℝ] ℝ × E where
  toFun J := ((J.val.trace).re, F (U * J.val * Uᴴ))
  map_add' J K := by
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c J := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul]

omit [Fintype n] in
private theorem exists_supported_direction {r : ℕ} (U : Matrix n (Fin r) ℂ)
    (F : Matrix n n ℂ →ₗ[ℝ] E) (hr : 1 + Module.finrank ℝ E < r ^ 2) :
    ∃ J : Matrix (Fin r) (Fin r) ℂ, J.IsHermitian ∧ J ≠ 0 ∧
      J.trace = 0 ∧ F (U * J * Uᴴ) = 0 := by
  classical
  let T := supportConstraints U F
  have hn : ¬ Function.Injective T := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_selfAdjoint_matrix, Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at h
    omega
  obtain ⟨J, hJ, hne⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp hn)
  have hz : T J = 0 := hJ
  have hre : J.val.trace.re = 0 := congrArg Prod.fst hz
  have hh : J.val.IsHermitian := J.property
  refine ⟨J.val, hh, fun h ↦ hne (Subtype.ext h), ?_, congrArg Prod.snd hz⟩
  apply Complex.ext hre
  rw [hh.trace_eq_sum_eigenvalues, Complex.im_sum]
  simp

/-- A smaller-rank positive semidefinite matrix with the same trace and real-linear measurements
exists whenever the squared rank exceeds one plus the real dimension of the measurement space. -/
theorem exists_lower_rank_same_measurements (F : Matrix n n ℂ →ₗ[ℝ] E)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (hr : 1 + Module.finrank ℝ E < A.rank ^ 2) :
    ∃ B : Matrix n n ℂ, B.PosSemidef ∧ B.trace = A.trace ∧ F B = F A ∧ B.rank < A.rank := by
  classical
  obtain ⟨a, U, ha, hU, hdecomp⟩ := hA.exists_compact_spectral_isometry
  let G := diagonal (fun i ↦ (a i : ℂ))
  have hG : G.PosDef := posDef_diagonal_iff.mpr (fun i ↦ by simpa [G] using ha i)
  obtain ⟨J, hJ, hne, htr, hF⟩ := exists_supported_direction U F hr
  obtain ⟨t, _, hpos, hlt⟩ := exists_posSemidef_rank_lt_on_trace_zero_line hG hJ hne htr
  let B := U * (G + t • J) * Uᴴ
  have heq : B = A + t • (U * J * Uᴴ) := by
    change U * (G + t • J) * Uᴴ = _
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (· + _) hdecomp.symm
  refine ⟨B, hpos.mul_mul_conjTranspose_same U, ?_, ?_, ?_⟩
  · rw [heq, trace_add, trace_smul, trace_mul_cycle, hU, one_mul, htr, smul_zero, add_zero]
  · simp [heq, hF]
  · exact lt_of_le_of_lt ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
      (hlt.trans_le G.rank_le_width)

/-- Every positive semidefinite matrix admits a positive semidefinite representative with the same
trace and real-linear measurements whose squared rank is at most one plus the real dimension of
the measurement space. -/
theorem exists_rank_sq_le_same_measurements (F : Matrix n n ℂ →ₗ[ℝ] E)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix n n ℂ, B.PosSemidef ∧ B.trace = A.trace ∧ F B = F A ∧
      B.rank ^ 2 ≤ 1 + Module.finrank ℝ E := by
  classical
  let feasible (r : ℕ) := ∃ B : Matrix n n ℂ,
    B.PosSemidef ∧ B.trace = A.trace ∧ F B = F A ∧ B.rank = r
  have hex : ∃ r, feasible r := ⟨A.rank, A, hA, rfl, rfl, rfl⟩
  obtain ⟨B, hB, htr, hF, hr⟩ := Nat.find_spec hex
  refine ⟨B, hB, htr, hF, ?_⟩
  by_contra! hbad
  obtain ⟨C, hC, htr', hF', hlt⟩ := exists_lower_rank_same_measurements F hB hbad
  exact Nat.find_min hex (hlt.trans_eq hr) ⟨C, hC, htr'.trans htr, hF'.trans hF, rfl⟩

end MeasurementConstraints

end Matrix
