/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.Isometry.FramePerturbation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Algebra of the trace norm on rectangular and general finite matrices

Adjoint invariance, isometric-sandwich invariance, reindexing, matrix-unit
Kronecker insertion, Hermitian-part monotonicity, and semidefinite-decomposition
characterizations of `Matrix.traceNorm` on arbitrary finite rectangular and
square complex matrices, including empty coordinate spaces.

These are original proofs supporting physical-entry reinsertion and expanded
branch sums in *Polynomial PEPS approximation of gapped square-grid ground
states*, Theorem 5.2, `04-compression.tex:518–561`, immutable revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
No OpenAI Lean code is copied or adapted.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Adjoint contraction tests give the trace norm bound in the opposite
rectangular orientation. -/
theorem traceNorm_conjTranspose_le [DecidableEq m] (A : Matrix m n ℂ) :
    traceNorm Aᴴ ≤ traceNorm A := by
  apply traceNorm_le_of_forall_contraction
  intro U hU
  have hpair : ((Aᴴ)ᴴ * U).trace = star ((Aᴴ * Uᴴ).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, trace_mul_comm]
  rw [hpair, norm_star]
  exact norm_trace_conjTranspose_mul_le_traceNorm A Uᴴ
    (by simpa only [l2_opNorm_conjTranspose] using hU)

/-- Passing to the adjoint preserves the trace norm, also when the
rectangular domain and codomain have unequal or zero dimensions. -/
@[simp]
theorem traceNorm_conjTranspose [DecidableEq m] (A : Matrix m n ℂ) :
    traceNorm Aᴴ = traceNorm A := by
  exact le_antisymm (traceNorm_conjTranspose_le A)
    (by simpa only [conjTranspose_conjTranspose] using traceNorm_conjTranspose_le Aᴴ)

/-- Independent isometric embeddings of the ket and bra spaces preserve the
trace norm of an arbitrary rectangular matrix. This gives exact physical
reinsertion without any positivity hypothesis. Source: Theorem 5.2,
`04-compression.tex:535–538`. -/
theorem traceNorm_isometry_sandwich
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq q]
    (A : Matrix m n ℂ) (K : Matrix p m ℂ) (L : Matrix q n ℂ)
    (hK : Kᴴ * K = 1) (hL : Lᴴ * L = 1) :
    traceNorm (K * A * Lᴴ) = traceNorm A := by
  classical
  have hKn := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hK
  have hLn := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hL
  apply le_antisymm
  · exact traceNorm_mul_conjTranspose_le A K L hKn hLn
  · have h := traceNorm_mul_conjTranspose_le (K * A * Lᴴ) Kᴴ Lᴴ
      (by simpa only [l2_opNorm_conjTranspose] using hKn)
      (by simpa only [l2_opNorm_conjTranspose] using hLn)
    have heq : Kᴴ * (K * A * Lᴴ) * (Lᴴ)ᴴ = A := by
      simp only [conjTranspose_conjTranspose, ← Matrix.mul_assoc, hK, Matrix.one_mul]
      rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    simpa only [heq] using h

/-- Independently reindexing the row and column spaces preserves the trace norm,
including when either space is empty. -/
@[simp]
theorem traceNorm_reindex
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (e : m ≃ p) (f : n ≃ q) (A : Matrix m n ℂ) :
    traceNorm (reindex e f A) = traceNorm A := by
  classical
  let K : Matrix p m ℂ := (1 : Matrix m m ℂ).submatrix e.symm id
  let L : Matrix q n ℂ := (1 : Matrix n n ℂ).submatrix f.symm id
  have hK : Kᴴ * K = 1 := by
    simp only [K, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hL : Lᴴ * L = 1 := by
    simp only [L, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hKA : K * A = A.submatrix e.symm id :=
    one_submatrix_mul e.symm (Equiv.refl m) A
  have hKAL : K * A * Lᴴ = reindex e f A := by
    rw [hKA]
    simp only [L, conjTranspose_submatrix, conjTranspose_one]
    exact mul_submatrix_one (Equiv.refl n) f.symm (A.submatrix e.symm id)
  rw [← hKAL]
  exact traceNorm_isometry_sandwich A K L hK hL

/-- Insert a fixed basis coordinate into the first factor of a product
register. This embedding is isometric and makes no assumption on the size
of the second register. -/
def basisRegisterInjection {X a : Type*} [DecidableEq X] [DecidableEq a]
    (x : X) : Matrix (X × a) a ℂ :=
  fun i j ↦ if i.1 = x then (1 : Matrix a a ℂ) i.2 j else 0

/-- The basis-register insertion is isometric, including a zero-dimensional
inserted domain. -/
theorem basisRegisterInjection_conjTranspose_mul_self
    {X a : Type*} [Fintype X] [Fintype a] [DecidableEq X] [DecidableEq a]
    (x : X) : (basisRegisterInjection (a := a) x)ᴴ *
      basisRegisterInjection (a := a) x = (1 : Matrix a a ℂ) := by
  ext i j
  simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, eq_comm]

/-- A pair of independent basis-register embeddings gives exactly a
matrix-unit Kronecker insertion. Source: Theorem 5.2,
`04-compression.tex:535–538`. -/
theorem basisRegisterInjection_sandwich_eq_single_kronecker
    {X Y a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq X] [DecidableEq Y] [DecidableEq a] [DecidableEq b]
    (x : X) (y : Y) (A : Matrix a b ℂ) :
    basisRegisterInjection x * A * (basisRegisterInjection y)ᴴ = single x y 1 ⊗ₖ A := by
  ext ⟨x', i⟩ ⟨y', j⟩
  by_cases hx : x' = x
  · subst x'
    by_cases hy : y' = y
    · subst y'
      simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    · simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        hy, Ne.symm hy]
  · simp [basisRegisterInjection, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      hx, Ne.symm hx]

/-- Reinserting an arbitrary affected physical basis matrix unit preserves
the trace norm exactly. Source: Theorem 5.2, `04-compression.tex:535–538`. -/
@[simp]
theorem traceNorm_single_kronecker
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (y : Y) (A : Matrix m n ℂ) :
    traceNorm (single x y 1 ⊗ₖ A) = traceNorm A := by
  classical
  rw [← basisRegisterInjection_sandwich_eq_single_kronecker]
  exact traceNorm_isometry_sandwich A _ _
    (basisRegisterInjection_conjTranspose_mul_self x)
    (basisRegisterInjection_conjTranspose_mul_self y)

omit [Fintype m] in
/-- `|tr(Y K)| ≤ ‖K‖ ‖Y‖₁` for square matrices, with the operator norm of `K` and the trace
norm of `Y`. -/
theorem norm_trace_mul_le_l2_opNorm_mul_traceNorm (Y K : Matrix n n ℂ) :
    ‖(Y * K).trace‖ ≤ ‖K‖ * traceNorm Y := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have hpos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hU : ‖(‖K‖⁻¹ : ℂ) • K‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  have h := norm_trace_conjTranspose_mul_le_traceNorm Yᴴ _ hU
  rw [conjTranspose_conjTranspose, traceNorm_conjTranspose, Matrix.mul_smul,
    trace_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
  rwa [inv_mul_le_iff₀ hpos] at h

/-- The Hermitian part of a square complex matrix, on an arbitrary finite coordinate type. -/
def matrixHermitianPart {k : Type*} [Fintype k] (A : Matrix k k ℂ) : Matrix k k ℂ :=
  (1 / 2 : ℂ) • (A + Aᴴ)

/-- The Hermitian part is Hermitian. -/
theorem matrixHermitianPart_isHermitian {k : Type*} [Fintype k]
    (A : Matrix k k ℂ) : (matrixHermitianPart A).IsHermitian := by
  classical
  simp [matrixHermitianPart, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, add_comm]

/-- Against a Hermitian matrix, a matrix and its Hermitian part have the same real trace
pairing. -/
theorem IsHermitian.re_trace_mul_matrixHermitianPart {k : Type*} [Fintype k] {ρ : Matrix k k ℂ}
    (hρ : ρ.IsHermitian) (X : Matrix k k ℂ) :
    (ρ * matrixHermitianPart X).trace.re = (ρ * X).trace.re := by
  have h1 : (ρ * Xᴴ).trace = star (ρ * X).trace := by
    rw [← trace_conjTranspose (ρ * X), conjTranspose_mul, hρ.eq, trace_mul_comm]
  rw [matrixHermitianPart, Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, h1,
    Complex.star_def, Complex.add_conj]
  simp

/-- Every square complex matrix decomposes into its Hermitian part and `I` times the Hermitian
part of `-I • A`. -/
theorem eq_matrixHermitianPart_add_I_smul {k : Type*} [Fintype k] (A : Matrix k k ℂ) :
    A = matrixHermitianPart A + Complex.I • matrixHermitianPart (-Complex.I • A) := by
  ext i j
  simp only [matrixHermitianPart, conjTranspose_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

omit [Fintype m] in
/-- Taking the Hermitian part does not increase the trace norm. -/
theorem traceNorm_matrixHermitianPart_le (A : Matrix n n ℂ) :
    traceNorm (matrixHermitianPart A) ≤ traceNorm A := by
  rw [matrixHermitianPart, traceNorm_smul]
  have htri := traceNorm_add_le A Aᴴ
  rw [traceNorm_conjTranspose] at htri
  norm_num
  linarith only [htri]

/-- A linear map that multiplies the trace norms of the two Hermitian parts of `X` by at most `c`
multiplies the trace norm of `X` by at most `2 c`. -/
theorem traceNorm_map_le_two_mul_of_matrixHermitianPart [DecidableEq m]
    (R : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix n n ℂ}
    (hH : traceNorm (R (matrixHermitianPart X)) ≤ c * traceNorm (matrixHermitianPart X))
    (hK : traceNorm (R (matrixHermitianPart (-Complex.I • X))) ≤
      c * traceNorm (matrixHermitianPart (-Complex.I • X))) :
    traceNorm (R X) ≤ c * (2 * traceNorm X) := by
  have hK' : traceNorm (matrixHermitianPart (-Complex.I • X)) ≤ traceNorm X := by
    simpa only [traceNorm_smul, norm_neg, Complex.norm_I, one_mul] using
      traceNorm_matrixHermitianPart_le (-Complex.I • X)
  have h := traceNorm_add_le (R (matrixHermitianPart X))
    (Complex.I • R (matrixHermitianPart (-Complex.I • X)))
  rw [← map_smul, ← map_add, ← eq_matrixHermitianPart_add_I_smul, map_smul, traceNorm_smul,
    Complex.norm_I, one_mul] at h
  linarith [mul_le_mul_of_nonneg_left (traceNorm_matrixHermitianPart_le X) hc,
    mul_le_mul_of_nonneg_left hK' hc]

omit [Fintype m] in
/-- Relative to a Hermitian target, replacing an arbitrary matrix by its Hermitian part
does not increase trace-norm distance. -/
theorem traceNorm_sub_matrixHermitianPart_le (Y X : Matrix n n ℂ) (hY : Y.IsHermitian) :
    traceNorm (Y - matrixHermitianPart X) ≤ traceNorm (Y - X) := by
  have heq : Y - matrixHermitianPart X = matrixHermitianPart (Y - X) := by
    simp only [matrixHermitianPart, Matrix.conjTranspose_sub, hY.eq]
    module
  rw [heq]
  exact traceNorm_matrixHermitianPart_le (Y - X)

omit [Fintype m] in
open scoped MatrixOrder in
/-- For a positive semidefinite matrix, the trace norm is its real trace. -/
theorem traceNorm_eq_re_trace_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  classical
  rw [Matrix.traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg _ hA.nonneg]

omit [Fintype m] in
/-- Total trace normalization of a positive matrix changes it in trace norm by exactly its
trace defect. -/
theorem traceNorm_normalizePosSemidef_sub (x₀ : n)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    traceNorm (Matrix.normalizePosSemidef x₀ A - A) = |1 - A.trace.re| := by
  classical
  let A₀ := Matrix.normalizePosSemidef x₀ A
  have hscale : (A.trace.re : ℂ) • A₀ = A := by
    simpa only [A₀] using Matrix.trace_re_smul_normalizePosSemidef x₀ hA
  have hA₀psd : A₀.PosSemidef := Matrix.normalizePosSemidef_posSemidef x₀ hA
  have hA₀trace : A₀.trace = 1 := Matrix.normalizePosSemidef_trace x₀ hA
  have heq : A₀ - A = ((1 - A.trace.re : ℝ) : ℂ) • A₀ := by
    calc
      A₀ - A = A₀ - (A.trace.re : ℂ) • A₀ :=
        congrArg (fun B : Matrix n n ℂ ↦ A₀ - B) hscale.symm
      _ = ((1 - A.trace.re : ℝ) : ℂ) • A₀ := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        ring
  rw [heq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    traceNorm_eq_re_trace_of_posSemidef hA₀psd, hA₀trace, Complex.one_re, mul_one]

omit [Fintype m] in
/-- Trace-norm accuracy of a compressed density controls both its normalization error and
the error in every linear energy objective. -/
theorem compressedDensity_trace_energy_perturbation (τ σ K : Matrix n n ℂ) (ε : ℝ)
    (hε : Matrix.traceNorm (σ - τ) ≤ ε) :
    ‖σ.trace - τ.trace‖ ≤ ε ∧
      |(σ * K).trace.re - (τ * K).trace.re| ≤ ‖K‖ * ε := by
  have htrace := Matrix.norm_trace_mul_le_l2_opNorm_mul_traceNorm
    (σ - τ) (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.trace_sub] at htrace
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := (IsStarProjection.one _).norm_le
  have htrace' : ‖σ.trace - τ.trace‖ ≤ ε :=
    htrace.trans ((mul_le_mul hone hε (Matrix.traceNorm_nonneg _) (by norm_num)).trans
      (one_mul ε).le)
  refine ⟨htrace', ?_⟩
  have henergy := Matrix.norm_trace_mul_le_l2_opNorm_mul_traceNorm (σ - τ) K
  have heq : ((σ - τ) * K).trace = (σ * K).trace - (τ * K).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
  rw [heq] at henergy
  calc
    |(σ * K).trace.re - (τ * K).trace.re| = |((σ * K).trace - (τ * K).trace).re| := by
      rw [Complex.sub_re]
    _ ≤ ‖(σ * K).trace - (τ * K).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖K‖ * Matrix.traceNorm (σ - τ) := henergy
    _ ≤ ‖K‖ * ε := mul_le_mul_of_nonneg_left hε (norm_nonneg K)

omit [Fintype m] in
/-- A positive approximate solution can be repaired to an exact density at trace-norm cost
at most twice its error from any trace-one target. -/
theorem exists_normalizedPositiveMatrix_close_of_close (τ σ : Matrix n n ℂ) (ε : ℝ)
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : traceNorm (σ - τ) ≤ ε) :
    ∃ σ₀ : Matrix n n ℂ, σ₀.PosSemidef ∧ σ₀.trace = 1 ∧
      traceNorm (σ₀ - τ) ≤ 2 * ε := by
  have : Nonempty n := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp [Matrix.trace] at hτtrace
  let x₀ : n := Classical.arbitrary n
  let σ₀ := Matrix.normalizePosSemidef x₀ σ
  have htrace := (compressedDensity_trace_energy_perturbation τ σ 0 ε hclose).1
  have hdefect : |1 - σ.trace.re| ≤ ε := by
    calc
      |1 - σ.trace.re| = |(σ.trace - τ.trace).re| := by
        rw [hτtrace, Complex.sub_re, Complex.one_re, abs_sub_comm]
      _ ≤ ‖σ.trace - τ.trace‖ := Complex.abs_re_le_norm _
      _ ≤ ε := htrace
  have hnorm : traceNorm (σ₀ - σ) = |1 - σ.trace.re| :=
    traceNorm_normalizePosSemidef_sub x₀ hσpsd
  refine ⟨σ₀, Matrix.normalizePosSemidef_posSemidef x₀ hσpsd,
    Matrix.normalizePosSemidef_trace x₀ hσpsd, ?_⟩
  have heq : σ₀ - τ = (σ₀ - σ) + (σ - τ) := by abel
  rw [heq]
  exact (Matrix.traceNorm_add_le _ _).trans (by linarith)

omit [Fintype m] in
open scoped MatrixOrder in
/-- A Hermitian trace-norm bound is equivalent to a semidefinite decomposition into positive
and negative matrix variables. Landau, Vazirani and Vidick, arXiv:1307.5143v1, equation
`eq:conv`, `algo53.tex`, lines 472–476. -/
theorem hermitian_traceNorm_le_iff_exists_posSemidef_sub
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (η : ℝ) :
    traceNorm H ≤ η ↔
      ∃ P N : Matrix n n ℂ,
        P.PosSemidef ∧ N.PosSemidef ∧ H = P - N ∧ P.trace.re + N.trace.re ≤ η := by
  constructor
  · intro hnorm
    refine ⟨H⁺, H⁻, Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H),
      Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H), ?_, ?_⟩
    · exact (CFC.posPart_sub_negPart H (isSelfAdjoint_iff.mpr hH)).symm
    · rw [traceNorm_eq_re_trace_abs,
        ← CFC.posPart_add_negPart H (isSelfAdjoint_iff.mpr hH), trace_add, Complex.add_re] at hnorm
      exact hnorm
  · rintro ⟨P, N, hP, hN, rfl, htrace⟩
    calc
      traceNorm (P - N) ≤
          traceNorm P + traceNorm (-N) := by
        simpa only [sub_eq_add_neg] using traceNorm_add_le P (-N)
      _ = P.trace.re + N.trace.re := by
        rw [traceNorm_neg, traceNorm_eq_re_trace_abs,
          CFC.abs_of_nonneg _ hP.nonneg,
          traceNorm_eq_re_trace_abs,
          CFC.abs_of_nonneg _ hN.nonneg]
      _ ≤ η := htrace

omit [Fintype m] in
/-- The difference of two trace-one positive semidefinite matrices has trace norm at most `2`. -/
theorem traceNorm_sub_le_two_of_posSemidef
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAt : A.trace = 1) (hBt : B.trace = 1) :
    traceNorm (A - B) ≤ 2 := by
  calc
    traceNorm (A - B) ≤ traceNorm A + traceNorm (-B) := by
      simpa only [sub_eq_add_neg] using traceNorm_add_le A (-B)
    _ = 2 := by
      rw [traceNorm_neg, traceNorm_eq_re_trace_of_posSemidef hA,
        traceNorm_eq_re_trace_of_posSemidef hB, hAt, hBt]
      norm_num

end Matrix
