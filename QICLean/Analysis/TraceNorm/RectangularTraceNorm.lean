/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Order.OrderClosed
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.TraceInequality.TraceMulBound

/-!
# Contraction duality and triangle inequality for the trace norm

The trace norm `Matrix.traceNorm` (`QICLean/Analysis/Norm/SchattenNorm.lean`) is
defined uniformly on arbitrary finite rectangular complex matrices as the sum of
Mathlib's singular values. Its contraction dual is attained by the partial
isometry of the polar decomposition; no invertibility hypothesis is imposed.

This file establishes rectangular contraction duality, two-sided contraction
monotonicity, the triangle inequality and finite-sum bounds, and closedness of
trace-norm sublevel sets. This supports the arbitrary, potentially non-Hermitian
rectangular operators in *Polynomial PEPS approximation of gapped square-grid
ground states*, Theorem 5.2, `04-compression.tex:454–538`. These are original
proofs and generalizations of QICLean's square variational argument; no OpenAI
Lean code is reused.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
/-- Unitary matrices have operator norm at most one, including the empty
matrix algebra. -/
lemma l2_opNorm_unitary_le_one {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
    ‖V‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim V 0]
  · exact (CStarRing.norm_of_mem_unitary hV).le

omit [Fintype n] [DecidableEq n] in
/-- A rectangular column pairing is an ordinary Euclidean inner product. -/
lemma conjTranspose_mul_apply_self_eq_inner_rectangular
    (P Q : Matrix m n ℂ) (i : n) :
    (Pᴴ * Q) i i = ⟪(WithLp.toLp 2 fun k ↦ P k i : EuclideanSpace ℂ m),
      (WithLp.toLp 2 fun k ↦ Q k i : EuclideanSpace ℂ m)⟫_ℂ := by
  classical
  rw [EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply]
  simp only [conjTranspose_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

omit [Fintype n] [DecidableEq n] in
/-- The squared norm of a column is the corresponding Gram diagonal. -/
lemma norm_column_eq_sqrt_gram (P : Matrix m n ℂ) (i : n) :
    ‖(WithLp.toLp 2 fun k ↦ P k i : EuclideanSpace ℂ m)‖ =
      Real.sqrt ((Pᴴ * P) i i).re := by
  classical
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),
    ← conjTranspose_mul_apply_self_eq_inner_rectangular]
  rfl

omit [DecidableEq n] in
/-- Columnwise Cauchy--Schwarz for a rectangular Hilbert--Schmidt pairing. -/
lemma norm_trace_conjTranspose_mul_rectangular_le (P Q : Matrix m n ℂ) :
    ‖(Pᴴ * Q).trace‖ ≤ ∑ i,
      ‖(WithLp.toLp 2 fun k ↦ P k i : EuclideanSpace ℂ m)‖ *
      ‖(WithLp.toLp 2 fun k ↦ Q k i : EuclideanSpace ℂ m)‖ := by
  classical
  calc
    ‖(Pᴴ * Q).trace‖ ≤ ∑ i, ‖(Pᴴ * Q) i i‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
      rw [conjTranspose_mul_apply_self_eq_inner_rectangular]
      exact norm_inner_le_norm _ _

/-- A contraction does not increase the Hilbert--Schmidt norm, written through the Gram matrix. -/
theorem re_trace_gram_mul_le {k : Type*} [Fintype k] {U : Matrix m n ℂ} (hU : ‖U‖ ≤ 1)
    (X : Matrix n k ℂ) : ((U * X)ᴴ * (U * X)).trace.re ≤ (Xᴴ * X).trace.re := by
  have hX : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  have hUU : ‖Uᴴ * U‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg U]
  have h : ((U * X)ᴴ * (U * X)).trace = (X * Xᴴ * (Uᴴ * U)).trace := by
    rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, trace_mul_comm (X * Xᴴ)]
    simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm Xᴴ]
  exact (Complex.re_le_norm _).trans ((hX.norm_trace_mul_le _).trans
    (mul_le_of_le_one_right (Complex.le_def.1 hX.trace_nonneg).1 hUU))

/-- With `A = V P` the polar decomposition, `Aᴴ V = P`. -/
private lemma conjTranspose_mul_polarIso (A : Matrix m n ℂ) : Aᴴ * polarIso A = polarPos A := by
  have h := congrArg conjTranspose (polarSupport_mul_polarPos A)
  rw [conjTranspose_mul, (isHermitian_polarSupport A).eq, (posSemidef_polarPos A).isHermitian.eq]
    at h
  conv_lhs => rw [← polarIso_mul_polarPos A]
  rw [conjTranspose_mul, (posSemidef_polarPos A).isHermitian.eq, polarIso_mul_polarPos,
    Matrix.mul_assoc, conjTranspose_polarIso_mul_polarIso, h]

/-- The partial isometry of the polar decomposition is a contraction. -/
private lemma l2_opNorm_polarIso_le_one (A : Matrix m n ℂ) : ‖polarIso A‖ ≤ 1 := by
  have h : ‖polarSupport A‖ ≤ 1 := IsStarProjection.norm_le _
    ⟨polarSupport_mul_polarSupport A, isHermitian_polarSupport A⟩
  rw [← conjTranspose_polarIso_mul_polarIso, l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg (polarIso A)]

/-- Rectangular trace-norm duality, upper-bound half, for arbitrary contractions
and without positivity of the tested matrix. Theorem 5.2,
`eq:compression-exterior-contraction`. -/
theorem norm_trace_conjTranspose_mul_le_traceNorm
    (A U : Matrix m n ℂ) (hU : ‖U‖ ≤ 1) :
    ‖(Aᴴ * U).trace‖ ≤ traceNorm A := by
  classical
  have hP := posSemidef_polarPos A
  have hV : ‖(polarIso A)ᴴ * U‖ ≤ 1 := l2_opNorm_mul_le_one _ U
    (by simpa only [l2_opNorm_conjTranspose] using l2_opNorm_polarIso_le_one A) hU
  conv_lhs => rw [← polarIso_mul_polarPos A]
  rw [conjTranspose_mul, hP.isHermitian.eq, Matrix.mul_assoc, traceNorm_eq_re_trace_sqrt_gram]
  exact (hP.norm_trace_mul_le _).trans
    (mul_le_of_le_one_right (Complex.le_def.1 hP.trace_nonneg).1 hV)

/-- The contraction dual of a rectangular trace norm is attained. The
partial isometry is zero on the kernel, so singular matrices require no
additional hypothesis. Theorem 5.2, `eq:compression-exterior-contraction`. -/
theorem exists_contraction_trace_conjTranspose_mul_eq
    (A : Matrix m n ℂ) :
    ∃ U : Matrix m n ℂ, ‖U‖ ≤ 1 ∧ (Aᴴ * U).trace = (traceNorm A : ℂ) := by
  refine ⟨polarIso A, l2_opNorm_polarIso_le_one A, ?_⟩
  rw [conjTranspose_mul_polarIso, traceNorm_eq_re_trace_sqrt_gram]
  exact Complex.eq_re_of_ofReal_le (posSemidef_polarPos A).trace_nonneg

/-- To bound the trace norm, it suffices to bound every operator-norm
contraction test. Theorem 5.2, `eq:compression-exterior-contraction`. -/
theorem traceNorm_le_of_forall_contraction (A : Matrix m n ℂ) (c : ℝ)
    (h : ∀ U : Matrix m n ℂ, ‖U‖ ≤ 1 → ‖(Aᴴ * U).trace‖ ≤ c) :
    traceNorm A ≤ c := by
  classical
  obtain ⟨U, hU, heq⟩ := exists_contraction_trace_conjTranspose_mul_eq A
  have hbound := h U hU
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (traceNorm_nonneg A)] at hbound
  exact hbound

/-- **Triangle inequality for the trace norm**:
$\|A + B\|_1 \le \|A\|_1 + \|B\|_1$ for arbitrary rectangular complex matrices.

Wolf §8.1; Notes/WolfNoteTexSource/ch08_distance_measures.tex lines 44–49;
branch sum in Theorem 5.2, `04-compression.tex:540–549`. -/
theorem traceNorm_add_le (A B : Matrix m n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  apply traceNorm_le_of_forall_contraction
  intro U hU
  rw [conjTranspose_add, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_trace_conjTranspose_mul_le_traceNorm A U hU)
    (norm_trace_conjTranspose_mul_le_traceNorm B U hU))

/-- The triangle inequality for the trace-norm distance. -/
theorem traceNorm_sub_le (A B C : Matrix m n ℂ) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using traceNorm_add_le (A - B) (B - C)

omit [Fintype m] [Fintype n] [DecidableEq n] in
/-- Composing two approximate conversions adds their trace-norm errors whenever the second map
is trace-norm contractive. -/
theorem traceNorm_comp_sub_le {α β γ : Type*}
    [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {Φ₁ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} {Φ₂ : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ}
    {ρ : Matrix α α ℂ} {σ : Matrix β β ℂ} {τ : Matrix γ γ ℂ} {ε₁ ε₂ : ℝ}
    (hΦ₂ : ∀ A, traceNorm (Φ₂ A) ≤ traceNorm A)
    (h₁ : traceNorm (Φ₁ ρ - σ) ≤ ε₁)
    (h₂ : traceNorm (Φ₂ σ - τ) ≤ ε₂) :
    traceNorm ((Φ₂ ∘ₗ Φ₁) ρ - τ) ≤ ε₁ + ε₂ := by
  have h : Φ₂ (Φ₁ ρ) - τ = Φ₂ (Φ₁ ρ - σ) + (Φ₂ σ - τ) := by rw [map_sub]; abel
  rw [LinearMap.comp_apply, h]
  exact (traceNorm_add_le _ _).trans (add_le_add ((hΦ₂ _).trans h₁) h₂)

/-- A finite rectangular matrix sum is bounded by the sum of its trace norms.
The empty sum has no exceptional case. Source: Theorem 5.2,
`eq:compression-total-error`. -/
theorem traceNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  apply traceNorm_le_of_forall_contraction
  intro U hU
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_trace_conjTranspose_mul_le_traceNorm (A i) U hU)

/-- Complex branch coefficients enter the trace-norm sum through their
absolute values. Source: Theorem 5.2, `04-compression.tex:518–549`. -/
theorem traceNorm_sum_smul_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (A : ι → Matrix m n ℂ) :
    traceNorm (∑ i ∈ s, c i • A i) ≤
      ∑ i ∈ s, ‖c i‖ * traceNorm (A i) := by
  simpa only [traceNorm_smul] using
    traceNorm_sum_le s (fun i ↦ c i • A i)

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] [DecidableEq m]

/-- Separate rectangular contractions on the two sides cannot increase the
trace norm of an arbitrary matrix. No Hermiticity or positivity hypothesis is
required. Theorem 5.2, the pullback in `eq:compression-exterior-contraction`. -/
theorem traceNorm_mul_conjTranspose_le
    (A : Matrix m n ℂ) (K : Matrix p m ℂ) (L : Matrix q n ℂ)
    (hK : ‖K‖ ≤ 1) (hL : ‖L‖ ≤ 1) :
    traceNorm (K * A * Lᴴ) ≤ traceNorm A := by
  classical
  apply traceNorm_le_of_forall_contraction
  intro U hU
  have htest : ‖Kᴴ * U * L‖ ≤ 1 := by
    exact l2_opNorm_mul_le_one _ L
      (l2_opNorm_mul_le_one Kᴴ U (by simpa only [l2_opNorm_conjTranspose] using hK) hU) hL
  have hpair : ((K * A * Lᴴ)ᴴ * U).trace = (Aᴴ * (Kᴴ * U * L)).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm L]
    simp only [Matrix.mul_assoc]
  rw [hpair]
  exact norm_trace_conjTranspose_mul_le_traceNorm A _ htest

end Matrix

section RectangularTraceNormTopology

/-!
# Closed trace-norm sublevel sets

Contraction duality expresses a trace-norm sublevel set as an intersection of closed
sublevel sets of continuous trace pairings. This applies to arbitrary rectangular complex
matrices, including empty coordinate spaces.
-/

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Every sublevel set of the trace norm is closed. -/
theorem isClosed_setOf_traceNorm_le (c : ℝ) :
    IsClosed {A : Matrix m n ℂ | traceNorm A ≤ c} := by
  have heq : {A : Matrix m n ℂ | traceNorm A ≤ c} =
      ⋂ U : Matrix m n ℂ, ⋂ _ : ‖U‖ ≤ 1, {A | ‖(Aᴴ * U).trace‖ ≤ c} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hA U hU
      exact (norm_trace_conjTranspose_mul_le_traceNorm A U hU).trans hA
    · exact traceNorm_le_of_forall_contraction A c
  rw [heq]
  exact isClosed_iInter fun U ↦ isClosed_iInter fun _ ↦
    isClosed_le
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace.norm)
      continuous_const

end Matrix

end RectangularTraceNormTopology
