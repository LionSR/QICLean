/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PartialTranspose
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Maximally entangled overlap, PPT upper bound, and trace-norm stability

For a bipartite operator `σ` on `ℂ^d ⊗ ℂ^d`, its **maximally entangled overlap**
(or singlet fraction when `σ` is a state) is the real trace pairing

  `maxEntangledOverlap d σ = Re tr(|Ω_d⟩⟨Ω_d| σ)`,

where `|Ω_d⟩ = d⁻¹/² ∑_j |j,j⟩` is the canonical maximally entangled unit vector
and `omegaProj d = |Ω_d⟩⟨Ω_d|`.

For a density matrix `σ`, this quantity is the squared pure-target fidelity
`⟨Ω_d|σ|Ω_d⟩`; it is intentionally kept distinct from `Matrix.rootFidelity`
and from half the trace norm `Matrix.traceDistance`.

## Main definitions

* `Matrix.maxEntangledOverlap`: the real trace pairing `Re tr(|Ω_d⟩⟨Ω_d| σ)`.

## Main results

* `Matrix.isStarProjection_omegaProj`, `Matrix.l2_opNorm_omegaProj_le_one`: projector and
  contraction properties of `|Ω_d⟩⟨Ω_d|`.
* `Matrix.maxEntangledOverlap_eq_swap_partialTransposeLeft`: rewriting the
  overlap via partial transpose as `Re tr(F_d σ^{T₁}) / d`.
* `Matrix.maxEntangledOverlap_le_trace_re_div_of_isPPT`: every PPT matrix `σ`
  with `d > 0` satisfies `maxEntangledOverlap d σ ≤ Re tr(σ) / d`.
* `Matrix.maxEntangledOverlap_le_one_div_of_isPPT`: every normalized PPT
  matrix (`tr σ = 1`, `d > 0`) satisfies `maxEntangledOverlap d σ ≤ 1 / d`.
* `Matrix.maxEntangledOverlap_sum_le_sum_trace_re_div_of_isPPT`: unnormalized
  finite-sum cap for PPT families.
* `Matrix.abs_maxEntangledOverlap_sub_le`:
  `|maxEntangledOverlap d σ - maxEntangledOverlap d τ| ≤ traceNorm (σ - τ)`.
* `Matrix.abs_one_sub_maxEntangledOverlap_le`:
  `|1 - maxEntangledOverlap d σ| ≤ traceNorm (σ - omegaProj d)` for `d > 0`.
* `Matrix.one_sub_one_div_le_traceNorm_sub_omegaProj_of_isPPT`:
  `1 - 1 / d ≤ traceNorm (σ - omegaProj d)` for any normalized PPT
  matrix and `d > 0`.
* `Matrix.traceNorm_sub_vecMulVec_le_two_sqrt`: the Fuchs--van de Graaf bound
  `traceNorm (σ - |φ⟩⟨φ|) ≤ 2 √(1 - ⟨φ, σ φ⟩)` for a density matrix `σ` and a unit vector `φ`.
* `Matrix.continuous_maxEntangledOverlap`: continuity of the overlap functional.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker BigOperators InnerProductSpace

noncomputable section

namespace Matrix

/-! ## Projector and contraction properties of `omegaProj` -/

/-- The maximally entangled projector `|Ω_d⟩⟨Ω_d|` is an orthogonal (star) projection
for every `d : ℕ` (for `d = 0` it is the unique empty matrix). -/
theorem isStarProjection_omegaProj (d : ℕ) : IsStarProjection (omegaProj d) := by
  rw [isStarProjection_iff']
  exact ⟨omegaProj_mul_self, by simpa only [star_eq_conjTranspose] using omegaProj_conjTranspose⟩

/-- The complementary projector `1 - |Ω_d⟩⟨Ω_d|` is positive semidefinite. -/
theorem one_sub_omegaProj_posSemidef (d : ℕ) :
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - omegaProj d).PosSemidef := by
  have hproj := (isStarProjection_omegaProj d).one_sub
  have h : ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - omegaProj d)ᴴ *
      (1 - omegaProj d) = 1 - omegaProj d := by
    rw [← star_eq_conjTranspose, hproj.isSelfAdjoint.star_eq, hproj.isIdempotentElem.eq]
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

/-- The maximally entangled projector is an `ℓ²`-operator contraction: `‖|Ω_d⟩⟨Ω_d|‖ ≤ 1`. -/
theorem l2_opNorm_omegaProj_le_one (d : ℕ) : ‖omegaProj d‖ ≤ 1 :=
  (isStarProjection_omegaProj d).norm_le

/-! ## Definition and basic algebraic properties -/

/-- The overlap of a bipartite matrix `σ` on `ℂ^d ⊗ ℂ^d` with the maximally entangled
projector `|Ω_d⟩⟨Ω_d|`, defined as `Re tr(|Ω_d⟩⟨Ω_d| σ)`.

For a density matrix `σ`, this is the squared pure-target fidelity `⟨Ω_d|σ|Ω_d⟩`,
distinct from `Matrix.rootFidelity` and half the trace norm `Matrix.traceDistance`. -/
def maxEntangledOverlap (d : ℕ)
    (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  (omegaProj d * σ).trace.re

theorem maxEntangledOverlap_def (d : ℕ)
    (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maxEntangledOverlap d σ = (omegaProj d * σ).trace.re :=
  rfl

@[simp]
theorem maxEntangledOverlap_zero (d : ℕ) :
    maxEntangledOverlap d 0 = 0 := by
  simp [maxEntangledOverlap]

theorem maxEntangledOverlap_add (d : ℕ)
    (σ τ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maxEntangledOverlap d (σ + τ) = maxEntangledOverlap d σ + maxEntangledOverlap d τ := by
  simp [maxEntangledOverlap, mul_add, trace_add]

theorem maxEntangledOverlap_sub (d : ℕ)
    (σ τ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maxEntangledOverlap d (σ - τ) = maxEntangledOverlap d σ - maxEntangledOverlap d τ := by
  simp [maxEntangledOverlap, mul_sub, trace_sub]

theorem maxEntangledOverlap_smul_real (d : ℕ) (r : ℝ)
    (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maxEntangledOverlap d (r • σ) = r * maxEntangledOverlap d σ := by
  simp [maxEntangledOverlap, trace_smul]

theorem maxEntangledOverlap_sum {ι : Type*} (d : ℕ) (s : Finset ι)
    (σ : ι → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maxEntangledOverlap d (∑ i ∈ s, σ i) = ∑ i ∈ s, maxEntangledOverlap d (σ i) := by
  simp [maxEntangledOverlap, Finset.mul_sum, trace_sum]

/-- The maximally entangled overlap is continuous on the finite-dimensional matrix space. -/
theorem continuous_maxEntangledOverlap (d : ℕ) :
    Continuous (maxEntangledOverlap d) := by
  unfold maxEntangledOverlap
  refine Complex.continuous_re.comp ?_
  have htr : Continuous (Matrix.trace :
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ → ℂ) := by
    change Continuous fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦ ∑ p, M p p
    fun_prop
  exact htr.comp (continuous_const.mul continuous_id)

/-! ## Canonical values and positivity bounds -/

/-- For `d > 0`, the maximally entangled state has overlap `1` with itself.
The hypothesis `0 < d` is necessary: for `d = 0`, the empty matrix has trace `0`. -/
theorem maxEntangledOverlap_omegaProj {d : ℕ} (hd : 0 < d) :
    maxEntangledOverlap d (omegaProj d) = 1 := by
  rw [maxEntangledOverlap, omegaProj_mul_self, trace_omegaProj hd, Complex.one_re]

/-- For a positive semidefinite matrix, the maximally entangled overlap is nonnegative. -/
theorem maxEntangledOverlap_nonneg_of_posSemidef {d : ℕ}
    {σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hσ : σ.PosSemidef) :
    0 ≤ maxEntangledOverlap d σ :=
  (Complex.nonneg_iff.mp ((omegaProj_posSemidef d).trace_mul_nonneg hσ)).1

/-- For a positive semidefinite matrix, the maximally entangled overlap is at most `Re tr(σ)`. -/
theorem maxEntangledOverlap_le_trace_re_of_posSemidef {d : ℕ}
    {σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hσ : σ.PosSemidef) :
    maxEntangledOverlap d σ ≤ σ.trace.re := by
  have hnonneg : 0 ≤ ((1 - omegaProj d) * σ).trace.re :=
    (Complex.nonneg_iff.mp ((one_sub_omegaProj_posSemidef d).trace_mul_nonneg hσ)).1
  rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hnonneg
  linarith [maxEntangledOverlap_def d σ]

/-! ## Partial-transpose identity and PPT overlap bound -/

/-- Rewriting the maximally entangled overlap via partial transpose:
`maxEntangledOverlap d σ = Re tr(F_d σ^{T₁}) / d`. -/
theorem maxEntangledOverlap_eq_swap_partialTransposeLeft (d : ℕ)
    (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maxEntangledOverlap d σ = (swapMatrix d * partialTransposeLeft σ).trace.re / (d : ℝ) := by
  rw [maxEntangledOverlap, ← trace_partialTransposeLeft_mul_partialTransposeLeft,
    partialTransposeLeft_omegaProj, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have hd : ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hd, Complex.re_ofReal_mul, inv_mul_eq_div]

/-- **Unnormalized PPT overlap bound.** Every bipartite matrix `σ` on `ℂ^d ⊗ ℂ^d` with
positive partial transpose and `d > 0` satisfies

  `maxEntangledOverlap d σ ≤ Re tr(σ) / d`.

No positivity or trace normalization of `σ` itself is needed beyond `IsPPT σ`; when `σ` is
additionally positive semidefinite, `0 ≤ maxEntangledOverlap d σ` also holds. -/
theorem maxEntangledOverlap_le_trace_re_div_of_isPPT {d : ℕ} (hd : 0 < d)
    {σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hσ : σ.IsPPT) :
    maxEntangledOverlap d σ ≤ σ.trace.re / (d : ℝ) := by
  rw [maxEntangledOverlap_eq_swap_partialTransposeLeft]
  have hnonneg : 0 ≤ ((1 - swapMatrix d) * partialTransposeLeft σ).trace.re :=
    (Complex.nonneg_iff.mp ((one_sub_swapMatrix_posSemidef d).trace_mul_nonneg hσ)).1
  rw [sub_mul, Matrix.one_mul, trace_sub, trace_partialTransposeLeft, Complex.sub_re] at hnonneg
  have hle : (swapMatrix d * partialTransposeLeft σ).trace.re ≤ σ.trace.re := by linarith
  exact div_le_div_of_nonneg_right hle (Nat.cast_pos.mpr hd).le

/-- **Normalized PPT overlap bound.** Every trace-one PPT matrix on `ℂ^d ⊗ ℂ^d` with `d > 0`
has maximally entangled overlap at most `1 / d`. -/
theorem maxEntangledOverlap_le_one_div_of_isPPT {d : ℕ} (hd : 0 < d)
    {σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hσ : σ.IsPPT) (htr : σ.trace = 1) :
    maxEntangledOverlap d σ ≤ 1 / (d : ℝ) := by
  have h := maxEntangledOverlap_le_trace_re_div_of_isPPT hd hσ
  simpa [htr] using h

/-- **Unnormalized PPT overlap bound for finite sums.** For any finite family of PPT
operators `σ_i` (such as postselection branches), the overlap of the sum is bounded by
`(∑_i Re tr(σ_i)) / d`. -/
theorem maxEntangledOverlap_sum_le_sum_trace_re_div_of_isPPT {ι : Type*} {d : ℕ} (hd : 0 < d)
    (s : Finset ι) (σ : ι → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hσ : ∀ i ∈ s, (σ i).IsPPT) :
    maxEntangledOverlap d (∑ i ∈ s, σ i) ≤ (∑ i ∈ s, (σ i).trace.re) / (d : ℝ) := by
  rw [maxEntangledOverlap_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun i hi ↦ maxEntangledOverlap_le_trace_re_div_of_isPPT hd (hσ i hi)

/-! ## Trace-norm stability and gap from the maximally entangled state -/

/-- **Overlap Lipschitz bound in the full trace norm.** For arbitrary bipartite matrices `σ, τ`,
the difference of their maximally entangled overlaps is bounded by
`traceNorm (σ - τ)`. -/
theorem abs_maxEntangledOverlap_sub_le (d : ℕ)
    (σ τ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    |maxEntangledOverlap d σ - maxEntangledOverlap d τ| ≤ traceNorm (σ - τ) := by
  rw [← maxEntangledOverlap_sub, maxEntangledOverlap]
  calc
    |((omegaProj d * (σ - τ)).trace).re| ≤ ‖(omegaProj d * (σ - τ)).trace‖ :=
      Complex.abs_re_le_norm _
    _ = ‖((σ - τ) * omegaProj d).trace‖ := by rw [Matrix.trace_mul_comm]
    _ ≤ ‖omegaProj d‖ * traceNorm (σ - τ) :=
      norm_trace_mul_le_l2_opNorm_mul_traceNorm (σ - τ) (omegaProj d)
    _ ≤ 1 * traceNorm (σ - τ) :=
      mul_le_mul_of_nonneg_right (l2_opNorm_omegaProj_le_one d) (traceNorm_nonneg _)
    _ = traceNorm (σ - τ) := one_mul _

/-- For `d > 0`, the overlap deficit `|1 - maxEntangledOverlap d σ|` is bounded by the full
trace norm `traceNorm (σ - omegaProj d)`. -/
theorem abs_one_sub_maxEntangledOverlap_le {d : ℕ} (hd : 0 < d)
    (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    |1 - maxEntangledOverlap d σ| ≤ traceNorm (σ - omegaProj d) := by
  have h := abs_maxEntangledOverlap_sub_le d σ (omegaProj d)
  rw [maxEntangledOverlap_omegaProj hd, abs_sub_comm] at h
  exact h

/-- For `d > 0`, `1 - traceNorm (σ - omegaProj d) ≤ maxEntangledOverlap d σ`. -/
theorem one_sub_traceNorm_le_maxEntangledOverlap {d : ℕ} (hd : 0 < d)
    (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    1 - traceNorm (σ - omegaProj d) ≤ maxEntangledOverlap d σ := by
  have h := (abs_le.mp (abs_one_sub_maxEntangledOverlap_le hd σ)).2
  linarith

/-- **PPT trace-norm gap from the maximally entangled state.** Any normalized PPT matrix
on `ℂ^d ⊗ ℂ^d` with `d > 0` is separated from `|Ω_d⟩⟨Ω_d|` in full trace norm by at least
`1 - 1 / d`. -/
theorem one_sub_one_div_le_traceNorm_sub_omegaProj_of_isPPT {d : ℕ} (hd : 0 < d)
    {σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hσ : σ.IsPPT) (htr : σ.trace = 1) :
    1 - 1 / (d : ℝ) ≤ traceNorm (σ - omegaProj d) := by
  have h1 := maxEntangledOverlap_le_one_div_of_isPPT hd hσ htr
  have h2 := one_sub_traceNorm_le_maxEntangledOverlap hd σ
  linarith

/-- **Pure-target Fuchs–van de Graaf upper bound**: a density matrix `σ` and a unit vector `φ`
satisfy `‖σ - |φ⟩⟨φ|‖₁ ≤ 2 √(1 - ⟨φ, σ φ⟩)`. The trace norm is convex in the spectral decomposition
of `σ`, the bound is an equality for pure states, and the square root is concave. -/
theorem traceNorm_sub_vecMulVec_le_two_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    {φ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1) :
    traceNorm (σ - vecMulVec φ.ofLp (star φ.ofLp)) ≤
      2 * Real.sqrt (1 - (vecMulVec φ.ofLp (star φ.ofLp) * σ).trace.re) := by
  let b := hσ.isHermitian.eigenvectorBasis
  let μ := hσ.isHermitian.eigenvalues
  let V (i : n) : Matrix n n ℂ := vecMulVec (b i).ofLp (star (b i).ofLp)
  have hspec : σ = ∑ i, (μ i : ℂ) • V i := hσ.eq_sum_eigenvalue_smul_eigenprojector
  have hμ : ∑ i, μ i = 1 := by
    have h := hσ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    exact Complex.ofReal_injective (by simpa using h.symm)
  have hov : (vecMulVec φ.ofLp (star φ.ofLp) * σ).trace.re = ∑ i, μ i * ‖⟪b i, φ⟫_ℂ‖ ^ 2 := by
    conv_lhs => rw [hspec, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, vecMulVec_mul_vecMulVec,
      trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm (star _),
      ← EuclideanSpace.inner_eq_star_dotProduct, ← EuclideanSpace.inner_eq_star_dotProduct,
      ← inner_conj_symm φ, RCLike.conj_mul, ← RCLike.ofReal_pow]
    rfl
  calc
    _ = traceNorm (∑ i, (μ i : ℂ) • (V i - vecMulVec φ.ofLp (star φ.ofLp))) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hspec,
        ← Complex.ofReal_sum, hμ, Complex.ofReal_one, one_smul]
    _ ≤ ∑ i, μ i * (2 * Real.sqrt (1 - ‖⟪b i, φ⟫_ℂ‖ ^ 2)) := by
      refine (traceNorm_sum_smul_le _ _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (hσ.eigenvalues_nonneg i),
        ← traceDistance_vecMulVec_eq (b.orthonormal.1 i) hφ, traceDistance_eq_traceNorm]
      exact le_of_eq (by ring)
    _ = 2 * ∑ i, μ i • Real.sqrt (1 - ‖⟪b i, φ⟫_ℂ‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    _ ≤ 2 * Real.sqrt (∑ i, μ i • (1 - ‖⟪b i, φ⟫_ℂ‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
        (fun i _ ↦ hσ.eigenvalues_nonneg i) hμ fun i _ ↦ ?_) zero_le_two
      refine sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ?_)
      simpa [b.orthonormal.1 i, hφ] using norm_inner_le_norm (𝕜 := ℂ) (b i) φ
    _ = _ := by
      simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hμ, hov]

/-- **Pure-target Fuchs–van de Graaf upper bound for the maximally entangled state.**
For every positive semidefinite trace-one bipartite state `σ` on `ℂ^d ⊗ ℂ^d` (`d > 0`),

  `traceNorm (σ - omegaProj d) ≤ 2 * Real.sqrt (1 - maxEntangledOverlap d σ)`. -/
theorem traceNorm_sub_omegaProj_le_two_sqrt {d : ℕ} (hd : 0 < d)
    {σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    traceNorm (σ - omegaProj d) ≤
      2 * Real.sqrt (1 - maxEntangledOverlap d σ) := by
  have hω : ‖WithLp.toLp 2 (omegaVec d)‖ = 1 := by
    have h : (omegaProj d).trace = 1 := trace_omegaProj hd
    rw [omegaProj, trace_vecMulVec, ← EuclideanSpace.inner_toLp_toLp,
      inner_self_eq_norm_sq_to_K] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (Complex.ofReal_injective (by simpa using h))
  simpa only [maxEntangledOverlap, omegaProj] using traceNorm_sub_vecMulVec_le_two_sqrt hσ htr hω

end Matrix
