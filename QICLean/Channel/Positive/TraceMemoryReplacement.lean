/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Algebra.PartialTrace
import QICLean.Analysis.TraceNorm.OptimizedPureStateTraceError
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.UnitDyadTesting
import QICLean.Channel.Positive.TraceMemoryCoefficient

/-!
# Trace-memory coefficient and replacement

The induced trace norm of the difference from a replacement map is bounded
below by the trace-memory coefficient. Preparing the image of any fixed
input state gives an upper bound by four times that coefficient, or by twice
the coefficient on Hermitian inputs.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Proposition 3.2 and Remark 3.3.
-/

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {a b : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-- Quotients defining the trace-to-trace induced norm of a complex-linear map. -/
def inducedTraceNormRatios (T : Mat a →ₗ[ℂ] Mat b) : Set ℝ :=
  {v | ∃ X : Mat a, X ≠ 0 ∧ v = traceNorm (T X) / traceNorm X}

/-- The induced trace norm on all complex matrices, not just Hermitian inputs. -/
def inducedTraceNorm (T : Mat a →ₗ[ℂ] Mat b) : ℝ :=
  sSup (inducedTraceNormRatios T)

open scoped Matrix.Norms.Frobenius in
private theorem norm_entry_le_traceNorm (X : Mat a) (i j : Fin a) :
    ‖X i j‖ ≤ traceNorm X := by
  apply le_trans _ (frobenius_norm_le_traceNorm X)
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (X i)) j).trans
    (PiLp.norm_apply_le (WithLp.toLp 2 (fun k => WithLp.toLp 2 (X k))) i)

private theorem inducedTraceNormRatios_bddAbove (T : Mat a →ₗ[ℂ] Mat b) :
    BddAbove (inducedTraceNormRatios T) := by
  refine ⟨∑ ij : Fin a × Fin a, traceNorm (T (Matrix.single ij.1 ij.2 1)), ?_⟩
  rintro v ⟨X, hX, rfl⟩
  apply (div_le_iff₀ ((traceNorm_pos_iff X).2 hX)).2
  rw [mul_comm, Finset.mul_sum]
  exact (traceNorm_linearMap_le_sum_entry T X).trans
    (Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right
      (norm_entry_le_traceNorm X ij.1 ij.2) (traceNorm_nonneg _))

/-- The induced trace norm is nonnegative, also on the zero-dimensional domain. -/
theorem inducedTraceNorm_nonneg (T : Mat a →ₗ[ℂ] Mat b) :
    0 ≤ inducedTraceNorm T := by
  by_cases h : (inducedTraceNormRatios T).Nonempty
  · obtain ⟨v, hv⟩ := h
    apply le_trans _ (le_csSup (inducedTraceNormRatios_bddAbove T) hv)
    obtain ⟨X, _, rfl⟩ := hv
    exact div_nonneg (traceNorm_nonneg _) (traceNorm_nonneg _)
  · rw [inducedTraceNorm, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

/-- Every input obeys the bound with the induced trace norm. -/
theorem traceNorm_map_le_inducedTraceNorm (T : Mat a →ₗ[ℂ] Mat b) (X : Mat a) :
    traceNorm (T X) ≤ inducedTraceNorm T * traceNorm X := by
  by_cases hX : X = 0
  · simp [hX, traceNorm_zero]
  · apply (div_le_iff₀ ((traceNorm_pos_iff X).2 hX)).1
    exact le_csSup (inducedTraceNormRatios_bddAbove T) ⟨X, hX, rfl⟩

/-- Any nonnegative uniform bound on the trace-norm ratios bounds the induced norm. -/
theorem inducedTraceNorm_le (T : Mat a →ₗ[ℂ] Mat b) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ X, traceNorm (T X) ≤ k * traceNorm X) :
    inducedTraceNorm T ≤ k := by
  by_cases hT : (inducedTraceNormRatios T).Nonempty
  · apply csSup_le hT
    rintro v ⟨X, hX, rfl⟩
    exact (div_le_iff₀ ((traceNorm_pos_iff X).2 hX)).2 (h X)
  · rwa [inducedTraceNorm, Set.not_nonempty_iff_eq_empty.mp hT, Real.sSup_empty]

/-- The trace-to-trace induced norm of a complex-linear map on full matrix
algebras is attained on a dyad between unit vectors. The dyad need not be a
projection. This is Watrous, Proposition 3.38. -/
theorem exists_unit_dyad_inducedTraceNorm_eq [Nonempty (Fin a)]
    (T : Mat a →ₗ[ℂ] Mat b) :
    ∃ (u v : EuclideanSpace ℂ (Fin a)), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      inducedTraceNorm T = traceNorm (T (euclideanOuterProduct u v)) := by
  obtain ⟨u, v, hu, hv, hopt⟩ := exists_unit_dyad_traceNorm_bound T
  have hn : traceNorm (euclideanOuterProduct u v) = 1 := by
    simpa only [rectangularTraceNorm_square] using
      rectangularTraceNorm_euclideanOuterProduct_of_unit u v hu hv
  refine ⟨u, v, hu, hv, le_antisymm ?_ ?_⟩
  · exact inducedTraceNorm_le T (traceNorm_nonneg _) (by
      simpa only [rectangularTraceNorm_square] using hopt)
  · simpa only [hn, mul_one] using traceNorm_map_le_inducedTraceNorm T
      (euclideanOuterProduct u v)

/-- The triangle inequality for the trace-to-trace induced norm. -/
theorem inducedTraceNorm_add_le (S T : Mat a →ₗ[ℂ] Mat b) :
    inducedTraceNorm (S + T) ≤ inducedTraceNorm S + inducedTraceNorm T := by
  apply inducedTraceNorm_le _ (add_nonneg (inducedTraceNorm_nonneg S)
    (inducedTraceNorm_nonneg T))
  intro X
  rw [LinearMap.add_apply, add_mul]
  exact (traceNorm_add_le (S X) (T X)).trans
    (add_le_add (traceNorm_map_le_inducedTraceNorm S X)
      (traceNorm_map_le_inducedTraceNorm T X))

private theorem norm_trace_le_traceNorm (X : Mat a) : ‖X.trace‖ ≤ traceNorm X := by
  simpa only [rectangularTraceNorm_square] using norm_trace_le_rectangularTraceNorm X

/-- Any replacement map vanishes on the traceless subspace, where subtracting
it cannot reduce the trace-memory coefficient. -/
theorem traceMemoryCoefficient_le_inducedTraceNorm_sub_tracePrepare
    (T : Mat a →ₗ[ℂ] Mat b) (ζ : Mat b) :
    traceMemoryCoefficient T ≤ inducedTraceNorm (T - tracePrepareMap (α := Fin a) ζ) := by
  apply (traceMemoryCoefficient_isLeast T).2
  refine ⟨inducedTraceNorm_nonneg _, ?_⟩
  intro H _ htr
  simpa only [LinearMap.sub_apply, tracePrepareMap_apply, htr, zero_smul, sub_zero] using
    traceNorm_map_le_inducedTraceNorm (T - tracePrepareMap (α := Fin a) ζ) H

/-- On Hermitian inputs, the difference from replacement by the image of a
reference state has trace norm at most twice the trace-memory bound. -/
theorem traceNorm_sub_tracePrepare_le_two_mul_traceMemoryCoefficient
    (T : Mat a →ₗ[ℂ] Mat b) {τ X : Mat a}
    (hτ : τ ∈ densityMatrices a) (hX : X.IsHermitian) :
    traceNorm ((T - tracePrepareMap (α := Fin a) (T τ)) X) ≤
      (2 * traceMemoryCoefficient T) * traceNorm X := by
  let H := X - X.trace • τ
  have htrstar : star X.trace = X.trace := by rw [← trace_conjTranspose, hX.eq]
  have hH : H.IsHermitian :=
    hX.sub (hτ.1.isHermitian.smul (isSelfAdjoint_iff.mpr htrstar))
  have htr : H.trace = 0 := by simp [H, trace_sub, trace_smul, hτ.2]
  have hnorm : traceNorm H ≤ 2 * traceNorm X := by
    calc
      _ ≤ traceNorm X + traceNorm (X.trace • τ) := traceNorm_sub_le_add _ _
      _ = traceNorm X + ‖X.trace‖ := by
        rw [traceNorm_smul, traceNorm_eq_one_of_density hτ, mul_one]
      _ ≤ _ := by linarith only [norm_trace_le_traceNorm X]
  rw [LinearMap.sub_apply, tracePrepareMap_apply, ← map_smul, ← map_sub]
  calc
    _ ≤ traceMemoryCoefficient T * traceNorm H := traceNorm_map_le_traceMemoryCoefficient T hH htr
    _ ≤ traceMemoryCoefficient T * (2 * traceNorm X) :=
      mul_le_mul_of_nonneg_left hnorm (traceMemoryCoefficient_nonneg T)
    _ = _ := by ring

/-- Complexification incurs at most one more factor of two, so replacement
by the image of a reference state has induced trace-norm error at most
four times the trace-memory coefficient (Pathirana, Proposition 3.2). -/
theorem inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient
    (T : Mat a →ₗ[ℂ] Mat b) {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    inducedTraceNorm (T - tracePrepareMap (α := Fin a) (T τ)) ≤ 4 * traceMemoryCoefficient T := by
  let R := T - tracePrepareMap (α := Fin a) (T τ)
  let k := traceMemoryCoefficient T
  have hk : 0 ≤ k := traceMemoryCoefficient_nonneg T
  apply inducedTraceNorm_le R (mul_nonneg (by norm_num) hk)
  intro X
  let H := matrixHermitianPart X
  let K := matrixHermitianPart (-Complex.I • X)
  have heq : X = H + Complex.I • K := eq_matrixHermitianPart_add_I_smul X
  have hH : traceNorm H ≤ traceNorm X := by
    simpa only [rectangularTraceNorm_square] using rectangularTraceNorm_matrixHermitianPart_le X
  have hK : traceNorm K ≤ traceNorm X := by
    simpa only [rectangularTraceNorm_square, traceNorm_smul, norm_neg, Complex.norm_I, one_mul]
      using rectangularTraceNorm_matrixHermitianPart_le (-Complex.I • X)
  calc
    traceNorm (R X) = traceNorm (R H + Complex.I • R K) := by
      rw [← R.map_smul, ← R.map_add, ← heq]
    _ ≤ traceNorm (R H) + traceNorm (R K) := by
      simpa only [traceNorm_smul, Complex.norm_I, one_mul] using
        traceNorm_add_le (R H) (Complex.I • R K)
    _ ≤ (2 * k) * traceNorm H + (2 * k) * traceNorm K :=
      add_le_add
        (traceNorm_sub_tracePrepare_le_two_mul_traceMemoryCoefficient T hτ
          (matrixHermitianPart_isHermitian X))
        (traceNorm_sub_tracePrepare_le_two_mul_traceMemoryCoefficient T hτ
          (matrixHermitianPart_isHermitian (-Complex.I • X)))
    _ ≤ 4 * k * traceNorm X := by
      have h2k : 0 ≤ 2 * k := mul_nonneg (by norm_num) hk
      calc
        _ ≤ (2 * k) * traceNorm X + (2 * k) * traceNorm X :=
          add_le_add (mul_le_mul_of_nonneg_left hH h2k) (mul_le_mul_of_nonneg_left hK h2k)
        _ = _ := by ring

/-- The best induced trace-norm error among all replacement states. -/
def bestReplacementError (T : Mat a →ₗ[ℂ] Mat b) : ℝ :=
  sInf ((fun ζ => inducedTraceNorm (T - tracePrepareMap (α := Fin a) ζ)) '' densityMatrices b)

/-- A state-preserving map has best replacement error between its trace-memory
coefficient and the error of replacement by the image of a reference state. -/
theorem bestReplacementError_bounds (T : Mat a →ₗ[ℂ] Mat b)
    (hT : Set.MapsTo T (densityMatrices a) (densityMatrices b))
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    traceMemoryCoefficient T ≤ bestReplacementError T ∧
      bestReplacementError T ≤ inducedTraceNorm (T - tracePrepareMap (α := Fin a) (T τ)) := by
  let E := (fun ζ => inducedTraceNorm (T - tracePrepareMap (α := Fin a) ζ)) '' densityMatrices b
  have hmem : inducedTraceNorm (T - tracePrepareMap (α := Fin a) (T τ)) ∈ E :=
    ⟨T τ, hT hτ, rfl⟩
  have hlo : ∀ e ∈ E, traceMemoryCoefficient T ≤ e := by
    rintro e ⟨ζ, _, rfl⟩
    exact traceMemoryCoefficient_le_inducedTraceNorm_sub_tracePrepare T ζ
  exact ⟨le_csInf ⟨_, hmem⟩ hlo, csInf_le ⟨_, hlo⟩ hmem⟩

/-- The induced norm distance between two replacement maps is exactly their
prepared matrices' trace-norm distance, provided the input admits a state. -/
theorem inducedTraceNorm_sub_tracePrepare_eq (ζ ξ : Mat b)
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    inducedTraceNorm (tracePrepareMap (α := Fin a) ζ - tracePrepareMap ξ) =
      traceNorm (ζ - ξ) := by
  let R := tracePrepareMap (α := Fin a) ζ - tracePrepareMap ξ
  have hR (X : Mat a) : traceNorm (R X) = ‖X.trace‖ * traceNorm (ζ - ξ) := by
    simp only [R, LinearMap.sub_apply, tracePrepareMap_apply, ← smul_sub, traceNorm_smul]
  apply le_antisymm
  · apply inducedTraceNorm_le R (traceNorm_nonneg _)
    intro X
    rw [hR, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_trace_le_traceNorm X) (traceNorm_nonneg _)
  · have h := traceNorm_map_le_inducedTraceNorm R τ
    rwa [hR, hτ.2, norm_one, one_mul, traceNorm_eq_one_of_density hτ, mul_one] at h

/-- Replacement by two different evolved reference states gives the same
approximation up to twice the trace-memory coefficient. -/
theorem inducedTraceNorm_sub_evolved_tracePrepare_le (T : Mat a →ₗ[ℂ] Mat b)
    {τ ξ : Mat a} (hτ : τ ∈ densityMatrices a) (hξ : ξ ∈ densityMatrices a) :
    inducedTraceNorm (tracePrepareMap (α := Fin a) (T τ) - tracePrepareMap (T ξ)) ≤
      2 * traceMemoryCoefficient T := by
  rw [inducedTraceNorm_sub_tracePrepare_eq _ _ hτ]
  exact traceNorm_map_sub_le_two_mul_traceMemoryCoefficient T hτ hξ

open Filter in
/-- Along any window filter, trace-memory loss is equivalent to convergence in
induced trace norm to replacement by the evolved reference state. -/
theorem tendsto_traceMemoryCoefficient_zero_iff_replacement {ι : Type*}
    (l : Filter ι) (T : ι → Mat a →ₗ[ℂ] Mat b) {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    Tendsto (fun i => traceMemoryCoefficient (T i)) l (nhds 0) ↔
      Tendsto (fun i => inducedTraceNorm (T i - tracePrepareMap (α := Fin a) (T i τ)))
        l (nhds 0) := by
  constructor
  · intro h
    apply squeeze_zero (fun i => inducedTraceNorm_nonneg _)
      (fun i => inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient (T i) hτ)
    have hfour : Tendsto (fun _ : ι => (4 : ℝ)) l (nhds 4) := tendsto_const_nhds
    simpa only [mul_zero] using hfour.mul h
  · intro h
    exact squeeze_zero (fun i => traceMemoryCoefficient_nonneg _)
      (fun i => traceMemoryCoefficient_le_inducedTraceNorm_sub_tracePrepare (T i) (T i τ)) h

open Filter in
/-- Vanishing trace memory is equivalent to asymptotic replacement by some
family of output states. The centers need not converge to a single state. -/
theorem tendsto_traceMemoryCoefficient_zero_iff_exists_replacement {ι : Type*}
    (l : Filter ι) (T : ι → Mat a →ₗ[ℂ] Mat b)
    (hT : ∀ i, Set.MapsTo (T i) (densityMatrices a) (densityMatrices b))
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    Tendsto (fun i => traceMemoryCoefficient (T i)) l (nhds 0) ↔
      ∃ ζ : ι → Mat b, (∀ i, ζ i ∈ densityMatrices b) ∧
        Tendsto (fun i => inducedTraceNorm (T i - tracePrepareMap (α := Fin a) (ζ i)))
          l (nhds 0) := by
  constructor
  · intro h
    exact ⟨fun i => T i τ, fun i => hT i hτ,
      (tendsto_traceMemoryCoefficient_zero_iff_replacement l T hτ).1 h⟩
  · rintro ⟨ζ, _, hζ⟩
    exact squeeze_zero (fun i => traceMemoryCoefficient_nonneg _)
      (fun i => traceMemoryCoefficient_le_inducedTraceNorm_sub_tracePrepare (T i) (ζ i)) hζ

/-- Zero trace memory is equivalent to exact replacement by the output of
any fixed input state. Positivity is not needed for this linear identity. -/
theorem traceMemoryCoefficient_eq_zero_iff_eq_tracePrepare
    (T : Mat a →ₗ[ℂ] Mat b) {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    traceMemoryCoefficient T = 0 ↔ T = tracePrepareMap (α := Fin a) (T τ) := by
  constructor
  · intro h
    have hu := inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient T hτ
    rw [h, mul_zero] at hu
    apply LinearMap.ext
    intro X
    have hX := traceNorm_map_le_inducedTraceNorm (T - tracePrepareMap (α := Fin a) (T τ)) X
    have hz : traceNorm ((T - tracePrepareMap (α := Fin a) (T τ)) X) ≤ 0 :=
      hX.trans (by simpa using mul_le_mul_of_nonneg_right hu (traceNorm_nonneg X))
    simpa using sub_eq_zero.mp ((traceNorm_eq_zero_iff _).1
      (le_antisymm hz (traceNorm_nonneg _)))
  · intro h
    apply le_antisymm _ (traceMemoryCoefficient_nonneg T)
    apply traceMemoryCoefficient_le_of_density T le_rfl
    intro P hP Q hQ
    have hp : T P = T τ := by
      simpa only [tracePrepareMap_apply, hP.2, one_smul] using LinearMap.congr_fun h P
    have hq : T Q = T τ := by
      simpa only [tracePrepareMap_apply, hQ.2, one_smul] using LinearMap.congr_fun h Q
    simp [hp, hq, traceNorm_zero]

end Matrix
