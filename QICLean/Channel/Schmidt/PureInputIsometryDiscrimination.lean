/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Analysis.TraceNorm.SubnormalizedPureStateError
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Trace distance of two isometric channel outputs

On a pure joint input, the trace distance between the outputs depends only
on the system marginal and the overlap matrix of the two isometries.
A purification of an optimal marginal yields exact attainment at a
reference of the system dimension.
-/

open scoped Matrix Kronecker BigOperators MatrixOrder ComplexOrder InnerProductSpace

noncomputable section

namespace Matrix

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Trace distance between the two sandwich outputs on a common input.
When both matrices are isometries these sandwiches are quantum channels. -/
def sandwichOutputTraceDistance [DecidableEq m]
    (V W : Matrix m n ℂ) (X : Matrix n n ℂ) : ℝ :=
  traceDistance (V * X * Vᴴ) (W * X * Wᴴ)

private theorem inner_mulVec_pair (V W : Matrix m n ℂ) (u : EuclideanSpace ℂ n) :
    ⟪WithLp.toLp 2 (V *ᵥ u.ofLp), WithLp.toLp 2 (W *ᵥ u.ofLp)⟫_ℂ =
      (Vᴴ * W * euclideanOuterProduct u u).trace := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec, dotProduct_mulVec,
    vecMul_vecMul, euclideanOuterProduct, mul_vecMulVec, trace_vecMulVec, ← dotProduct_mulVec,
    dotProduct_comm (star u.ofLp)]

private theorem norm_toLp_mulVec_isIsometry [DecidableEq n]
    {V : Matrix m n ℂ} (hV : V.IsIsometry) (u : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (V *ᵥ u.ofLp)‖ = ‖u‖ := by
  have hh := inner_mulVec_pair V V u
  rw [IsIsometry] at hV
  rw [hV, one_mul, euclideanOuterProduct, trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct u u] at hh
  have hr := congrArg (RCLike.re (K := ℂ)) hh
  simp only [← @norm_sq_eq_re_inner ℂ] at hr
  nlinarith [norm_nonneg u, norm_nonneg (WithLp.toLp 2 (V *ᵥ u.ofLp))]

omit [Fintype m] in
private theorem sandwich_euclideanOuterProduct_self
    (V : Matrix m n ℂ) (u : EuclideanSpace ℂ n) :
    V * euclideanOuterProduct u u * Vᴴ =
      euclideanOuterProduct (WithLp.toLp 2 (V *ᵥ u.ofLp)) (WithLp.toLp 2 (V *ᵥ u.ofLp)) := by
  simp [euclideanOuterProduct, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- A pure input gives the exact output trace distance from its overlap pairing. -/
theorem sandwichOutputTraceDistance_pure [DecidableEq m] [DecidableEq n]
    {V W : Matrix m n ℂ} (hV : V.IsIsometry) (hW : W.IsIsometry)
    {u : EuclideanSpace ℂ n} (hu : ‖u‖ = 1) :
    sandwichOutputTraceDistance V W (euclideanOuterProduct u u) =
      Real.sqrt (1 - ‖(Vᴴ * W * euclideanOuterProduct u u).trace‖ ^ 2) := by
  rw [sandwichOutputTraceDistance, sandwich_euclideanOuterProduct_self,
    sandwich_euclideanOuterProduct_self]
  rw [euclideanOuterProduct, euclideanOuterProduct, traceDistance_vecMulVec_eq
    ((norm_toLp_mulVec_isIsometry hV u).trans hu)
    ((norm_toLp_mulVec_isIsometry hW u).trans hu), inner_mulVec_pair]

omit [Fintype n] in
private theorem isIsometry_kronecker_identity [DecidableEq n] [DecidableEq r]
    {V : Matrix m n ℂ} (hV : V.IsIsometry) :
    (V ⊗ₖ (1 : Matrix r r ℂ)).IsIsometry := by
  unfold IsIsometry at *
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV,
    one_mul, one_kronecker_one]

/-- For a normalized pure joint input, the two isometric outputs are separated
by a trace distance determined solely by the system marginal. -/
theorem sandwichOutputTraceDistance_kronecker_identity_pure
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {V W : Matrix m n ℂ} (hV : V.IsIsometry) (hW : W.IsIsometry)
    {u : EuclideanSpace ℂ (n × r)} (hu : ‖u‖ = 1) :
    sandwichOutputTraceDistance (V ⊗ₖ (1 : Matrix r r ℂ))
        (W ⊗ₖ (1 : Matrix r r ℂ)) (euclideanOuterProduct u u) =
      Real.sqrt (1 - ‖(Vᴴ * W * partialTraceRight (euclideanOuterProduct u u)).trace‖ ^ 2) := by
  rw [sandwichOutputTraceDistance_pure (isIsometry_kronecker_identity hV)
    (isIsometry_kronecker_identity hW) hu]
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
    trace_mul_comm ((Vᴴ * W) ⊗ₖ (1 : Matrix r r ℂ)), ← trace_partialTraceRight_mul,
    trace_mul_comm]

/-- A density matrix has a unit-vector purification on a copy of the input
coordinate space. No full-rank hypothesis is required. -/
theorem exists_unit_purification_copy
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ u : EuclideanSpace ℂ (n × n), ‖u‖ = 1 ∧
      partialTraceRight (euclideanOuterProduct u u) = ρ := by
  classical
  let S := CFC.sqrt ρ
  let u : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 fun i => S i.1 i.2
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hmul : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hm : partialTraceRight (euclideanOuterProduct u u) = ρ := by
    unfold euclideanOuterProduct
    rw [partialTraceRight_vecMulVec_eq]
    change S * Sᴴ = ρ
    rw [hS, hmul]
  have hnorm := trace_euclideanOuterProduct_self u
  rw [← trace_partialTraceRight, hm, ht] at hnorm
  have hn : (1 : ℝ) = ‖u‖ ^ 2 := by exact_mod_cast hnorm
  exact ⟨u, by nlinarith [norm_nonneg u], hm⟩

/-- A pointwise bound on normalized pure inputs extends to all density inputs
for the difference of the two sandwich maps. -/
theorem sandwichOutputTraceDistance_le_of_pure_bound [DecidableEq m]
    (V W : Matrix m n ℂ) {X : Matrix n n ℂ}
    (hX : X.PosSemidef) (ht : X.trace = 1) {C : ℝ}
    (hbound : ∀ u : EuclideanSpace ℂ n, ‖u‖ = 1 →
      sandwichOutputTraceDistance V W (euclideanOuterProduct u u) ≤ C) :
    sandwichOutputTraceDistance V W X ≤ C := by
  classical
  let D (Y : Matrix n n ℂ) := V * Y * Vᴴ - W * Y * Wᴴ
  let p := hX.isHermitian.eigenvalues
  let u (i : n) := hX.isHermitian.eigenvectorBasis i
  have hp (i : n) : 0 ≤ p i := hX.eigenvalues_nonneg i
  have hup (i : n) : ‖u i‖ = 1 := hX.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
  have hsum : ∑ i, p i = 1 := by
    have h := hX.isHermitian.trace_eq_sum_eigenvalues
    change X.trace = ∑ i, (p i : ℂ) at h
    rw [ht, ← Complex.ofReal_sum] at h
    exact_mod_cast h.symm
  have hspec : X = ∑ i, (p i : ℂ) • euclideanOuterProduct (u i) (u i) :=
    hX.eq_sum_eigenvalue_smul_eigenprojector
  have hD : D X = ∑ i, (p i : ℂ) • D (euclideanOuterProduct (u i) (u i)) := by
    conv_lhs => rw [hspec]
    simp only [D, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.sum_sub_distrib, smul_sub]
  have hform (Y : Matrix n n ℂ) :
      sandwichOutputTraceDistance V W Y = rectangularTraceNorm (D Y) / 2 := by
    rw [sandwichOutputTraceDistance, traceDistance, rectangularTraceNorm_eq_re_trace_abs]
  rw [hform, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), hD]
  refine (rectangularTraceNorm_sum_smul_le _ _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * (C * 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.norm_real, Real.norm_of_nonneg (hp i)]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      have hh := hbound (u i) (hup i)
      rwa [hform, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hh
    _ = C * 2 := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem continuous_norm_trace_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun X : Matrix (Fin d) (Fin d) ℂ => ‖(A * X).trace‖) := by
  apply Continuous.norm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  fun_prop

/-- The minimum overlap modulus over the system's density matrices yields an
upper bound for any finite reference. A pure input at a reference of the
system dimension attains that bound. -/
theorem exists_isometry_overlap_minimum_reference_attainment
    {d : ℕ} [DecidableEq m] (hd : 0 < d)
    {V W : Matrix m (Fin d) ℂ} (hV : V.IsIsometry) (hW : W.IsIsometry) :
    ∃ ρ ∈ densityMatrices d,
      (∀ σ ∈ densityMatrices d, ‖(Vᴴ * W * ρ).trace‖ ≤ ‖(Vᴴ * W * σ).trace‖) ∧
      (∀ (r : Type*) [Fintype r] [DecidableEq r]
        (X : Matrix (Fin d × r) (Fin d × r) ℂ),
        X.PosSemidef → X.trace = 1 →
        sandwichOutputTraceDistance (V ⊗ₖ (1 : Matrix r r ℂ))
          (W ⊗ₖ (1 : Matrix r r ℂ)) X ≤ Real.sqrt (1 - ‖(Vᴴ * W * ρ).trace‖ ^ 2)) ∧
      (∃ u : EuclideanSpace ℂ (Fin d × Fin d), ‖u‖ = 1 ∧
        sandwichOutputTraceDistance (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
          (W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) (euclideanOuterProduct u u) =
            Real.sqrt (1 - ‖(Vᴴ * W * ρ).trace‖ ^ 2)) := by
  obtain ⟨ρ, hρ, hmin⟩ := (densityMatrices_isCompact (D := d)).exists_isMinOn
    (densityMatrices_nonempty hd) (continuous_norm_trace_mul (Vᴴ * W)).continuousOn
  refine ⟨ρ, hρ, fun σ hσ => hmin hσ, ?_, ?_⟩
  · intro r _ _ X hX ht
    apply sandwichOutputTraceDistance_le_of_pure_bound _ _ hX ht
    intro u hu
    rw [sandwichOutputTraceDistance_kronecker_identity_pure hV hW hu]
    let σ := partialTraceRight (euclideanOuterProduct u u)
    have hσ : σ ∈ densityMatrices d := by
      refine ⟨(posSemidef_vecMulVec_self_star _).partialTraceRight, ?_⟩
      change (partialTraceRight (euclideanOuterProduct u u)).trace = 1
      rw [trace_partialTraceRight, trace_euclideanOuterProduct_self, hu]
      simp
    apply Real.sqrt_le_sqrt
    have he := hmin hσ
    change ‖(Vᴴ * W * ρ).trace‖ ≤ ‖(Vᴴ * W * σ).trace‖ at he
    change 1 - ‖(Vᴴ * W * σ).trace‖ ^ 2 ≤ 1 - ‖(Vᴴ * W * ρ).trace‖ ^ 2
    gcongr
  · obtain ⟨u, hu, hm⟩ := exists_unit_purification_copy hρ.1 hρ.2
    exact ⟨u, hu, by rw [sandwichOutputTraceDistance_kronecker_identity_pure hV hW hu, hm]⟩

/-- If an arbitrary finite-reference density input attains distance one, then
the overlap matrix has a vanishing density expectation. -/
theorem exists_density_overlap_eq_zero_of_sandwichOutputTraceDistance_eq_one
    {d : ℕ} [DecidableEq m] [DecidableEq r] (hd : 0 < d)
    {V W : Matrix m (Fin d) ℂ} (hV : V.IsIsometry) (hW : W.IsIsometry)
    {X : Matrix (Fin d × r) (Fin d × r) ℂ} (hX : X.PosSemidef) (ht : X.trace = 1)
    (h : sandwichOutputTraceDistance (V ⊗ₖ (1 : Matrix r r ℂ))
      (W ⊗ₖ (1 : Matrix r r ℂ)) X = 1) :
    ∃ ρ ∈ densityMatrices d, (Vᴴ * W * ρ).trace = 0 := by
  obtain ⟨ρ, hρ, -, hupper, -⟩ :=
    exists_isometry_overlap_minimum_reference_attainment hd hV hW
  have hu := hupper r X hX ht
  rw [h, Real.le_sqrt' zero_lt_one] at hu
  refine ⟨ρ, hρ, norm_eq_zero.mp ?_⟩
  nlinarith [norm_nonneg (Vᴴ * W * ρ).trace]

/-- A vanishing density overlap is sufficient for distance one, attained by
a pure joint input with a reference of the system dimension. -/
theorem exists_unit_sandwichOutputTraceDistance_eq_one_of_density_overlap_eq_zero
    {d : ℕ} [DecidableEq m] {V W : Matrix m (Fin d) ℂ}
    (hV : V.IsIsometry) (hW : W.IsIsometry)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ ∈ densityMatrices d)
    (hz : (Vᴴ * W * ρ).trace = 0) :
    ∃ u : EuclideanSpace ℂ (Fin d × Fin d), ‖u‖ = 1 ∧
      sandwichOutputTraceDistance (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
        (W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) (euclideanOuterProduct u u) = 1 := by
  obtain ⟨u, hu, hm⟩ := exists_unit_purification_copy hρ.1 hρ.2
  refine ⟨u, hu, ?_⟩
  rw [sandwichOutputTraceDistance_kronecker_identity_pure hV hW hu, hm, hz]
  simp

end Matrix
