/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormTruncation
import QICLean.Analysis.TraceNorm.SubnormalizedPureStateError
import Mathlib.Analysis.Convex.Combination

/-!
# Testing induced trace-norm bounds on singular dyads

Every rectangular matrix is a nonnegative weighted sum of unit-vector dyads,
with total weight equal to its trace norm. Consequently a trace-norm bound for
a complex-linear map on unit dyads controls every input matrix, including
non-Hermitian matrices. This is the rank-one reduction of Watrous, *The
Theory of Quantum Information*, Proposition 3.38, extended to rectangular
input and output matrices.
-/

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

noncomputable section

namespace Matrix

variable {m n p q ι : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq q]

omit [Fintype m] in
/-- The outer product acts by inner product against the right vector followed
by multiplication of the left vector. -/
theorem toEuclideanLin_euclideanOuterProduct (u : EuclideanSpace ℂ m)
    (v x : EuclideanSpace ℂ n) :
    toEuclideanLin (euclideanOuterProduct u v) x = ⟪v, x⟫_ℂ • u := by
  ext i
  change (vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp v)) *ᵥ WithLp.ofLp x) i =
    ⟪v, x⟫_ℂ * u i
  rw [vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, Pi.smul_apply]
  change u i * (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp x) = _
  rw [mul_comm, dotProduct_comm]

omit [Fintype m] [Fintype n] [DecidableEq n] in
/-- The outer product is linear in its left vector. -/
theorem euclideanOuterProduct_smul_left (a : ℂ) (u : EuclideanSpace ℂ m)
    (v : EuclideanSpace ℂ n) :
    euclideanOuterProduct (a • u) v = a • euclideanOuterProduct u v := by
  simp only [euclideanOuterProduct, WithLp.ofLp_smul, smul_vecMulVec]

omit [Fintype m] in
/-- Expanding the identity in an orthonormal basis gives a dyadic expansion
of a rectangular operator through its action on the basis vectors. -/
theorem eq_sum_euclideanOuterProduct_orthonormalBasis [Fintype ι]
    (A : Matrix m n ℂ) (w : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    A = ∑ i, euclideanOuterProduct (toEuclideanLin A (w i)) (w i) := by
  classical
  apply (toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).injective
  rw [map_sum]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sum_apply, toEuclideanLin_euclideanOuterProduct]
  simp_rw [← map_smul]
  rw [← map_sum, w.sum_repr']

/-- The nonzero right singular images give unit left vectors. Zero weights
carry no constraint on the left vector, which covers empty row spaces. -/
theorem exists_weighted_unit_dyads (A : Matrix m n ℂ) :
    ∃ (s : Fin (Fintype.card n) → ℝ)
      (u : Fin (Fintype.card n) → EuclideanSpace ℂ m)
      (v : Fin (Fintype.card n) → EuclideanSpace ℂ n),
      (∀ i, 0 ≤ s i) ∧ (∀ i, s i ≠ 0 → ‖u i‖ = 1) ∧ (∀ i, ‖v i‖ = 1) ∧
      (∑ i, s i) = rectangularTraceNorm A ∧
      A = ∑ i, (s i : ℂ) • euclideanOuterProduct (u i) (v i) := by
  let v := rightSingularBasis A
  let y (i) := toEuclideanLin A (v i)
  let s (i) := ‖y i‖
  let u (i) := ((s i)⁻¹ : ℂ) • y i
  refine ⟨s, u, v, fun i ↦ norm_nonneg _, ?_, v.orthonormal.1, ?_, ?_⟩
  · intro i hi
    rw [show u i = ((s i)⁻¹ : ℂ) • y i from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hi
  · exact (rectangularTraceNorm_eq_sum_norm A).symm
  · refine (eq_sum_euclideanOuterProduct_orthonormalBasis A v).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← euclideanOuterProduct_smul_left]
    apply congrArg (fun z ↦ euclideanOuterProduct z (v i))
    change y i = (s i : ℂ) • u i
    by_cases hi : s i = 0
    · have hzero : y i = 0 := norm_eq_zero.mp hi
      simp [hi, hzero]
    · change y i = (s i : ℂ) • (((s i)⁻¹ : ℂ) • y i)
      have hc : (s i : ℂ) ≠ 0 := by exact_mod_cast hi
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem unit_inner_eq_one {d : Type*} [Fintype d] (v : EuclideanSpace ℂ d)
    (hv : ‖v‖ = 1) : star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hv] at h
  simpa using h

/-- A dyad between unit vectors has trace norm exactly one, also when the
two vectors live in different spaces. -/
theorem rectangularTraceNorm_euclideanOuterProduct_of_unit
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rectangularTraceNorm (euclideanOuterProduct u v) = 1 := by
  have hGram : (euclideanOuterProduct u v)ᴴ * euclideanOuterProduct u v =
      euclideanOuterProduct v v := by
    simp only [euclideanOuterProduct, conjTranspose_vecMulVec, star_star,
      vecMulVec_mul_vecMulVec, unit_inner_eq_one u hu, one_smul]
  have hidem : euclideanOuterProduct v v * euclideanOuterProduct v v =
      euclideanOuterProduct v v := by
    simp only [euclideanOuterProduct, vecMulVec_mul_vecMulVec, unit_inner_eq_one v hv, one_smul]
  have hV : (euclideanOuterProduct v v).PosSemidef := posSemidef_vecMulVec_self_star _
  rw [rectangularTraceNorm_eq_re_trace_sqrt_gram, hGram, CFC.sqrt_unique hidem hV.nonneg,
    trace_euclideanOuterProduct_self, hv]
  norm_num

/-- Every homogeneous induced trace-norm bound holds as soon as it holds
on all unit-vector dyads. The constant may be negative if the input matrix
space is zero-dimensional, since then all inputs and outputs are zero. -/
theorem rectangularTraceNorm_map_le_mul_iff_unit_dyads
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix p q ℂ) (c : ℝ) :
    (∀ A, rectangularTraceNorm (T A) ≤ c * rectangularTraceNorm A) ↔
      (∀ u : EuclideanSpace ℂ m, ∀ v : EuclideanSpace ℂ n,
        ‖u‖ = 1 → ‖v‖ = 1 → rectangularTraceNorm (T (euclideanOuterProduct u v)) ≤ c) := by
  constructor
  · intro h u v hu hv
    simpa only [rectangularTraceNorm_euclideanOuterProduct_of_unit u v hu hv, mul_one]
      using h (euclideanOuterProduct u v)
  · intro h A
    obtain ⟨s, u, v, hs, hu, hv, hweights, hA⟩ := exists_weighted_unit_dyads A
    calc
      rectangularTraceNorm (T A) =
          rectangularTraceNorm (∑ i, (s i : ℂ) • T (euclideanOuterProduct (u i) (v i))) := by
        conv_lhs => rw [hA]
        simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖(s i : ℂ)‖ * rectangularTraceNorm (T (euclideanOuterProduct (u i) (v i))) :=
        rectangularTraceNorm_sum_smul_le _ _ _
      _ ≤ ∑ i, c * s i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hs i), mul_comm c]
        by_cases hi : s i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (h _ _ (hu i hi) (hv i)) (hs i)
      _ = c * rectangularTraceNorm A := by rw [← Finset.mul_sum, hweights]


/-- The trace-norm unit ball is convex in real matrix coordinates. -/
theorem convex_rectangularTraceNorm_unitBall :
    Convex ℝ {A : Matrix m n ℂ | rectangularTraceNorm A ≤ 1} := by
  intro X hX Y hY a b ha hb hab
  change rectangularTraceNorm (a • X + b • Y) ≤ 1
  have hX' : rectangularTraceNorm X ≤ 1 := hX
  have hY' : rectangularTraceNorm Y ≤ 1 := hY
  rw [← Complex.coe_smul a X, ← Complex.coe_smul b Y]
  calc
    _ ≤ rectangularTraceNorm ((a : ℂ) • X) + rectangularTraceNorm ((b : ℂ) • Y) :=
      rectangularTraceNorm_add_le _ _
    _ = a * rectangularTraceNorm X + b * rectangularTraceNorm Y := by
      rw [rectangularTraceNorm_smul, rectangularTraceNorm_smul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hX' ha)
      (mul_le_mul_of_nonneg_left hY' hb)
    _ = 1 := by simpa only [mul_one] using hab

/-- In nonzero row and column dimensions, the whole trace-norm unit ball is
the real convex hull of dyads between unit vectors. Missing weight in a
singular decomposition can be assigned to zero, itself the midpoint of two
opposite unit dyads. -/
theorem convexHull_unit_dyads_eq_rectangularTraceNorm_unitBall [Nonempty m] [Nonempty n] :
    convexHull ℝ {A : Matrix m n ℂ | ∃ (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ A = euclideanOuterProduct u v} =
      {A | rectangularTraceNorm A ≤ 1} := by
  classical
  let D := {A : Matrix m n ℂ | ∃ (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ A = euclideanOuterProduct u v}
  change convexHull ℝ D = _
  have hD (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      euclideanOuterProduct u v ∈ convexHull ℝ D :=
    subset_convexHull ℝ D ⟨u, v, hu, hv, rfl⟩
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_rectangularTraceNorm_unitBall
    rintro _ ⟨u, v, hu, hv, rfl⟩
    exact (rectangularTraceNorm_euclideanOuterProduct_of_unit u v hu hv).le
  · intro A hA
    obtain ⟨s, u, v, hs, hu, hv, ht, hrepr⟩ := exists_weighted_unit_dyads A
    have hc := convex_convexHull ℝ D
    have hzero : (0 : Matrix m n ℂ) ∈ convexHull ℝ D := by
      have hnu : (Metric.sphere (0 : EuclideanSpace ℂ m) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hnv : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      obtain ⟨u₀, hu₀⟩ := hnu
      obtain ⟨v₀, hv₀⟩ := hnv
      have hu₁ : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
      have hv₁ : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀
      have hu₂ : ‖-u₀‖ = 1 := by rw [norm_neg, hu₁]
      have h := hc (hD u₀ v₀ hu₁ hv₁) (hD (-u₀) v₀ hu₂ hv₁)
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [← neg_one_smul ℂ u₀, euclideanOuterProduct_smul_left, neg_one_smul, smul_neg,
        add_neg_cancel] at h
      exact h
    let w : Option (Fin (Fintype.card n)) → ℝ
      | none => 1 - ∑ i, s i
      | some i => s i
    let f : Option (Fin (Fintype.card n)) → Matrix m n ℂ
      | none => 0
      | some i => if s i = 0 then 0 else euclideanOuterProduct (u i) (v i)
    have hw (i) : 0 ≤ w i := by
      cases i with
      | none => exact sub_nonneg.mpr (ht.trans_le hA)
      | some i => exact hs i
    have hw₁ : ∑ i, w i = 1 := by
      rw [Fintype.sum_option]
      change (1 - ∑ i, s i) + ∑ i, s i = 1
      ring
    have hf (i) : f i ∈ convexHull ℝ D := by
      cases i with
      | none => exact hzero
      | some i =>
        change (if s i = 0 then 0 else euclideanOuterProduct (u i) (v i)) ∈ _
        split_ifs with hi
        · exact hzero
        · exact hD _ _ (hu _ hi) (hv _)
    have h := hc.sum_mem (fun i _ ↦ hw i) hw₁ (fun i _ ↦ hf i)
    rw [Fintype.sum_option] at h
    change (w none) • (0 : Matrix m n ℂ) +
      (∑ i, s i • (if s i = 0 then 0 else euclideanOuterProduct (u i) (v i))) ∈ _ at h
    rw [smul_zero, zero_add] at h
    have hsum : (∑ i, s i • (if s i = 0 then 0 else euclideanOuterProduct (u i) (v i))) = A := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrepr.symm
      rw [← Complex.coe_smul]
      split_ifs with hi
      · simp [hi]
      · rfl
    rwa [hsum] at h

section Attainment

open scoped Matrix.Norms.Frobenius

/-- The rectangular trace norm is Lipschitz in the Frobenius metric, with
constant the Frobenius norm of the right identity. -/
theorem lipschitzWith_rectangularTraceNorm_frobenius :
    LipschitzWith ‖(1 : Matrix n n ℂ)‖₊ (rectangularTraceNorm : Matrix m n ℂ → ℝ) := by
  have hbound (A : Matrix m n ℂ) :
      rectangularTraceNorm A ≤ ‖A‖ * ‖(1 : Matrix n n ℂ)‖ := by
    simpa only [transpose_one, Matrix.mul_one] using
      rectangularTraceNorm_mul_transpose_le A (1 : Matrix n n ℂ)
  have h (A B : Matrix m n ℂ) :
      rectangularTraceNorm A - rectangularTraceNorm B ≤
        ‖(1 : Matrix n n ℂ)‖ * ‖A - B‖ := by
    have htri := rectangularTraceNorm_add_le (A - B) B
    rw [sub_add_cancel] at htri
    exact (sub_le_iff_le_add.mpr htri).trans (by rw [mul_comm]; exact hbound _)
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [Real.dist_eq, dist_eq_norm]
  change |rectangularTraceNorm A - rectangularTraceNorm B| ≤
    ‖(1 : Matrix n n ℂ)‖ * ‖A - B‖
  have hb := h B A
  rw [norm_sub_rev B A] at hb
  exact abs_le.mpr ⟨by linarith, h A B⟩

omit [Fintype m] [Fintype n] [DecidableEq n] in
private theorem continuous_euclideanOuterProduct_pair :
    Continuous (fun x : EuclideanSpace ℂ m × EuclideanSpace ℂ n ↦
      euclideanOuterProduct x.1 x.2) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun x : EuclideanSpace ℂ m × EuclideanSpace ℂ n ↦
    x.1 i * star (x.2 j))
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
    (((PiLp.continuous_apply 2 _ j).comp continuous_snd).star)

/-- The greatest output trace norm on the trace-norm unit ball is attained
by a unit dyad whenever both input index types are nonempty. This extends
Watrous, Proposition 3.38, to rectangular input and output spaces. -/
theorem exists_unit_dyad_isMaxOn_rectangularTraceNorm [Nonempty m] [Nonempty n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix p q ℂ) :
    ∃ (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      IsMaxOn (fun X ↦ rectangularTraceNorm (T X))
        {X | rectangularTraceNorm X ≤ 1} (euclideanOuterProduct u v) := by
  let S := Metric.sphere (0 : EuclideanSpace ℂ m) 1 ×ˢ
    Metric.sphere (0 : EuclideanSpace ℂ n) 1
  let payoff (x : EuclideanSpace ℂ m × EuclideanSpace ℂ n) :=
    rectangularTraceNorm (T (euclideanOuterProduct x.1 x.2))
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hn : S.Nonempty := (NormedSpace.sphere_nonempty.mpr zero_le_one).prod
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hpayoff : Continuous payoff := lipschitzWith_rectangularTraceNorm_frobenius.continuous.comp
    (T.continuous_of_finiteDimensional.comp continuous_euclideanOuterProduct_pair)
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hn hpayoff.continuousOn
  rw [isMaxOn_iff] at hmax
  have hu₀ : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1
  have hv₀ : ‖x.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx.2
  refine ⟨x.1, x.2, hu₀, hv₀, ?_⟩
  have hp (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      rectangularTraceNorm (T (euclideanOuterProduct u v)) ≤ payoff x := by
    have hu' : u ∈ Metric.sphere (0 : EuclideanSpace ℂ m) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hv' : v ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    exact hmax (u, v) ⟨hu', hv'⟩
  have hB := (rectangularTraceNorm_map_le_mul_iff_unit_dyads T (payoff x)).mpr hp
  rw [isMaxOn_iff]
  intro A hA
  exact (hB A).trans (mul_le_of_le_one_right (rectangularTraceNorm_nonneg _) hA)

/-- Unit vectors attaining the maximum give a bound for unrestricted, not
just unit-ball, inputs by multiplying by the input trace norm. -/
theorem exists_unit_dyad_traceNorm_bound [Nonempty m] [Nonempty n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix p q ℂ) :
    ∃ (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ∀ A, rectangularTraceNorm (T A) ≤
        rectangularTraceNorm (T (euclideanOuterProduct u v)) * rectangularTraceNorm A := by
  obtain ⟨u, v, hu, hv, hopt⟩ := exists_unit_dyad_isMaxOn_rectangularTraceNorm T
  refine ⟨u, v, hu, hv, (rectangularTraceNorm_map_le_mul_iff_unit_dyads T _).mpr ?_⟩
  intro x y hx hy
  exact (isMaxOn_iff.mp hopt) _ (show rectangularTraceNorm (euclideanOuterProduct x y) ≤ 1 by
    rw [rectangularTraceNorm_euclideanOuterProduct_of_unit x y hx hy])

end Attainment

end Matrix
