/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Haar.UnitaryHaar
public import QICLean.Probability.Gaussian.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Projection of a unit vector onto a Haar-random coordinate subspace

Arad, Landau, Vazirani and Vidick, *Rigorous RG algorithms and area laws for low energy
eigenstates in 1D* (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, Lemma `l:rs`, lines 532–547),
choose a uniformly random subspace of a fixed dimension and bound the squared norm of the
projection of a fixed unit vector onto it by "a standard concentration argument". This module
supplies the distributional identity that reduces the random subspace to Gaussian coordinates.

Let `W₀` be the span of the standard basis vectors indexed by a finite set `A`, let `U` be
distributed by the Haar probability measure on the unitary group, and let `x` be a unit vector.
The random subspace `U W₀` satisfies `‖P_{U W₀} x‖² = ∑_{i ∈ A} |(Uᴴ x)_i|²`, and for every real
`c` the probability that this is at most `c` equals the probability that
`∑_{i ∈ A} |g_i|² ≤ c ∑_i |g_i|²` for independent standard circular complex Gaussians `g_i`.

The proof uses Tonelli's theorem on the product of the unitary group and `ℂ^ι` with the standard
Gaussian measure: the Gaussian is invariant under every unitary, the Haar measure is invariant
under left multiplication, and the event is invariant under nonzero scalings.

## Main declarations

* `QICLean.HaarProjection.unitaryHaar_sum_norm_sq_le` — the distributional identity.
* `QICLean.HaarProjection.norm_sq_starProjection_map_coordinateSubspace` — the squared weight
  of `Uᴴ x` on `A` is the squared norm of the projection of `x` onto `U W₀`.
* `QICLean.HaarProjection.unitaryHaar_norm_sq_starProjection_le` — the identity stated for the
  projection onto the random subspace `U W₀`.
* `Submodule.basisEmbedding`, `Submodule.randomSubspace`, `Submodule.finrank_randomSubspace` —
  the Haar-rotated coordinate subspace carried into a subspace `W` by an orthonormal basis of
  `W`, of dimension `#A`.
* `Submodule.randomSubspace_eq_span_rotated_basis`,
  `Submodule.starProjection_randomSubspace_eq_sum_rankOne` — the random subspace is the span of
  the rotated basis vectors, and its projection is their rank-one sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace QICLean.HaarProjection

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The cone of vectors whose squared weight on `A` is at most `c` times their squared norm. -/
def weightCone (A : Finset ι) (c : ℝ) : Set (ι → ℂ) :=
  {v | ∑ i ∈ A, ‖v i‖ ^ 2 ≤ c * ∑ i, ‖v i‖ ^ 2}

theorem isClosed_weightCone (A : Finset ι) (c : ℝ) : IsClosed (weightCone A c) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- The weight cone is invariant under nonzero complex scalings. -/
theorem smul_mem_weightCone_iff (A : Finset ι) (c : ℝ) {a : ℂ} (ha : a ≠ 0) (v : ι → ℂ) :
    a • v ∈ weightCone A c ↔ v ∈ weightCone A c := by
  have hpos : 0 < ‖a‖ ^ 2 := by positivity
  simp only [weightCone, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]
  rw [mul_left_comm c]
  exact mul_le_mul_iff_of_pos_left hpos

/-- The standard Gaussian measure on a nonzero real inner product space has no atom at the
origin. -/
theorem stdGaussian_singleton_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {a : E} (ha : a ≠ 0) :
    stdGaussian E {0} = 0 := by
  have hm : Measurable (ComplexGaussian.realField a) := by
    unfold ComplexGaussian.realField; fun_prop
  have hv : (‖a‖₊ ^ 2 : NNReal) ≠ 0 := by simpa using ha
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  refine measure_mono_null (t := ComplexGaussian.realField a ⁻¹' {0}) ?_ ?_
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    simp [hy, ComplexGaussian.realField]
  · rw [← Measure.map_apply hm (measurableSet_singleton 0), ComplexGaussian.realField_law,
      measure_singleton]

/-- The real coordinates `(g (i, 0), g (i, 1))` assembled into the complex vector with entries
`g (i, 0) + g (i, 1) i`; a real linear isometry. -/
def sampleEquiv : ComplexGaussian.Sample ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun g := WithLp.toLp 2 fun i ↦ (g (i, 0) : ℂ) + (g (i, 1) : ℂ) * Complex.I
  invFun y := WithLp.toLp 2 fun p ↦ if p.2 = 0 then (y p.1).re else (y p.1).im
  map_add' g h := by
    ext i
    simp only [PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' a g := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring
  left_inv g := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  right_inv y := by
    ext i
    apply Complex.ext <;> simp
  norm_map' g := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The circular complex coordinates are the complexified sample divided by `√2`. -/
theorem coordinate_eq (g : ComplexGaussian.Sample ι) :
    (fun i ↦ EuclideanSpace.complexCoordinate i g) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (sampleEquiv g).ofLp := by
  ext i
  simp [EuclideanSpace.complexCoordinate_apply, sampleEquiv, div_eq_inv_mul, mul_comm Complex.I]

/-- The law of the complexified Gaussian sample is the standard Gaussian on `ℂ^ι`. -/
theorem law_map_sampleEquiv :
    (ComplexGaussian.law ι).map sampleEquiv = stdGaussian (EuclideanSpace ℂ ι) :=
  stdGaussian_map _

variable [DecidableEq ι]

/-- The action of a unitary matrix on Euclidean space, as a linear isometry. -/
def unitaryAction (U : unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv
    ⟨toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ), Unitary.map_mem _ U.property⟩

/-- The action of `Uᴴ` on Euclidean space, as a real linear isometry. -/
def starAction (U : unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
  { (unitaryAction U⁻¹).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (unitaryAction U⁻¹).norm_map }

/-- A unitary matrix carries any unit vector to any other. -/
theorem exists_unitary_mulVec_eq {x z : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ∃ V : unitaryGroup ι ℂ, (V : Matrix ι ι ℂ) *ᵥ x.ofLp = z.ofLp := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Subsingleton.elim x 0] at hx
  obtain ⟨i₀⟩ := this
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  have hon {w : EuclideanSpace ℂ ι} (hw : ‖w‖ = 1) :
      Orthonormal ℂ (({i₀} : Set ι).domRestrict fun _ ↦ w) :=
    ⟨fun _ ↦ hw, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (hon hx)
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (hon hz)
  let f := b.repr.trans b'.repr.symm
  have hf : f x = z := by
    rw [← hb i₀ rfl, ← hb' i₀ rfl]
    simp [f]
  let u := Unitary.linearIsometryEquiv.symm f
  refine ⟨⟨(toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
    (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι), Unitary.map_mem _ u.property⟩, ?_⟩
  rw [← ofLp_toEuclideanCLM]
  simp only [StarAlgEquiv.apply_symm_apply]
  exact congrArg WithLp.ofLp hf

/-- The Haar measure of `{U | Uᴴ y ∈ K}` is the same for every nonzero `y` and every unit `x`,
when `K` is the weight cone: rotate `y / ‖y‖` to `x` and use left invariance. -/
theorem unitaryHaar_weightCone_eq_of_ne_zero (A : Finset ι) (c : ℝ) {x y : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    unitaryHaar ι {U | star (U : Matrix ι ι ℂ) *ᵥ y.ofLp ∈ weightCone A c} =
      unitaryHaar ι {U | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ weightCone A c} := by
  set r : ℂ := (‖y‖ : ℂ) with hr_def
  have hr : r ≠ 0 := by simpa [r] using hy
  have hz : ‖r⁻¹ • y‖ = 1 := by
    simp [r, norm_smul, hy]
  obtain ⟨V, hV⟩ := exists_unitary_mulVec_eq hx hz
  have hy' : y.ofLp = r • ((V : Matrix ι ι ℂ) *ᵥ x.ofLp) := by
    rw [hV, WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hset : {U : unitaryGroup ι ℂ | star (U : Matrix ι ι ℂ) *ᵥ y.ofLp ∈ weightCone A c} =
      (fun U ↦ V⁻¹ * U) ⁻¹'
        {U | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ weightCone A c} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hy', mulVec_smul, smul_mem_weightCone_iff _ _ hr, mulVec_mulVec]
    simp [star_mul]
  rw [hset, measure_preimage_mul]

/-- The Haar probability that `Uᴴ x` lies in the weight cone equals the standard Gaussian
probability of the weight cone in `ℂ^ι`, regarded as a real inner product space. The proof
integrates the indicator of `{(U, y) | Uᴴ y ∈ K}` in both orders: for fixed `U`, the Gaussian is
invariant under `Uᴴ`; for fixed `y ≠ 0`, the Haar probability does not depend on `y`. -/
theorem unitaryHaar_weightCone_eq_stdGaussian (A : Finset ι) (c : ℝ) {x : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) :
    unitaryHaar ι {U | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ weightCone A c} =
      stdGaussian (EuclideanSpace ℂ ι) {y | y.ofLp ∈ weightCone A c} := by
  set μ := stdGaussian (EuclideanSpace ℂ ι)
  set K := weightCone A c
  have hKc := isClosed_weightCone A c
  let T : Set (unitaryGroup ι ℂ × EuclideanSpace ℂ ι) :=
    {p | star (p.1 : Matrix ι ι ℂ) *ᵥ p.2.ofLp ∈ K}
  have hT : MeasurableSet T := (hKc.preimage (by fun_prop)).measurableSet
  have hK : MeasurableSet {y : EuclideanSpace ℂ ι | y.ofLp ∈ K} :=
    (hKc.preimage (by fun_prop)).measurableSet
  have key := lintegral_lintegral_swap (μ := unitaryHaar ι) (ν := μ)
    (f := fun U y ↦ T.indicator 1 (U, y)) ((measurable_one.indicator hT).aemeasurable)
  have h1 (U : unitaryGroup ι ℂ) :
      ∫⁻ y, T.indicator 1 (U, y) ∂μ = μ {y | y.ofLp ∈ K} := by
    have hU : (fun y ↦ T.indicator (1 : unitaryGroup ι ℂ × EuclideanSpace ℂ ι → ℝ≥0∞) (U, y)) =
        (starAction U ⁻¹' {y | y.ofLp ∈ K}).indicator 1 := by
      ext y
      rfl
    rw [hU, lintegral_indicator_one (hK.preimage (starAction U).continuous.measurable),
      ← Measure.map_apply (starAction U).continuous.measurable hK, stdGaussian_map]
  have h2 (y : EuclideanSpace ℂ ι) (hy : y ≠ 0) :
      ∫⁻ U, T.indicator 1 (U, y) ∂unitaryHaar ι =
        unitaryHaar ι {U | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ K} := by
    have hy' : (fun U ↦ T.indicator (1 : unitaryGroup ι ℂ × EuclideanSpace ℂ ι → ℝ≥0∞) (U, y)) =
        {U : unitaryGroup ι ℂ | star (U : Matrix ι ι ℂ) *ᵥ y.ofLp ∈ K}.indicator 1 := by
      ext U
      rfl
    have hm : MeasurableSet {U : unitaryGroup ι ℂ | star (U : Matrix ι ι ℂ) *ᵥ y.ofLp ∈ K} :=
      (hKc.preimage (by fun_prop)).measurableSet
    rw [hy', lintegral_indicator_one hm,
      unitaryHaar_weightCone_eq_of_ne_zero A c hx hy]
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hnull : μ {0} = 0 := stdGaussian_singleton_zero hx0
  have h3 : ∫⁻ y, ∫⁻ U, T.indicator 1 (U, y) ∂unitaryHaar ι ∂μ =
      unitaryHaar ι {U | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ K} := by
    rw [lintegral_congr_ae (g := fun _ ↦ unitaryHaar ι
      {U | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ K}) ?_]
    · simp
    · filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy using h2 y hy
  rw [← h3, ← key]
  simp [h1]

/-- **Projection onto a Haar-random coordinate subspace.** For a unit vector `x`, the squared
weight of `Uᴴ x` on a fixed set of coordinates `A`, with `U` Haar distributed, has the law of
`∑_{i ∈ A} |g_i|² / ∑_i |g_i|²` for independent standard circular complex Gaussians `g_i`. -/
theorem unitaryHaar_sum_norm_sq_le (A : Finset ι) (c : ℝ) {x : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) :
    unitaryHaar ι {U | ∑ i ∈ A, ‖(star (U : Matrix ι ι ℂ) *ᵥ x.ofLp) i‖ ^ 2 ≤ c} =
      ComplexGaussian.law ι {g | ∑ i ∈ A, ‖EuclideanSpace.complexCoordinate i g‖ ^ 2 ≤
        c * ∑ i, ‖EuclideanSpace.complexCoordinate i g‖ ^ 2} := by
  have hL : {U : unitaryGroup ι ℂ |
      ∑ i ∈ A, ‖(star (U : Matrix ι ι ℂ) *ᵥ x.ofLp) i‖ ^ 2 ≤ c} =
      {U : unitaryGroup ι ℂ | star (U : Matrix ι ι ℂ) *ᵥ x.ofLp ∈ weightCone A c} := by
    ext U
    have hn : ∑ i, ‖(star (U : Matrix ι ι ℂ) *ᵥ x.ofLp) i‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (starAction U x)
      rw [(starAction U).norm_map, hx, one_pow] at h
      exact h.symm
    simp [weightCone, hn]
  have hR : {g : ComplexGaussian.Sample ι | ∑ i ∈ A, ‖EuclideanSpace.complexCoordinate i g‖ ^ 2 ≤
      c * ∑ i, ‖EuclideanSpace.complexCoordinate i g‖ ^ 2} =
      sampleEquiv ⁻¹' {y | y.ofLp ∈ weightCone A c} := by
    ext g
    change (fun i ↦ EuclideanSpace.complexCoordinate i g) ∈ weightCone A c ↔ _
    rw [coordinate_eq, smul_mem_weightCone_iff _ _ (by simp)]
    rfl
  have hK : MeasurableSet {y : EuclideanSpace ℂ ι | y.ofLp ∈ weightCone A c} :=
    ((isClosed_weightCone A c).preimage (by fun_prop)).measurableSet
  rw [hL, hR, ← Measure.map_apply sampleEquiv.continuous.measurable hK, law_map_sampleEquiv,
    unitaryHaar_weightCone_eq_stdGaussian A c hx]

/-- The coordinate subspace spanned by the standard basis vectors indexed by `A`. -/
def coordinateSubspace (A : Finset ι) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ ((fun i ↦ EuclideanSpace.single i (1 : ℂ)) '' (A : Set ι))

/-- The orthogonal projection onto a coordinate subspace keeps the coordinates in `A` and
discards the others. -/
theorem starProjection_coordinateSubspace (A : Finset ι) (v : EuclideanSpace ℂ ι) :
    (coordinateSubspace A).starProjection v =
      WithLp.toLp 2 fun i ↦ if i ∈ A then v i else 0 := by
  have hp : (WithLp.toLp 2 fun i ↦ if i ∈ A then v i else 0 : EuclideanSpace ℂ ι) =
      ∑ i ∈ A, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [hp]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, hi, rfl⟩ := hw
      simp [EuclideanSpace.inner_single_right, Finset.mem_coe.mp hi]
    | zero => simp
    | add w w' _ _ h h' => rw [inner_add_right, h, h', add_zero]
    | smul a w _ h => rw [inner_smul_right, h, mul_zero]

/-- The squared norm of the projection onto a coordinate subspace is the squared weight on its
coordinates. -/
theorem norm_sq_starProjection_coordinateSubspace (A : Finset ι) (v : EuclideanSpace ℂ ι) :
    ‖(coordinateSubspace A).starProjection v‖ ^ 2 = ∑ i ∈ A, ‖v i‖ ^ 2 := by
  rw [starProjection_coordinateSubspace, EuclideanSpace.norm_sq_eq]
  simp [apply_ite, Finset.sum_ite_mem]

/-- The squared weight of `Uᴴ x` on the coordinates `A` is the squared norm of the projection of
`x` onto the image under `U` of the coordinate subspace of `A`. -/
theorem norm_sq_starProjection_map_coordinateSubspace (A : Finset ι) (U : unitaryGroup ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    ‖((coordinateSubspace A).map (unitaryAction U).toLinearEquiv.toLinearMap).starProjection x‖
        ^ 2 = ∑ i ∈ A, ‖(star (U : Matrix ι ι ℂ) *ᵥ x.ofLp) i‖ ^ 2 := by
  rw [Submodule.starProjection_map_apply, LinearIsometryEquiv.norm_map,
    norm_sq_starProjection_coordinateSubspace]
  have h : ((unitaryAction U).symm x).ofLp = star (U : Matrix ι ι ℂ) *ᵥ x.ofLp := by
    change (star (toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ)) x).ofLp = _
    rw [← map_star]
    rfl
  rw [h]

/-- `unitaryHaar_sum_norm_sq_le` for the projection onto the Haar-random subspace `U W₀`, where
`W₀` is the coordinate subspace of `A`. -/
theorem unitaryHaar_norm_sq_starProjection_le (A : Finset ι) (c : ℝ) {x : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) :
    unitaryHaar ι {U | ‖((coordinateSubspace A).map
        (unitaryAction U).toLinearEquiv.toLinearMap).starProjection x‖ ^ 2 ≤ c} =
      ComplexGaussian.law ι {g | ∑ i ∈ A, ‖EuclideanSpace.complexCoordinate i g‖ ^ 2 ≤
        c * ∑ i, ‖EuclideanSpace.complexCoordinate i g‖ ^ 2} := by
  simp_rw [norm_sq_starProjection_map_coordinateSubspace]
  exact unitaryHaar_sum_norm_sq_le A c hx

end

end QICLean.HaarProjection

/-! ## The basis-parametrized Haar-random subspace

An orthonormal basis `b` of a subspace `W`, indexed by `ι`, carries the Haar-rotated coordinate
subspace `U W₀` into `W`. This is the random subspace of Arad, Landau, Vazirani and Vidick,
arXiv:1602.08828v2, Lemma `l:rs`, lines 532–547. -/

section RandomSubspace

open QICLean.HaarProjection
open Module

namespace Submodule

variable {M : Type*}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  {W : Submodule ℂ M} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear isometry `ℂ^ι → M` onto `W` given by an orthonormal basis `b` of `W`. -/
noncomputable def basisEmbedding (b : OrthonormalBasis ι ℂ W) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] M :=
  W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry

omit [FiniteDimensional ℂ M] [DecidableEq ι] in
theorem basisEmbedding_mem (b : OrthonormalBasis ι ℂ W) (x : EuclideanSpace ℂ ι) :
    basisEmbedding b x ∈ W :=
  (b.repr.symm x).property

/-- The random subspace of Lemma `l:rs`: the image of the coordinate subspace of `A` under the
unitary `U`, carried into `W` by the orthonormal basis `b`. For `U` distributed by the Haar
measure it is a uniformly random subspace of `W` of dimension `#A`. -/
noncomputable def randomSubspace (b : OrthonormalBasis ι ℂ W) (A : Finset ι)
    (U : unitaryGroup ι ℂ) : Submodule ℂ M :=
  ((coordinateSubspace A).map (unitaryAction U).toLinearEquiv.toLinearMap).map
    (basisEmbedding b).toLinearMap

omit [FiniteDimensional ℂ M] in
theorem randomSubspace_le (b : OrthonormalBasis ι ℂ W) (A : Finset ι) (U : unitaryGroup ι ℂ) :
    randomSubspace b A U ≤ W := by
  rintro _ ⟨x, -, rfl⟩
  exact basisEmbedding_mem b x

omit [FiniteDimensional ℂ M] in
/-- The random subspace has dimension `#A`. -/
theorem finrank_randomSubspace (b : OrthonormalBasis ι ℂ W) (A : Finset ι)
    (U : unitaryGroup ι ℂ) : finrank ℂ (randomSubspace b A U) = A.card := by
  have hli : LinearIndependent ℂ fun i : (A : Set ι) => EuclideanSpace.single (i : ι) (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun ι ℂ).toBasis.linearIndependent.comp
      (fun i : (A : Set ι) => (i : ι)) Subtype.coe_injective
    simpa [Function.comp_def, EuclideanSpace.basisFun_apply] using h
  rw [randomSubspace, ← (equivMapOfInjective _ (basisEmbedding b).injective _).finrank_eq,
    LinearEquiv.finrank_map_eq, coordinateSubspace, Set.image_eq_range,
    finrank_span_eq_card hli]
  simp

omit [FiniteDimensional ℂ M] in
/-- Carrying the basis along a linear isometric equivalence carries the random subspace along
with it. -/
theorem randomSubspace_map_linearIsometryEquiv {M' : Type*} [NormedAddCommGroup M']
    [InnerProductSpace ℂ M'] (b : OrthonormalBasis ι ℂ W) (I : M ≃ₗᵢ[ℂ] M') (A : Finset ι)
    (U : unitaryGroup ι ℂ) :
    randomSubspace (b.map (LinearIsometryEquiv.submoduleMap W I)) A U =
      (randomSubspace b A U).map I.toLinearMap := by
  have hEmb : (basisEmbedding (b.map (LinearIsometryEquiv.submoduleMap W I))).toLinearMap =
      I.toLinearMap.comp (basisEmbedding b).toLinearMap := by
    ext x
    rfl
  simp only [randomSubspace, hEmb, Submodule.map_comp]

end Submodule

end RandomSubspace

section RandomSubspaceProjection

/-!
# Ambient projections of the existing Haar subspace sampler

The existing basis-parametrized random subspace is exactly the span of the
retained rotated basis vectors. Its actual ambient orthogonal projection
is their finite rank-one sum. These are geometric identities for the same
sampler in ALVV, arXiv:1602.08828v2, `l:rs`, lines 530–558; they assert no
measurability for an arbitrary varying basis and no adaptive probability.
-/

open QICLean.HaarProjection

namespace Submodule

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] {W : Submodule ℂ M}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℂ M] [DecidableEq ι] in
/-- The existing basis embedding is the ambient finite basis expansion. -/
theorem basisEmbedding_apply_eq_sum (b : OrthonormalBasis ι ℂ W)
    (x : EuclideanSpace ℂ ι) :
    basisEmbedding b x = ∑ i, x i • (b i : M) := by
  change (b.repr.symm x : M) = _
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using
    congrArg (fun y : W ↦ (y : M)) (b.sum_repr_symm x).symm

omit [FiniteDimensional ℂ M] in
/-- The existing sampled subspace is precisely the span of the actual
retained Haar-rotated basis vectors. -/
theorem randomSubspace_eq_span_rotated_basis (b : OrthonormalBasis ι ℂ W)
    (A : Finset ι) (U : Matrix.unitaryGroup ι ℂ) :
    randomSubspace b A U = Submodule.span ℂ
      ((fun j ↦ basisEmbedding b (unitaryAction U (EuclideanSpace.basisFun ι ℂ j))) ''
        (A : Set ι)) := by
  rw [randomSubspace, coordinateSubspace, Submodule.map_span, Submodule.map_span]
  simp only [Set.image_image, EuclideanSpace.basisFun_apply]
  rfl

/-- The actual ambient projection of the existing sampled subspace is the
rank-one sum of its retained rotated orthonormal vectors. Empty retained
sets are allowed. -/
theorem starProjection_randomSubspace_eq_sum_rankOne (b : OrthonormalBasis ι ℂ W)
    (A : Finset ι) (U : Matrix.unitaryGroup ι ℂ) :
    (randomSubspace b A U).starProjection =
      ∑ j : A, InnerProductSpace.rankOne ℂ
        (basisEmbedding b (unitaryAction U (EuclideanSpace.basisFun ι ℂ j.val)))
        (basisEmbedding b (unitaryAction U (EuclideanSpace.basisFun ι ℂ j.val))) := by
  classical
  let v := fun j ↦ basisEmbedding b (unitaryAction U (EuclideanSpace.basisFun ι ℂ j))
  have hon : Orthonormal ℂ v :=
    ((EuclideanSpace.basisFun ι ℂ).orthonormal.comp_linearIsometry
      (unitaryAction U).toLinearIsometry).comp_linearIsometry (basisEmbedding b)
  have hproj := (OrthonormalBasis.span hon A).starProjection_eq_sum_rankOne
  rw [randomSubspace_eq_span_rotated_basis]
  simpa only [Finset.coe_image, OrthonormalBasis.span_apply, v] using hproj

end Submodule

end RandomSubspaceProjection
