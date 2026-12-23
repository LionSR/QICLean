/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded uniformly continuous maps of a Euclidean space have fixed points

This file proves the analytic form of Brouwer's fixed-point theorem from which the statements
about cubes and compact convex sets follow. The argument is the volume computation of
J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed-point theorem*,
Amer. Math. Monthly 85 (1978), in the form given by C. A. Rogers, *A less strange version of
Milnor's proof of Brouwer's fixed-point theorem*, Amer. Math. Monthly 87 (1980).

Let `B` be the ball of radius `R` about the origin and `g` a `C¹` map that vanishes on the
sphere. For small `t > 0` the map `x ↦ x + t g(x)` is a bijection of `B` onto itself, so that
`∫_B det (1 + t g'(x)) dx` is the volume of `B`. This integral is a polynomial in `t`, hence it is
the volume of `B` at `t = 1` as well. If `x + g(x)` had norm `R` for every `x`, its derivative
would be singular everywhere and the integral at `t = 1` would vanish.

## Main results

* `Brouwer.integral_det_one_add_fderiv`: the volume identity at `t = 1`.
* `Brouwer.exists_sphere_ne_of_norm_eq`: a `C¹` map into a sphere is not the identity on it.
* `Brouwer.exists_fixedPoint_of_uniformContinuous`: a bounded uniformly continuous self-map of a
  finite-dimensional real inner product space has a fixed point.
-/

@[expose] public section

open MeasureTheory Metric Set Polynomial Module

namespace Brouwer

/-! ### Polynomial dependence on the parameter -/

/-- The value at `1` of a polynomial of degree at most `n` is a fixed linear combination of its
values at `n + 1` points of any interval `(0, δ)`. -/
theorem exists_eval_one_eq_sum (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w τ : Fin (n + 1) → ℝ, (∀ i, τ i ∈ Ioo 0 δ) ∧
      ∀ P : ℝ[X], P.natDegree ≤ n → P.eval 1 = ∑ i, w i * P.eval (τ i) := by
  let τ : Fin (n + 1) → ℝ := fun i ↦ δ / (i + 2)
  have hτ : Function.Injective τ := fun i j hij ↦ by
    have hi : (0 : ℝ) < i + 2 := by positivity
    have hj : (0 : ℝ) < j + 2 := by positivity
    have h : δ * (j + 2) = δ * (i + 2) := (div_eq_div_iff hi.ne' hj.ne').1 hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel (mul_left_cancel₀ hδ.ne' h)).symm)
  refine ⟨fun i ↦ (Lagrange.basis Finset.univ τ i).eval 1, τ, fun i ↦ ⟨by positivity, ?_⟩, ?_⟩
  · have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact div_lt_self hδ (by linarith)
  · intro P hP
    have hdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast n.lt_succ_self)
    conv_lhs => rw [Lagrange.eq_interpolate hτ.injOn hdeg]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- The determinant of `1 + t M` is a polynomial in `t` of degree at most the size of `M`. -/
theorem exists_polynomial_eval_eq_matrix_det {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ Fintype.card n ∧ ∀ t : ℝ, P.eval t = (1 + t • M).det := by
  refine ⟨((X : ℝ[X]) • M.map C + (1 : Matrix n n ℝ).map C).det,
    Polynomial.natDegree_det_X_add_C_le M 1, fun t ↦ ?_⟩
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C, add_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of `1 + t A` is a polynomial in `t` of degree at most the dimension. -/
theorem exists_polynomial_eval_eq_det (A : E →L[ℝ] E) :
    ∃ P : ℝ[X], P.natDegree ≤ finrank ℝ E ∧ ∀ t : ℝ, P.eval t = (1 + t • A).det := by
  have b := finBasis ℝ E
  obtain ⟨M, hM⟩ : ∃ M, M = LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  obtain ⟨P, hP, hPt⟩ := exists_polynomial_eval_eq_matrix_det M
  refine ⟨P, hP.trans_eq (Fintype.card_fin _), fun t ↦ ?_⟩
  have hmat : LinearMap.toMatrix b b ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • M := by
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul, hM]
    exact congrArg (· + t • _) (LinearMap.toMatrix_one b)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat, hPt]

/-! ### The volume identity -/

omit [FiniteDimensional ℝ E] in
/-- If `‖A‖ < 1`, then `det (1 + A)` is positive. -/
theorem det_one_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) : 0 < (1 + A).det := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s • A).det ≠ 0 := by
    intro s hs h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hv1 : v + s • A v = 0 := hv
    have hle : ‖v‖ ≤ ‖A‖ * ‖v‖ := by
      calc ‖v‖ = s * ‖A v‖ := by
            rw [eq_neg_of_add_eq_zero_left hv1, norm_neg, norm_smul, Real.norm_of_nonneg hs.1,
              ← eq_neg_of_add_eq_zero_left hv1]
        _ ≤ ‖A v‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
        _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    exact absurd hle (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 hv0) hA))
  by_contra hneg
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s • A).det) (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Icc _ _ by
      refine ⟨by simpa using not_lt.1 hneg, ?_⟩
      simp [ContinuousLinearMap.det])
  exact hne s hs h0

/-- A map that is `C¹` and vanishes on the sphere of radius `R` agrees on the closed ball with a
globally Lipschitz map that vanishes outside the ball. -/
theorem exists_lipschitzWith_indicator {g : E → E} (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ x ∈ sphere (0 : E) R, g x = 0) :
    ∃ K : ℝ, 0 < K ∧ (∀ x ∈ closedBall (0 : E) R, ‖fderiv ℝ g x‖ ≤ K) ∧
      ∀ x y, ‖(ball (0 : E) R).indicator g x - (ball (0 : E) R).indicator g y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  let L := max C 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hbound : ∀ x ∈ closedBall (0 : E) R, ‖fderiv ℝ g x‖ ≤ L :=
    fun x hx ↦ (hC x hx).trans (le_max_left _ _)
  have hlip : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖g x - g y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hg.differentiable one_ne_zero) z) hbound hy hx
  -- a point inside and a point outside, compared through the radial projection of the latter
  have hmix : ∀ x ∈ ball (0 : E) R, ∀ y ∉ ball (0 : E) R, ‖g x‖ ≤ 2 * L * ‖x - y‖ := by
    intro x hx y hy
    rw [mem_ball_zero_iff] at hx hy
    have hy' : R ≤ ‖y‖ := not_lt.1 hy
    have hy0 : 0 < ‖y‖ := hR.trans_le hy'
    let z := (R / ‖y‖) • y
    have hz : ‖z‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
    have hyz : ‖y - z‖ = ‖y‖ - R := by
      have : y - z = (1 - R / ‖y‖) • y := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hy0).2 hy')), sub_mul,
        one_mul, div_mul_cancel₀ _ hy0.ne']
    have hxy : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := norm_sub_rev x y ▸ norm_sub_norm_le y x
    have hxz : ‖x - z‖ ≤ 2 * ‖x - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x y z
      linarith
    have h := hlip x (mem_closedBall_zero_iff.2 hx.le) z (mem_closedBall_zero_iff.2 hz.le)
    rw [h0 z (mem_sphere_zero_iff_norm.2 hz), sub_zero] at h
    calc ‖g x‖ ≤ L * ‖x - z‖ := h
      _ ≤ L * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hxz hL.le
      _ = 2 * L * ‖x - y‖ := by ring
  refine ⟨2 * L, by positivity, fun x hx ↦ (hbound x hx).trans (by linarith), fun x y ↦ ?_⟩
  by_cases hx : x ∈ ball (0 : E) R <;> by_cases hy : y ∈ ball (0 : E) R
  · rw [indicator_of_mem hx, indicator_of_mem hy]
    have h := hlip x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    have := mul_nonneg hL.le (norm_nonneg (x - y))
    linarith
  · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
    exact hmix x hx y hy
  · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg, norm_sub_rev]
    exact hmix y hy x hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    positivity

/-- A perturbation of the identity by a map with Lipschitz constant less than one is a
bijection. -/
theorem bijective_id_add {h : E → E} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (hh : ∀ x y, ‖h x - h y‖ ≤ k * ‖x - y‖) : Function.Bijective fun x ↦ x + h x := by
  constructor
  · intro x y hxy
    have hsub : x - y = -(h x - h y) := by
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (h y)]
      simpa using hxy
    have h1 : ‖x - y‖ ≤ k * ‖x - y‖ := by
      conv_lhs => rw [hsub, norm_neg]
      exact hh x y
    have h2 : ‖x - y‖ = 0 := by
      by_contra hne
      have := mul_lt_of_lt_one_left ((norm_nonneg _).lt_of_ne' hne) hk
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  · intro y
    have hc : ContractingWith ⟨k, hk0⟩ fun x ↦ y - h x :=
      ⟨by exact_mod_cast hk, LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
        exact hh a b⟩
    exact ⟨_, eq_sub_iff_add_eq.1 hc.fixedPoint_isFixedPt.symm⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- For a `C¹` map `g` that vanishes on the sphere, the integral of `det (1 + t g')` over the ball
is the volume of the ball for all small positive `t`. -/
theorem exists_forall_integral_det_eq {g : E → E} (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ x ∈ sphere (0 : E) R, g x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      ∫ x in ball (0 : E) R, (1 + t • fderiv ℝ g x).det = volume.real (ball (0 : E) R) := by
  obtain ⟨K, hK, hbound, hlip⟩ := exists_lipschitzWith_indicator hg hR h0
  refine ⟨K⁻¹, inv_pos.2 hK, fun t ht ↦ ?_⟩
  have htK : t * K < 1 := (lt_inv_mul_iff₀' hK).1 (by simpa using ht.2)
  let B := ball (0 : E) R
  let F : E → E := fun x ↦ x + t • B.indicator g x
  have hF : Function.Bijective F := by
    refine bijective_id_add (mul_nonneg ht.1.le hK.le) htK fun x y ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip x y) ht.1.le
  have hout : ∀ x ∉ B, F x = x := fun x hx ↦ by simp [F, indicator_of_notMem hx]
  have himage : F '' B = B := by
    rw [← compl_inj_iff, ← image_compl_eq hF]
    exact (image_congr hout).trans (image_id' _)
  have hderiv : ∀ x ∈ B, HasFDerivWithinAt F (1 + t • fderiv ℝ g x) B x := by
    intro x hx
    have h1 : HasFDerivAt (fun x ↦ x + t • g x) (1 + t • fderiv ℝ g x) x :=
      (hasFDerivAt_id x).add (((hg.differentiable one_ne_zero) x).hasFDerivAt.const_smul t)
    exact h1.hasFDerivWithinAt.congr (fun y hy ↦ by simp only [F, indicator_of_mem hy])
      (by simp only [F, indicator_of_mem hx])
  have hvol := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hderiv
    hF.injective.injOn fun _ ↦ (1 : ℝ)
  rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hvol
  rw [hvol]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  have hpos : 0 < (1 + t • fderiv ℝ g x).det := by
    refine det_one_add_pos ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left (hbound x (ball_subset_closedBall hx)) ht.1.le).trans_lt htK
  simp only [abs_of_pos hpos, smul_eq_mul, mul_one]

/-- For a `C¹` map `g` that vanishes on the sphere, the Jacobian determinant of `x ↦ x + g(x)`
integrates over the ball to the volume of the ball. -/
theorem integral_det_one_add_fderiv {g : E → E} (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ x ∈ sphere (0 : E) R, g x = 0) :
    ∫ x in ball (0 : E) R, (1 + fderiv ℝ g x).det = volume.real (ball (0 : E) R) := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_integral_det_eq hg hR h0
  obtain ⟨w, τ, hτ, hw⟩ := exists_eval_one_eq_sum (finrank ℝ E) hδ
  have hdet : ∀ x, (1 + fderiv ℝ g x).det = ∑ i, w i * (1 + τ i • fderiv ℝ g x).det := by
    intro x
    obtain ⟨P, hP, hPt⟩ := exists_polynomial_eval_eq_det (fderiv ℝ g x)
    simpa only [hPt, one_smul] using hw P hP
  have hsum : ∑ i, w i = 1 := by simpa using (hw 1 (by simp)).symm
  have hcont := hg.continuous_fderiv one_ne_zero
  have hint : ∀ i ∈ Finset.univ, IntegrableOn
      (fun x ↦ w i * (1 + τ i • fderiv ℝ g x).det) (ball (0 : E) R) := fun i _ ↦
    ((continuous_const.mul (ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (hcont.const_smul (τ i))))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  simp_rw [hdet]
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul, hsmall _ (hτ _), ← Finset.sum_mul, hsum, one_mul]

omit [MeasurableSpace E] [BorelSpace E]

/-- A `C¹` map whose values all have norm `R > 0` is not the identity on the sphere of
radius `R`. -/
theorem exists_sphere_ne_of_norm_eq {G : E → E} (hG : ContDiff ℝ 1 G) {R : ℝ} (hR : 0 < R)
    (hnorm : ∀ x, ‖G x‖ = R) : ∃ x ∈ sphere (0 : E) R, G x ≠ x := by
  by_contra! hid
  borelize E
  have hvol := integral_det_one_add_fderiv (hG.sub contDiff_id) hR
    fun x hx ↦ sub_eq_zero.2 (hid x hx)
  have hdet : ∀ x, (1 + fderiv ℝ (fun x ↦ G x - x) x).det = 0 := by
    intro x
    have hGx := (hG.differentiable one_ne_zero) x
    have hfd : 1 + fderiv ℝ (fun x ↦ G x - x) x = fderiv ℝ G x := by
      rw [fderiv_fun_sub hGx differentiableAt_fun_id, fderiv_fun_id]
      exact add_sub_cancel _ _
    rw [hfd]
    by_contra hne
    -- the derivative of the constant function `‖G‖²` vanishes
    have horth : ∀ v, inner ℝ (G x) (fderiv ℝ G x v) = 0 := by
      intro v
      have h1 := (hGx.hasFDerivAt.norm_sq).unique
        ((hasFDerivAt_const (R ^ 2) x).congr_of_eventuallyEq (.of_forall fun y ↦ by
          simp only [hnorm y]))
      simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h1
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero _ hne).surjective (G x)
    have h2 := horth v
    rw [show fderiv ℝ G x v = G x from hv, real_inner_self_eq_norm_sq, hnorm] at h2
    exact (pow_pos hR 2).ne' h2
  have hzero : volume.real (ball (0 : E) R) = 0 := by
    rw [← hvol]
    exact integral_eq_zero_of_ae (.of_forall hdet)
  exact (ENNReal.toReal_pos (measure_ball_pos _ _ hR).ne' measure_ball_lt_top.ne).ne' hzero

/-! ### Fixed points -/

/-- A smooth self-map of `E` whose values have norm less than `R` has a fixed point in the closed
ball of radius `R`. -/
theorem exists_fixedPoint_of_contDiff {h : E → E} (hh : ContDiff ℝ 1 h) {R : ℝ}
    (hbound : ∀ x, ‖h x‖ < R) : ∃ x ∈ closedBall (0 : E) R, h x = x := by
  by_contra! hne
  have hR : 0 < R := (norm_nonneg _).trans_lt (hbound 0)
  let χ : ContDiffBump (0 : E) := ⟨R, 2 * R, hR, by linarith⟩
  -- `F` has no zero, and it is the identity outside the ball of radius `2 R`
  let F : E → E := fun x ↦ x - χ x • h x
  have hF : ContDiff ℝ 1 F := contDiff_id.sub (χ.contDiff.smul hh)
  have hF0 : ∀ x, F x ≠ 0 := by
    intro x hx
    have hx' : x = χ x • h x := sub_eq_zero.1 hx
    by_cases hxR : x ∈ closedBall (0 : E) R
    · exact hne x hxR (by simpa [χ.one_of_mem_closedBall hxR] using hx'.symm)
    · refine hxR (mem_closedBall_zero_iff.2 ?_)
      rw [hx', norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hbound x).le
  obtain ⟨x, hx, hGx⟩ := exists_sphere_ne_of_norm_eq (R := 2 * R)
    (G := fun x ↦ (2 * R / ‖F x‖) • F x)
    ((contDiff_const.div (hF.norm ℝ hF0) fun x ↦ norm_ne_zero_iff.2 (hF0 x)).smul hF)
    (by positivity) fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hF0 x))]
  have hxn : ‖x‖ = 2 * R := mem_sphere_zero_iff_norm.1 hx
  have hχ : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right, hxn])
  have hFx : F x = x := by simp only [F, hχ, zero_smul, sub_zero]
  exact hGx (by simp only [hFx, hxn, div_self (by positivity : 2 * R ≠ 0), one_smul])

/-- **Brouwer's fixed-point theorem**, analytic form: a bounded uniformly continuous self-map of a
finite-dimensional real inner product space has a fixed point. -/
theorem exists_fixedPoint_of_uniformContinuous {f : E → E} (hf : UniformContinuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : ∃ x, f x = x := by
  by_contra! hne
  -- on the closed ball of radius `M + 1` the displacement is bounded below
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : E) (M + 1)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith [(norm_nonneg _).trans (hM 0)])⟩
    (hf.continuous.dist continuous_id).continuousOn
  have hε : 0 < dist (f x₀) x₀ := dist_pos.2 (hne x₀)
  obtain ⟨h, hh, hfh⟩ := hf.exists_contDiff_dist_le (lt_min hε one_pos)
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_of_contDiff (hh.of_le (by exact_mod_cast le_top))
    (R := M + 1) fun x ↦ by
      have h1 := (hfh x).trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h1
      linarith [norm_le_norm_add_norm_sub' (h x) (f x), hM x]
  have h1 : dist (f x₀) x₀ ≤ dist (f x) x := hx₀ hx
  have h2 := (hfh x).trans_le (min_le_left _ _)
  rw [hfix, dist_comm] at h2
  exact absurd h1 (not_le.2 h2)

end Brouwer
