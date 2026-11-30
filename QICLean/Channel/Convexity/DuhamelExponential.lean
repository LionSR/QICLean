/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import QICLean.Analysis.Exponential.HermitianUnitaryPath
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Channel.Convexity.OperatorConvexJensen

/-!
# Duhamel identities and exponential divided differences

This file develops the first- and second-order Duhamel expansion formulas for unitary matrix
exponential paths `Matrix.hermitianUnitaryPath` and the scalar integral identities for first
and second divided differences of complex exponentials.

## Main definitions

* `Matrix.dividedDiff`: the first divided difference `(g x - g y) / (x - y)` extended by
  `deriv g x` on the diagonal `x = y`.
* `Matrix.expDiv1`, `Matrix.expQuot0`, `Matrix.expQuot0Deriv`, `Matrix.expDiv2`: the first and
  second divided differences of `x ↦ exp (i ξ x)`.

## Main results

* `Matrix.cfc_eq_tsum_hermitianUnitaryPath`: Hermitian functional calculus of a Fourier-represented
  function expressed as a series of unitary exponential paths.
* `Matrix.hasDerivAt_hermitianUnitaryPath_add_smul`, `Matrix.norm_duhamel_first_le`: first-order
  Duhamel derivative and uniform operator-norm bound `|ξ| * |t| * ‖H‖`.
* `Matrix.norm_duhamel_second_even_le`, `Matrix.tendsto_duhamel_second_even`: second-order even
  difference quotient bound `ξ ^ 2 * ‖H‖ ^ 2` and limit as `t → 0`.
* `Matrix.integral_exp_first`, `Matrix.integral_exp_second_diag`: exact scalar evaluations of the
  first and second Duhamel integrals in an eigenbasis.

## References

* F. Kraus, *Über konvexe Matrixfunktionen*, Math. Z. 41 (1936), 18–42.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Chapter V.
-/

open Complex Filter MeasureTheory Metric NormedSpace Real Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Divided differences -/

/-- The first divided difference of `g : ℝ → ℝ`, extended by `deriv g x` on the diagonal. -/
noncomputable def dividedDiff (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv g x else (g x - g y) / (x - y)

/-- Divided differences are symmetric in their two arguments. -/
theorem dividedDiff_comm (g : ℝ → ℝ) (x y : ℝ) : dividedDiff g x y = dividedDiff g y x := by
  by_cases h : x = y
  · simp [dividedDiff, h]
  · have h' : y ≠ x := Ne.symm h
    simp only [dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h')]
    rw [← neg_sub (g x) (g y), ← neg_sub x y, neg_div_neg_eq]

/-! ### Spectral representation and norm bounds for unitary exponential paths -/

section ExponentialPath

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem isHermitian_add_ofReal_smul {n : Type*} {A H : Matrix n n ℂ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (t : ℝ) : (A + (t : ℂ) • H).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, hA.eq, hH.eq]

/-- A Hermitian exponential path `exp (i t H)` has L2 operator norm at most `1`. -/
theorem norm_hermitianUnitaryPath_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖hermitianUnitaryPath H t‖ ≤ 1 := by
  have hmem : hermitianUnitaryPath H t ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff]
    refine ⟨?_, hermitianUnitaryPath_mul_conjTranspose H hH t⟩
    have hconj : (hermitianUnitaryPath H t)ᴴ = hermitianUnitaryPath H (-t) := by
      unfold hermitianUnitaryPath
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_smul, hH.eq]
      simp [neg_smul]
    rw [star_eq_conjTranspose, hconj, ← hermitianUnitaryPath_add, neg_add_cancel,
      hermitianUnitaryPath_zero]
  exact CStarRing.norm_le_one_of_mem_unitary hmem

/-- Spectral diagonalization of `hermitianUnitaryPath A ξ` for Hermitian `A`. -/
theorem hermitianUnitaryPath_eq_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) (ξ : ℝ) :
    hermitianUnitaryPath A ξ =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦ Complex.exp (Complex.I * (ξ * hA.eigenvalues i))) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU_unit : IsUnit U :=
    ⟨⟨U, Uᴴ, Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hsmul : ξ • (Complex.I • A) =
      U * diagonal (fun i ↦ Complex.I * ((ξ : ℂ) * (hA.eigenvalues i : ℂ))) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hA.spectral_form]
    have hdiag : ((ξ : ℂ) * Complex.I) • diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) =
        diagonal (fun i ↦ Complex.I * ((ξ : ℂ) * (hA.eigenvalues i : ℂ))) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    simp only [U, star_eq_conjTranspose, ← Complex.coe_smul, smul_smul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  unfold hermitianUnitaryPath
  rw [hsmul, Matrix.exp_conj U _ hU_unit, hU_inv, Matrix.exp_diagonal]
  congr 2
  have hexp_fn : NormedSpace.exp (fun i : n ↦ Complex.I * ((ξ : ℂ) * (hA.eigenvalues i : ℂ))) =
      fun i : n ↦ Complex.exp (Complex.I * ((ξ : ℂ) * (hA.eigenvalues i : ℂ))) := by
    ext i
    rw [Complex.exp_eq_exp_ℂ]
    let ev : (n → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : n ↦ ℂ) i
    exact NormedSpace.map_exp ev (continuous_apply i) _
  rw [hexp_fn]

/-- If a real function agrees on the spectrum of a Hermitian matrix `A` with an absolutely
convergent Fourier series, its functional calculus equals the corresponding series of unitary
exponential paths. -/
theorem cfc_eq_tsum_hermitianUnitaryPath {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} {ω : ℝ} {c : ℤ → ℂ} (hc : Summable c)
    (hrep : ∀ i, (f (hA.eigenvalues i) : ℂ) =
      ∑' k : ℤ, c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i))) :
    cfc f A = ∑' k : ℤ, c k • hermitianUnitaryPath A ((k : ℝ) * ω) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hcfc : cfc f A = U * diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ)) * Uᴴ := by
    rw [hA.cfc_eq f, hA.cfc_form f]; rfl
  rw [hcfc]
  have hterm : ∀ k : ℤ, c k • hermitianUnitaryPath A ((k : ℝ) * ω) =
      U * diagonal (fun i ↦ c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i))) *
        Uᴴ := by
    intro k
    rw [hermitianUnitaryPath_eq_spectral hA ((k : ℝ) * ω)]
    have hdiag : c k • diagonal (fun i ↦ Complex.exp (Complex.I *
        (((k : ℝ) * ω : ℝ) * hA.eigenvalues i))) =
        diagonal (fun i ↦ c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i))) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    change c k • (U * diagonal (fun i ↦ Complex.exp (Complex.I *
        (((k : ℝ) * ω : ℝ) * hA.eigenvalues i))) * Uᴴ) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  simp_rw [hterm]
  have hdiag_sum : Summable (fun k : ℤ ↦
      diagonal (fun i ↦ c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i)))) := by
    refine Summable.of_norm_bounded hc.norm fun k ↦ ?_
    have hU' : Uᴴ * (c k • hermitianUnitaryPath A ((k : ℝ) * ω)) * U =
        diagonal (fun i ↦ c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i))) := by
      have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
      rw [hterm k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
        Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← hU']
    have hU_le : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hA.eigenvectorUnitary.2
    have hUh_le : ‖Uᴴ‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary
      (Unitary.star_mem hA.eigenvectorUnitary.2)
    have hk : ‖c k • hermitianUnitaryPath A ((k : ℝ) * ω)‖ ≤ ‖c k‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_hermitianUnitaryPath_le_one hA _)
    calc ‖Uᴴ * (c k • hermitianUnitaryPath A ((k : ℝ) * ω)) * U‖
        ≤ ‖Uᴴ‖ * ‖c k • hermitianUnitaryPath A ((k : ℝ) * ω)‖ * ‖U‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖c k‖ * 1 := by gcongr
      _ = ‖c k‖ := by ring
  let conjL : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ U * M * Uᴴ
        map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun a M ↦ by simp }
  have hmul : (∑' k : ℤ, U * diagonal (fun i ↦
      c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i))) * Uᴴ) =
      U * (∑' k : ℤ, diagonal (fun i ↦
        c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues i)))) * Uᴴ :=
    (conjL.map_tsum hdiag_sum).symm
  rw [hmul]
  congr 2
  ext i j
  let ev : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  rw [show (∑' k : ℤ, diagonal (fun r ↦
      c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues r)))) i j =
      ∑' k : ℤ, (diagonal (fun r ↦
        c k * Complex.exp (Complex.I * ((k : ℝ) * ω * hA.eigenvalues r)))) i j
    from ev.map_tsum hdiag_sum]
  by_cases hij : i = j
  · subst hij; simp [hrep i]
  · simp [hij]

/-! ### First and second Duhamel identities -/

private theorem hasDerivAt_hermitianUnitaryPath_scale (H : Matrix n n ℂ) (ξ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ hermitianUnitaryPath H (u * ξ))
      (hermitianUnitaryPath H (s * ξ) * (ξ • (Complex.I • H))) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u * ξ) ξ s := by simpa using (hasDerivAt_id s).mul_const ξ
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) (s * ξ)).scomp s h1
  refine h2.congr_deriv ?_
  simp only [hermitianUnitaryPath, Matrix.mul_smul]

private theorem hasDerivAt_hermitianUnitaryPath_one_sub_scale (H : Matrix n n ℂ) (ξ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ hermitianUnitaryPath H ((1 - u) * ξ))
      (-(ξ • (Complex.I • H)) * hermitianUnitaryPath H ((1 - s) * ξ)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * ξ) (-ξ) s := by
    simpa using ((hasDerivAt_id s).const_sub 1).mul_const ξ
  have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) ((1 - s) * ξ)).scomp s h1
  refine h2.congr_deriv ?_
  simp only [hermitianUnitaryPath, neg_smul, Matrix.neg_mul, Matrix.smul_mul]

/-- First-order Duhamel formula for `hermitianUnitaryPath`. -/
theorem duhamel_first (A B : Matrix n n ℂ) (ξ : ℝ) :
    hermitianUnitaryPath B ξ - hermitianUnitaryPath A ξ =
      (Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
        hermitianUnitaryPath B (s * ξ) * (B - A) * hermitianUnitaryPath A ((1 - s) * ξ) := by
  let g : ℝ → Matrix n n ℂ := fun s ↦
    hermitianUnitaryPath B (s * ξ) * hermitianUnitaryPath A ((1 - s) * ξ)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g ((Complex.I * ξ) •
        (hermitianUnitaryPath B (s * ξ) * (B - A) * hermitianUnitaryPath A ((1 - s) * ξ))) s := by
    intro s _
    have hd := (hasDerivAt_hermitianUnitaryPath_scale B ξ s).mul
      (hasDerivAt_hermitianUnitaryPath_one_sub_scale A ξ s)
    refine hd.congr_deriv ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.neg_mul, Matrix.mul_neg, ← Complex.coe_smul, smul_smul, mul_comm (ξ : ℂ) Complex.I]
    rw [smul_sub]; abel
  have hint : IntervalIntegrable (fun s : ℝ ↦ (Complex.I * ξ) •
      (hermitianUnitaryPath B (s * ξ) * (B - A) * hermitianUnitaryPath A ((1 - s) * ξ)))
      volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hB : Continuous (fun s : ℝ ↦ hermitianUnitaryPath B (s * ξ)) :=
      (continuous_hermitianUnitaryPath B).comp (continuous_id.mul continuous_const)
    have hA : Continuous (fun s : ℝ ↦ hermitianUnitaryPath A ((1 - s) * ξ)) :=
      (continuous_hermitianUnitaryPath A).comp
        ((continuous_const.sub continuous_id).mul continuous_const)
    exact ((hB.mul continuous_const).mul hA).const_smul (Complex.I * (ξ : ℂ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_smul] at hftc
  have hg1 : g 1 = hermitianUnitaryPath B ξ := by simp [g]
  have hg0 : g 0 = hermitianUnitaryPath A ξ := by simp [g]
  rw [hg1, hg0] at hftc
  exact hftc.symm

/-- First-order Duhamel formula along an affine perturbation `A + t H`. -/
theorem duhamel_first_add_smul (A H : Matrix n n ℂ) (t ξ : ℝ) :
    hermitianUnitaryPath (A + (t : ℂ) • H) ξ - hermitianUnitaryPath A ξ =
      (Complex.I * ξ * t) • ∫ s in (0 : ℝ)..1,
        hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ) * H *
          hermitianUnitaryPath A ((1 - s) * ξ) := by
  have h := duhamel_first A (A + (t : ℂ) • H) ξ
  simp only [add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
    intervalIntegral.integral_smul, smul_smul] at h
  exact h

/-- Uniform Lipschitz bound for `t ↦ hermitianUnitaryPath (A + t H) ξ`. -/
theorem norm_duhamel_first_le {A H : Matrix n n ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian)
    (t ξ : ℝ) :
    ‖hermitianUnitaryPath (A + (t : ℂ) • H) ξ - hermitianUnitaryPath A ξ‖ ≤
      |ξ| * |t| * ‖H‖ := by
  rw [duhamel_first_add_smul, norm_smul]
  have hHerm : (A + (t : ℂ) • H).IsHermitian := isHermitian_add_ofReal_smul hA hH t
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ) * H *
        hermitianUnitaryPath A ((1 - s) * ξ)‖ ≤ ‖H‖ * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    have h1 := norm_hermitianUnitaryPath_le_one hHerm (s * ξ)
    have h2 := norm_hermitianUnitaryPath_le_one hA ((1 - s) * ξ)
    calc ‖hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ) * H *
            hermitianUnitaryPath A ((1 - s) * ξ)‖
        ≤ ‖hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ)‖ * ‖H‖ *
            ‖hermitianUnitaryPath A ((1 - s) * ξ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖H‖ * 1 := by gcongr
      _ = ‖H‖ := by ring
  have h10 : |1 - (0 : ℝ)| = 1 := by norm_num
  rw [h10, mul_one] at hint_le
  have hc : ‖(Complex.I * (ξ : ℂ) * (t : ℂ))‖ = |ξ| * |t| := by simp [Complex.norm_real]
  rw [hc]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Derivative of `t ↦ hermitianUnitaryPath (A + t H) ξ` at `t₀`. -/
theorem hasDerivAt_hermitianUnitaryPath_add_smul (A H : Matrix n n ℂ) (ξ t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ hermitianUnitaryPath (A + (t : ℂ) • H) ξ)
      ((Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
        hermitianUnitaryPath (A + (t₀ : ℂ) • H) (s * ξ) * H *
          hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - s) * ξ)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hrew : ∀ t ≠ t₀,
      slope (fun u : ℝ ↦ hermitianUnitaryPath (A + (u : ℂ) • H) ξ) t₀ t =
        (Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
          hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ) * H *
            hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - s) * ξ) := by
    intro t ht
    rw [slope_def_module]
    have hsplit : A + (t : ℂ) • H = (A + (t₀ : ℂ) • H) + ((t - t₀ : ℝ) : ℂ) • H := by
      push_cast; rw [sub_smul]; abel
    rw [hsplit, duhamel_first_add_smul (A + (t₀ : ℂ) • H) H (t - t₀) ξ, ← hsplit]
    have hne : ((t : ℂ) - (t₀ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht)
    rw [← Complex.coe_smul, smul_smul]
    congr 1; push_cast; field_simp [hne]
  have hlim : Tendsto (fun t : ℝ ↦ (Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
      hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ) * H *
        hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - s) * ξ))
      (𝓝[≠] t₀)
      (𝓝 ((Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
        hermitianUnitaryPath (A + (t₀ : ℂ) • H) (s * ξ) * H *
          hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - s) * ξ))) := by
    refine Tendsto.const_smul ?_ (Complex.I * ξ)
    letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℂ)
    have hcont : Continuous (Function.uncurry fun t s : ℝ ↦
        hermitianUnitaryPath (A + (t : ℂ) • H) (s * ξ) * H *
          hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - s) * ξ)) := by
      change Continuous (fun p : ℝ × ℝ ↦
        hermitianUnitaryPath (A + (p.1 : ℂ) • H) (p.2 * ξ) * H *
          hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - p.2) * ξ))
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          hermitianUnitaryPath (A + (p.1 : ℂ) • H) (p.2 * ξ)) :=
        (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp (by fun_prop)
      have h2 : Continuous (fun p : ℝ × ℝ ↦
          hermitianUnitaryPath (A + (t₀ : ℂ) • H) ((1 - p.2) * ξ)) :=
        (continuous_hermitianUnitaryPath _).comp (by fun_prop)
      exact (h1.mul continuous_const).mul h2
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1).tendsto
      t₀ |>.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hrew t ht).symm)

/-- Operator-norm bound for the first Duhamel derivative integral. -/
theorem norm_duhamel_deriv_le {A H : Matrix n n ℂ} (hA : A.IsHermitian) (ξ : ℝ) :
    ‖(Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
      hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)‖ ≤
      |ξ| * ‖H‖ := by
  rw [norm_smul]
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)‖ ≤
      ‖H‖ * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    have h1 := norm_hermitianUnitaryPath_le_one hA (s * ξ)
    have h2 := norm_hermitianUnitaryPath_le_one hA ((1 - s) * ξ)
    calc ‖hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)‖
        ≤ ‖hermitianUnitaryPath A (s * ξ)‖ * ‖H‖ * ‖hermitianUnitaryPath A ((1 - s) * ξ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖H‖ * 1 := by gcongr
      _ = ‖H‖ := by ring
  have h10 : |1 - (0 : ℝ)| = 1 := by norm_num
  rw [h10, mul_one] at hint_le
  have hc : ‖Complex.I * (ξ : ℂ)‖ = |ξ| := by simp [Complex.norm_real]
  rw [hc]
  exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg ξ)

/-- Second-order even difference quotient identity for `hermitianUnitaryPath`. -/
theorem duhamel_second_even (A H : Matrix n n ℂ) (t ξ : ℝ) (ht : t ≠ 0) :
    (t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) ξ +
        hermitianUnitaryPath (A + (-t : ℂ) • H) ξ - 2 • hermitianUnitaryPath A ξ) =
      (Complex.I * ξ) ^ 2 • ∫ s in (0 : ℝ)..1,
        (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
            hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - s) * ξ)) := by
  let E : Matrix n n ℂ → ℝ → Matrix n n ℂ := hermitianUnitaryPath
  have hneg : ((-t : ℝ) : ℂ) = -(t : ℂ) := Complex.ofReal_neg t
  have hplus := duhamel_first_add_smul A H t ξ
  have hminus : E (A + -(t : ℂ) • H) ξ - E A ξ =
      (Complex.I * ξ * ((-t : ℝ) : ℂ)) • ∫ s in (0 : ℝ)..1,
        E (A + -(t : ℂ) • H) (s * ξ) * H * E A ((1 - s) * ξ) := by
    simpa only [E, hneg] using duhamel_first_add_smul A H (-t) ξ
  have hsum : E (A + (t : ℂ) • H) ξ + E (A + -(t : ℂ) • H) ξ - 2 • E A ξ =
      (E (A + (t : ℂ) • H) ξ - E A ξ) + (E (A + -(t : ℂ) • H) ξ - E A ξ) := by
    rw [two_nsmul]; abel
  rw [show hermitianUnitaryPath (A + (t : ℂ) • H) ξ +
        hermitianUnitaryPath (A + (-t : ℂ) • H) ξ - 2 • hermitianUnitaryPath A ξ =
      (E (A + (t : ℂ) • H) ξ - E A ξ) + (E (A + -(t : ℂ) • H) ξ - E A ξ) from hsum,
    show E (A + (t : ℂ) • H) ξ - E A ξ = _ from hplus, hminus]
  have hcont_base : ∀ (r : ℝ), IntervalIntegrable (fun s : ℝ ↦
      E (A + (r : ℂ) • H) (s * ξ) * H * E A ((1 - s) * ξ)) volume 0 1 := by
    intro r; refine Continuous.intervalIntegrable ?_ 0 1
    exact (((continuous_hermitianUnitaryPath _).comp (continuous_id.mul continuous_const)).mul
      continuous_const).mul ((continuous_hermitianUnitaryPath _).comp
        ((continuous_const.sub continuous_id).mul continuous_const))
  have hcont_A : IntervalIntegrable (fun s : ℝ ↦
      E A (s * ξ) * H * E A ((1 - s) * ξ)) volume 0 1 := by
    simpa using hcont_base 0
  have hdiff : ∀ (r : ℝ),
      ∫ s in (0 : ℝ)..1, E (A + (r : ℂ) • H) (s * ξ) * H * E A ((1 - s) * ξ) =
      (∫ s in (0 : ℝ)..1, (E (A + (r : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) +
      (∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) := by
    intro r
    simp_rw [Matrix.sub_mul]
    rw [← intervalIntegral.integral_add ((hcont_base r).sub hcont_A) hcont_A]
    refine intervalIntegral.integral_congr fun s _ ↦ by abel
  have hdiff_neg :
      ∫ s in (0 : ℝ)..1, E (A + -(t : ℂ) • H) (s * ξ) * H * E A ((1 - s) * ξ) =
      (∫ s in (0 : ℝ)..1, (E (A + -(t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) +
      (∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) := by
    simpa only [hneg] using hdiff (-t)
  rw [hdiff t, hdiff_neg]
  have hcancel :
      (Complex.I * ξ * t) • ((∫ s in (0 : ℝ)..1,
          (E (A + (t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) +
          ∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) +
      (Complex.I * ξ * ((-t : ℝ) : ℂ)) • ((∫ s in (0 : ℝ)..1,
          (E (A + -(t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) +
          ∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) =
      (Complex.I * ξ * t) • (∫ s in (0 : ℝ)..1,
          (E (A + (t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) +
      (Complex.I * ξ * ((-t : ℝ) : ℂ)) • (∫ s in (0 : ℝ)..1,
          (E (A + -(t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) := by
    simp only [smul_add]
    have hzero : (Complex.I * (ξ : ℂ) * (t : ℂ)) + (Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    have h0 : (Complex.I * (ξ : ℂ) * (t : ℂ)) •
        (∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) +
        (Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) •
        (∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) = 0 := by
      rw [← add_smul, hzero, zero_smul]
    calc _ = ((Complex.I * (ξ : ℂ) * (t : ℂ)) • (∫ s in (0 : ℝ)..1,
            (E (A + (t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ)) +
          (Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) • (∫ s in (0 : ℝ)..1,
            (E (A + -(t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ))) +
          ((Complex.I * (ξ : ℂ) * (t : ℂ)) •
            (∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ)) +
          (Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) •
            (∫ s in (0 : ℝ)..1, E A (s * ξ) * H * E A ((1 - s) * ξ))) := by abel
      _ = _ := by rw [h0, add_zero]
  rw [hcancel]
  have hinner : ∀ (r : ℝ) (s : ℝ),
      (E (A + (r : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ) =
      (Complex.I * ξ * r) • ((s : ℂ) • ((∫ u in (0 : ℝ)..1,
        E (A + (r : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) * H *
        E A ((1 - s) * ξ))) := by
    intro r s
    rw [show E (A + (r : ℂ) • H) (s * ξ) - E A (s * ξ) = _ from duhamel_first_add_smul A H r (s * ξ),
      Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    congr 1; push_cast; ring
  have hinner_neg : ∀ (s : ℝ),
      (E (A + -(t : ℂ) • H) (s * ξ) - E A (s * ξ)) * H * E A ((1 - s) * ξ) =
      (Complex.I * ξ * ((-t : ℝ) : ℂ)) • ((s : ℂ) • ((∫ u in (0 : ℝ)..1,
        E (A + -(t : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) * H *
        E A ((1 - s) * ξ))) := by
    intro s; simpa only [hneg] using hinner (-t) s
  simp_rw [hinner t, hinner_neg]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul, smul_smul, smul_smul]
  have hcoeff1 : (Complex.I * (ξ : ℂ) * (t : ℂ)) * (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      ((t ^ 2 : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) ^ 2 := by push_cast; ring
  have hcoeff2 : (Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) * (Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) =
      ((t ^ 2 : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) ^ 2 := by push_cast; ring
  rw [hcoeff1, hcoeff2, ← smul_add, ← Complex.coe_smul, smul_smul]
  have hcancel_t : (((t ^ 2)⁻¹ : ℝ) : ℂ) * (((t ^ 2 : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) ^ 2) =
      (Complex.I * (ξ : ℂ)) ^ 2 := by
    push_cast; field_simp [ht]
  rw [hcancel_t]
  congr 1
  have hcont_double : ∀ (r : ℝ), Continuous (fun s : ℝ ↦
      (s : ℂ) • ((∫ u in (0 : ℝ)..1,
        E (A + (r : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) * H *
        E A ((1 - s) * ξ))) := by
    intro r
    have hc2 : Continuous (Function.uncurry fun s u : ℝ ↦
        E (A + (r : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) := by
      change Continuous (fun p : ℝ × ℝ ↦
        E (A + (r : ℂ) • H) (p.2 * (p.1 * ξ)) * H * E A ((1 - p.2) * (p.1 * ξ)))
      exact (((continuous_hermitianUnitaryPath _).comp (by fun_prop)).mul continuous_const).mul
        ((continuous_hermitianUnitaryPath A).comp (by fun_prop))
    have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc2 0 1
    exact (Complex.continuous_ofReal.smul ((hint_c.mul continuous_const).mul
      ((continuous_hermitianUnitaryPath A).comp
        ((continuous_const.sub continuous_id).mul continuous_const))))
  have hcd_neg : IntervalIntegrable (fun s : ℝ ↦
      (s : ℂ) • ((∫ u in (0 : ℝ)..1,
        E (A + -(t : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) * H *
        E A ((1 - s) * ξ))) volume 0 1 := by
    simpa only [hneg] using (hcont_double (-t)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add ((hcont_double t).intervalIntegrable 0 1) hcd_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← smul_add, ← Matrix.add_mul, ← Matrix.add_mul]
  congr 3
  have hc_u : ∀ (r : ℝ), IntervalIntegrable (fun u : ℝ ↦
      E (A + (r : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) volume 0 1 := by
    intro r; refine Continuous.intervalIntegrable ?_ 0 1
    exact (((continuous_hermitianUnitaryPath _).comp (by fun_prop)).mul continuous_const).mul
      ((continuous_hermitianUnitaryPath A).comp (by fun_prop))
  have hc_u_neg : IntervalIntegrable (fun u : ℝ ↦
      E (A + -(t : ℂ) • H) (u * (s * ξ)) * H * E A ((1 - u) * (s * ξ))) volume 0 1 := by
    simpa only [hneg] using hc_u (-t)
  rw [← intervalIntegral.integral_add (hc_u t) hc_u_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ by simp only [E, Matrix.add_mul]

/-- Uniform operator-norm bound `ξ ^ 2 * ‖H‖ ^ 2` for the second even difference quotient. -/
theorem norm_duhamel_second_even_le {A H : Matrix n n ℂ} (hA : A.IsHermitian)
    (hH : H.IsHermitian) (t ξ : ℝ) (ht : t ≠ 0) :
    ‖(t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) ξ +
        hermitianUnitaryPath (A + (-t : ℂ) • H) ξ - 2 • hermitianUnitaryPath A ξ)‖ ≤
      ξ ^ 2 * ‖H‖ ^ 2 := by
  rw [duhamel_second_even A H t ξ ht, norm_smul]
  have htp : (A + (t : ℂ) • H).IsHermitian := isHermitian_add_ofReal_smul hA hH t
  have htm : (A + (-t : ℂ) • H).IsHermitian := by
    simpa [Complex.ofReal_neg] using isHermitian_add_ofReal_smul hA hH (-t)
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(s : ℂ) • ((∫ u in (0 : ℝ)..1,
          (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
            hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - s) * ξ))‖ ≤ 2 * ‖H‖ ^ 2 * s := by
    intro s hs
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    have hinner : ‖∫ u in (0 : ℝ)..1,
        (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
          hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - u) * (s * ξ))‖ ≤ 2 * ‖H‖ * |1 - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
      have hsum_le : ‖hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
          hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))‖ ≤ 2 := by
        calc _ ≤ ‖hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ))‖ +
              ‖hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_hermitianUnitaryPath_le_one htp _)
              (norm_hermitianUnitaryPath_le_one htm _)
          _ = 2 := by norm_num
      have hA_le := norm_hermitianUnitaryPath_le_one hA ((1 - u) * (s * ξ))
      calc _ ≤ ‖hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
              hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))‖ * ‖H‖ *
              ‖hermitianUnitaryPath A ((1 - u) * (s * ξ))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 2 * ‖H‖ * 1 := by gcongr
        _ = 2 * ‖H‖ := mul_one _
    have h10 : |1 - (0 : ℝ)| = 1 := by norm_num
    rw [h10, mul_one] at hinner
    have hA_le := norm_hermitianUnitaryPath_le_one hA ((1 - s) * ξ)
    have hprod : ‖(∫ u in (0 : ℝ)..1,
        (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
          hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
        hermitianUnitaryPath A ((1 - s) * ξ)‖ ≤ 2 * ‖H‖ ^ 2 := by
      calc _ ≤ ‖∫ u in (0 : ℝ)..1,
            (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
              hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
              hermitianUnitaryPath A ((1 - u) * (s * ξ))‖ * ‖H‖ *
            ‖hermitianUnitaryPath A ((1 - s) * ξ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (2 * ‖H‖) * ‖H‖ * 1 := by gcongr
        _ = 2 * ‖H‖ ^ 2 := by ring
    calc s * ‖(∫ u in (0 : ℝ)..1,
            (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
              hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
              hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
            hermitianUnitaryPath A ((1 - s) * ξ)‖
        ≤ s * (2 * ‖H‖ ^ 2) := mul_le_mul_of_nonneg_left hprod hs.1.le
      _ = 2 * ‖H‖ ^ 2 * s := by ring
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
            hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - s) * ξ))‖ ≤ ∫ s in (0 : ℝ)..1, 2 * ‖H‖ ^ 2 * s := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    exact Filter.Eventually.of_forall hbound
  have hval : ∫ s in (0 : ℝ)..1, 2 * ‖H‖ ^ 2 * s = ‖H‖ ^ 2 := by
    have hid : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_const_mul, hid]; ring
  rw [hval] at hint_le
  have hc : ‖(Complex.I * (ξ : ℂ)) ^ 2‖ = ξ ^ 2 := by simp [Complex.norm_real]
  rw [hc]
  exact mul_le_mul_of_nonneg_left hint_le (sq_nonneg ξ)

/-- Limit of the second even difference quotient of `hermitianUnitaryPath` as `t → 0`. -/
theorem tendsto_duhamel_second_even (A H : Matrix n n ℂ) (ξ : ℝ) :
    Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) ξ +
        hermitianUnitaryPath (A + (-t : ℂ) • H) ξ - 2 • hermitianUnitaryPath A ξ))
      (𝓝[≠] 0)
      (𝓝 (((2 : ℂ) * (Complex.I * ξ) ^ 2) • ∫ s in (0 : ℝ)..1,
        (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          hermitianUnitaryPath A (u * (s * ξ)) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - s) * ξ)))) := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℂ)
  let F : ℝ → ℝ → Matrix n n ℂ := fun t s ↦
    (s : ℂ) • ((∫ u in (0 : ℝ)..1,
      (hermitianUnitaryPath (A + (t : ℂ) • H) (u * (s * ξ)) +
        hermitianUnitaryPath (A + (-t : ℂ) • H) (u * (s * ξ))) * H *
        hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
      hermitianUnitaryPath A ((1 - s) * ξ))
  have hcont_inner : Continuous (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) ↦
      (hermitianUnitaryPath (A + (p.1 : ℂ) • H) (u * (p.2 * ξ)) +
        hermitianUnitaryPath (A + (-p.1 : ℂ) • H) (u * (p.2 * ξ))) * H *
        hermitianUnitaryPath A ((1 - u) * (p.2 * ξ))) := by
    change Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      (hermitianUnitaryPath (A + (q.1.1 : ℂ) • H) (q.2 * (q.1.2 * ξ)) +
        hermitianUnitaryPath (A + (-q.1.1 : ℂ) • H) (q.2 * (q.1.2 * ξ))) * H *
        hermitianUnitaryPath A ((1 - q.2) * (q.1.2 * ξ)))
    have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        hermitianUnitaryPath (A + (q.1.1 : ℂ) • H) (q.2 * (q.1.2 * ξ))) :=
      (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp (by fun_prop)
    have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        hermitianUnitaryPath (A + (-q.1.1 : ℂ) • H) (q.2 * (q.1.2 * ξ))) :=
      (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp (by fun_prop)
    have h3 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        hermitianUnitaryPath A ((1 - q.2) * (q.1.2 * ξ))) :=
      (continuous_hermitianUnitaryPath A).comp (by fun_prop)
    exact ((h1.add h2).mul continuous_const).mul h3
  have hcont_u := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hcont_inner 0 1
  have hcont_F : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ ↦
      (p.2 : ℂ) • ((∫ u in (0 : ℝ)..1, _) * H * hermitianUnitaryPath A ((1 - p.2) * ξ)))
    refine (Complex.continuous_ofReal.comp continuous_snd).smul
      ((hcont_u.mul continuous_const).mul ?_)
    exact (continuous_hermitianUnitaryPath A).comp (by fun_prop)
  have hlim : Tendsto (fun t ↦ (Complex.I * ξ) ^ 2 • ∫ s in (0 : ℝ)..1, F t s) (𝓝[≠] 0)
      (𝓝 ((Complex.I * ξ) ^ 2 • ∫ s in (0 : ℝ)..1, F 0 s)) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_F 0 1).tendsto 0
      |>.mono_left nhdsWithin_le_nhds).const_smul _
  have hEq : (Complex.I * ξ) ^ 2 • ∫ s in (0 : ℝ)..1, F 0 s =
      ((2 : ℂ) * (Complex.I * ξ) ^ 2) • ∫ s in (0 : ℝ)..1,
        (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          hermitianUnitaryPath A (u * (s * ξ)) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
          hermitianUnitaryPath A ((1 - s) * ξ)) := by
    have hF0 : ∀ s : ℝ, F 0 s = (2 : ℂ) • ((s : ℂ) • ((∫ u in (0 : ℝ)..1,
        hermitianUnitaryPath A (u * (s * ξ)) * H *
          hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
        hermitianUnitaryPath A ((1 - s) * ξ))) := by
      intro s
      simp only [F, Complex.ofReal_zero, neg_zero, zero_smul, add_zero]
      have h2u : ∀ u : ℝ,
          (hermitianUnitaryPath A (u * (s * ξ)) + hermitianUnitaryPath A (u * (s * ξ))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ)) =
          (2 : ℂ) • (hermitianUnitaryPath A (u * (s * ξ)) * H *
            hermitianUnitaryPath A ((1 - u) * (s * ξ))) := by
        intro u; rw [← two_smul ℂ, Matrix.smul_mul, Matrix.smul_mul]
      simp_rw [h2u]
      rw [intervalIntegral.integral_smul, Matrix.smul_mul, Matrix.smul_mul, smul_comm]
    simp_rw [hF0]
    rw [intervalIntegral.integral_smul, smul_smul, mul_comm]
  rw [← hEq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (duhamel_second_even A H t ξ ht).symm

end ExponentialPath

/-! ### Scalar integral identities for exponential divided differences -/

section ScalarExpDividedDiff

/-- First divided difference of `x ↦ exp (i ξ x)`. -/
noncomputable def expDiv1 (ξ x y : ℝ) : ℂ :=
  if x = y then Complex.I * ξ * Complex.exp (Complex.I * (ξ * x))
  else (Complex.exp (Complex.I * (ξ * x)) - Complex.exp (Complex.I * (ξ * y))) / (x - y : ℂ)

/-- Evaluation of the first scalar Duhamel integral for complex exponentials. -/
theorem integral_exp_first (ξ x y : ℝ) :
    (Complex.I * ξ) * ∫ s in (0 : ℝ)..1,
      Complex.exp (Complex.I * (s * ξ * x)) * Complex.exp (Complex.I * ((1 - s) * ξ * y)) =
      expDiv1 ξ x y := by
  by_cases hxy : x = y
  · subst hxy
    simp only [expDiv1, ↓reduceIte]
    have hfun : ∀ s : ℝ,
        Complex.exp (Complex.I * (s * ξ * x)) * Complex.exp (Complex.I * ((1 - s) * ξ * x)) =
        Complex.exp (Complex.I * (ξ * x)) := by
      intro s; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hfun, intervalIntegral.integral_const]
    simp
  · by_cases hξ : ξ = 0
    · subst hξ; simp [expDiv1, hxy]
    · simp only [expDiv1, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy)]
      let c : ℂ := Complex.I * ξ * ((x - y : ℝ) : ℂ)
      have hc : c ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ))
          (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hxy))
      have hfun : ∀ s : ℝ,
          Complex.exp (Complex.I * (s * ξ * x)) * Complex.exp (Complex.I * ((1 - s) * ξ * y)) =
          Complex.exp (Complex.I * (ξ * y)) * Complex.exp (c * s) := by
        intro s
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [c]; push_cast; ring
      simp_rw [hfun, intervalIntegral.integral_const_mul]
      have hftc : ∫ s in (0 : ℝ)..1, Complex.exp (c * s) = (Complex.exp c - 1) / c := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ ↦ Complex.exp (c * u) / c) (Complex.exp (c * s)) s := by
          intro s _
          have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
          have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
              (Complex.exp (c * s) * c) s := (Complex.hasDerivAt_exp (c * s)).comp s h1
          have h3 := h2.div_const c
          rwa [mul_div_cancel_right₀ _ hc] at h3
        have hi : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (c * s)) volume 0 1 :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
        simp [sub_div]
      rw [hftc]
      have hexp : Complex.exp (Complex.I * (ξ * y)) * Complex.exp c =
          Complex.exp (Complex.I * (ξ * x)) := by
        rw [← Complex.exp_add]; congr 1; simp only [c, Complex.ofReal_sub]; ring
      rw [← mul_div_assoc, mul_sub, mul_one, hexp]
      simp only [c]
      have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have hxyc : ((x : ℂ) - (y : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
      push_cast
      field_simp [Complex.I_ne_zero, hξc, hxyc]

/-- Difference quotient `(exp (i ξ x) - 1) / x` extended by `i ξ` at `0`. -/
noncomputable def expQuot0 (ξ x : ℝ) : ℂ :=
  if x = 0 then Complex.I * ξ else (Complex.exp (Complex.I * (ξ * x)) - 1) / (x : ℂ)

/-- Derivative of `expQuot0 ξ`. -/
noncomputable def expQuot0Deriv (ξ x : ℝ) : ℂ :=
  if x = 0 then (Complex.I * ξ) ^ 2 / 2
  else (Complex.I * ξ * (x : ℂ) * Complex.exp (Complex.I * (ξ * x)) -
      (Complex.exp (Complex.I * (ξ * x)) - 1)) / ((x : ℂ) ^ 2)

/-- First divided difference of `expQuot0 ξ`, i.e., second divided difference of `exp (i ξ ·)`
at `(x, y, 0)`. -/
noncomputable def expDiv2 (ξ x y : ℝ) : ℂ :=
  if x = y then expQuot0Deriv ξ x else (expQuot0 ξ x - expQuot0 ξ y) / (x - y : ℂ)

private theorem expQuot0_eq_integral (ξ z : ℝ) :
    expQuot0 ξ z = (Complex.I * ξ) * ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * z)) := by
  have h := integral_exp_first ξ z 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h, expDiv1, expQuot0]
  split_ifs with hz
  · subst hz; simp
  · simp

private theorem hasDerivAt_expQuot0_integral (ξ x : ℝ) :
    HasDerivAt (expQuot0 ξ)
      ((Complex.I * ξ) ^ 2 * ∫ u in (0 : ℝ)..1,
        (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x))) x := by
  have heq : expQuot0 ξ = fun z : ℝ ↦
      (Complex.I * ξ) * ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * z)) :=
    funext (expQuot0_eq_integral ξ)
  rw [heq]
  have hd_int : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * z)))
      (∫ u in (0 : ℝ)..1, (Complex.I * u * ξ) * Complex.exp (Complex.I * (u * ξ * x))) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (x₀ := x) (s := Metric.ball x 1)
      (F := fun (z : ℝ) (u : ℝ) ↦ Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ))))
      (F' := fun (z : ℝ) (u : ℝ) ↦ (Complex.I * (u : ℂ) * (ξ : ℂ)) *
        Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ))))
      (bound := fun _ ↦ |ξ|)
      (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun z ↦
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · exact (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun u : ℝ ↦
        (Complex.I * (u : ℂ) * (ξ : ℂ)) *
          Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u hu z _ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hnorm : ‖Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ)))‖ = 1 := by
        rw [show Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ)) = ((u * ξ * z : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu.1.le, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg ξ) hu.2
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun u _ z _ ↦ ?_
      have h1 : HasDerivAt (fun w : ℝ ↦ Complex.I * ((u : ℂ) * (ξ : ℂ) * (w : ℂ)))
          (Complex.I * (u : ℂ) * (ξ : ℂ)) z := by
        have h0 : HasDerivAt (fun w : ℝ ↦ (Complex.I * (u : ℂ) * (ξ : ℂ)) * (w : ℂ))
            (Complex.I * (u : ℂ) * (ξ : ℂ)) z := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul
            (Complex.I * (u : ℂ) * (ξ : ℂ))
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by ring)
      have h2 := (Complex.hasDerivAt_exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ)))).comp z h1
      exact h2.congr_deriv (by ring)
  convert hd_int.const_mul (Complex.I * (ξ : ℂ)) using 1
  have hpull : ∫ u in (0 : ℝ)..1,
      Complex.I * (u : ℂ) * (ξ : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ))) =
      (Complex.I * (ξ : ℂ)) * ∫ u in (0 : ℝ)..1,
        (u : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hpull]; ring

private theorem expQuot0Deriv_eq_integral (ξ x : ℝ) :
    expQuot0Deriv ξ x = (Complex.I * ξ) ^ 2 * ∫ u in (0 : ℝ)..1,
      (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [expQuot0Deriv, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hid : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) s s := fun s _ ↦ by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_ofReal, hid]
    push_cast; ring
  · by_cases hξ : ξ = 0
    · subst hξ; simp [expQuot0Deriv, hx]
    · simp only [expQuot0Deriv, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hx)]
      let c : ℂ := Complex.I * (ξ : ℂ) * (x : ℂ)
      have hc : c ≠ 0 := mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ))
        (Complex.ofReal_ne_zero.mpr hx)
      have hftc : ∫ u in (0 : ℝ)..1, (u : ℂ) * Complex.exp (c * u) =
          (c * Complex.exp c - (Complex.exp c - 1)) / c ^ 2 := by
        have hd_ant : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ ((c * s - 1) * Complex.exp (c * s)) / c ^ 2)
              ((u : ℂ) * Complex.exp (c * u)) u := by
          intro u _
          have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ) - 1) c u := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c).sub_const 1
          have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
              (Complex.exp (c * u) * c) u := by
            have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
            exact (Complex.hasDerivAt_exp (c * u)).comp u h1
          have hmul := (hlin.mul hexp).div_const (c ^ 2)
          convert hmul using 1
          field_simp [hc]; ring
        have hi : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) * Complex.exp (c * u)) volume 0 1 :=
          (Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hi]
        simp [sub_div]; ring
      have hrew : ∫ u in (0 : ℝ)..1,
          (u : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ))) =
          ∫ u in (0 : ℝ)..1, (u : ℂ) * Complex.exp (c * u) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp only [c]; ring_nf
      rw [hrew, hftc]
      simp only [c]
      have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      field_simp [Complex.I_ne_zero, hξc, hxc]

/-- `expQuot0 ξ` has derivative `expQuot0Deriv ξ x` at every `x : ℝ`. -/
theorem hasDerivAt_expQuot0 (ξ x : ℝ) : HasDerivAt (expQuot0 ξ) (expQuot0Deriv ξ x) x := by
  rw [expQuot0Deriv_eq_integral]
  exact hasDerivAt_expQuot0_integral ξ x

/-- `expDiv2 ξ` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_expDiv2 (ξ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ expDiv2 ξ p.1 p.2) := by
  have hcont_deriv : Continuous (expQuot0Deriv ξ) := by
    have heq : expQuot0Deriv ξ = fun x : ℝ ↦ (Complex.I * ξ) ^ 2 * ∫ u in (0 : ℝ)..1,
        (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x)) := funext (expQuot0Deriv_eq_integral ξ)
    rw [heq]
    have hc : Continuous (Function.uncurry fun x u : ℝ ↦
        (u : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ)))) := by
      change Continuous (fun p : ℝ × ℝ ↦
        (p.2 : ℂ) * Complex.exp (Complex.I * ((p.2 : ℂ) * (ξ : ℂ) * (p.1 : ℂ))))
      fun_prop
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)
  have hrep : ∀ p : ℝ × ℝ, expDiv2 ξ p.1 p.2 =
      ∫ t in (0 : ℝ)..1, expQuot0Deriv ξ (t * p.1 + (1 - t) * p.2) := by
    intro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [expDiv2, ↓reduceIte]
      have hconst : ∀ t : ℝ, t * x + (1 - t) * x = x := fun t ↦ by ring
      simp_rw [hconst, intervalIntegral.integral_const]
      simp
    · simp only [expDiv2, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy)]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ expQuot0 ξ (u * x + (1 - u) * y))
            (((x - y : ℝ) : ℂ) * expQuot0Deriv ξ (t * x + (1 - t) * y)) t := by
        intro t _
        have hlin : HasDerivAt (fun u : ℝ ↦ u * x + (1 - u) * y) (x - y) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
            simpa using (hasDerivAt_id t).mul_const x
          have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) * y) (-y) t := by
            simpa using ((hasDerivAt_id t).const_sub 1).mul_const y
          exact (h1.add h2).congr_deriv (sub_eq_add_neg x y).symm
        have hc := (hasDerivAt_expQuot0 ξ (t * x + (1 - t) * y)).scomp t hlin
        simpa [Function.comp_def, Complex.real_smul] using hc
      have hint : IntervalIntegrable (fun t : ℝ ↦
          ((x - y : ℝ) : ℂ) * expQuot0Deriv ξ (t * x + (1 - t) * y)) volume 0 1 :=
        (continuous_const.mul (hcont_deriv.comp (by fun_prop))).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [intervalIntegral.integral_const_mul] at hftc
      have h1 : (1 : ℝ) * x + (1 - 1) * y = x := by ring
      have h0 : (0 : ℝ) * x + (1 - 0) * y = y := by ring
      rw [h1, h0] at hftc
      have hne : ((x : ℂ) - (y : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
      push_cast at hftc
      exact (div_eq_iff hne).mpr (by rw [mul_comm]; exact hftc.symm)
  simp_rw [hrep]
  have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) ↦
      expQuot0Deriv ξ (t * p.1 + (1 - t) * p.2)) :=
    hcont_deriv.comp (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

/-- Evaluation of the second scalar Duhamel double integral at `(x, y, 0)`. -/
theorem integral_exp_second_diag (ξ x y : ℝ) :
    (Complex.I * ξ) ^ 2 * ∫ s in (0 : ℝ)..1,
      (s : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * (s * ξ) * x))) *
        Complex.exp (Complex.I * ((1 - s) * ξ * y))) = expDiv2 ξ x y := by
  let L : ℝ × ℝ → ℂ := fun p ↦ (Complex.I * ξ) ^ 2 * ∫ s in (0 : ℝ)..1,
    (s : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * (s * ξ) * p.1))) *
      Complex.exp (Complex.I * ((1 - s) * ξ * p.2)))
  change L (x, y) = expDiv2 ξ x y
  have hgen : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b → L (a, b) = expDiv2 ξ a b := by
    intro a b ha hb hab
    by_cases hξ : ξ = 0
    · subst hξ; simp [L, expDiv2, expQuot0, ha, hb, hab]
    · have hinner : ∀ s : ℝ,
          (Complex.I * (ξ : ℂ)) * ((s : ℂ) * ∫ u in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ)))) =
          (Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) - 1) / (a : ℂ) := by
        intro s
        have h := expQuot0_eq_integral (s * ξ) a
        rw [expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ha)] at h
        have hrew : (Complex.I * (ξ : ℂ)) * ((s : ℂ) * ∫ u in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ)))) =
            (Complex.I * ((s * ξ : ℝ) : ℂ)) * ∫ u in (0 : ℝ)..1,
              Complex.exp (Complex.I * ((u : ℂ) * ((s * ξ : ℝ) : ℂ) * (a : ℂ))) := by
          push_cast; rw [← mul_assoc]; congr 1
          ring
        rw [hrew, ← h]; push_cast; ring
      have hL : L (a, b) = ((a : ℂ))⁻¹ *
          (((Complex.I * (ξ : ℂ)) * ∫ s in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) -
          ((Complex.I * (ξ : ℂ)) * ∫ s in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))))) := by
        simp only [L]
        rw [sq, mul_assoc, ← intervalIntegral.integral_const_mul]
        have hrew : ∀ s : ℝ,
            (Complex.I * (ξ : ℂ)) * ((s : ℂ) * ((∫ u in (0 : ℝ)..1,
              Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ)))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))))) =
            ((a : ℂ))⁻¹ * (Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) -
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) := by
          intro s
          have h1 := hinner s
          calc _ = ((Complex.I * (ξ : ℂ)) * ((s : ℂ) * ∫ u in (0 : ℝ)..1,
                Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ))))) *
                Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) := by ring
            _ = ((Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) - 1) / (a : ℂ)) *
                Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) := by rw [h1]
            _ = _ := by ring
        simp_rw [hrew, intervalIntegral.integral_const_mul]
        have hi1 : IntervalIntegrable (fun s : ℝ ↦
            Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) volume 0 1 :=
          (by fun_prop : Continuous _).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun s : ℝ ↦
            Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) volume 0 1 :=
          (by fun_prop : Continuous _).intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub hi1 hi2]
        ring
      rw [hL]
      have hfirst := integral_exp_first ξ a b
      rw [expDiv1, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hab)] at hfirst
      have hsecond : (Complex.I * (ξ : ℂ)) * ∫ s in (0 : ℝ)..1,
          Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) =
          (Complex.exp (Complex.I * ((ξ : ℂ) * (b : ℂ))) - 1) / (b : ℂ) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (b : ℂ)))) (1 : ℝ)
          (a := 0) (b := 1)
        simp only [sub_zero, sub_self, Complex.ofReal_sub, Complex.ofReal_one] at hsub
        rw [hsub]
        have hb0 := expQuot0_eq_integral ξ b
        rw [expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hb)] at hb0
        exact hb0.symm
      rw [hfirst, hsecond]
      simp only [expDiv2, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hab),
        expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ha),
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hb)]
      have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      have habc : ((a : ℂ) - (b : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      field_simp [hac, hbc, habc]
      ring
  have hcont_L : Continuous L := by
    let innerInt : ℝ × ℝ → ℂ := fun p ↦
      ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * ((u : ℂ) * ((p.2 : ℂ) * (ξ : ℂ)) * (p.1 : ℂ)))
    have hcont_inner : Continuous innerInt := by
      have hc_u : Continuous (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) ↦
          Complex.exp (Complex.I * ((u : ℂ) * ((p.2 : ℂ) * (ξ : ℂ)) * (p.1 : ℂ)))) := by
        refine Complex.continuous_exp.comp (continuous_const.mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul
            ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
              continuous_const)).mul
            (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc_u 0 1
    have hc_s : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
        (s : ℂ) * (innerInt (p.1, s) *
          Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (p.2 : ℂ))))) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ innerInt (q.1.1, q.2)) :=
        hcont_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          Complex.exp (Complex.I * ((1 - (q.2 : ℂ)) * (ξ : ℂ) * (q.1.2 : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const).mul
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst))))
      exact (Complex.continuous_ofReal.comp continuous_snd).mul (h1.mul h2)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_s 0 1)
  let seq : ℕ → ℝ × ℝ := fun k ↦ (x + ((k : ℝ) + 1)⁻¹, y + 2 * ((k : ℝ) + 1)⁻¹)
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_lim : Tendsto seq atTop (𝓝 (x, y)) :=
    (by simpa using tendsto_const_nhds.add hinv : Tendsto (fun k : ℕ ↦ x + ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 x)).prodMk_nhds
      (by simpa using tendsto_const_nhds.add (hinv.const_mul 2))
  have hev : ∀ᶠ (k : ℕ) in atTop, L (seq k) = expDiv2 ξ (seq k).1 (seq k).2 := by
    have hne1 : ∀ᶠ (k : ℕ) in atTop, x + ((k : ℝ) + 1)⁻¹ ≠ 0 := by
      by_cases hx : x = 0
      · subst hx; exact Filter.Eventually.of_forall fun k ↦ by positivity
      · exact (tendsto_const_nhds.add hinv).eventually_ne (by simpa using hx)
    have hne2 : ∀ᶠ (k : ℕ) in atTop, y + 2 * ((k : ℝ) + 1)⁻¹ ≠ 0 := by
      by_cases hy : y = 0
      · subst hy; exact Filter.Eventually.of_forall fun k ↦ by positivity
      · exact (tendsto_const_nhds.add (hinv.const_mul 2)).eventually_ne (by simpa using hy)
    have hne3 : ∀ᶠ (k : ℕ) in atTop, x + ((k : ℝ) + 1)⁻¹ ≠ y + 2 * ((k : ℝ) + 1)⁻¹ := by
      by_cases hxy : x = y
      · subst hxy
        refine Filter.Eventually.of_forall fun k heq ↦ ?_
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
      · have hdiff : Tendsto (fun k : ℕ ↦ (x + ((k : ℝ) + 1)⁻¹) - (y + 2 * ((k : ℝ) + 1)⁻¹))
            atTop (𝓝 (x - y)) := by
          simpa using (tendsto_const_nhds.add hinv).sub (tendsto_const_nhds.add (hinv.const_mul 2))
        filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hxy)] with k hk heq
        exact hk (sub_eq_zero.mpr heq)
    filter_upwards [hne1, hne2, hne3] with k h1 h2 h3
    exact hgen _ _ h1 h2 h3
  have hlim1 : Tendsto (fun k ↦ L (seq k)) atTop (𝓝 (L (x, y))) :=
    (hcont_L.tendsto (x, y)).comp hseq_lim
  have hlim2 : Tendsto (fun k ↦ expDiv2 ξ (seq k).1 (seq k).2) atTop (𝓝 (expDiv2 ξ x y)) :=
    ((continuous_expDiv2 ξ).tendsto (x, y)).comp hseq_lim
  exact tendsto_nhds_unique hlim1 (hlim2.congr' (hev.mono fun _ h ↦ h.symm))

end ScalarExpDividedDiff

end Matrix
