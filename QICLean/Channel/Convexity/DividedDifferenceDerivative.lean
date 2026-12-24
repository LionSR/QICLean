/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Channel.Convexity.OperatorConvexJensen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import QICLean.Channel.Convexity.DuhamelExponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Channel.Convexity.FourierDividedDiff
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Loewner matrix positivity and Kraus's theorem

This file proves the finite-dimensional matrix-calculus theorems needed for the Krein--Milman
proof of Loewner's theorem:

1. Positivity of all finite Loewner divided-difference matrices of a `C^4` function on an open
   convex set implies operator monotonicity
   (`Matrix.isOperatorMonotoneOn_of_loewnerMatrix_posSemidef`), proved via first-order Duhamel
   differentiation and the Schur product theorem (`Matrix.PosSemidef.hadamard`).
2. Kraus's theorem (`Matrix.isOperatorMonotoneOn_div_of_isOperatorConvexOn`): for a `C^5`
   operator-convex function `f` on an open convex set `I ∋ 0` with `f 0 = 0`, the divided
   difference `x ↦ dividedDiff f x 0` is operator monotone on `I`, proved via second-order even
   Duhamel differentiation on a star-graph perturbation.

## Main results

* `Matrix.posSemidef_of_tendsto`: closedness of the positive semidefinite cone under limits.
* `Matrix.isOperatorMonotoneOn_of_loewnerMatrix_posSemidef`: Loewner matrix positivity implies
  operator monotonicity for `C^4` functions.
* `Matrix.isOperatorMonotoneOn_div_of_isOperatorConvexOn`: Kraus's theorem for `C^5`
  operator-convex functions vanishing at `0`.

## References

* K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. 38 (1934), 177–216.
* F. Kraus, *Über konvexe Matrixfunktionen*, Math. Z. 41 (1936), 18–42.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Chapter V.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric NormedSpace Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Closedness of the positive semidefinite cone and spectral bounds -/

section SpectralBounds

/-- The limit of positive semidefinite matrices along a nontrivial filter is positive
semidefinite. -/
theorem posSemidef_of_tendsto {ι : Type*} [Finite ι] {α : Type*}
    {l : Filter α} [l.NeBot] {M : α → Matrix ι ι ℂ} {L : Matrix ι ι ℂ}
    (hlim : Tendsto M l (𝓝 L)) (hpsd : ∀ᶠ a in l, (M a).PosSemidef) : L.PosSemidef := by
  have := Fintype.ofFinite ι
  classical
  have hcont_ct : Continuous (fun X : Matrix ι ι ℂ ↦ Xᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  have hL_herm : L.IsHermitian := by
    have hconj : Tendsto (fun a ↦ (M a)ᴴ) l (𝓝 Lᴴ) := (hcont_ct.tendsto L).comp hlim
    have heq : ∀ᶠ a in l, (M a)ᴴ = M a := hpsd.mono fun _ h ↦ h.isHermitian.eq
    exact tendsto_nhds_unique (hconj.congr' heq) hlim
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hL_herm, fun v ↦ ?_⟩
  have hqf : Tendsto (fun a ↦ star v ⬝ᵥ M a *ᵥ v) l (𝓝 (star v ⬝ᵥ L *ᵥ v)) := by
    have hcont : Continuous (fun X : Matrix ι ι ℂ ↦ star v ⬝ᵥ X *ᵥ v) := by
      change Continuous (fun X : Matrix ι ι ℂ ↦ ∑ i, star (v i) * ∑ j, X i j * v j)
      fun_prop
    exact (hcont.tendsto L).comp hlim
  have hre_lim : Tendsto (fun a ↦ (star v ⬝ᵥ M a *ᵥ v).re) l (𝓝 (star v ⬝ᵥ L *ᵥ v).re) :=
    (Complex.continuous_re.tendsto _).comp hqf
  have hre_nonneg : 0 ≤ (star v ⬝ᵥ L *ᵥ v).re :=
    ge_of_tendsto hre_lim (hpsd.mono fun a ha ↦ by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ha).2 v
      exact (Complex.nonneg_iff.mp h0).1)
  have him : (star v ⬝ᵥ L *ᵥ v).im = 0 := by
    have hc : star (star v ⬝ᵥ L *ᵥ v) = star v ⬝ᵥ L *ᵥ v := by
      calc star (star v ⬝ᵥ L *ᵥ v) = star (L *ᵥ v) ⬝ᵥ v := (star_dotProduct (L *ᵥ v) v).symm
        _ = (star v ᵥ* Lᴴ) ⬝ᵥ v := by rw [star_mulVec]
        _ = star v ⬝ᵥ L *ᵥ v := by rw [hL_herm.eq, dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp hc
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him.symm⟩

private theorem spectrum_subset_Icc_of_bounds {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {a b : ℝ}
    (ha : algebraMap ℝ (Matrix m m ℂ) a ≤ A) (hb : A ≤ algebraMap ℝ (Matrix m m ℂ) b) :
    spectrum ℝ A ⊆ Set.Icc a b := fun x hx ↦
  ⟨(algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mp ha x hx,
    (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mp hb x hx⟩

private theorem ofReal_smul_eq_real_smul {m : Type*} (t : ℝ) (H : Matrix m m ℂ) :
    (t : ℂ) • H = t • H := by
  ext i j; simp [Complex.real_smul]

/-- A nonempty compact subset of a convex set `I ⊆ ℝ` lies in a closed interval contained
in `I`. -/
private theorem exists_Icc_subset_of_isCompact {I s : Set ℝ} (hI : Convex ℝ I) (hs : IsCompact s)
    (hne : s.Nonempty) (hsI : s ⊆ I) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ I ∧ s ⊆ Set.Icc a b :=
  have hsub : s ⊆ Set.Icc (sInf s) (sSup s) := fun _ hx ↦
    ⟨csInf_le hs.bddBelow hx, le_csSup hs.bddAbove hx⟩
  ⟨sInf s, sSup s, Set.nonempty_Icc.mp (hne.mono hsub),
    hI.ordConnected.out (hsI (hs.sInf_mem hne)) (hsI (hs.sSup_mem hne)), hsub⟩

/-- If `f` has the Fourier representation `f x = ∑ₖ cₖ e^{ikωx}` on `[a, b]` and the spectrum of `A`
lies in `[a, b]`, then `f(A) = ∑ₖ cₖ e^{ikωA}`. -/
private theorem cfc_eq_tsum_of_spectrum_subset {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} {ω a b : ℝ} {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2))
    (hrep : ∀ x ∈ Set.Icc a b, (f x : ℂ) = ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * x)))
    (hsp : spectrum ℝ A ⊆ Set.Icc a b) :
    cfc f A = ∑' k : ℤ, c k • hermitianUnitaryPath A (k * ω) :=
  cfc_eq_tsum_hermitianUnitaryPath hA (Summable.of_norm (summable_norm_of_summable_mul_sq hc))
    fun i ↦ hrep _ (hsp (hA.eigenvalues_mem_spectrum_real i))

/-- If `∑ₖ |cₖ| k² < ∞`, then the matrix Fourier series `∑ₖ cₖ e^{ikωA}` converges absolutely. -/
private theorem summable_smul_hermitianUnitaryPath {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (ω : ℝ) {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2)) :
    Summable (fun k : ℤ ↦ c k • hermitianUnitaryPath A (k * ω)) :=
  Summable.of_norm_bounded (summable_norm_of_summable_mul_sq hc) fun k ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_hermitianUnitaryPath_le_one hA _)

end SpectralBounds

/-! ### Loewner matrix positivity implies operator monotonicity -/

section LoewnerPositivity

/-- If `F : ℝ → M_m(ℂ)` is differentiable with positive semidefinite derivative on `[0, 1]`, and
`F 0` and `F 1` are Hermitian, then `F 0 ≤ F 1`. -/
private theorem le_of_forall_hasDerivAt_posSemidef {m : Type*} [Finite m]
    {F F' : ℝ → Matrix m m ℂ} (hF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F' t).PosSemidef)
    (h0 : (F 0).IsHermitian) (h1 : (F 1).IsHermitian) : F 0 ≤ F 1 := by
  have := Fintype.ofFinite m
  classical
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨h1.sub h0, fun v ↦ ?_⟩
  let qf : Matrix m m ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (star v ⬝ᵥ X *ᵥ v).re
        map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r X ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  let φ : ℝ → ℝ := fun t ↦ qf (F t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (qf (F' t)) t := fun t ↦
    qf.hasFDerivAt.comp_hasDerivAt t (hF t)
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hφ_deriv t).deriv]
    exact (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF' t (interior_subset ht))).2 v)).1
  have hle : φ 0 ≤ φ 1 := hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hre : (star v ⬝ᵥ (F 1 - F 0) *ᵥ v).re = φ 1 - φ 0 := map_sub qf (F 1) (F 0)
  exact Complex.nonneg_iff.mpr
    ⟨by linarith, ((h1.sub h0).im_star_dotProduct_mulVec_self v).symm⟩

/-- The Duhamel integral `iξ ∫₀¹ e^{isξA} H e^{i(1-s)ξA} ds`, the derivative of
`t ↦ e^{iξ(A + tH)}` at `t = 0`. -/
private noncomputable def duhamelFirst {m : Type*} [Fintype m] [DecidableEq m]
    (A H : Matrix m m ℂ) (ξ : ℝ) : Matrix m m ℂ :=
  (Complex.I * ξ) • ∫ s in (0 : ℝ)..1,
    hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)

/-- Each term of the Duhamel series satisfies `‖cₖ D(kω)‖ ≤ |cₖ| |k| ω ‖H‖`, where `D(ξ)` is the
Duhamel integral at frequency `ξ`. -/
private theorem norm_smul_duhamelFirst_le {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (H : Matrix m m ℂ) {ω : ℝ} (hω : 0 < ω)
    (c : ℂ) (k : ℤ) :
    ‖c • duhamelFirst A H (k * ω)‖ ≤ ‖c‖ * (|(k : ℝ)| * ω * ‖H‖) := by
  have hbd := norm_duhamel_deriv_le hA (H := H) (k * ω)
  rw [abs_mul, abs_of_pos hω] at hbd
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hbd (norm_nonneg c)

/-- Termwise differentiation of a Fourier series along a line of Hermitian matrices:
`d/dt ∑ₖ cₖ e^{ikω(A + tH)}` is the sum of the Duhamel integrals weighted by `cₖ`. -/
private theorem hasDerivAt_tsum_smul_hermitianUnitaryPath {m : Type*} [Fintype m] [DecidableEq m]
    {A H : Matrix m m ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) {ω : ℝ} (hω : 0 < ω)
    {c : ℤ → ℂ} (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∑' k : ℤ, c k • hermitianUnitaryPath (A + (r : ℂ) • H) (k * ω))
      (∑' k : ℤ, c k • duhamelFirst (A + (t : ℂ) • H) H (k * ω)) t := by
  have hAr : ∀ r : ℝ, (A + (r : ℂ) • H).IsHermitian := fun r ↦
    hA.add (hH.smul (Complex.conj_ofReal r))
  exact hasDerivAt_tsum (y₀ := (0 : ℝ))
    (u := fun k : ℤ ↦ ‖c k‖ * (|(k : ℝ)| * ω * ‖H‖))
    (by simpa only [mul_assoc] using
      ((summable_norm_mul_abs_of_summable_mul_sq hc).mul_right ω).mul_right ‖H‖)
    (fun k r ↦ (hasDerivAt_hermitianUnitaryPath_add_smul A H (k * ω) r).const_smul (c k))
    (fun k r ↦ norm_smul_duhamelFirst_le (hAr r) H hω (c k) k)
    (summable_smul_hermitianUnitaryPath (hAr 0) ω hc) t

/-- In an eigenbasis of `A` with eigenvalues `μ`, the Duhamel integral is the Hadamard product of
the matrix of divided differences of `x ↦ e^{iξx}` at the `μ i` with the direction `H`. -/
private theorem conjTranspose_mul_duhamelFirst_mul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (H : Matrix m m ℂ) (ξ : ℝ) :
    (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ * duhamelFirst A H ξ *
        (hA.eigenvectorUnitary : Matrix m m ℂ) =
      Matrix.of (fun i j ↦ expDiv1 ξ (hA.eigenvalues i) (hA.eigenvalues j)) ⊙
        ((hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ * H *
          (hA.eigenvectorUnitary : Matrix m m ℂ)) := by
  let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  let μ : m → ℝ := hA.eigenvalues
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  ext i j
  let Φ : Matrix m m ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (Uᴴ * X * U) i j
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        map_smul' := fun r X ↦ by simp }
  have hint : IntervalIntegrable (fun s : ℝ ↦
      hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)) volume 0 1 :=
    ((((continuous_hermitianUnitaryPath A).comp (by fun_prop)).mul continuous_const).mul
      ((continuous_hermitianUnitaryPath A).comp (by fun_prop))).intervalIntegrable 0 1
  have hentry : ∀ s : ℝ, Φ (hermitianUnitaryPath A (s * ξ) * H *
      hermitianUnitaryPath A ((1 - s) * ξ)) =
      (Complex.exp (Complex.I * (s * ξ * μ i)) *
        Complex.exp (Complex.I * ((1 - s) * ξ * μ j))) * (Uᴴ * H * U) i j := by
    intro s
    let D : ℝ → Matrix m m ℂ := fun r ↦
      diagonal (fun l ↦ Complex.exp (Complex.I * ((r : ℂ) * (μ l : ℂ))))
    have hD : ∀ r : ℝ, hermitianUnitaryPath A r = U * D r * Uᴴ :=
      hermitianUnitaryPath_eq_spectral hA
    have hsimp : Uᴴ * (hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)) *
        U = D (s * ξ) * (Uᴴ * H * U) * D ((1 - s) * ξ) := by
      rw [hD, hD]
      calc Uᴴ * ((U * D (s * ξ) * Uᴴ) * H * (U * D ((1 - s) * ξ) * Uᴴ)) * U
          = (Uᴴ * U) * D (s * ξ) * (Uᴴ * H * U) * D ((1 - s) * ξ) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    change (Uᴴ * (hermitianUnitaryPath A (s * ξ) * H * hermitianUnitaryPath A ((1 - s) * ξ)) *
      U) i j = _
    rw [hsimp]
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    push_cast; ring
  change Φ (duhamelFirst A H ξ) = expDiv1 ξ (μ i) (μ j) * (Uᴴ * H * U) i j
  rw [duhamelFirst, map_smul, ← Φ.intervalIntegral_comp_comm hint]
  simp_rw [hentry, intervalIntegral.integral_mul_const, smul_eq_mul]
  rw [← mul_assoc, integral_exp_first]

/-- If `g x = ∑ₖ cₖ e^{ikωx}` on `[a, b]`, the spectrum of `A` lies in `(a, b)` and the Loewner
matrix of `g` at the eigenvalues of `A` is positive semidefinite, then the derivative of `g(A + tH)`
at `t = 0` in a positive semidefinite direction `H` is positive semidefinite, by the Schur product
theorem. -/
private theorem posSemidef_tsum_smul_duhamelFirst {m : Type*} [Fintype m] [DecidableEq m]
    {A H : Matrix m m ℂ} (hA : A.IsHermitian) (hH : H.PosSemidef) {g : ℝ → ℝ} {ω a b : ℝ}
    {c : ℤ → ℂ} (hω : 0 < ω) (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2))
    (hrep : ∀ x ∈ Set.Icc a b, (g x : ℂ) = ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * x)))
    (hsp : spectrum ℝ A ⊆ Set.Ioo a b)
    (hloew : (Matrix.of fun i j : m ↦
      (dividedDiff g (hA.eigenvalues i) (hA.eigenvalues j) : ℂ)).PosSemidef) :
    (∑' k : ℤ, c k • duhamelFirst A H (k * ω)).PosSemidef := by
  let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  have hsumm : Summable (fun k : ℤ ↦ c k • duhamelFirst A H (k * ω)) :=
    Summable.of_norm_bounded (g := fun k : ℤ ↦ ‖c k‖ * (|(k : ℝ)| * ω * ‖H‖))
      (by simpa only [mul_assoc] using
        ((summable_norm_mul_abs_of_summable_mul_sq hc).mul_right ω).mul_right ‖H‖)
      fun k ↦ norm_smul_duhamelFirst_le hA H hω (c k) k
  have hconj : Uᴴ * (∑' k : ℤ, c k • duhamelFirst A H (k * ω)) * U =
      Matrix.of (fun i j : m ↦ (dividedDiff g (hA.eigenvalues i) (hA.eigenvalues j) : ℂ)) ⊙
        (Uᴴ * H * U) := by
    ext i j
    let Φ : Matrix m m ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ (Uᴴ * X * U) i j
          map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
          map_smul' := fun r X ↦ by simp }
    have hterm : ∀ k : ℤ, Φ (c k • duhamelFirst A H (k * ω)) =
        c k * expDiv1 (k * ω) (hA.eigenvalues i) (hA.eigenvalues j) * (Uᴴ * H * U) i j := by
      intro k
      rw [map_smul, smul_eq_mul, mul_assoc]
      exact congrArg (c k * ·) (congrFun (congrFun
        (conjTranspose_mul_duhamelFirst_mul hA H (k * ω)) i) j)
    change Φ (∑' k : ℤ, c k • duhamelFirst A H (k * ω)) = _
    rw [Φ.map_tsum hsumm, tsum_congr hterm, tsum_mul_right,
      tsum_expDiv1_eq_dividedDiff hω hc hrep (hsp (hA.eigenvalues_mem_spectrum_real i))
        (hsp (hA.eigenvalues_mem_spectrum_real j))]
    simp
  have hU : IsUnit U := (Unitary.toUnits hA.eigenvectorUnitary).isUnit
  rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hU, star_eq_conjTranspose, hconj]
  exact hloew.hadamard (hH.conjTranspose_mul_mul_same U)

/-- If `g` is `C^4` on an open convex set `I ⊆ ℝ` and every finite Loewner matrix
`(dividedDiff g (lam i) (lam j))` for points in `I` is positive semidefinite, then `g` is
operator monotone on `I`. -/
theorem isOperatorMonotoneOn_of_loewnerMatrix_posSemidef {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 4 g I)
    (hloew : ∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, lam i ∈ I) →
      (Matrix.of fun i j : Fin n ↦ (dividedDiff g (lam i) (lam j) : ℂ)).PosSemidef) :
    IsOperatorMonotoneOn I g := by
  intro m A B hA hB hspecA hspecB hAB
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (Subsingleton.elim _ _).le
  obtain ⟨a, b, hab, hIcc_sub, hsub⟩ := exists_Icc_subset_of_isCompact hI_conv
    (A.finite_real_spectrum.union B.finite_real_spectrum).isCompact
    ⟨_, Or.inl (hA.eigenvalues_mem_spectrum_real ⟨0, hm⟩)⟩ (Set.union_subset hspecA hspecB)
  have hspecA_lo : algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) a ≤ A :=
    (algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr fun x hx ↦ (hsub (Or.inl hx)).1
  have hspecB_hi : B ≤ algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) b :=
    (le_algebraMap_iff_spectrum_le hB.isSelfAdjoint).mpr fun x hx ↦ (hsub (Or.inr hx)).2
  obtain ⟨δ, hδ, hpad⟩ := exists_pad_Icc_subset_open hI_open hab hIcc_sub
  obtain ⟨ω, c, hω, hc, hrep⟩ := exists_fourier_rep_of_contDiffOn hI_open hg
    (by linarith : a - 2 * δ ≤ b + 2 * δ) hpad
  let H : Matrix (Fin m) (Fin m) ℂ := B - A
  have hH_psd : H.PosSemidef := Matrix.le_iff.mp hAB
  have hH : H.IsHermitian := hH_psd.isHermitian
  let C : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ A + (t : ℂ) • H
  have hC : ∀ t, (C t).IsHermitian := fun t ↦ hA.add (hH.smul (Complex.conj_ofReal t))
  let F : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦
    ∑' k : ℤ, c k • hermitianUnitaryPath (C t) (k * ω)
  have hCt_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1, spectrum ℝ (C t) ⊆ Set.Icc a b := by
    intro t ht
    have hlo : A ≤ C t := by
      rw [Matrix.le_iff]
      have : C t - A = t • H := by rw [← ofReal_smul_eq_real_smul]; simp [C]
      rw [this]
      exact hH_psd.smul ht.1
    have hhi : C t ≤ B := by
      rw [Matrix.le_iff]
      have : B - C t = (1 - t) • H := by
        rw [← ofReal_smul_eq_real_smul]; simp [C, H, sub_smul]; abel
      rw [this]
      exact hH_psd.smul (sub_nonneg.mpr ht.2)
    exact spectrum_subset_Icc_of_bounds (hC t) (hspecA_lo.trans hlo) (hhi.trans hspecB_hi)
  have hF_eq_cfc : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = cfc g (C t) := fun t ht ↦
    (cfc_eq_tsum_of_spectrum_subset (hC t) hc hrep ((hCt_spec t ht).trans
      (Set.Icc_subset_Icc (by linarith) (by linarith)))).symm
  have h0 : F 0 = cfc g A := by
    simpa [C] using hF_eq_cfc 0 ⟨le_rfl, zero_le_one⟩
  have h1 : F 1 = cfc g B := by
    simpa [C, H] using hF_eq_cfc 1 ⟨zero_le_one, le_rfl⟩
  rw [← h0, ← h1]
  refine le_of_forall_hasDerivAt_posSemidef
    (hasDerivAt_tsum_smul_hermitianUnitaryPath hA hH hω hc) (fun t ht ↦ ?_)
    (h0 ▸ (IsSelfAdjoint.cfc (a := A) (f := g)).isHermitian)
    (h1 ▸ (IsSelfAdjoint.cfc (a := B) (f := g)).isHermitian)
  exact posSemidef_tsum_smul_duhamelFirst (hC t) hH_psd hω hc hrep
    ((hCt_spec t ht).trans (Set.Icc_subset_Ioo (by linarith) (by linarith)))
    (hloew m _ fun i ↦ hIcc_sub (hCt_spec t ht ((hC t).eigenvalues_mem_spectrum_real i)))

end LoewnerPositivity

/-! ### Kraus's theorem: operator convexity implies operator monotonicity of `dividedDiff f · 0` -/

section KrausTheorem

/-- The adjacency matrix of the star graph with centre `none` and leaves `some i`. -/
private def starGraph (n : ℕ) : Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
  Matrix.of fun o₁ o₂ ↦
    match o₁, o₂ with
    | none, some _ => 1
    | some _, none => 1
    | _, _ => 0

private theorem isHermitian_starGraph (n : ℕ) : (starGraph n).IsHermitian := by
  ext o₁ o₂
  cases o₁ <;> cases o₂ <;> simp [starGraph]

private theorem smul_le_algebraMap_abs_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (t : ℂ) • H ≤ algebraMap ℝ (Matrix ι ι ℂ) (|t| * ‖H‖) := by
  rw [ofReal_smul_eq_real_smul]
  have hH_le : H ≤ algebraMap ℝ (Matrix ι ι ℂ) ‖H‖ := hH.isSelfAdjoint.le_algebraMap_norm_self
  by_cases hts : 0 ≤ t
  · rw [abs_of_nonneg hts, Algebra.algebraMap_eq_smul_one]
    have h1 := smul_le_smul_of_nonneg_left hH_le hts
    rw [Algebra.algebraMap_eq_smul_one, smul_smul] at h1
    exact h1
  · have htn : 0 ≤ -t := by linarith
    rw [abs_of_neg (lt_of_not_ge hts), Algebra.algebraMap_eq_smul_one]
    have hneg : (-t) • (-H) ≤ (-t) • algebraMap ℝ (Matrix ι ι ℂ) ‖H‖ :=
      smul_le_smul_of_nonneg_left
        (by simpa [norm_neg] using hH.neg.isSelfAdjoint.le_algebraMap_norm_self) htn
    rw [Algebra.algebraMap_eq_smul_one, smul_neg, neg_smul, neg_neg, smul_smul] at hneg
    exact hneg

/-- If `A` and `H` are Hermitian and the spectrum of `A` lies in `[a, b]`, then the spectra of
`A + tH` and `A - tH` lie in `[a - δ, b + δ]` for all sufficiently small `t`. -/
private theorem eventually_spectrum_add_smul_subset_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) {a b δ : ℝ}
    (hsp : spectrum ℝ A ⊆ Set.Icc a b) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, spectrum ℝ (A + (t : ℂ) • H) ⊆ Set.Icc (a - δ) (b + δ) ∧
      spectrum ℝ (A + (-t : ℂ) • H) ⊆ Set.Icc (a - δ) (b + δ) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖H‖ < δ :=
    (continuous_abs.mul continuous_const).continuousAt.eventually
      (Iio_mem_nhds (by simpa using hδ))
  suffices hkey : ∀ t : ℝ, |t| * ‖H‖ < δ →
      spectrum ℝ (A + (t : ℂ) • H) ⊆ Set.Icc (a - δ) (b + δ) by
    filter_upwards [hsmall] with t ht
    exact ⟨hkey t ht, by simpa only [Complex.ofReal_neg] using hkey (-t) (by rwa [abs_neg])⟩
  intro t ht
  have hδ_le : algebraMap ℝ (Matrix ι ι ℂ) (|t| * ‖H‖) ≤ algebraMap ℝ (Matrix ι ι ℂ) δ := by
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr ht.le)
  have htH_le : (t : ℂ) • H ≤ algebraMap ℝ (Matrix ι ι ℂ) δ :=
    (smul_le_algebraMap_abs_mul_norm hH t).trans hδ_le
  have htH_ge : algebraMap ℝ (Matrix ι ι ℂ) (-δ) ≤ (t : ℂ) • H := by
    have hneg : ((-t : ℝ) : ℂ) • H ≤ algebraMap ℝ (Matrix ι ι ℂ) δ := by
      have := smul_le_algebraMap_abs_mul_norm hH (-t)
      rw [abs_neg] at this
      exact this.trans hδ_le
    rw [map_neg]
    simpa [Complex.ofReal_neg, neg_smul] using neg_le_neg hneg
  refine spectrum_subset_Icc_of_bounds (hA.add (hH.smul (Complex.conj_ofReal t))) ?_ ?_
  · rw [map_sub, sub_eq_add_neg, ← map_neg]
    exact add_le_add ((algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr
      fun x hx ↦ (hsp hx).1) htH_ge
  · rw [map_add]
    exact add_le_add ((le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mpr
      fun x hx ↦ (hsp hx).2) htH_le

/-- Midpoint form of operator convexity: `f(X) + f(Y) - 2 f(M) ≥ 0` for `M = (X + Y) / 2`. -/
private theorem posSemidef_cfc_add_cfc_sub_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorConvexOn I f) {X Y M : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hspX : spectrum ℝ X ⊆ I)
    (hspY : spectrum ℝ Y ⊆ I) (hM : (2⁻¹ : ℝ) • X + (1 - (2⁻¹ : ℝ)) • Y = M) :
    (cfc f X + cfc f Y - 2 • cfc f M).PosSemidef := by
  have hconv := hf.apply hX hY hspX hspY (t := 2⁻¹) ⟨by norm_num, by norm_num⟩
  rw [hM] at hconv
  have hsc := smul_le_smul_of_nonneg_left hconv (by norm_num : (0 : ℝ) ≤ 2)
  rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num,
    show (2 : ℝ) * (1 - 2⁻¹) = 1 by norm_num, one_smul, one_smul, two_smul] at hsc
  rw [two_smul]
  exact Matrix.le_iff.mp hsc

/-- The iterated Duhamel integral
`2(iξ)² ∫₀¹ s (∫₀¹ e^{iusξA} H e^{i(1-u)sξA} du) H e^{i(1-s)ξA} ds`, the second derivative of
`t ↦ e^{iξ(A + tH)}` at `t = 0`. -/
private noncomputable def duhamelSecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A H : Matrix ι ι ℂ) (ξ : ℝ) : Matrix ι ι ℂ :=
  ((2 : ℂ) * (Complex.I * ξ) ^ 2) • ∫ s in (0 : ℝ)..1,
    (s : ℂ) • ((∫ u in (0 : ℝ)..1,
      hermitianUnitaryPath A (u * (s * ξ)) * H *
        hermitianUnitaryPath A ((1 - u) * (s * ξ))) * H *
      hermitianUnitaryPath A ((1 - s) * ξ))

/-- The second difference quotient of `t ↦ c e^{ikω(A + tH)}` at `t = 0` has norm at most
`|c| k² ω² ‖H‖²`, uniformly in the step `t ≠ 0`. -/
private theorem norm_smul_second_even_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) (ω : ℝ) (c : ℂ) (k : ℤ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖c • ((t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω) +
      hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω) - 2 • hermitianUnitaryPath A (k * ω)))‖ ≤
      ‖c‖ * (k : ℝ) ^ 2 * (ω ^ 2 * ‖H‖ ^ 2) := by
  rw [norm_smul]
  calc _ ≤ ‖c‖ * ((k * ω : ℝ) ^ 2 * ‖H‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_duhamel_second_even_le hA hH t (k * ω) ht) (norm_nonneg _)
    _ = _ := by ring

/-- If `∑ₖ |cₖ| k² < ∞`, then the series of the iterated Duhamel integrals weighted by `cₖ`
converges absolutely. -/
private theorem summable_smul_duhamelSecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) (ω : ℝ) {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2)) :
    Summable (fun k : ℤ ↦ c k • duhamelSecond A H (k * ω)) := by
  refine Summable.of_norm_bounded (hc.mul_right (ω ^ 2 * ‖H‖ ^ 2)) fun k ↦ ?_
  refine le_of_tendsto ((tendsto_duhamel_second_even A H (k * ω)).const_smul (c k)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_smul_second_even_le hA hH ω (c k) k ht

/-- If `f x = ∑ₖ cₖ e^{ikωx}` on `[a, b]` and the spectra of `A ± tH` lie in `[a, b]` for small
`t`, then the second difference quotient `(f(A + tH) + f(A - tH) - 2 f(A)) / t²` tends to the sum of
the iterated Duhamel integrals weighted by `cₖ` as `t → 0`. -/
private theorem tendsto_cfc_second_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) {f : ℝ → ℝ} {ω a b : ℝ}
    {c : ℤ → ℂ} (hc : Summable (fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2))
    (hrep : ∀ x ∈ Set.Icc a b, (f x : ℂ) = ∑' k : ℤ, c k * Complex.exp (Complex.I * (k * ω * x)))
    (hsp : ∀ᶠ t : ℝ in 𝓝 0, spectrum ℝ (A + (t : ℂ) • H) ⊆ Set.Icc a b ∧
      spectrum ℝ (A + (-t : ℂ) • H) ⊆ Set.Icc a b) :
    Tendsto (fun t : ℝ ↦
        (t ^ 2)⁻¹ • (cfc f (A + (t : ℂ) • H) + cfc f (A + (-t : ℂ) • H) - 2 • cfc f A))
      (𝓝[≠] 0) (𝓝 (∑' k : ℤ, c k • duhamelSecond A H (k * ω))) := by
  have hser_lim : Tendsto (fun t : ℝ ↦ ∑' k : ℤ, c k • ((t ^ 2)⁻¹ •
      (hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω) +
        hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω) - 2 • hermitianUnitaryPath A (k * ω))))
      (𝓝[≠] 0) (𝓝 (∑' k : ℤ, c k • duhamelSecond A H (k * ω))) := by
    refine tendsto_tsum_of_dominated_convergence (hc.mul_right (ω ^ 2 * ‖H‖ ^ 2))
      (fun k ↦ (tendsto_duhamel_second_even A H (k * ω)).const_smul (c k)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht k
    exact norm_smul_second_even_le hA hH ω (c k) k ht
  refine hser_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hsp] with t ⟨htp, htm⟩
  have hp : (A + (t : ℂ) • H).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
  have hm : (A + (-t : ℂ) • H).IsHermitian :=
    hA.add (hH.smul (IsSelfAdjoint.neg (Complex.conj_ofReal t)))
  have hsp1 := summable_smul_hermitianUnitaryPath hp ω hc
  have hsp2 := summable_smul_hermitianUnitaryPath hm ω hc
  have hsp3 := summable_smul_hermitianUnitaryPath hA ω hc
  have h0 : spectrum ℝ A ⊆ Set.Icc a b := by simpa using hsp.self_of_nhds.1
  rw [cfc_eq_tsum_of_spectrum_subset hp hc hrep htp, cfc_eq_tsum_of_spectrum_subset hm hc hrep htm,
    cfc_eq_tsum_of_spectrum_subset hA hc hrep h0, ← hsp1.tsum_add hsp2,
    ← hsp3.tsum_const_smul 2, ← (hsp1.add hsp2).tsum_sub (hsp3.const_smul 2),
    ← ((hsp1.add hsp2).sub (hsp3.const_smul 2)).tsum_const_smul ((t ^ 2)⁻¹)]
  refine tsum_congr fun k ↦ ?_
  simp only [smul_sub, smul_add, smul_comm ((t ^ 2)⁻¹ : ℝ) (c k), smul_comm (2 : ℕ) (c k)]

/-- The exponential path of a real diagonal matrix is `e^{ir diag(x)} = diag(e^{irx})`. -/
private theorem hermitianUnitaryPath_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (r : ℝ) :
    hermitianUnitaryPath (diagonal (fun o ↦ (x o : ℂ))) r =
      diagonal (fun o ↦ Complex.exp (Complex.I * (r * x o))) := by
  have hcomm : r • (Complex.I • diagonal (fun o ↦ (x o : ℂ))) =
      diagonal (fun o ↦ Complex.I * ((r : ℂ) * (x o : ℂ))) := by
    ext o₁ o₂; by_cases h : o₁ = o₂ <;> simp [h, Complex.real_smul]; ring
  rw [hermitianUnitaryPath, hcomm, Matrix.exp_diagonal]
  congr 1; ext o
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : ι ↦ ℂ) o) (continuous_apply o) _

/-- For `A = diag(0, λ₁, …, λₙ)`, with `0` at the centre of the star graph, the `(i, j)` entry,
between two leaves, of the iterated Duhamel integral in the direction of the star graph is twice
the second divided difference of `x ↦ e^{iξx}` at `(λᵢ, λⱼ, 0)`: the only path of length two between
two leaves passes through the centre. -/
private theorem duhamelSecond_starGraph_apply {n : ℕ} (lam : Fin n → ℝ) (ξ : ℝ) (i j : Fin n) :
    duhamelSecond (diagonal fun o ↦ ((Option.elim' 0 lam o : ℝ) : ℂ)) (starGraph n) ξ
      (some i) (some j) = 2 * expDiv2 ξ (lam i) (lam j) := by
  let A : Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
    diagonal fun o ↦ ((Option.elim' 0 lam o : ℝ) : ℂ)
  let H := starGraph n
  let entry : Option (Fin n) → Option (Fin n) →
      Matrix (Option (Fin n)) (Option (Fin n)) ℂ →L[ℂ] ℂ := fun o₁ o₂ ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X o₁ o₂
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hpath : ∀ r : ℝ, hermitianUnitaryPath A r =
      diagonal (fun o ↦ Complex.exp (Complex.I * (r * (Option.elim' 0 lam o : ℝ)))) :=
    hermitianUnitaryPath_diagonal (Option.elim' 0 lam)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ hermitianUnitaryPath A (p.2 * (p.1 * ξ)) * H *
      hermitianUnitaryPath A ((1 - p.2) * (p.1 * ξ))) :=
    (((continuous_hermitianUnitaryPath A).comp (by fun_prop)).mul continuous_const).mul
      ((continuous_hermitianUnitaryPath A).comp (by fun_prop))
  have hcont_s : Continuous (fun s : ℝ ↦ (s : ℂ) • ((∫ u in (0 : ℝ)..1,
      hermitianUnitaryPath A (u * (s * ξ)) * H * hermitianUnitaryPath A ((1 - u) * (s * ξ))) *
        H * hermitianUnitaryPath A ((1 - s) * ξ))) :=
    Complex.continuous_ofReal.smul
      (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hcont 0 1).mul continuous_const).mul
        ((continuous_hermitianUnitaryPath A).comp (by fun_prop)))
  have hs_entry : ∀ s : ℝ, entry (some i) (some j) ((s : ℂ) • ((∫ u in (0 : ℝ)..1,
      hermitianUnitaryPath A (u * (s * ξ)) * H * hermitianUnitaryPath A ((1 - u) * (s * ξ))) *
        H * hermitianUnitaryPath A ((1 - s) * ξ))) =
      (s : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * (s * ξ) * lam i))) *
        Complex.exp (Complex.I * ((1 - s) * ξ * lam j))) := by
    intro s
    have hstep1 : ∀ X : Matrix (Option (Fin n)) (Option (Fin n)) ℂ,
        (X * H * hermitianUnitaryPath A ((1 - s) * ξ)) (some i) (some j) =
        X (some i) none * Complex.exp (Complex.I * ((1 - s) * ξ * lam j)) := by
      intro X
      rw [hpath, Matrix.mul_diagonal, Matrix.mul_apply, Fintype.sum_option]
      simp [H, starGraph]
    have hstep2 : ∀ u : ℝ, entry (some i) none (hermitianUnitaryPath A (u * (s * ξ)) * H *
        hermitianUnitaryPath A ((1 - u) * (s * ξ))) =
        Complex.exp (Complex.I * (u * (s * ξ) * lam i)) := by
      intro u
      change (hermitianUnitaryPath A (u * (s * ξ)) * H *
        hermitianUnitaryPath A ((1 - u) * (s * ξ))) (some i) none = _
      rw [hpath, hpath, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp [H, starGraph]
    rw [map_smul, smul_eq_mul]
    refine congrArg ((s : ℂ) * ·) ((hstep1 _).trans (congrArg (· * _) ?_))
    refine ((entry (some i) none).intervalIntegral_comp_comm
      ((hcont.comp (Continuous.prodMk_right s)).intervalIntegrable (μ := volume) 0 1)).symm.trans ?_
    exact intervalIntegral.integral_congr fun u _ ↦ hstep2 u
  change entry (some i) (some j) (duhamelSecond A H ξ) = _
  rw [duhamelSecond, map_smul, ← (entry (some i) (some j)).intervalIntegral_comp_comm
    (hcont_s.intervalIntegrable 0 1), smul_eq_mul, mul_assoc]
  simp_rw [hs_entry]
  exact congrArg (2 * ·) (by simpa using integral_exp_second_diag ξ (lam i) (lam j))

/-- **Kraus's theorem:** If `f` is `C^5` and operator convex on an open convex set `I ⊆ ℝ`
containing `0` with `f 0 = 0`, then `x ↦ dividedDiff f x 0` is operator monotone on `I`. -/
theorem isOperatorMonotoneOn_div_of_isOperatorConvexOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf_smooth : ContDiffOn ℝ 5 f I)
    (hf0 : f 0 = 0) (hf_conv : IsOperatorConvexOn I f) :
    IsOperatorMonotoneOn I (fun x ↦ dividedDiff f x 0) := by
  let q : ℝ → ℝ := fun x ↦ dividedDiff f x 0
  have hq_smooth : ContDiffOn ℝ 4 q I :=
    contDiffOn_dividedDiff_zero hI_conv hI_open h0 hf_smooth hf0
  refine isOperatorMonotoneOn_of_loewnerMatrix_posSemidef hI_open hI_conv hq_smooth ?_
  intro n lam hlam
  let eig : Option (Fin n) → ℝ := Option.elim' 0 lam
  obtain ⟨a, b, hab, hIcc_sub, hsub⟩ := exists_Icc_subset_of_isCompact hI_conv
    (Set.finite_range eig).isCompact (Set.range_nonempty eig) (by
      rintro _ ⟨o, rfl⟩
      cases o with | none => exact h0 | some i => exact hlam i)
  obtain ⟨δ, hδ, hpad⟩ := exists_pad_Icc_subset_open hI_open hab hIcc_sub
  obtain ⟨ω, c, hω, hc, hrep⟩ := exists_fourier_rep_of_contDiffOn hI_open
    (hf_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5))
    (by linarith : a - 2 * δ ≤ b + 2 * δ) hpad
  let A : Matrix (Option (Fin n)) (Option (Fin n)) ℂ := diagonal (fun o ↦ (eig o : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_ofReal eig
  have hH := isHermitian_starGraph n
  have hsp := eventually_spectrum_add_smul_subset_Icc hA hH
    ((spectrum_real_diagonal_ofReal eig).trans_subset hsub) (by linarith : 0 < 2 * δ)
  have hlim_psd : (∑' k : ℤ, c k • duhamelSecond A (starGraph n) (k * ω)).PosSemidef := by
    refine posSemidef_of_tendsto (tendsto_cfc_second_even hA hH hc hrep hsp) ?_
    filter_upwards [nhdsWithin_le_nhds hsp] with t ⟨htp, htm⟩
    refine (posSemidef_cfc_add_cfc_sub_two_smul hf_conv
      (hA.add (hH.smul (Complex.conj_ofReal t)))
      (hA.add (hH.smul (IsSelfAdjoint.neg (Complex.conj_ofReal t))))
      (htp.trans hpad) (htm.trans hpad) ?_).smul (inv_nonneg.mpr (sq_nonneg t))
    ext o₁ o₂; simp [Complex.real_smul]; ring
  have hsub_eq : (∑' k : ℤ, c k • duhamelSecond A (starGraph n) (k * ω)).submatrix some some =
      (2 : ℝ) • Matrix.of fun i j : Fin n ↦ (dividedDiff q (lam i) (lam j) : ℂ) := by
    ext i j
    let evalIJ : Matrix (Option (Fin n)) (Option (Fin n)) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X (some i) (some j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hterm : ∀ k : ℤ, evalIJ (c k • duhamelSecond A (starGraph n) (k * ω)) =
        2 * (c k * expDiv2 (k * ω) (lam i) (lam j)) := fun k ↦ by
      rw [map_smul, smul_eq_mul, mul_left_comm]
      exact congrArg (c k * ·) (duhamelSecond_starGraph_apply lam (k * ω) i j)
    have hmem : ∀ o, eig o ∈ Set.Ioo (a - 2 * δ) (b + 2 * δ) := fun o ↦
      Set.Icc_subset_Ioo (by linarith) (by linarith) (hsub ⟨o, rfl⟩)
    change evalIJ (∑' k : ℤ, c k • duhamelSecond A (starGraph n) (k * ω)) =
      ((2 : ℝ) : ℂ) * (dividedDiff q (lam i) (lam j) : ℂ)
    rw [evalIJ.map_tsum (summable_smul_duhamelSecond hA hH ω hc), tsum_congr hterm, tsum_mul_left,
      tsum_expDiv2_eq_dividedDiff (x := lam i) (y := lam j) hω hc hf0 (hmem none) hrep
        (hmem (some i)) (hmem (some j))]
    simp [q]
  have hsub_psd := hlim_psd.submatrix (some : Fin n → Option (Fin n))
  rw [hsub_eq] at hsub_psd
  simpa [smul_smul] using hsub_psd.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)

end KrausTheorem

end Matrix
