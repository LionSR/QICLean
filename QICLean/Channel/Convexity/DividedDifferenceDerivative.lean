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
import QICLean.Channel.Convexity.KrausTheorem
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Loewner's matrix criterion for operator monotonicity

1. Positivity of all finite Loewner divided-difference matrices of a `C^4` function on an open
   convex set implies operator monotonicity
   (`Matrix.isOperatorMonotoneOn_of_loewnerMatrix_posSemidef`), proved via first-order Duhamel
   differentiation and the Schur product theorem (`Matrix.PosSemidef.hadamard`).
2. Kraus's theorem (`Matrix.isOperatorMonotoneOn_div_of_isOperatorConvexOn`): for a `C^5`
   operator-convex function `f` on an open convex set `I ∋ 0` with `f 0 = 0`, the divided
   difference `x ↦ dividedDiff f x 0` is operator monotone on `I`. This is a case of
   `Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff`.

## Main results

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

/-! ### Spectral bounds -/

section SpectralBounds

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

/-! ### Kraus's theorem for smooth functions -/

/-- **Kraus's theorem** for a `C^5` function; see
`Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff`, which only requires differentiability
at `0`. -/
theorem isOperatorMonotoneOn_div_of_isOperatorConvexOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf_smooth : ContDiffOn ℝ 5 f I)
    (hf0 : f 0 = 0) (hf_conv : IsOperatorConvexOn I f) :
    IsOperatorMonotoneOn I (fun x ↦ dividedDiff f x 0) :=
  hf_conv.isOperatorMonotoneOn_dividedDiff hI_open hI_conv h0
    ((hf_smooth.contDiffAt (hI_open.mem_nhds h0)).differentiableAt (by simp)) hf0

end Matrix
