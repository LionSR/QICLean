/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import QICLean.Channel.Convexity.FourierDividedDiff
public import QICLean.Channel.Convexity.OperatorConvexJensen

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

end SpectralBounds

/-! ### Loewner matrix positivity implies operator monotonicity -/

section LoewnerPositivity

set_option linter.longDeclaration false in
/-- If `g` is `C^4` on an open convex set `I ⊆ ℝ` and every finite Loewner matrix
`(dividedDiff g (lam i) (lam j))` for points in `I` is positive semidefinite, then `g` is
operator monotone on `I`. -/
theorem isOperatorMonotoneOn_of_loewnerMatrix_posSemidef {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 4 g I)
    (hloew : ∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, lam i ∈ I) →
      (Matrix.of fun i j : Fin n ↦ (dividedDiff g (lam i) (lam j) : ℂ)).PosSemidef) :
    IsOperatorMonotoneOn I g := by
  intro m A B hA hB hspecA hspecB hAB
  by_cases hm : m = 0
  · subst hm
    have : cfc g B - cfc g A = 0 := Subsingleton.elim _ _
    rw [Matrix.le_iff, this]; exact PosSemidef.zero
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let a : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty hA.eigenvalues
  let b : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty hB.eigenvalues
  obtain ⟨ia, -, hia⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  obtain ⟨ib, -, hib⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hB.eigenvalues
  have ha_mem : a ∈ I := by
    change Finset.inf' Finset.univ Finset.univ_nonempty hA.eigenvalues ∈ I
    rw [hia]; exact hspecA (hA.eigenvalues_mem_spectrum_real ia)
  have hb_mem : b ∈ I := by
    change Finset.sup' Finset.univ Finset.univ_nonempty hB.eigenvalues ∈ I
    rw [hib]; exact hspecB (hB.eigenvalues_mem_spectrum_real ib)
  have hspecA_lo : algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) a ≤ A := by
    refine (algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr fun x hx ↦ ?_
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hspecB_hi : B ≤ algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) b := by
    refine (le_algebraMap_iff_spectrum_le hB.isSelfAdjoint).mpr fun x hx ↦ ?_
    rw [hB.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.le_sup' _ (Finset.mem_univ i)
  have hab : a ≤ b := by
    have h0 := (algebraMap_le_iff_le_spectrum hB.isSelfAdjoint).mp (hspecA_lo.trans hAB)
      (hB.eigenvalues ib) (hB.eigenvalues_mem_spectrum_real ib)
    change a ≤ Finset.sup' Finset.univ Finset.univ_nonempty hB.eigenvalues
    linarith [hib]
  have hIcc_sub : Set.Icc a b ⊆ I := hI_conv.ordConnected.out ha_mem hb_mem
  obtain ⟨δ, hδ, hpad⟩ := exists_pad_Icc_subset_open hI_open hab hIcc_sub
  obtain ⟨ω, c, hω, hc, hrep⟩ := exists_fourier_rep_of_contDiffOn hI_open hg
    (by linarith : a - 2 * δ ≤ b + 2 * δ) hpad
  let H : Matrix (Fin m) (Fin m) ℂ := B - A
  have hH_psd : H.PosSemidef := Matrix.le_iff.mp hAB
  have hH : H.IsHermitian := hH_psd.isHermitian
  let C : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ A + (t : ℂ) • H
  let F : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦
    ∑' k : ℤ, c k • hermitianUnitaryPath (C t) (k * ω)
  let F' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦
    ∑' k : ℤ, c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) • ∫ s in (0 : ℝ)..1,
      hermitianUnitaryPath (C t) (s * (k * ω)) * H *
        hermitianUnitaryPath (C t) ((1 - s) * (k * ω)))
  have hc_norm := summable_norm_of_summable_mul_sq hc
  have hc_abs := summable_norm_mul_abs_of_summable_mul_sq hc
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    refine hasDerivAt_tsum (y₀ := (0 : ℝ))
      (g := fun (k : ℤ) (r : ℝ) ↦ c k • hermitianUnitaryPath (C r) (k * ω))
      (g' := fun (k : ℤ) (r : ℝ) ↦ c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) • ∫ s in (0 : ℝ)..1,
        hermitianUnitaryPath (C r) (s * (k * ω)) * H *
          hermitianUnitaryPath (C r) ((1 - s) * (k * ω))))
      (u := fun k : ℤ ↦ ‖c k‖ * (|(k : ℝ)| * ω * ‖H‖))
      (by simpa only [mul_assoc] using (hc_abs.mul_right ω).mul_right ‖H‖)
      (fun k r ↦ (hasDerivAt_hermitianUnitaryPath_add_smul A H (k * ω) r).const_smul (c k))
      (fun k r ↦ ?_) ?_ t
    · rw [norm_smul]
      have hbd := norm_duhamel_deriv_le (hA.add (hH.smul (Complex.conj_ofReal r))) (H := H) (k * ω)
      rw [abs_mul, abs_of_pos hω] at hbd
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg (c k))
    · refine Summable.of_norm_bounded hc_norm fun k ↦ ?_
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_hermitianUnitaryPath_le_one (hA.add (hH.smul (Complex.conj_ofReal 0))) _)
  have hCt_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1, spectrum ℝ (C t) ⊆ Set.Icc a b := by
    intro t ht
    have hCt_herm : (C t).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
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
    exact spectrum_subset_Icc_of_bounds hCt_herm (hspecA_lo.trans hlo) (hhi.trans hspecB_hi)
  have hF_eq_cfc : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = cfc g (C t) := by
    intro t ht
    have hCt_herm : (C t).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
    refine (cfc_eq_tsum_hermitianUnitaryPath hCt_herm (Summable.of_norm hc_norm) fun i ↦ ?_).symm
    have hi := hCt_spec t ht (hCt_herm.eigenvalues_mem_spectrum_real i)
    exact hrep _ ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hF'_psd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F' t).PosSemidef := by
    intro t ht
    have hCt_herm : (C t).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
    let U : Matrix (Fin m) (Fin m) ℂ := (hCt_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    let μ : Fin m → ℝ := hCt_herm.eigenvalues
    have hμ_mem : ∀ i, μ i ∈ Set.Icc a b := fun i ↦
      hCt_spec t ht (hCt_herm.eigenvalues_mem_spectrum_real i)
    let Htilde : Matrix (Fin m) (Fin m) ℂ := Uᴴ * H * U
    have hHtilde_psd : Htilde.PosSemidef := hH_psd.conjTranspose_mul_mul_same U
    let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ (dividedDiff g (μ i) (μ j) : ℂ)
    have hL_psd : L.PosSemidef := hloew m μ (fun i ↦ hIcc_sub (hμ_mem i))
    have hU_mul_U' : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
        hCt_herm.eigenvectorUnitary.property
    have hU'_mul_U : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem
        hCt_herm.eigenvectorUnitary.property
    have hconj_eq : Uᴴ * F' t * U = L ⊙ Htilde := by
      let Φ : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ Uᴴ * X * U
            map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun r X ↦ by simp }
      have hsumm_F' : Summable (fun k : ℤ ↦ c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω)))) := by
        refine Summable.of_norm_bounded (g := fun k : ℤ ↦ ‖c k‖ * (|(k : ℝ)| * ω * ‖H‖))
          (by simpa only [mul_assoc] using (hc_abs.mul_right ω).mul_right ‖H‖) fun k ↦ ?_
        rw [norm_smul]
        have hbd := norm_duhamel_deriv_le hCt_herm (H := H) (k * ω)
        rw [abs_mul, abs_of_pos hω] at hbd
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg (c k))
      have hΦ_term : ∀ k : ℤ, Φ (c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω)))) =
          c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U) := fun k ↦ by
        rw [map_smul, map_smul]
        congr 2
        have hint : IntervalIntegrable (fun s : ℝ ↦
            hermitianUnitaryPath (C t) (s * (k * ω)) * H *
              hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) volume 0 1 := by
          refine Continuous.intervalIntegrable ?_ 0 1
          exact (((continuous_hermitianUnitaryPath _).comp (by fun_prop)).mul continuous_const).mul
            ((continuous_hermitianUnitaryPath _).comp (by fun_prop))
        exact (Φ.intervalIntegral_comp_comm hint).symm
      have hΦ_tsum : Uᴴ * F' t * U = ∑' k : ℤ, c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U) := by
        change Φ (F' t) = _
        rw [Φ.map_tsum hsumm_F']
        exact tsum_congr hΦ_term
      rw [hΦ_tsum]
      ext i j
      let evalIJ : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ X i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      have hsumm_Φ : Summable (fun k : ℤ ↦ c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U)) :=
        (hsumm_F'.map Φ Φ.continuous).congr fun k ↦ hΦ_term k
      change evalIJ (∑' k : ℤ, c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U)) = (L ⊙ Htilde) i j
      rw [evalIJ.map_tsum hsumm_Φ]
      have hterm : ∀ k : ℤ, evalIJ (c k • ((Complex.I * ((k * ω : ℝ) : ℂ)) •
          ∫ s in (0 : ℝ)..1, Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U)) =
          (c k * expDiv1 (k * ω) (μ i) (μ j)) * Htilde i j := by
        intro k
        rw [map_smul, map_smul]
        have hint : IntervalIntegrable (fun s : ℝ ↦
            Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
              hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U) volume 0 1 := by
          refine Continuous.intervalIntegrable ?_ 0 1
          exact (continuous_const.mul ((((continuous_hermitianUnitaryPath _).comp
            (by fun_prop)).mul continuous_const).mul
            ((continuous_hermitianUnitaryPath _).comp (by fun_prop)))).mul continuous_const
        rw [← evalIJ.intervalIntegral_comp_comm hint]
        have hentry : ∀ s : ℝ, evalIJ (Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
            hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U) =
            (Complex.exp (Complex.I * (s * (k * ω) * μ i)) *
              Complex.exp (Complex.I * ((1 - s) * (k * ω) * μ j))) * Htilde i j := by
          intro s
          have he1 := hermitianUnitaryPath_eq_spectral hCt_herm (s * (k * ω))
          have he2 := hermitianUnitaryPath_eq_spectral hCt_herm ((1 - s) * (k * ω))
          let D1 := diagonal (fun r ↦
            Complex.exp (Complex.I * (((s * (k * ω) : ℝ) : ℂ) * (μ r : ℂ))))
          let D2 := diagonal (fun r ↦
            Complex.exp (Complex.I * ((((1 - s) * (k * ω) : ℝ) : ℂ) * (μ r : ℂ))))
          have hsimp : Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
              hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U = D1 * Htilde * D2 := by
            rw [he1, he2]
            change Uᴴ * ((U * D1 * Uᴴ) * H * (U * D2 * Uᴴ)) * U = D1 * (Uᴴ * H * U) * D2
            calc Uᴴ * ((U * D1 * Uᴴ) * H * (U * D2 * Uᴴ)) * U
                = (Uᴴ * U) * D1 * (Uᴴ * H * U) * D2 * (Uᴴ * U) := by
                    simp only [Matrix.mul_assoc]
              _ = D1 * (Uᴴ * H * U) * D2 := by rw [hU'_mul_U, Matrix.one_mul, Matrix.mul_one]
          change (Uᴴ * (hermitianUnitaryPath (C t) (s * (k * ω)) * H *
              hermitianUnitaryPath (C t) ((1 - s) * (k * ω))) * U) i j = _
          rw [hsimp]
          simp only [D1, D2, Matrix.mul_diagonal, Matrix.diagonal_mul]
          push_cast; ring
        simp_rw [hentry, intervalIntegral.integral_mul_const, smul_eq_mul]
        have h1 : (Complex.I * ((k * ω : ℝ) : ℂ)) * ∫ s in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((s : ℂ) * ((k : ℂ) * (ω : ℂ)) * (μ i : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * ((k : ℂ) * (ω : ℂ)) * (μ j : ℂ))) =
            expDiv1 (k * ω) (μ i) (μ j) := by
          simpa [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] using
            integral_exp_first (k * ω) (μ i) (μ j)
        calc c k * (Complex.I * ((k * ω : ℝ) : ℂ) *
              ((∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (s * (k * ω) * μ i)) *
                Complex.exp (Complex.I * ((1 - s) * (k * ω) * μ j))) * Htilde i j))
            = c k * (((Complex.I * ((k * ω : ℝ) : ℂ)) * ∫ s in (0 : ℝ)..1,
                Complex.exp (Complex.I * (s * (k * ω) * μ i)) *
                  Complex.exp (Complex.I * ((1 - s) * (k * ω) * μ j))) * Htilde i j) := by
                ring
          _ = (c k * expDiv1 (k * ω) (μ i) (μ j)) * Htilde i j := by rw [h1]; ring
      simp_rw [hterm, tsum_mul_right]
      have hsum_eq := tsum_expDiv1_eq_dividedDiff hω hc hrep
        (x := μ i) (y := μ j)
        ⟨by linarith [(hμ_mem i).1], by linarith [(hμ_mem i).2]⟩
        ⟨by linarith [(hμ_mem j).1], by linarith [(hμ_mem j).2]⟩
      rw [hsum_eq]
      simp [L, Matrix.hadamard_apply]
    have hprod_psd : (Uᴴ * F' t * U).PosSemidef := by
      rw [hconj_eq]; exact hL_psd.hadamard hHtilde_psd
    have hrec : F' t = U * (Uᴴ * F' t * U) * Uᴴ := by
      calc F' t = 1 * F' t * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U * Uᴴ) * F' t * (U * Uᴴ) := by rw [hU_mul_U']
        _ = U * (Uᴴ * F' t * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    rw [hrec]
    simpa [conjTranspose_conjTranspose] using hprod_psd.conjTranspose_mul_mul_same Uᴴ
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsub_herm : (cfc g B - cfc g A).IsHermitian :=
    (IsSelfAdjoint.cfc (a := B) (f := g)).isHermitian.sub
      (IsSelfAdjoint.cfc (a := A) (f := g)).isHermitian
  refine ⟨hsub_herm, fun v ↦ ?_⟩
  let qf : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (star v ⬝ᵥ X *ᵥ v).re
        map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r X ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  let φ : ℝ → ℝ := fun t ↦ qf (F t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (qf (F' t)) t := fun t ↦
    qf.hasFDerivAt.comp_hasDerivAt t (hF_deriv t)
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hφ_deriv t).deriv]
    exact (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF'_psd t (interior_subset ht))).2 v)).1
  have hle : φ 0 ≤ φ 1 := hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : F 0 = cfc g A := by
    have := hF_eq_cfc 0 ⟨le_rfl, zero_le_one⟩
    simpa [C] using this
  have h1 : F 1 = cfc g B := by
    have := hF_eq_cfc 1 ⟨zero_le_one, le_rfl⟩
    simpa [C, H] using this
  have hre : (star v ⬝ᵥ (cfc g B - cfc g A) *ᵥ v).re = φ 1 - φ 0 := by
    simp only [φ, qf, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      h0, h1, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have him : (star v ⬝ᵥ (cfc g B - cfc g A) *ᵥ v).im = 0 := by
    have hc : star (star v ⬝ᵥ (cfc g B - cfc g A) *ᵥ v) = star v ⬝ᵥ (cfc g B - cfc g A) *ᵥ v := by
      calc star (star v ⬝ᵥ (cfc g B - cfc g A) *ᵥ v)
          = star ((cfc g B - cfc g A) *ᵥ v) ⬝ᵥ v := (star_dotProduct _ v).symm
        _ = (star v ᵥ* (cfc g B - cfc g A)ᴴ) ⬝ᵥ v := by rw [star_mulVec]
        _ = star v ⬝ᵥ (cfc g B - cfc g A) *ᵥ v := by rw [hsub_herm.eq, dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp hc
  exact Complex.nonneg_iff.mpr ⟨by linarith, him.symm⟩

end LoewnerPositivity

/-! ### Kraus's theorem: operator convexity implies operator monotonicity of `dividedDiff f · 0` -/

section KrausTheorem

private theorem isHermitian_starGraph (n : ℕ) :
    (Matrix.of fun o₁ o₂ : Option (Fin n) ↦
      match o₁, o₂ with
      | none, some _ => (1 : ℂ)
      | some _, none => (1 : ℂ)
      | _, _ => 0).IsHermitian := by
  ext o₁ o₂
  cases o₁ <;> cases o₂ <;> simp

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

set_option linter.longDeclaration false in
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
  have heig_mem : ∀ o, eig o ∈ I := fun o ↦ by
    cases o with | none => exact h0 | some i => exact hlam i
  let a : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty eig
  let b : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty eig
  obtain ⟨oa, -, hoa⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty eig
  obtain ⟨ob, -, hob⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty eig
  have ha_mem : a ∈ I := by
    change Finset.inf' Finset.univ Finset.univ_nonempty eig ∈ I
    rw [hoa]; exact heig_mem oa
  have hb_mem : b ∈ I := by
    change Finset.sup' Finset.univ Finset.univ_nonempty eig ∈ I
    rw [hob]; exact heig_mem ob
  have hab : a ≤ b := by
    have := Finset.inf'_le eig (Finset.mem_univ ob)
    change a ≤ Finset.sup' Finset.univ Finset.univ_nonempty eig
    linarith [hob]
  have hIcc_sub : Set.Icc a b ⊆ I := hI_conv.ordConnected.out ha_mem hb_mem
  obtain ⟨δ, hδ, hpad⟩ := exists_pad_Icc_subset_open hI_open hab hIcc_sub
  obtain ⟨ω, c, hω, hc, hrep⟩ := exists_fourier_rep_of_contDiffOn hI_open
    (hf_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5))
    (by linarith : a - 2 * δ ≤ b + 2 * δ) hpad
  have hc_norm := summable_norm_of_summable_mul_sq hc
  let A : Matrix (Option (Fin n)) (Option (Fin n)) ℂ := diagonal (fun o ↦ (eig o : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_ofReal eig
  let H : Matrix (Option (Fin n)) (Option (Fin n)) ℂ := Matrix.of fun o₁ o₂ ↦
    match o₁, o₂ with
    | none, some _ => 1
    | some _, none => 1
    | _, _ => 0
  have hH : H.IsHermitian := isHermitian_starGraph n
  have hA_lo : algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) a ≤ A := by
    refine (algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr fun x hx ↦ ?_
    rw [spectrum_real_diagonal_ofReal] at hx
    obtain ⟨o, rfl⟩ := hx
    exact Finset.inf'_le eig (Finset.mem_univ o)
  have hA_hi : A ≤ algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) b := by
    refine (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mpr fun x hx ↦ ?_
    rw [spectrum_real_diagonal_ofReal] at hx
    obtain ⟨o, rfl⟩ := hx
    exact Finset.le_sup' eig (Finset.mem_univ o)
  have hspec_pert : ∀ t : ℝ, |t| * ‖H‖ ≤ δ →
      spectrum ℝ (A + (t : ℂ) • H) ⊆ Set.Icc (a - δ) (b + δ) := by
    intro t ht
    have hAt : (A + (t : ℂ) • H).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
    have hδ_le : algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) (|t| * ‖H‖) ≤
        algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) δ := by
      rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr ht)
    have htH_le : (t : ℂ) • H ≤ algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) δ :=
      (smul_le_algebraMap_abs_mul_norm hH t).trans hδ_le
    have htH_ge : algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) (-δ) ≤
        (t : ℂ) • H := by
      have hneg : ((-t : ℝ) : ℂ) • H ≤
          algebraMap ℝ (Matrix (Option (Fin n)) (Option (Fin n)) ℂ) δ := by
        have := smul_le_algebraMap_abs_mul_norm hH (-t)
        rw [abs_neg] at this
        exact this.trans hδ_le
      rw [map_neg]
      simpa [Complex.ofReal_neg, neg_smul] using neg_le_neg hneg
    refine spectrum_subset_Icc_of_bounds hAt ?_ ?_
    · rw [map_sub, sub_eq_add_neg, ← map_neg]
      exact add_le_add hA_lo htH_ge
    · rw [map_add]
      exact add_le_add hA_hi htH_le
  let Q : ℝ → Matrix (Option (Fin n)) (Option (Fin n)) ℂ := fun t ↦
    (t ^ 2)⁻¹ • (cfc f (A + (t : ℂ) • H) + cfc f (A + (-t : ℂ) • H) - 2 • cfc f A)
  let Qseries : ℝ → Matrix (Option (Fin n)) (Option (Fin n)) ℂ := fun t ↦
    ∑' k : ℤ, c k • ((t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω) +
      hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω) -
        2 • hermitianUnitaryPath A (k * ω)))
  let Llim : Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
    ∑' k : ℤ, c k • (((2 : ℂ) * (Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2) • ∫ s in (0 : ℝ)..1,
      (s : ℂ) • ((∫ u in (0 : ℝ)..1,
        hermitianUnitaryPath A (u * (s * (k * ω))) * H *
          hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
        hermitianUnitaryPath A ((1 - s) * (k * ω))))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| * ‖H‖ ≤ δ ∧ t ≠ 0 := by
    have hcont : Continuous (fun t : ℝ ↦ |t| * ‖H‖) := continuous_abs.mul continuous_const
    have hlt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| * ‖H‖ < δ := by
      have : |0| * ‖H‖ < δ := by simp [hδ]
      exact hcont.continuousAt.eventually (Iio_mem_nhds this)
    filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with t h1 h2
    exact ⟨h1.le, h2⟩
  have hQ_psd : ∀ᶠ t : ℝ in 𝓝[≠] 0, (Q t).PosSemidef := by
    filter_upwards [hsmall] with t ⟨ht, _⟩
    have htp : (A + (t : ℂ) • H).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
    have htm : (A + (-t : ℂ) • H).IsHermitian :=
      hA.add (hH.smul (IsSelfAdjoint.neg (Complex.conj_ofReal t)))
    have hsp : spectrum ℝ (A + (t : ℂ) • H) ⊆ I :=
      (hspec_pert t ht).trans (fun x hx ↦ hpad ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hsm : spectrum ℝ (A + (-t : ℂ) • H) ⊆ I := by
      have hsm0 : spectrum ℝ (A + (-t : ℂ) • H) ⊆ Set.Icc (a - δ) (b + δ) := by
        simpa [Complex.ofReal_neg] using hspec_pert (-t) (by simpa using ht)
      exact hsm0.trans (fun x hx ↦ hpad ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hmid : (2⁻¹ : ℝ) • (A + (t : ℂ) • H) + (1 - (2⁻¹ : ℝ)) • (A + (-t : ℂ) • H) = A := by
      ext o₁ o₂; simp [Complex.real_smul]; ring
    have hconv := hf_conv.apply htp htm hsp hsm (t := 2⁻¹) ⟨by norm_num, by norm_num⟩
    rw [hmid] at hconv
    have h2le : (2 : ℝ) • cfc f A ≤ cfc f (A + (t : ℂ) • H) + cfc f (A + (-t : ℂ) • H) := by
      have hsc := smul_le_smul_of_nonneg_left hconv (by norm_num : (0 : ℝ) ≤ 2)
      rw [smul_add, smul_smul, smul_smul] at hsc
      have h21 : (2 : ℝ) * 2⁻¹ = 1 := by norm_num
      have h22 : (2 : ℝ) * (1 - 2⁻¹) = 1 := by norm_num
      rwa [h21, h22, one_smul, one_smul] at hsc
    have hdiff_psd : (cfc f (A + (t : ℂ) • H) + cfc f (A + (-t : ℂ) • H) -
        2 • cfc f A).PosSemidef := by
      have h2eq : (2 : ℕ) • cfc f A = (2 : ℝ) • cfc f A := by
        rw [two_smul, two_smul]
      rw [h2eq]
      exact Matrix.le_iff.mp h2le
    exact hdiff_psd.smul (inv_nonneg.mpr (sq_nonneg t))
  have hQ_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0, Q t = Qseries t := by
    filter_upwards [hsmall] with t ⟨ht, _⟩
    have htp : (A + (t : ℂ) • H).IsHermitian := hA.add (hH.smul (Complex.conj_ofReal t))
    have htm : (A + (-t : ℂ) • H).IsHermitian :=
      hA.add (hH.smul (IsSelfAdjoint.neg (Complex.conj_ofReal t)))
    have h1 := cfc_eq_tsum_hermitianUnitaryPath htp (Summable.of_norm hc_norm) fun o ↦ by
      have ho := hspec_pert t ht (htp.eigenvalues_mem_spectrum_real o)
      exact hrep _ ⟨by linarith [ho.1], by linarith [ho.2]⟩
    have h2 := cfc_eq_tsum_hermitianUnitaryPath htm (Summable.of_norm hc_norm) fun o ↦ by
      have hsp_m : spectrum ℝ (A + (-t : ℂ) • H) ⊆ Set.Icc (a - δ) (b + δ) := by
        have := hspec_pert (-t) (by simpa using ht)
        simpa [Complex.ofReal_neg] using this
      have ho := hsp_m (htm.eigenvalues_mem_spectrum_real o)
      exact hrep _ ⟨by linarith [ho.1], by linarith [ho.2]⟩
    have h3 := cfc_eq_tsum_hermitianUnitaryPath hA (Summable.of_norm hc_norm) fun o ↦ by
      have ho := spectrum_subset_Icc_of_bounds hA hA_lo hA_hi (hA.eigenvalues_mem_spectrum_real o)
      exact hrep _ ⟨by linarith [ho.1], by linarith [ho.2]⟩
    have hsp1 : Summable (fun k : ℤ ↦ c k • hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω)) :=
      Summable.of_norm_bounded hc_norm fun k ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_hermitianUnitaryPath_le_one htp _)
    have hsp2 : Summable (fun k : ℤ ↦ c k • hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω)) :=
      Summable.of_norm_bounded hc_norm fun k ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_hermitianUnitaryPath_le_one htm _)
    have hsp3 : Summable (fun k : ℤ ↦ c k • hermitianUnitaryPath A (k * ω)) :=
      Summable.of_norm_bounded hc_norm fun k ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_hermitianUnitaryPath_le_one hA _)
    simp only [Q, Qseries, h1, h2, h3]
    rw [← hsp1.tsum_add hsp2, ← hsp3.tsum_const_smul 2,
      ← (hsp1.add hsp2).tsum_sub (hsp3.const_smul 2),
      ← ((hsp1.add hsp2).sub (hsp3.const_smul 2)).tsum_const_smul ((t ^ 2)⁻¹)]
    refine tsum_congr fun k ↦ ?_
    simp only [smul_sub, smul_add, smul_comm ((t ^ 2)⁻¹ : ℝ) (c k), smul_comm (2 : ℕ) (c k)]
  have hQ_lim : Tendsto Q (𝓝[≠] 0) (𝓝 Llim) := by
    have hser_lim : Tendsto Qseries (𝓝[≠] 0) (𝓝 Llim) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2 * (ω ^ 2 * ‖H‖ ^ 2))
        (hc.mul_right (ω ^ 2 * ‖H‖ ^ 2))
        (fun k ↦ (tendsto_duhamel_second_even A H (k * ω)).const_smul (c k)) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht k
      rw [norm_smul]
      calc ‖c k‖ * ‖(t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω) +
              hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω) -
                2 • hermitianUnitaryPath A (k * ω))‖
          ≤ ‖c k‖ * ((k * ω : ℝ) ^ 2 * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_duhamel_second_even_le hA hH t (k * ω) ht)
              (norm_nonneg _)
        _ = ‖c k‖ * (k : ℝ) ^ 2 * (ω ^ 2 * ‖H‖ ^ 2) := by ring
    exact hser_lim.congr' (hQ_eq.mono fun _ h ↦ h.symm)
  have hLlim_psd : Llim.PosSemidef := posSemidef_of_tendsto hQ_lim hQ_psd
  have hsub_psd : (Llim.submatrix some some).PosSemidef := hLlim_psd.submatrix some
  have hsub_eq : Llim.submatrix some some =
      (2 : ℝ) • Matrix.of fun i j : Fin n ↦ (dividedDiff q (lam i) (lam j) : ℂ) := by
    have hsumm_L : Summable (fun k : ℤ ↦ c k • (((2 : ℂ) * (Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2) •
        ∫ s in (0 : ℝ)..1, (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          hermitianUnitaryPath A (u * (s * (k * ω))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
          hermitianUnitaryPath A ((1 - s) * (k * ω))))) := by
      refine Summable.of_norm_bounded
        (g := fun k : ℤ ↦ ‖c k‖ * (k : ℝ) ^ 2 * (ω ^ 2 * ‖H‖ ^ 2))
        (hc.mul_right (ω ^ 2 * ‖H‖ ^ 2)) fun k ↦ ?_
      have hterm_lim : Tendsto (fun t : ℝ ↦ ‖c k • ((t ^ 2)⁻¹ •
          (hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω) +
            hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω) -
              2 • hermitianUnitaryPath A (k * ω)))‖) (𝓝[≠] 0)
          (𝓝 ‖c k • (((2 : ℂ) * (Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2) •
            ∫ s in (0 : ℝ)..1, (s : ℂ) • ((∫ u in (0 : ℝ)..1,
              hermitianUnitaryPath A (u * (s * (k * ω))) * H *
                hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
              hermitianUnitaryPath A ((1 - s) * (k * ω))))‖) :=
        (continuous_norm.tendsto _).comp
          ((tendsto_duhamel_second_even A H (k * ω)).const_smul (c k))
      refine le_of_tendsto hterm_lim ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [norm_smul]
      calc ‖c k‖ * ‖(t ^ 2)⁻¹ • (hermitianUnitaryPath (A + (t : ℂ) • H) (k * ω) +
              hermitianUnitaryPath (A + (-t : ℂ) • H) (k * ω) -
                2 • hermitianUnitaryPath A (k * ω))‖
          ≤ ‖c k‖ * ((k * ω : ℝ) ^ 2 * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_duhamel_second_even_le hA hH t (k * ω) ht)
              (norm_nonneg _)
        _ = ‖c k‖ * (k : ℝ) ^ 2 * (ω ^ 2 * ‖H‖ ^ 2) := by ring
    ext i j
    let evalIJ : Matrix (Option (Fin n)) (Option (Fin n)) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X (some i) (some j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hdiag_path : ∀ r : ℝ,
        hermitianUnitaryPath A r = diagonal (fun o ↦ Complex.exp (Complex.I * (r * eig o))) := by
      intro r
      have hcomm : r • (Complex.I • A) =
          diagonal (fun o ↦ Complex.I * ((r : ℂ) * (eig o : ℂ))) := by
        ext o₁ o₂; by_cases h : o₁ = o₂ <;> simp [A, h, Complex.real_smul]; ring
      rw [hermitianUnitaryPath, hcomm, Matrix.exp_diagonal]
      congr 1; ext o
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Option (Fin n) ↦ ℂ) o)
        (continuous_apply o) _
    have hterm_entry : ∀ k : ℤ, evalIJ (c k • (((2 : ℂ) * (Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2) •
        ∫ s in (0 : ℝ)..1, (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          hermitianUnitaryPath A (u * (s * (k * ω))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
          hermitianUnitaryPath A ((1 - s) * (k * ω))))) =
        (2 : ℂ) * (c k * expDiv2 (k * ω) (lam i) (lam j)) := by
      intro k
      rw [map_smul, map_smul]
      have hcont_s : Continuous (fun s : ℝ ↦ (s : ℂ) • ((∫ u in (0 : ℝ)..1,
          hermitianUnitaryPath A (u * (s * (k * ω))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
          hermitianUnitaryPath A ((1 - s) * (k * ω)))) := by
        have hc2 : Continuous (Function.uncurry fun s u : ℝ ↦
            hermitianUnitaryPath A (u * (s * (k * ω))) * H *
              hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) := by
          change Continuous (fun p : ℝ × ℝ ↦
            hermitianUnitaryPath A (p.2 * (p.1 * (k * ω))) * H *
              hermitianUnitaryPath A ((1 - p.2) * (p.1 * (k * ω))))
          exact (((continuous_hermitianUnitaryPath A).comp (by fun_prop)).mul continuous_const).mul
            ((continuous_hermitianUnitaryPath A).comp (by fun_prop))
        exact Complex.continuous_ofReal.smul
          (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := volume) hc2 0 1).mul continuous_const).mul
            ((continuous_hermitianUnitaryPath A).comp (by fun_prop)))
      rw [← evalIJ.intervalIntegral_comp_comm (hcont_s.intervalIntegrable 0 1)]
      have hs_entry : ∀ s : ℝ, evalIJ ((s : ℂ) • ((∫ u in (0 : ℝ)..1,
          hermitianUnitaryPath A (u * (s * (k * ω))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
          hermitianUnitaryPath A ((1 - s) * (k * ω)))) =
          (s : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * (s * (k * ω)) * lam i))) *
            Complex.exp (Complex.I * ((1 - s) * (k * ω) * lam j))) := by
        intro s
        let evalI0 : Matrix (Option (Fin n)) (Option (Fin n)) ℂ →L[ℂ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun X ↦ X (some i) none
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
        have hcont_u : Continuous (fun u : ℝ ↦
            hermitianUnitaryPath A (u * (s * (k * ω))) * H *
              hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) :=
          (((continuous_hermitianUnitaryPath A).comp (by fun_prop)).mul continuous_const).mul
            ((continuous_hermitianUnitaryPath A).comp (by fun_prop))
        have hstep1 : ∀ X : Matrix (Option (Fin n)) (Option (Fin n)) ℂ,
            (X * H * hermitianUnitaryPath A ((1 - s) * (k * ω))) (some i) (some j) =
            X (some i) none * Complex.exp (Complex.I * ((1 - s) * (k * ω) * lam j)) := by
          intro X
          rw [hdiag_path ((1 - s) * (k * ω)), Matrix.mul_diagonal, Matrix.mul_apply,
            Fintype.sum_option]
          simp [H, eig]
        have hstep2 : ∀ u : ℝ, evalI0 (hermitianUnitaryPath A (u * (s * (k * ω))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) =
            Complex.exp (Complex.I * (u * (s * (k * ω)) * lam i)) := by
          intro u
          change (hermitianUnitaryPath A (u * (s * (k * ω))) * H *
            hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) (some i) none = _
          rw [hdiag_path, hdiag_path, Matrix.mul_diagonal, Matrix.diagonal_mul]
          simp [H, eig]
        change (s : ℂ) * ((∫ u in (0 : ℝ)..1,
            hermitianUnitaryPath A (u * (s * (k * ω))) * H *
              hermitianUnitaryPath A ((1 - u) * (s * (k * ω)))) * H *
            hermitianUnitaryPath A ((1 - s) * (k * ω))) (some i) (some j) = _
        rw [hstep1]
        congr 1
        have hiu := (evalI0.intervalIntegral_comp_comm
          (hcont_u.intervalIntegrable (μ := volume) 0 1)).symm
        change evalI0 _ * _ = _
        rw [hiu]
        simp_rw [hstep2]
      simp_rw [hs_entry, smul_eq_mul]
      have h2 := integral_exp_second_diag (k * ω) (lam i) (lam j)
      have hint_eq : (Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2 *
          ∫ s in (0 : ℝ)..1, (s : ℂ) * ((∫ u in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * ((k * ω : ℝ) : ℂ)) * (lam i : ℂ)))) *
            Complex.exp (Complex.I * (((1 - s : ℝ) : ℂ) * ((k * ω : ℝ) : ℂ) * (lam j : ℂ)))) =
          expDiv2 (k * ω) (lam i) (lam j) := by
        simpa [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul] using h2
      calc c k * ((2 : ℂ) * (Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2 *
            ∫ s in (0 : ℝ)..1, (s : ℂ) * ((∫ u in (0 : ℝ)..1,
              Complex.exp (Complex.I * (u * (s * (k * ω)) * lam i))) *
              Complex.exp (Complex.I * ((1 - s) * (k * ω) * lam j))))
          = (2 : ℂ) * (c k * ((Complex.I * ((k * ω : ℝ) : ℂ)) ^ 2 *
              ∫ s in (0 : ℝ)..1, (s : ℂ) * ((∫ u in (0 : ℝ)..1,
                Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * ((k * ω : ℝ) : ℂ)) *
                  (lam i : ℂ)))) *
                Complex.exp (Complex.I * (((1 - s : ℝ) : ℂ) * ((k * ω : ℝ) : ℂ) *
                  (lam j : ℂ)))))) := by
              push_cast; ring
        _ = (2 : ℂ) * (c k * expDiv2 (k * ω) (lam i) (lam j)) := by rw [hint_eq]
    change evalIJ Llim = ((2 : ℝ) : ℂ) * (dividedDiff q (lam i) (lam j) : ℂ)
    rw [evalIJ.map_tsum hsumm_L]
    simp_rw [hterm_entry, tsum_mul_left]
    have ha0 : a ≤ 0 := Finset.inf'_le eig (Finset.mem_univ none)
    have hb0 : 0 ≤ b := Finset.le_sup' eig (Finset.mem_univ none)
    have hai : a ≤ lam i := Finset.inf'_le eig (Finset.mem_univ (some i))
    have hbi : lam i ≤ b := Finset.le_sup' eig (Finset.mem_univ (some i))
    have haj : a ≤ lam j := Finset.inf'_le eig (Finset.mem_univ (some j))
    have hbj : lam j ≤ b := Finset.le_sup' eig (Finset.mem_univ (some j))
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (a - 2 * δ) (b + 2 * δ) := ⟨by linarith, by linarith⟩
    have hi_mem : lam i ∈ Set.Ioo (a - 2 * δ) (b + 2 * δ) := ⟨by linarith, by linarith⟩
    have hj_mem : lam j ∈ Set.Ioo (a - 2 * δ) (b + 2 * δ) := ⟨by linarith, by linarith⟩
    rw [tsum_expDiv2_eq_dividedDiff hω hc hf0 h0_mem hrep hi_mem hj_mem]
    simp [q]
  rw [hsub_eq] at hsub_psd
  have hhalf := hsub_psd.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  simpa [smul_smul] using hhalf

end KrausTheorem

end Matrix
