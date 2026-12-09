/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import QICLean.Channel.Convexity.IntegralJensen
import QICLean.Channel.Convexity.OperatorMonotoneDual

/-!
# Smooth mollification and Hansen's splitting lemma for operator-monotone functions

This file proves the smooth-approximation and extreme-point splitting steps in Hansen's
Krein--Milman proof of Loewner's theorem:

1. Extending operator monotonicity from `(0, ∞)` to `[0, ∞)` when the function is continuous on
   `[0, ∞)` (`Matrix.IsOperatorMonotoneOn.Ici_of_Ioi_continuousOn`), and continuity on `(0, ∞)` of
   every operator-monotone function on `(0, ∞)`.
2. Smooth `C^∞` mollification of a normalized operator-monotone function on `[0, ∞)` continuous
   at `0`, preserving operator monotonicity on `(-ε, ∞)` and converging pointwise on `[0, ∞)`.
3. Hansen's splitting lemma (`Matrix.IsOperatorMonotoneOn.exists_dividedDiff_split`): for
   operator-monotone `h` on `[0, ∞)` continuous at `0` with `h 0 = 0` and `h 1 = 1`, there exists
   `α ∈ [0, 1]` such that `g(t) := if t = 1 then α else (h t - 1) / (t - 1)` satisfies both
   `IsOperatorMonotoneOn (Set.Ici 0) (fun t ↦ 1 - g t)` and
   `IsOperatorMonotoneOn (Set.Ici 0) (fun t ↦ t * g t)`.

## Main results

* `Matrix.IsOperatorMonotoneOn.continuousOn_Ioi_of_Ioi`: every operator-monotone function on
  `(0, ∞)` is continuous on `(0, ∞)`.
* `Matrix.IsOperatorMonotoneOn.Ici_of_Ioi_continuousOn`: continuous extension from `(0, ∞)` to
  `[0, ∞)` preserves operator monotonicity.
* `Matrix.IsOperatorMonotoneOn.exists_dividedDiff_split`: Hansen's extreme-point splitting lemma.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5.
-/

open Complex Filter MeasureTheory Metric NormedSpace Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Convolution ContDiff

namespace Matrix

/-! ### Continuity on `(0, ∞)` and extension to `[0, ∞)` -/

section ContinuityExtension

/-- Every operator-monotone function on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.continuousOn_Ioi_of_Ioi {q : ℝ → ℝ}
    (hq : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) q) : ContinuousOn q (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hupos : 0 < u := hu
  have hshift : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun x ↦ q (x + u / 2)) :=
    hq.comp_add_const fun x hx ↦ by
      have hx' : 0 ≤ x := hx
      change 0 < x + u / 2; linarith
  have hca : ContinuousAt (fun x ↦ q (x + u / 2)) (u / 2) :=
    hshift.continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds (half_pos hupos))
  let τ : ℝ → ℝ := fun z ↦ z - u / 2
  have hca' : ContinuousAt (fun x ↦ q (x + u / 2)) (τ u) := by
    convert hca using 1; dsimp [τ]; ring
  have hsub : ContinuousAt τ u := by fun_prop
  have hcomp : ContinuousAt ((fun x ↦ q (x + u / 2)) ∘ τ) u := hca'.comp hsub
  have heq : ((fun x ↦ q (x + u / 2)) ∘ τ) = q := funext fun z ↦ by
    simp only [Function.comp_def, τ]; ring_nf
  rw [heq] at hcomp
  exact hcomp.continuousWithinAt

/-- If `q` is operator monotone on `(0, ∞)` and continuous on `[0, ∞)`, then `q` is operator
monotone on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.Ici_of_Ioi_continuousOn {q : ℝ → ℝ}
    (hq : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) q)
    (hcont : ContinuousOn q (Set.Ici (0 : ℝ))) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) q := by
  intro m A B hA hB hspecA hspecB hAB
  have hA_psd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecA (hA.eigenvalues_mem_spectrum_real i)
  have hB_psd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecB (hB.eigenvalues_mem_spectrum_real i)
  refine le_of_tendsto_of_tendsto (tendsto_cfc_add_inv_nat hcont hA_psd)
    (tendsto_cfc_add_inv_nat hcont hB_psd) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hAk : (A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [add_comm]; exact (PosDef.one.smul hk).add_posSemidef hA_psd
  have hBk : (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [add_comm]; exact (PosDef.one.smul hk).add_posSemidef hB_psd
  have hspA : spectrum ℝ (A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)) ⊆
      Set.Ioi 0 := fun x hx ↦ by
    rw [hAk.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact hAk.eigenvalues_pos i
  have hspB : spectrum ℝ (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)) ⊆
      Set.Ioi 0 := fun x hx ↦ by
    rw [hBk.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact hBk.eigenvalues_pos i
  have hle : A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.le_iff] at hAB ⊢; simpa [add_sub_add_right_eq_sub] using hAB
  exact hq m _ _ hAk.isHermitian hBk.isHermitian hspA hspB hle

end ContinuityExtension

/-! ### Smooth mollification preserving operator monotonicity -/

section SmoothMollification

private theorem exists_smooth_approx_opMon {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h)
    (hcont0 : ContinuousWithinAt h (Set.Ici (0 : ℝ)) 0)
    (hh0 : h 0 = 0) (hh1 : h 1 = 1) :
    ∃ (ε : ℕ → ℝ) (f : ℕ → ℝ → ℝ),
      (∀ k, 0 < ε k) ∧
      (∀ k, ContDiff ℝ ∞ (f k)) ∧
      (∀ k, IsOperatorMonotoneOn (Set.Ioi (-ε k)) (f k)) ∧
      (∀ k, f k 0 = 0) ∧
      (∀ k, f k 1 = 1) ∧
      (∀ x ≥ 0, Tendsto (fun k ↦ f k x) atTop (𝓝 (h x))) := by
  have hcont_Ici : ContinuousOn h (Set.Ici (0 : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
    · exact hcont0
    · exact (hh.continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds hxpos)).continuousWithinAt
  let hExt : ℝ → ℝ := fun x ↦ h (max 0 x)
  have hhExt_cont : Continuous hExt :=
    hcont_Ici.comp_continuous (continuous_const.max continuous_id) fun x ↦
      Set.mem_Ici.mpr (le_max_left 0 x)
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ / 4
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε] using h1.div_const 4
  let χ : ∀ k, ContDiffBump (0 : ℝ) := fun k ↦
    ⟨ε k / 2, ε k, by have := hε_pos k; linarith, by have := hε_pos k; linarith⟩
  let ρ : ℕ → ℝ → ℝ := fun k ↦ (χ k).normed volume
  let hM : ℕ → ℝ → ℝ := fun k x ↦ (ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun s ↦ hExt (s + 2 * ε k))) x
  have hM_smooth : ∀ k, ContDiff ℝ ∞ (hM k) := fun k ↦ by
    refine (χ k).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (χ k).contDiff_normed ?_
    exact (hhExt_cont.comp (continuous_id.add continuous_const)).locallyIntegrable
  have hM_opMon : ∀ k, IsOperatorMonotoneOn (Set.Ioi (-ε k)) (hM k) := by
    intro k m A B hA hB hspecA hspecB hAB
    let K : ℝ → ℝ → ℝ := fun y x ↦ ρ k y * hExt (x - y + 2 * ε k)
    have hM_eq : hM k = fun x ↦ ∫ y, K y x ∂volume := by
      ext x
      simp only [hM, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, K]
    have hK_int : ∀ x : ℝ, Integrable (fun y ↦ K y x) volume := fun x ↦ by
      refine Continuous.integrable_of_hasCompactSupport
        ((χ k).continuous_normed.mul (hhExt_cont.comp (by fun_prop))) ?_
      exact (χ k).hasCompactSupport_normed.mul_right
    have hK_le : ∀ y : ℝ, cfc (K y) A ≤ cfc (K y) B := by
      intro y
      by_cases hy : ε k ≤ |y|
      · have hρ0 : ρ k y = 0 := by
          simp only [ρ, ContDiffBump.normed_def,
            (χ k).zero_of_le_dist (by simpa [Real.dist_eq, χ] using hy), zero_div]
        have hK0 : K y = fun _ ↦ 0 := funext fun x ↦ by simp [K, hρ0]
        rw [hK0, cfc_const (0 : ℝ) A, cfc_const (0 : ℝ) B]
      · have hylt : |y| < ε k := not_le.mp hy
        have hρ_nonneg : 0 ≤ ρ k y := (χ k).nonneg_normed y
        have hshift : ∀ x ∈ Set.Ioi (-ε k), x + (2 * ε k - y) ∈ Set.Ici (0 : ℝ) := by
          intro x hx
          have hx' : -ε k < x := hx
          have hy' : y < ε k := (abs_lt.mp hylt).2
          change 0 ≤ x + (2 * ε k - y); linarith
        have hmon_y : IsOperatorMonotoneOn (Set.Ioi (-ε k))
            (fun x ↦ ρ k y * h (x + (2 * ε k - y))) :=
          (hh.comp_add_const hshift).const_mul hρ_nonneg
        have hcongr_y : Set.EqOn (fun x ↦ ρ k y * h (x + (2 * ε k - y))) (K y)
            (Set.Ioi (-ε k)) := by
          intro x hx
          have hpos : 0 ≤ x - y + 2 * ε k := by
            have hx' : 0 ≤ x + (2 * ε k - y) := hshift x hx
            linarith
          simp only [K, hExt, max_eq_right hpos]
          congr 2; ring
        exact (hmon_y.congr hcongr_y) m A B hA hB hspecA hspecB hAB
    rw [hM_eq, hA.cfc_integral_of_eigenvalues K (fun i ↦ hK_int _),
      hB.cfc_integral_of_eigenvalues K (fun i ↦ hK_int _)]
    have hInt : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.IsHermitian →
        Integrable (fun y ↦ cfc (K y) M) volume := by
      intro M hM'
      have hcont : Continuous (fun y ↦ cfc (K y) M) := by
        simp_rw [hM'.cfc_eq, hM'.cfc_form]
        refine (continuous_const.mul ?_).mul continuous_const
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq]
          exact Complex.continuous_ofReal.comp
            ((χ k).continuous_normed.mul (hhExt_cont.comp (by fun_prop)))
        · simp only [diagonal_apply_ne _ hij]; exact continuous_const
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (ε k)) ?_
      intro y hy
      by_contra hnot
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hnot
      have hρ0 : ρ k y = 0 := by
        simp only [ρ, ContDiffBump.normed_def,
          (χ k).zero_of_le_dist (by simpa [Real.dist_eq, χ] using hnot.le), zero_div]
      have hK0 : K y = fun _ ↦ 0 := funext fun x ↦ by simp [K, hρ0]
      exact hy (by dsimp only; rw [hK0, cfc_const (0 : ℝ) M]; simp)
    exact Matrix.integral_le_map_integral LinearMap.id (hInt B hB) (hInt A hA)
      (Filter.Eventually.of_forall hK_le)
  have hM_lim : ∀ x ≥ 0, Tendsto (fun k ↦ hM k x) atTop (𝓝 (h x)) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hhExt_cont.continuousAt (x := x))
      (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_lim) (δ / 4) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hεk : ε k < δ / 4 := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at this
    have hint1 : ∫ y, ρ k y ∂volume = 1 := (χ k).integral_normed
    have hint_diff : hM k x - h x = ∫ y, ρ k y * (hExt (x - y + 2 * ε k) - h x) ∂volume := by
      have h1 : Integrable (fun y ↦ ρ k y * hExt (x - y + 2 * ε k)) volume :=
        ((χ k).continuous_normed.mul
          (hhExt_cont.comp (by fun_prop))).integrable_of_hasCompactSupport
          (χ k).hasCompactSupport_normed.mul_right
      have h2 : Integrable (fun y ↦ ρ k y * h x) volume :=
        ((χ k).integrable_normed).mul_const (h x)
      have hsub : ∫ y, ρ k y * (hExt (x - y + 2 * ε k) - h x) ∂volume =
          (∫ y, ρ k y * hExt (x - y + 2 * ε k) ∂volume) - (∫ y, ρ k y * h x ∂volume) := by
        simp_rw [mul_sub]
        exact integral_sub h1 h2
      rw [hsub, integral_mul_const, hint1, one_mul]
      rfl
    rw [Real.dist_eq, hint_diff]
    have hbd : ∀ y : ℝ, ‖ρ k y * (hExt (x - y + 2 * ε k) - h x)‖ ≤ ρ k y * (η / 2) := by
      intro y
      by_cases hy : ε k ≤ |y|
      · have hρ0 : ρ k y = 0 := by
          simp only [ρ, ContDiffBump.normed_def,
            (χ k).zero_of_le_dist (by simpa [Real.dist_eq, χ] using hy), zero_div]
        simp [hρ0]
      · have hylt : |y| < ε k := not_le.mp hy
        have hdist : dist (x - y + 2 * ε k) x < δ := by
          rw [Real.dist_eq]
          have : x - y + 2 * ε k - x = 2 * ε k - y := by ring
          rw [this]
          calc |2 * ε k - y| ≤ |2 * ε k| + |y| := abs_sub _ _
            _ = 2 * ε k + |y| := by rw [abs_of_pos (by linarith [hε_pos k])]
            _ < 3 * ε k := by linarith
            _ < δ := by linarith
        have hlt := hclose hdist
        simp only [hExt, max_eq_right hx] at hlt
        rw [norm_mul, Real.norm_of_nonneg ((χ k).nonneg_normed y), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq, hExt] using hlt))
          ((χ k).nonneg_normed y)
    have hle : |∫ y, ρ k y * (hExt (x - y + 2 * ε k) - h x) ∂volume| ≤
        ∫ y, ρ k y * (η / 2) ∂volume := by
      calc |∫ y, ρ k y * (hExt (x - y + 2 * ε k) - h x) ∂volume|
          = ‖∫ y, ρ k y * (hExt (x - y + 2 * ε k) - h x) ∂volume‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖ρ k y * (hExt (x - y + 2 * ε k) - h x)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, ρ k y * (η / 2) ∂volume :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (((χ k).integrable_normed).mul_const (η / 2)) (Filter.Eventually.of_forall hbd)
    rw [integral_mul_const, hint1, one_mul] at hle
    linarith
  have hden_lim : Tendsto (fun k ↦ hM k 1 - hM k 0) atTop (𝓝 1) := by
    simpa [hh1, hh0] using (hM_lim 1 zero_le_one).sub (hM_lim 0 le_rfl)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hden_lim) (1 / 2) (by norm_num)
  have hden_pos : ∀ k, 0 < hM (k + N₀) 1 - hM (k + N₀) 0 := fun k ↦ by
    have h := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  refine ⟨fun k ↦ ε (k + N₀),
    fun k x ↦ (hM (k + N₀) x - hM (k + N₀) 0) / (hM (k + N₀) 1 - hM (k + N₀) 0),
    fun k ↦ hε_pos (k + N₀), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ((hM_smooth (k + N₀)).sub contDiff_const).div_const _
  · intro k
    have h1 := ((hM_opMon (k + N₀)).add_const (-hM (k + N₀) 0)).const_mul
      (inv_nonneg.mpr (hden_pos k).le)
    refine h1.congr fun x _ ↦ ?_
    ring
  · intro k; simp
  · intro k; exact div_self (hden_pos k).ne'
  · intro x hx
    have hnum : Tendsto (fun k ↦ hM (k + N₀) x - hM (k + N₀) 0) atTop (𝓝 (h x)) := by
      have h1 := (hM_lim x hx).comp (tendsto_add_atTop_nat N₀)
      have h0 := (hM_lim 0 le_rfl).comp (tendsto_add_atTop_nat N₀)
      simpa [hh0] using h1.sub h0
    have hden : Tendsto (fun k ↦ hM (k + N₀) 1 - hM (k + N₀) 0) atTop (𝓝 1) :=
      hden_lim.comp (tendsto_add_atTop_nat N₀)
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv

end SmoothMollification

/-! ### Hansen's splitting lemma -/

section HansenSplitting

private theorem isOperatorConvexOn_comp_add_const {I J : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : IsOperatorConvexOn J f) (hshift : ∀ x ∈ I, x + c ∈ J) :
    IsOperatorConvexOn I (fun x ↦ f (x + c)) := by
  intro m A B hA hB hspecA hspecB t ht
  have hAc : (A + (c : ℂ) • 1).IsHermitian := hA.add (isHermitian_one.smul (Complex.conj_ofReal c))
  have hBc : (B + (c : ℂ) • 1).IsHermitian := hB.add (isHermitian_one.smul (Complex.conj_ofReal c))
  have hAB_herm : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  have hcomb : t • (A + (c : ℂ) • 1) + (1 - t) • (B + (c : ℂ) • 1) =
      (t • A + (1 - t) • B) + (c : ℂ) • 1 := by
    ext i j; simp [Complex.real_smul]; ring
  rw [cfc_comp_add_const hAB_herm, cfc_comp_add_const hA, cfc_comp_add_const hB, ← hcomb]
  exact hf m _ _ hAc hBc (spectrum_add_smul_one_subset hspecA hshift)
    (spectrum_add_smul_one_subset hspecB hshift) t ht

private theorem isOperatorConvexOn_add_const {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (c : ℝ) : IsOperatorConvexOn I (fun x ↦ f x + c) := by
  intro m A B hA hB hspecA hspecB t ht
  have hAB_herm : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  have hrew : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.IsHermitian →
      cfc (fun x ↦ f x + c) M = cfc f M + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c := by
    intro M hM
    rw [hM.cfc_eq, hM.cfc_form, hM.cfc_eq, hM.cfc_form]
    have hconst : algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c =
        (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) * diagonal (fun _ ↦ (c : ℂ)) *
          star (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) := by
      have hd : diagonal (fun _ : Fin m ↦ (c : ℂ)) = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.property, Algebra.algebraMap_eq_smul_one]
      ext i j; simp [Complex.real_smul]
    rw [hconst, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hrew _ hAB_herm, hrew A hA, hrew B hB, smul_add, smul_add]
  have h1 : t • algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c +
      (1 - t) • algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c =
      algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c := by
    rw [← add_smul, add_sub_cancel, one_smul]
  have hrhs : t • cfc f A + t • algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c +
      ((1 - t) • cfc f B + (1 - t) • algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c) =
      (t • cfc f A + (1 - t) • cfc f B) + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c := by
    conv_rhs => rw [← h1]
    abel
  rw [hrhs]
  have h0 := hf m A B hA hB hspecA hspecB t ht
  rw [Matrix.le_iff] at h0 ⊢
  simpa [add_sub_add_right_eq_sub] using h0

/-- Part A of the splitting: `1 - g` is operator monotone on `[0, ∞)`, by the Kraus criterion
applied to `φ(s) = -(f(1 + s) - 1)`. -/
private theorem one_sub_dividedDiff_isOperatorMonotoneOn {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_mon : IsOperatorMonotoneOn (Set.Ioi (-ε)) f)
    (hf1 : f 1 = 1) :
    let g : ℝ → ℝ := fun t ↦ dividedDiff f t 1
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ 1 - g t) := by
  intro g
  let φ : ℝ → ℝ := fun s ↦ -f (s + 1) + 1
  have hφ_conv : IsOperatorConvexOn (Set.Ioi (-1 - ε)) φ := by
    have h1 := isOperatorConvexOn_comp_add_const hf_mon.isOperatorConvexOn_neg_Ioi
      (I := Set.Ioi (-1 - ε)) (c := 1) fun s hs ↦ by
        have hs' : -1 - ε < s := hs
        change -ε < s + 1; linarith
    exact isOperatorConvexOn_add_const h1 1
  have hφ_smooth : ContDiffOn ℝ 5 φ (Set.Ioi (-1 - ε)) :=
    (((hf_smooth.of_le (by simp : (5 : WithTop ℕ∞) ≤ ∞)).comp
      (contDiff_id.add contDiff_const)).neg.add contDiff_const).contDiffOn
  have hφ0 : φ 0 = 0 := by simp [φ, hf1]
  have hkraus := isOperatorMonotoneOn_div_of_isOperatorConvexOn isOpen_Ioi (convex_Ioi _)
    (show (-1 - ε : ℝ) < 0 by linarith) hφ_smooth hφ0 hφ_conv
  have hshift := (hkraus.comp_add_const (I := Set.Ici (0 : ℝ)) (c := -1) fun t ht ↦ by
    have ht' : 0 ≤ t := ht
    change -1 - ε < t + (-1); linarith).add_const 1
  refine hshift.congr fun t _ ↦ ?_
  by_cases ht1 : t = 1
  · subst ht1
    have hderiv : deriv φ 0 = -deriv f 1 := by
      have hd : HasDerivAt φ (-deriv f 1) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).add_const 1
        have hfd : HasDerivAt f (deriv f 1) ((0 : ℝ) + 1) := by
          simpa using (hf_smooth.differentiable (by simp) 1).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ ↦ f (s + 1)) (deriv f 1) (0 : ℝ) := by
          have hc := hfd.comp (0 : ℝ) h1
          change HasDerivAt (fun s : ℝ ↦ f (s + 1)) _ (0 : ℝ) at hc
          exact hc.congr_deriv (mul_one _)
        have h3 : HasDerivAt (fun s : ℝ ↦ -f (s + 1) + 1) (-deriv f 1) (0 : ℝ) :=
          h2.neg.add_const 1
        exact h3
      exact hd.deriv
    simp [g, dividedDiff, hderiv]; ring
  · have hne : t + -1 ≠ 0 := by intro h; exact ht1 (by linarith)
    simp only [g, dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), φ, sub_zero, hf1]
    have hsub1 : t + -1 + 1 = t := by ring
    have hsub2 : t + -1 = t - 1 := by ring
    rw [hsub1, hsub2, zero_add, hf1]
    field_simp [sub_ne_zero.mpr ht1]
    ring

/-- The reciprocal divided difference `u ↦ g u⁻¹` is operator monotone on `(0, ∞)`, by the Kraus
criterion applied to the dual function `f*`. -/
private theorem dividedDiff_inv_isOperatorMonotoneOn_Ioi {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_Ici : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    let g : ℝ → ℝ := fun t ↦ dividedDiff f t 1
    IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun u ↦ g u⁻¹) := by
  intro g
  let fStar : ℝ → ℝ := dualOpMon f
  have hfStar_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) fStar := hf_Ici.dual hf0
  have hfStar_conv : IsOperatorConvexOn (Set.Ioi (0 : ℝ)) (fun u ↦ -fStar u) :=
    hfStar_mon.isOperatorConvexOn_neg.subset Set.Ioi_subset_Ici_self
  let ψ : ℝ → ℝ := fun s ↦ -fStar (s + 1) + 1
  have hψ_conv : IsOperatorConvexOn (Set.Ioi (-1 : ℝ)) ψ := by
    have h1 := isOperatorConvexOn_comp_add_const hfStar_conv (I := Set.Ioi (-1 : ℝ)) (c := 1)
      fun s hs ↦ by
        have hs' : -1 < s := hs
        change 0 < s + 1; linarith
    exact isOperatorConvexOn_add_const h1 1
  have hψ_smooth : ContDiffOn ℝ 5 ψ (Set.Ioi (-1 : ℝ)) := by
    have hEq : Set.EqOn ψ (fun s ↦ -((s + 1) * f (s + 1)⁻¹) + 1) (Set.Ioi (-1 : ℝ)) := by
      intro s hs
      have hs' : 0 < s + 1 := by have : -1 < s := hs; linarith
      simp [ψ, fStar, dualOpMon, not_le.mpr hs']
    have hsmooth_rhs : ContDiffOn ℝ 5 (fun s : ℝ ↦ -((s + 1) * f (s + 1)⁻¹) + 1)
        (Set.Ioi (-1 : ℝ)) := by
      have hadd : ContDiffOn ℝ 5 (fun s : ℝ ↦ s + 1) (Set.Ioi (-1 : ℝ)) :=
        (contDiff_id.add contDiff_const).contDiffOn
      have hinv : ContDiffOn ℝ 5 (fun s : ℝ ↦ (s + 1)⁻¹) (Set.Ioi (-1 : ℝ)) :=
        hadd.inv fun s hs ↦ by have : -1 < s := hs; linarith
      have hfcomp : ContDiffOn ℝ 5 (fun s : ℝ ↦ f (s + 1)⁻¹) (Set.Ioi (-1 : ℝ)) :=
        (hf_smooth.of_le (by simp : (5 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn hinv
      exact ((hadd.mul hfcomp).neg).add contDiffOn_const
    exact hsmooth_rhs.congr hEq
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, fStar, dualOpMon, show ¬((1 : ℝ) ≤ 0) by norm_num, hf1]
  have hkraus := isOperatorMonotoneOn_div_of_isOperatorConvexOn isOpen_Ioi (convex_Ioi _)
    (Set.mem_Ioi.mpr (by norm_num : (-1 : ℝ) < 0)) hψ_smooth hψ0 hψ_conv
  have hshift := (hkraus.comp_add_const (I := Set.Ioi (0 : ℝ)) (c := -1) fun u hu ↦ by
    have hu' : 0 < u := hu
    change -1 < u + (-1); linarith).add_const 1
  refine hshift.congr fun u hu ↦ ?_
  have hu' : 0 < u := hu
  by_cases hu1 : u = 1
  · subst hu1
    have hderiv_ψ : deriv ψ 0 = deriv f 1 - 1 := by
      have hev : ψ =ᶠ[𝓝 (0 : ℝ)] (fun s ↦ -((s + 1) * f (s + 1)⁻¹) + 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by norm_num : (-1 : ℝ) < 0))]
          with s hs
        have hs' : 0 < s + 1 := by have : -1 < s := hs; linarith
        simp [ψ, fStar, dualOpMon, not_le.mpr hs']
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const 1
      have hinv : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-1) (0 : ℝ) := by
        have h0 := h1.inv (by norm_num : (0 : ℝ) + 1 ≠ 0)
        change HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) _ (0 : ℝ) at h0
        exact h0.congr_deriv (by norm_num)
      have hfcomp : HasDerivAt (fun s : ℝ ↦ f (s + 1)⁻¹) (-deriv f 1) (0 : ℝ) := by
        have hd : HasDerivAt f (deriv f 1) (((0 : ℝ) + 1)⁻¹) := by
          simpa using (hf_smooth.differentiable (by simp) 1).hasDerivAt
        exact (HasDerivAt.comp (h := fun s : ℝ ↦ (s + 1)⁻¹) (0 : ℝ) hd hinv).congr_deriv
          (by ring)
      have hmul : HasDerivAt (fun s : ℝ ↦ (s + 1) * f (s + 1)⁻¹) (1 - deriv f 1) (0 : ℝ) := by
        have hm := h1.mul hfcomp
        change HasDerivAt (fun s : ℝ ↦ (s + 1) * f (s + 1)⁻¹) _ (0 : ℝ) at hm
        exact hm.congr_deriv (by simp [hf1]; ring)
      have hall : HasDerivAt (fun s : ℝ ↦ -((s + 1) * f (s + 1)⁻¹) + 1)
          (deriv f 1 - 1) (0 : ℝ) := by
        have hneg := hmul.neg.add_const 1
        change HasDerivAt (fun s : ℝ ↦ -((s + 1) * f (s + 1)⁻¹) + 1) _ (0 : ℝ) at hneg
        exact hneg.congr_deriv (by ring)
      exact hall.deriv
    simp [g, dividedDiff, hderiv_ψ]
  · have hne : u + -1 ≠ 0 := by intro h; exact hu1 (by linarith)
    have huinv_ne : u⁻¹ ≠ 1 := fun h ↦ hu1 (by rw [← inv_inv u, h, inv_one])
    have h1_not_le : ¬((1 : ℝ) ≤ 0) := by norm_num
    simp only [g, dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq huinv_ne), ψ, sub_zero, zero_add,
      show u + -1 + 1 = u by ring, fStar, dualOpMon,
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hu')),
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle h1_not_le), hf1]
    have hu0 : u ≠ 0 := hu'.ne'
    have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hu1'' : u⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr huinv_ne
    have huadd : u + -1 = u - 1 := by ring
    rw [huadd]
    field_simp [hu0, hu1', hu1'']
    rw [hf1]; ring

/-- Part B of the splitting: `t ↦ t * g t` is operator monotone on `[0, ∞)`, by duality from
the reciprocal divided difference. -/
private theorem mul_dividedDiff_isOperatorMonotoneOn {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_Ici : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    let g : ℝ → ℝ := fun t ↦ dividedDiff f t 1
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ t * g t) := by
  intro g
  have hq_mon_Ioi : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun u ↦ g u⁻¹) :=
    dividedDiff_inv_isOperatorMonotoneOn_Ioi hf_smooth hf_Ici hf0 hf1
  let L : ℝ := sInf ((fun s : ℝ ↦ f s / s) '' Set.Ioi (0 : ℝ))
  have hL_nonneg : 0 ≤ L := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs' : 0 < s := hs
    have hfs : 0 ≤ f s := by
      rw [← hf0]; exact hf_Ici.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs'.le) hs'.le
    exact div_nonneg hfs hs'.le
  let qExt : ℝ → ℝ := fun u ↦ if u ≤ 0 then L else g u⁻¹
  have hqExt_cont : ContinuousOn qExt (Set.Ici (0 : ℝ)) := by
    intro u hu
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u from hu) with rfl | hupos
    · rw [ContinuousWithinAt]
      have hq0 : qExt 0 = L := by simp [qExt]
      rw [hq0]
      have hlim_pos : Tendsto (fun v : ℝ ↦ g v⁻¹) (𝓝[>] 0) (𝓝 L) := by
        have hslope : Tendsto (fun v : ℝ ↦ f v⁻¹ / v⁻¹) (𝓝[>] 0) (𝓝 L) :=
          (tendsto_slope_atTop hf_Ici hf0).comp tendsto_inv_nhdsGT_zero
        have hsub : Tendsto (fun v : ℝ ↦ (f v⁻¹ / v⁻¹ - v) / (1 - v)) (𝓝[>] 0)
            (𝓝 ((L - 0) / (1 - 0))) :=
          (hslope.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).div
            (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)) (by norm_num)
        simp only [sub_zero, div_one] at hsub
        refine hsub.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with v hv
        have hv0 : v ≠ 0 := hv.1.ne'
        have hv1 : v⁻¹ ≠ 1 := fun h ↦ by
          have : v = 1 := by rw [← inv_inv v, h, inv_one]
          linarith [hv.2]
        simp only [g, dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hv1), hf1]
        have h1v : 1 - v ≠ 0 := by linarith [hv.2]
        have hv1' : v⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hv1
        field_simp [hv0, h1v, hv1']
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro δ hδ
      obtain ⟨r, hr, hball⟩ := hlim_pos δ hδ
      refine ⟨r, hr, fun v hv hvd ↦ ?_⟩
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ v from hv) with rfl | hvpos
      · simpa [qExt] using hδ
      · have hqv : qExt v = g v⁻¹ :=
          ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hvpos))
        rw [hqv]
        exact hball hvpos hvd
    · have hcont_Ioi : ContinuousOn (fun v : ℝ ↦ g v⁻¹) (Set.Ioi 0) :=
        hq_mon_Ioi.continuousOn_Ioi_of_Ioi
      have hca := hcont_Ioi.continuousAt (Ioi_mem_nhds hupos)
      have hev : qExt =ᶠ[𝓝 u] (fun v : ℝ ↦ g v⁻¹) := by
        filter_upwards [Ioi_mem_nhds hupos] with v hv
        exact ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hv))
      exact (hca.congr hev.symm).continuousWithinAt
  have hqExt_mon_Ioi : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) qExt :=
    hq_mon_Ioi.congr fun u hu ↦ by simp [qExt, not_le.mpr (show (0 : ℝ) < u from hu)]
  have hqExt_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) qExt :=
    hqExt_mon_Ioi.Ici_of_Ioi_continuousOn hqExt_cont
  let r : ℝ → ℝ := fun u ↦ qExt u + (-L)
  have hr_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) r := hqExt_mon.add_const (-L)
  have hr0 : r 0 = 0 := by simp [r, qExt]
  have hrStar_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (dualOpMon r) := hr_mon.dual hr0
  have hsum_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ dualOpMon r t + L * t) :=
    hrStar_mon.add ((isOperatorMonotoneOn_id _).const_mul hL_nonneg)
  refine hsum_mon.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
  · simp only [mul_zero, add_zero, zero_mul]
    have hr_lim0 : Tendsto (fun s : ℝ ↦ r s / s) atTop (𝓝 0) := by
      have hgs_lim : Tendsto (fun s : ℝ ↦ g s⁻¹) atTop (𝓝 1) := by
        have h1 : Tendsto (fun s : ℝ ↦ (f s⁻¹ - 1) / (s⁻¹ - 1)) atTop
            (𝓝 ((f 0 - 1) / (0 - 1))) :=
          (((hf_smooth.continuous.tendsto 0).comp tendsto_inv_atTop_zero).sub
            tendsto_const_nhds).div (tendsto_inv_atTop_zero.sub tendsto_const_nhds)
            (by norm_num)
        simp only [hf0, zero_sub, div_self (by norm_num : (-1 : ℝ) ≠ 0)] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
        have hs1 : s⁻¹ ≠ 1 := fun h ↦ by
          have : s = 1 := by rw [← inv_inv s, h, inv_one]
          linarith
        simp [g, dividedDiff, hs1, hf1]
      have hnum : Tendsto (fun s : ℝ ↦ r s) atTop (𝓝 (1 + (-L))) := by
        refine (hgs_lim.add tendsto_const_nhds).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
        simp [r, qExt, not_le.mpr hs]
      have hdiv := hnum.mul tendsto_inv_atTop_zero
      simp only [mul_zero] at hdiv
      simpa [div_eq_mul_inv] using hdiv
    have huniq := tendsto_nhds_unique (tendsto_slope_atTop hr_mon hr0) hr_lim0
    simpa [dualOpMon] using huniq
  · simp only [dualOpMon, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr htpos)), r, qExt,
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr (inv_pos.mpr htpos))), inv_inv]
    ring

private theorem smooth_dividedDiff_split {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_mon : IsOperatorMonotoneOn (Set.Ioi (-ε)) f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    let g : ℝ → ℝ := fun t ↦ dividedDiff f t 1
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ 1 - g t) ∧
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ t * g t) ∧
    deriv f 1 ∈ Set.Icc (0 : ℝ) 1 := by
  intro g
  have hf_Ici : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f :=
    hf_mon.subset fun x hx ↦ by
      have hx' : 0 ≤ x := hx
      change -ε < x; linarith
  have h1g_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ 1 - g t) :=
    one_sub_dividedDiff_isOperatorMonotoneOn hε hf_smooth hf_mon hf1
  have htg_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ t * g t) :=
    mul_dividedDiff_isOperatorMonotoneOn hf_smooth hf_Ici hf0 hf1
  -- Part C: `deriv f 1 ∈ [0, 1]`
  have hderiv_mem : deriv f 1 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have hmono := hf_Ici.monotoneOn
      have hslope : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹ * (f t - f 1)) (𝓝[>] 1) (𝓝 (deriv f 1)) := by
        have hd := (hf_smooth.differentiable (by simp) 1).hasDerivAt
        exact ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono (1 : ℝ) fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ by
            rw [slope_def_field, div_eq_inv_mul]
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 1 < t := ht
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (sub_nonneg.mpr (hmono (Set.mem_Ici.mpr zero_le_one)
          (Set.mem_Ici.mpr (by linarith)) ht'.le))
    · have hmono := h1g_mon.monotoneOn
      have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
      have hg0 : g 0 = 1 := by simp [g, dividedDiff, hf0, hf1]
      have hg1 : g 1 = deriv f 1 := by simp [g, dividedDiff]
      linarith
  exact ⟨h1g_mon, htg_mon, hderiv_mem⟩

/-- **Hansen's splitting lemma:** If `h` is operator monotone on `[0, ∞)`, continuous at `0`,
with `h 0 = 0` and `h 1 = 1`, then there exists `α ∈ [0, 1]` such that the divided difference
`g(t) := if t = 1 then α else (h t - 1) / (t - 1)` satisfies both
`IsOperatorMonotoneOn (Set.Ici 0) (fun t ↦ 1 - g t)` and
`IsOperatorMonotoneOn (Set.Ici 0) (fun t ↦ t * g t)`. -/
theorem IsOperatorMonotoneOn.exists_dividedDiff_split {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h)
    (hcont0 : ContinuousWithinAt h (Set.Ici (0 : ℝ)) 0)
    (hh0 : h 0 = 0) (hh1 : h 1 = 1) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      let g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
      IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ 1 - g t) ∧
      IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ t * g t) := by
  obtain ⟨ε, f, hε, hfs, hfm, hf0, hf1, hflim⟩ := exists_smooth_approx_opMon hh hcont0 hh0 hh1
  have hsplit : ∀ k,
      IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ 1 - dividedDiff (f k) t 1) ∧
      IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ t * dividedDiff (f k) t 1) ∧
      deriv (f k) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    fun k ↦ smooth_dividedDiff_split (hε k) (hfs k) (hfm k) (hf0 k) (hf1 k)
  obtain ⟨α, hα_mem, σ, hσ_mono, hα_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ (hsplit k).2.2)
  refine ⟨α, hα_mem, ?_, ?_⟩
  · refine isOperatorMonotoneOn_of_tendsto (l := atTop)
      (f := fun k t ↦ 1 - dividedDiff (f (σ k)) t 1)
      (Filter.Eventually.of_forall fun k ↦ (hsplit (σ k)).1) fun t ht ↦ ?_
    refine tendsto_const_nhds.sub ?_
    by_cases ht1 : t = 1
    · subst ht1
      simpa [dividedDiff] using show Tendsto (fun k ↦ deriv (f (σ k)) 1) atTop (𝓝 α) from hα_lim
    · simp only [dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1), hf1]
      exact (((hflim t ht).comp hσ_mono.tendsto_atTop).sub tendsto_const_nhds).div_const (t - 1)
  · refine isOperatorMonotoneOn_of_tendsto (l := atTop)
      (f := fun k t ↦ t * dividedDiff (f (σ k)) t 1)
      (Filter.Eventually.of_forall fun k ↦ (hsplit (σ k)).2.1) fun t ht ↦ ?_
    refine tendsto_const_nhds.mul ?_
    by_cases ht1 : t = 1
    · subst ht1
      simpa [dividedDiff] using show Tendsto (fun k ↦ deriv (f (σ k)) 1) atTop (𝓝 α) from hα_lim
    · simp only [dividedDiff, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1), hf1]
      exact (((hflim t ht).comp hσ_mono.tendsto_atTop).sub tendsto_const_nhds).div_const (t - 1)

end HansenSplitting

end Matrix
