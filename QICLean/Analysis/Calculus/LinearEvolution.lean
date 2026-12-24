/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Linear evolution equations on an interval

## Main results

* `LinearEvolution.exists_solution` — a linear equation `x' = T(t) x` with continuous bounded
  coefficients on `[0, b]` has a solution on all of `[0, b]`.
* `LinearEvolution.norm_le_of_forced_deriv` — if `x' = -i h(t) x + r(t)` with `h(t)` self-adjoint
  and `‖r‖ ≤ F'`, then `‖x(t)‖ ≤ ‖x(0)‖ + F(t) - F(0)`; `LinearEvolution.norm_le_of_forced` is the
  case of a constant bound.
* `LinearEvolution.norm_eq_of_selfAdjoint`, `LinearEvolution.eq_of_selfAdjoint` — conservation of
  the norm and uniqueness for `x' = -i h(t) x`.
* `LinearEvolution.exists_propagator` — the propagator of `x' = -i h(t) x` is an isometry.
-/

@[expose] public section

open Set MeasureTheory
open scoped Nat

namespace LinearEvolution

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global existence for a linear equation with continuous coefficients on `[0, b]`. -/
theorem exists_solution {b : ℝ} (hb : 0 ≤ b) {T : ℝ → E →L[ℝ] E} (hT : ContinuousOn T (Icc 0 b))
    (x₀ : E) : ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 b, HasDerivWithinAt x (T t (x t)) (Icc 0 b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hb⟩)
  let J := Icc (0 : ℝ) b
  have : Nonempty J := ⟨⟨0, le_rfl, hb⟩⟩
  let S : ℝ → E →L[ℝ] E := fun t ↦ T (projIcc 0 b hb t)
  have hS : Continuous S := hT.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t ↦ (projIcc 0 b hb t).property
  have hSM (t : ℝ) : ‖S t‖ ≤ M := hM _ (projIcc 0 b hb t).property
  have hc (f : C(J, E)) : Continuous fun s ↦ S s (f (projIcc 0 b hb s)) :=
    hS.clm_apply (f.continuous.comp continuous_projIcc)
  let N : C(J, E) → C(J, E) := fun f ↦
    ⟨fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, S s (f (projIcc 0 b hb s)),
      continuous_const.add ((intervalIntegral.continuous_primitive
        (fun a c ↦ (hc f).intervalIntegrable a c) 0).comp continuous_subtypeVal)⟩
  have hN (f : C(J, E)) (t : J) :
      N f t = x₀ + ∫ s in (0 : ℝ)..t, S s (f (projIcc 0 b hb s)) := rfl
  have hiter (n : ℕ) (f g : C(J, E)) (t : J) :
      ‖N^[n] f t - N^[n] g t‖ ≤ (M * t) ^ n / n ! * dist f g := by
    induction n generalizing t with
    | zero => simpa [dist_eq_norm] using (f - g).norm_coe_le_norm t
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hN, hN,
        add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _)
          ((hc _).intervalIntegrable _ _)]
      have hbd : ∀ s ∈ Ioc (0 : ℝ) t, ‖S s (N^[n] f (projIcc 0 b hb s)) -
          S s (N^[n] g (projIcc 0 b hb s))‖ ≤ M ^ (n + 1) / n ! * dist f g * s ^ n := by
        intro s hs
        have hsJ : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.trans t.property.2⟩
        rw [← map_sub]
        calc _ ≤ M * ((M * s) ^ n / n ! * dist f g) := by
              refine (S s).le_of_opNorm_le_of_le (hSM s) ?_
              simpa only [projIcc_of_mem hb hsJ] using ih (projIcc 0 b hb s)
          _ = _ := by ring
      refine (intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Filter.Eventually.of_forall hbd)
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _)).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      have : (n ! : ℝ) ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (M * b)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hq0 : 0 ≤ (M * b) ^ n / n ! := div_nonneg (pow_nonneg (mul_nonneg hM0 hb) n) (by positivity)
  have hcontr : ContractingWith ⟨(M * b) ^ n / n !, hq0⟩ N^[n] := by
    refine ⟨by exact_mod_cast hn, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg hq0 dist_nonneg)).mpr fun t ↦ ?_
    refine (hiter n f g t).trans ?_
    have h1 : (0 : ℝ) ≤ t := t.property.1
    have h2 : (t : ℝ) ≤ b := t.property.2
    change _ ≤ (M * b) ^ n / n ! * dist f g
    gcongr
  have : Nonempty C(J, E) := ⟨0⟩
  have hfix := hcontr.isFixedPt_fixedPoint_iterate
  set f := ContractingWith.fixedPoint N^[n] hcontr
  refine ⟨fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, S s (f (projIcc 0 b hb s)), by simp, fun t ht ↦ ?_⟩
  have h1 := (((hc f).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀).hasDerivWithinAt
    (s := Icc 0 b)
  have h2 : f ⟨t, ht⟩ = x₀ + ∫ s in (0 : ℝ)..t, S s (f (projIcc 0 b hb s)) :=
    (congrArg (fun g : C(J, E) ↦ g ⟨t, ht⟩) hfix).symm
  beta_reduce
  rw [← h2]
  simpa [S, projIcc_of_mem hb ht] using h1

end Existence

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The norm grows at most by the integral of the forcing term: `F` is an antiderivative of a bound
`B` of `‖r‖`. -/
theorem norm_le_of_forced_deriv {b : ℝ} {B F : ℝ → ℝ} {h : ℝ → E →L[ℂ] E}
    (hh : ∀ t ∈ Icc 0 b, (h t : E →ₗ[ℂ] E).IsSymmetric) {x r : ℝ → E}
    (hx : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (-Complex.I • h t (x t) + r t) (Icc 0 b) t)
    (hF : ∀ t ∈ Icc 0 b, HasDerivWithinAt F (B t) (Icc 0 b) t)
    (hr : ∀ t ∈ Icc 0 b, ‖r t‖ ≤ B t) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖x t‖ ≤ ‖x 0‖ + (F t - F 0) := by
  have key : ∀ δ : ℝ, 0 < δ → ‖x t‖ ≤ ‖x 0‖ + δ + (F t - F 0) := by
    intro δ hδ
    let f : ℝ → ℝ := fun s ↦ Real.sqrt (‖x s‖ ^ 2 + δ ^ 2)
    have hpos (s : ℝ) : 0 < ‖x s‖ ^ 2 + δ ^ 2 := by positivity
    have hf : ∀ s ∈ Icc 0 b, HasDerivWithinAt f
        ((2 * (inner ℂ (x s) (r s)).re) / (2 * f s)) (Icc 0 b) s := by
      intro s hs
      have h1 : HasDerivWithinAt (fun s ↦ (inner ℂ (x s) (x s) : ℂ).re)
          (2 * (inner ℂ (x s) (r s)).re) (Icc 0 b) s := by
        have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
          (HasDerivWithinAt.inner ℂ (hx s hs) (hx s hs))
        convert! h2 using 1
        have hsym : (inner ℂ (x s) (h s (x s)) : ℂ).im = 0 := by
          have h3 := hh s hs (x s) (x s)
          have h4 := inner_conj_symm (𝕜 := ℂ) (x s) (h s (x s))
          rw [ContinuousLinearMap.coe_coe] at h3
          rw [h3] at h4
          exact Complex.conj_eq_iff_im.mp h4
        have h5 : (inner ℂ (r s) (x s) : ℂ).re = (inner ℂ (x s) (r s) : ℂ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        have h6 : (inner ℂ (h s (x s)) (x s) : ℂ) = inner ℂ (x s) (h s (x s)) :=
          hh s hs (x s) (x s)
        simp only [Complex.reCLM_apply, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.add_re, Complex.mul_re, h5, h6, hsym]
        simp
        ring
      have h2 : ∀ s, (inner ℂ (x s) (x s) : ℂ).re = ‖x s‖ ^ 2 := fun s ↦ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp only [h2] at h1
      exact (h1.add_const (δ ^ 2)).sqrt (hpos s).ne'
    have hbound : ∀ s ∈ Icc 0 b, (2 * (inner ℂ (x s) (r s)).re) / (2 * f s) ≤ B s := by
      intro s hs
      have hfpos : 0 < f s := Real.sqrt_pos.mpr (hpos s)
      rw [div_le_iff₀ (by positivity)]
      have h1 : (inner ℂ (x s) (r s) : ℂ).re ≤ ‖x s‖ * ‖r s‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖x s‖ ≤ f s := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
      have h3 : ‖x s‖ * ‖r s‖ ≤ f s * B s := by gcongr; exact hr s hs
      linarith
    have hmono := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 b)
      (fun s hs ↦ ((hf s hs).sub (hF s hs)).continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs ⊢
        exact (((hf s (Ioo_subset_Icc_self hs)).sub (hF s (Ioo_subset_Icc_self hs))).mono
          Ioo_subset_Icc_self).differentiableWithinAt)
      (C := 0) (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hs' := Ioo_subset_Icc_self hs
        rw [(((hf s hs').sub (hF s hs')).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
        exact sub_nonpos.mpr (hbound s hs'))
      0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
    have h0 : f 0 ≤ ‖x 0‖ + δ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg (x 0), mul_nonneg (norm_nonneg (x 0)) hδ.le]
    have h1 : ‖x t‖ ≤ f t := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
    simp only [sub_zero, zero_mul, Pi.sub_apply] at hmono
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  linarith [key δ hδ]

/-- The norm grows at most linearly under a bounded forcing term. -/
theorem norm_le_of_forced {b B : ℝ} {h : ℝ → E →L[ℂ] E}
    (hh : ∀ t ∈ Icc 0 b, (h t : E →ₗ[ℂ] E).IsSymmetric) {x r : ℝ → E}
    (hx : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (-Complex.I • h t (x t) + r t) (Icc 0 b) t)
    (hr : ∀ t ∈ Icc 0 b, ‖r t‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 b) : ‖x t‖ ≤ ‖x 0‖ + B * t := by
  have := norm_le_of_forced_deriv hh hx (F := fun t ↦ B * t) (B := fun _ ↦ B)
    (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul B).hasDerivWithinAt) hr ht
  simpa using this

/-- The norm is conserved by a self-adjoint generator. -/
theorem norm_eq_of_selfAdjoint {b : ℝ} {h : ℝ → E →L[ℂ] E}
    (hh : ∀ t ∈ Icc 0 b, (h t : E →ₗ[ℂ] E).IsSymmetric) {x : ℝ → E}
    (hx : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (-Complex.I • h t (x t)) (Icc 0 b) t)
    {t : ℝ} (ht : t ∈ Icc 0 b) : ‖x t‖ = ‖x 0‖ := by
  have h0 := norm_le_of_forced (B := 0) hh (r := fun _ ↦ 0) (by simpa using hx) (by simp) ht
  refine le_antisymm (by simpa using h0) ?_
  have hmaps : MapsTo (fun s ↦ t - s) (Icc 0 t) (Icc 0 b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have h1 := norm_le_of_forced (b := t) (B := 0) (h := fun s ↦ -h (t - s))
    (fun s hs y z ↦ by simpa using hh _ (hmaps hs) y z) (x := fun s ↦ x (t - s)) (r := fun _ ↦ 0)
    (fun s hs ↦ by
      have h2 := (hx _ (hmaps hs)).scomp s
        (((hasDerivAt_id s).const_sub t).hasDerivWithinAt (s := Icc 0 t)) hmaps
      simpa [Function.comp_def] using h2) (by simp) (t := t) ⟨ht.1, le_rfl⟩
  simpa using h1

/-- Uniqueness for a self-adjoint generator. -/
theorem eq_of_selfAdjoint {b : ℝ} {h : ℝ → E →L[ℂ] E}
    (hh : ∀ t ∈ Icc 0 b, (h t : E →ₗ[ℂ] E).IsSymmetric) {x y : ℝ → E}
    (hx : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (-Complex.I • h t (x t)) (Icc 0 b) t)
    (hy : ∀ t ∈ Icc 0 b, HasDerivWithinAt y (-Complex.I • h t (y t)) (Icc 0 b) t)
    (h0 : x 0 = y 0) {t : ℝ} (ht : t ∈ Icc 0 b) : x t = y t := by
  have := norm_eq_of_selfAdjoint hh (x := fun s ↦ x s - y s)
    (fun s hs ↦ by
      have h := (hx s hs).fun_sub (hy s hs)
      rwa [← smul_sub, ← map_sub] at h) ht
  simpa [h0, sub_eq_zero] using this

/-- The solutions of `x' = -i h(t) x` on `[0, b]` are the images of their initial values under one
linear isometry. -/
theorem exists_propagator [CompleteSpace E] {b : ℝ} (hb : 0 ≤ b) {h : ℝ → E →L[ℂ] E}
    (hh : ∀ t ∈ Icc 0 b, (h t : E →ₗ[ℂ] E).IsSymmetric) (hc : ContinuousOn h (Icc 0 b)) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ x : ℝ → E,
      (∀ t ∈ Icc 0 b, HasDerivWithinAt x (-Complex.I • h t (x t)) (Icc 0 b) t) →
        x b = U (x 0) := by
  have hc' : ContinuousOn (fun t ↦ ((-Complex.I) • h t).restrictScalars ℝ) (Icc 0 b) :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp_continuousOn
      (hc.fun_const_smul _)
  choose u hu0 hu using fun x₀ ↦ exists_solution hb hc' x₀
  have hbm : b ∈ Icc 0 b := ⟨hb, le_rfl⟩
  refine ⟨⟨⟨⟨fun x₀ ↦ u x₀ b, fun x₀ y₀ ↦ ?_⟩, fun c x₀ ↦ ?_⟩, fun x₀ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · refine eq_of_selfAdjoint hh (hu (x₀ + y₀)) (y := fun t ↦ u x₀ t + u y₀ t) (fun t ht ↦ ?_)
      (by simp only [hu0]) hbm
    refine ((hu x₀ t ht).fun_add (hu y₀ t ht)).congr_deriv ?_
    exact (map_add ((-Complex.I) • h t) _ _).symm
  · refine eq_of_selfAdjoint hh (hu (c • x₀)) (y := fun t ↦ c • u x₀ t) (fun t ht ↦ ?_)
      (by simp only [hu0]) hbm
    refine ((hu x₀ t ht).const_smul c).congr_deriv ?_
    exact (map_smul ((-Complex.I) • h t) _ _).symm
  · exact (norm_eq_of_selfAdjoint hh (hu x₀) hbm).trans (by rw [hu0])
  · exact eq_of_selfAdjoint hh hx (hu (x 0)) (hu0 _).symm hbm

end Norm

end LinearEvolution
