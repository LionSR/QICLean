/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution
public import QICLean.Analysis.Gevrey.ReducedResolvent
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The adiabatic expansion

Let `g(s)`, `s ∈ [0, 1]`, be a smooth path of self-adjoint operators with a one-dimensional
kernel and reduced resolvent `q(s)`. This file constructs the unit vector `φ(s)` of the kernel
with `⟪φ, φ'⟫ = 0` and the vectors of the adiabatic expansion

`φ_{j+1} = β_{j+1} φ + i q φ_j'`,  `β_{j+1}(s) = i ∫₀ˢ ⟪φ', q φ_j'⟫`,

and bounds their derivatives when `g` is of Gevrey class.

Source: Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, Eq.
`eq:adiabatic_recursion` and Lemmas `lem:parallel`, `lem:gs_derivative`, `lem:derivative_bound`.
-/

@[expose] public section

open Set MeasureTheory Gevrey
open scoped ContDiff InnerProductSpace

namespace Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The unit interval of the rescaled time. -/
abbrev J : Set ℝ := Icc 0 1

theorem uniqueDiffOn_J : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one

/-- Application of an operator to a vector, as a real bilinear map. -/
noncomputable def app : (E →L[ℂ] E) →L[ℝ] E →L[ℝ] E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (T : E →L[ℂ] E) (x : E) ↦ T x) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun T x y ↦ map_add T x y) fun c T x ↦ by
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul]) 1
    fun T x ↦ by simpa using T.le_opNorm x

@[simp] theorem app_apply (T : E →L[ℂ] E) (x : E) : app T x = T x := rfl

theorem norm_app_le (T : E →L[ℂ] E) (x : E) : ‖app T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x

/-- The inner product as a real bilinear map. -/
noncomputable def innerR : E →L[ℝ] E →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : E ↦ ⟪x, y⟫_ℂ) (fun x y z ↦ inner_add_left x y z)
      (fun c x y ↦ by
        rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul])
      (fun x y z ↦ inner_add_right x y z) fun c x y ↦ by
        rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]) 1
    fun x y ↦ by simpa using norm_inner_le_norm x y

@[simp] theorem innerR_apply (x y : E) : innerR x y = ⟪x, y⟫_ℂ := rfl

theorem norm_innerR_le (x y : E) : ‖innerR x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y

/-- Scalar multiplication as a real bilinear map. -/
noncomputable def smulR : ℂ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ

@[simp] theorem smulR_apply (z : ℂ) (x : E) : smulR z x = z • x := rfl

theorem norm_smulR_le (z : ℂ) (x : E) : ‖smulR z x‖ ≤ ‖z‖ * ‖x‖ := (norm_smul z x).le

/-- Multiplication by `i`, as a real linear map. -/
noncomputable def mulI : E →L[ℝ] E := smulR Complex.I

@[simp] theorem mulI_apply (x : E) : mulI x = Complex.I • x := rfl

theorem norm_mulI_le : ‖(mulI : E →L[ℝ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [norm_smul]

/-- A smooth gapped path on `[0, 1]`: the derivatives `g k` of a path of self-adjoint operators,
its kernel projection `p`, and the derivatives `q k` of its reduced resolvent. -/
structure GappedPath (g : ℕ → ℝ → E →L[ℂ] E) (p : ℝ → E →L[ℂ] E) (q : ℕ → ℝ → E →L[ℂ] E) :
    Prop where
  jet : IsJet J g
  jet_q : IsJet J q
  symm : ∀ s ∈ J, (g 0 s : E →ₗ[ℂ] E).IsSymmetric
  symm_q : ∀ s ∈ J, (q 0 s : E →ₗ[ℂ] E).IsSymmetric
  reduced : ∀ s ∈ J, IsReducedResolvent (g 0 s) (p s) (q 0 s)

variable {g : ℕ → ℝ → E →L[ℂ] E} {p : ℝ → E →L[ℂ] E} {q : ℕ → ℝ → E →L[ℂ] E}

/-- The derivatives of the generator `-q g'` of parallel transport of the kernel vector. -/
noncomputable def transport (g q : ℕ → ℝ → E →L[ℂ] E) (k : ℕ) (s : ℝ) : E →L[ℂ] E :=
  -bilin (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)) q (fun k ↦ g (k + 1)) k s

/-- The derivatives of the kernel vector `φ` with `φ' = -q g' φ`. -/
structure GroundPath (g q : ℕ → ℝ → E →L[ℂ] E) (φ : ℕ → ℝ → E) : Prop where
  jet : IsJet J φ
  ground : ∀ s ∈ J, g 0 s (φ 0 s) = 0
  norm_eq : ∀ s ∈ J, ‖φ 0 s‖ = 1
  succ : ∀ k, ∀ s ∈ J, φ (k + 1) s = bilin app (transport g q) φ k s

namespace GappedPath

theorem jet_transport (h : GappedPath g p q) : IsJet J (transport g q) := by
  intro k s hs
  exact ((h.jet_q.bilin _ h.jet.shift) k s hs).neg

/-- `p g' p = 0`: first-order perturbation theory at a fixed kernel energy. -/
theorem p_mul_deriv_mul_p (h : GappedPath g p q) {s : ℝ} (hs : s ∈ J) :
    p s * g 1 s * p s = 0 := by
  set m := ContinuousLinearMap.mul ℝ (E →L[ℂ] E)
  -- `g q g = g` on the interval; differentiate and compress with `p`
  have e1 : EqOn (fun t ↦ g 0 t * q 0 t * g 0 t) (g 0) J := by
    intro t ht
    simp only
    rw [(h.reduced t ht).g_mul_q, sub_mul, one_mul]
    have : p t * g 0 t = 0 := by
      have h1 := (h.reduced t ht).q_mul_g
      have h2 := (h.reduced t ht).g_mul_q
      calc p t * g 0 t = (1 - g 0 t * q 0 t) * g 0 t := by rw [h2]; simp
        _ = g 0 t * p t := by rw [sub_mul, one_mul, mul_assoc, h1, mul_sub, mul_one]; simp
        _ = 0 := (h.reduced t ht).g_mul_p
    rw [this, sub_zero]
  have hd := ((h.jet 0 s hs).fun_mul (h.jet_q 0 s hs)).fun_mul (h.jet 0 s hs)
  have hd' := hd.congr (fun t ht ↦ (e1 ht).symm) (e1 hs).symm
  have e2 := (uniqueDiffOn_J s hs).eq_deriv _ (h.jet 0 s hs) hd'
  have hgp := (h.reduced s hs).g_mul_p
  have hpg : p s * g 0 s = 0 := by
    have h1 := (h.reduced s hs).q_mul_g
    have h2 := (h.reduced s hs).g_mul_q
    calc p s * g 0 s = (1 - g 0 s * q 0 s) * g 0 s := by rw [h2]; simp
      _ = g 0 s * p s := by rw [sub_mul, one_mul, mul_assoc, h1, mul_sub, mul_one]; simp
      _ = 0 := hgp
  have hqg := (h.reduced s hs).q_mul_g
  have hgq := (h.reduced s hs).g_mul_q
  have hpp := (h.reduced s hs).p_mul_p
  -- the compressed derivative is `p (g' q g + g q' g + g q g') p = 0`
  have e3 : p s * g 1 s * p s =
      p s * ((g 1 s * q 0 s + g 0 s * q 1 s) * g 0 s + g 0 s * q 0 s * g 1 s) * p s := by
    conv_lhs => rw [show g 1 s = _ from e2]
  rw [e3]
  have t1 : p s * ((g 1 s * q 0 s + g 0 s * q 1 s) * g 0 s) * p s = 0 := by
    simp only [mul_assoc, hgp, mul_zero]
  have t2 : p s * (g 0 s * q 0 s * g 1 s) * p s = 0 := by
    have : p s * (g 0 s * q 0 s * g 1 s) = (p s * g 0 s) * (q 0 s * g 1 s) := by
      simp only [mul_assoc]
    rw [this, hpg, zero_mul, zero_mul]
  rw [mul_add, add_mul, t1, t2, add_zero]

private theorem ground_of_transport (h : GappedPath g p q) {x : ℝ → E}
    (hx : ∀ s ∈ J, HasDerivWithinAt x (transport g q 0 s (x s)) J s) (h0 : g 0 0 (x 0) = 0) :
    ∀ s ∈ J, g 0 s (x s) = 0 := by
  -- the vector `y = g φ` satisfies the linear equation `y' = p g' q y`
  let y : ℝ → E := fun s ↦ g 0 s (x s)
  have hy : ∀ s ∈ J, HasDerivWithinAt y ((p s * g 1 s * q 0 s) (y s)) J s := by
    intro s hs
    have h1 := app.hasDerivWithinAt_of_bilinear (h.jet 0 s hs) (hx s hs)
    refine h1.congr_deriv ?_
    have hr := h.reduced s hs
    have e1 : g 0 s * transport g q 0 s = -g 1 s + p s * g 1 s := by
      simp only [transport, bilin_zero, ContinuousLinearMap.mul_apply', mul_neg]
      rw [← mul_assoc, hr.g_mul_q, sub_mul, one_mul]; abel
    have e2 : p s * g 1 s * q 0 s * g 0 s = p s * g 1 s := by
      rw [mul_assoc, hr.q_mul_g, mul_sub, mul_one, h.p_mul_deriv_mul_p hs, sub_zero]
    have e3 := congrArg (fun T : E →L[ℂ] E ↦ T (x s)) e1
    have e4 := congrArg (fun T : E →L[ℂ] E ↦ T (x s)) e2
    simp only [mul_apply_eq_comp, add_apply, neg_apply] at e3 e4
    simp only [app_apply, y, mul_apply_eq_comp]
    rw [e3, e4]; simp
  have hc : ContinuousOn (fun s ↦ ‖p s * g 1 s * q 0 s‖) J := by
    have hp : ContinuousOn p J := by
      have : ContinuousOn (fun s ↦ 1 - g 0 s * q 0 s) J :=
        continuousOn_const.sub ((h.jet.continuousOn 0).mul (h.jet_q.continuousOn 0))
      exact this.congr fun s hs ↦ by simp [(h.reduced s hs).g_mul_q]
    exact ((hp.mul (h.jet.continuousOn 1)).mul (h.jet_q.continuousOn 0)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := M) (f := y)
    (f' := fun s ↦ (p s * g 1 s * q 0 s) (y s)) (a := 0) (b := 1)
    (fun s hs ↦ (hy s hs).continuousWithinAt)
    (fun s hs ↦ (hy s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) (by simp [y, h0])
    (fun s hs ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
      gcongr
      simpa using hM s (Ico_subset_Icc_self hs)))
  exact this

private theorem norm_of_transport (h : GappedPath g p q) {x : ℝ → E}
    (hx : ∀ s ∈ J, HasDerivWithinAt x (transport g q 0 s (x s)) J s) (h0 : g 0 0 (x 0) = 0)
    (hn : ‖x 0‖ = 1) : ∀ s ∈ J, ‖x s‖ = 1 := by
  have hground := h.ground_of_transport hx h0
  -- the norm is constant because `φ' ⟂ φ`
  have horth : ∀ s ∈ J, ⟪x s, transport g q 0 s (x s)⟫_ℂ = 0 := by
    intro s hs
    have hr := h.reduced s hs
    have hqx : q 0 s (x s) = 0 := by
      have h1 : p s (x s) = x s := by
        have := congrArg (fun T : E →L[ℂ] E ↦ T (x s)) hr.q_mul_g
        simp only [mul_apply_eq_comp, hground s hs, map_zero, sub_apply,
          one_apply_eq_self] at this
        exact (sub_eq_zero.mp this.symm).symm
      have h2 := congrArg (fun T : E →L[ℂ] E ↦ T (x s)) hr.q_mul_p
      simpa only [mul_apply_eq_comp, h1, zero_apply] using h2
    have h3 := h.symm_q s hs (x s) (g 1 s (x s))
    simp only [ContinuousLinearMap.coe_coe, hqx, inner_zero_left] at h3
    simp [transport, ← h3]
  have hsq : ∀ s ∈ J, ⟪x s, x s⟫_ℂ = ⟪x 0, x 0⟫_ℂ := by
    intro s hs
    refine constant_of_derivWithin_zero (f := fun s ↦ ⟪x s, x s⟫_ℂ) (a := 0) (b := 1)
      (fun t ht ↦ (HasDerivWithinAt.inner ℂ (hx t ht) (hx t ht)).differentiableWithinAt)
      (fun t ht ↦ ?_) s hs
    have ht' := Ico_subset_Icc_self ht
    rw [(HasDerivWithinAt.inner ℂ (hx t ht') (hx t ht')).derivWithin (uniqueDiffOn_J t ht')]
    have h1 := horth t ht'
    have h2 : ⟪transport g q 0 t (x t), x t⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h1, map_zero]
    simp [h1, h2]
  intro s hs
  have h1 := hsq s hs
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn] at h1
  have h2 : ‖x s‖ ^ 2 = 1 := by
    have h3 : ((‖x s‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h1
    exact_mod_cast h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- **The parallel transported ground state.** It exists for every normalized initial vector of
the kernel. -/
theorem exists_groundPath [CompleteSpace E] (h : GappedPath g p q) {φ₀ : E} (h0 : g 0 0 φ₀ = 0)
    (hn : ‖φ₀‖ = 1) : ∃ φ : ℕ → ℝ → E, GroundPath g q φ ∧ φ 0 0 = φ₀ := by
  have hT := h.jet_transport
  obtain ⟨x, hx0, hx⟩ := LinearEvolution.exists_solution (E := E) zero_le_one
    (T := fun s ↦ app (transport g q 0 s))
    ((app (E := E)).continuous.comp_continuousOn (hT.continuousOn 0)) φ₀
  -- smoothness of the solution
  have hsm : ContDiffOn ℝ ∞ x J := by
    refine ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) (u := univ)
      (f := fun s y ↦ app (transport g q 0 s) y) ?_ hx (fun _ _ ↦ mem_univ _)
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ app (transport g q 0 z.1)) (J ×ˢ univ) :=
      (app (E := E)).contDiff.comp_contDiffOn
        ((hT.contDiffOn uniqueDiffOn_J).comp contDiffOn_fst fun z hz ↦ hz.1)
    exact h1.clm_apply contDiffOn_snd
  obtain ⟨φ, hφ, hφ0⟩ : ∃ φ : ℕ → ℝ → E, IsJet J φ ∧ φ 0 = x :=
    ⟨fun k ↦ iteratedDerivWithin k x J, isJet_iteratedDerivWithin uniqueDiffOn_J hsm, by simp⟩
  have hsucc : ∀ k, ∀ s ∈ J, φ (k + 1) s = bilin app (transport g q) φ k s := by
    intro k s hs
    have hu : IsJet J fun k ↦ φ (k + 1) := hφ.shift
    have hv : IsJet J (bilin app (transport g q) φ) :=
      Gevrey.IsJet.bilin (E := E →L[ℂ] E) (F := E) (G := E) app hT hφ
    refine hu.unique uniqueDiffOn_J hv (fun t ht ↦ ?_) k hs
    have h2 := hφ 0 t ht
    rw [hφ0] at h2
    rw [bilin_zero, hφ0]
    exact (uniqueDiffOn_J t ht).eq_deriv _ h2 (hx t ht)
  exact ⟨φ, ⟨hφ, fun s hs ↦ by rw [hφ0]; exact h.ground_of_transport hx (by rw [hx0, h0]) s hs,
    fun s hs ↦ by rw [hφ0]; exact h.norm_of_transport hx (by rw [hx0, h0]) (by rw [hx0, hn]) s hs,
    hsucc⟩, by rw [hφ0, hx0]⟩

end GappedPath

end Adiabatic
