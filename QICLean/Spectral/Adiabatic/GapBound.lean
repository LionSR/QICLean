/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution
public import QICLean.Spectral.Adiabatic.BandDerivative
public import QICLean.Spectral.Adiabatic.Expansion
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The adiabatic theorem of Jansen, Ruskai and Seiler

Let `H(s)`, `0 ≤ s ≤ 1`, be a twice continuously differentiable path of bounded self-adjoint
operators on a Hilbert space, and let `P(s)` be the spectral projection of a band bordered by gaps
which contains `m(s)` points of the spectrum, separated by `g(s)` from the rest. Let
`U' = -i τ H U`, `U(0) = 1`, and `P_τ(s) = U(s) P(0) U(s)*`. Then `‖P_τ(s) - P(s)‖ ≤ A(s)`, and a
state which starts in `P(0)` is found outside `P(s)` with probability at most `A(s)²`, where
`τ A(s)` is

`(√m ‖P'‖ / g)(0) + (√m ‖P'‖ / g)(s)`
`+ ∫₀ˢ (√m (‖(1 - P) P'' P‖ + ‖P'‖²) / g + 2 m ‖H'‖ ‖P'‖ / g²)`,

which is at most

`(m ‖H'‖ / g²)(0) + (m ‖H'‖ / g²)(s) + ∫₀ˢ (m ‖H''‖ / g² + 7 m √m ‖H'‖² / g³)`.

The proof does not use the adiabatic evolution: with `Z` the solution of `H Z - Z H = (1 - P) P' P`
in the block `(1 - P) · P`, the vector `(1 - P) ψ - (i/τ) Z ψ` solves the adiabatic evolution
equation with a forcing term of order `1/τ`.

## Main results

* `Adiabatic.BandPath.norm_evolved_proj_sub_le`, `Adiabatic.BandPath.norm_evolved_proj_sub_le'` —
  the two forms of `A(s)`, Theorem 3 of the source; `Adiabatic.BandPath.bound_le` compares them.
* `Adiabatic.BandPath.transition_le` — the transition probability is at most `A(s)²`.
* `Adiabatic.BandPath.exists_norm_evolved_proj_sub_le` — Theorem 1 of the source, for bounded
  operators.
* `Adiabatic.BandPath.norm_evolved_proj_sub_le_of_gap` — the bound for constant `m` and `g`.

The integrals of the source contain the functions `m(s)` and `g(s)`; the integrability of the
integrand is a hypothesis here, since the integral has no meaning otherwise. The interval of the
source is taken to be `[0, 1]`; a longer interval is reduced to it by rescaling `s` and `τ`.

## References

* S. Jansen, M.-B. Ruskai, R. Seiler, *Bounds for the adiabatic approximation with applications to
  quantum computation*, J. Math. Phys. 48, 102111 (2007), arXiv:quant-ph/0603175, Theorem 3.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Adiabatic

local notation "J" => Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem hasDerivWithinAt_apply {T : ℝ → E →L[ℂ] E} {T' : E →L[ℂ] E} {x : ℝ → E} {x' : E}
    {I : Set ℝ} {s : ℝ} (hT : HasDerivWithinAt T T' I s) (hx : HasDerivWithinAt x x' I s) :
    HasDerivWithinAt (fun t ↦ T t (x t)) (T' (x s) + T s x') I s :=
  ((app (E := E)).hasFDerivAt.comp_hasDerivWithinAt s hT).clm_apply hx

variable [CompleteSpace E]

/-- A vector which starts in the range of the projection `p(0)` stays close to the range of `p(s)`:
the estimate in terms of a solution `Z` of the commutator equation. -/
theorem norm_complement_le {H p p₁ Z Z₁ : ℝ → E →L[ℂ] E} {τ : ℝ} (hτ : 0 < τ)
    (hH : ∀ s ∈ J, IsSelfAdjoint (H s)) (hp : ∀ s ∈ J, IsStarProjection (p s))
    (hcomm : ∀ s ∈ J, H s * p s = p s * H s) (hd : ∀ s ∈ J, HasDerivWithinAt p (p₁ s) J s)
    (hc : ContinuousOn p₁ J) (hoff : ∀ s ∈ J, p₁ s * p s + p s * p₁ s = p₁ s)
    (hdZ : ∀ s ∈ J, HasDerivWithinAt Z (Z₁ s) J s) (hcZ : ContinuousOn Z₁ J)
    (hb : ∀ s ∈ J, (1 - p s) * Z s * p s = Z s)
    (he : ∀ s ∈ J, H s * Z s - Z s * H s = (1 - p s) * p₁ s * p s) {ψ : ℝ → E}
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • H s (ψ s)) J s)
    (h0 : p 0 (ψ 0) = ψ 0) {s : ℝ} (hs : s ∈ J) :
    ‖(1 - p s) (ψ s)‖ ≤ 1 / τ * (‖Z 0‖ + ‖Z s‖ +
      ∫ t in (0 : ℝ)..s, (‖(1 - p t) * Z₁ t * p t‖ + ‖Z t‖ * ‖p₁ t‖)) * ‖ψ 0‖ := by
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have hIτ : Complex.I * τ ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hτ.ne')
  let c : ℂ := (Complex.I * τ)⁻¹
  have hcn : ‖c‖ = 1 / τ := by simp [c, abs_of_pos hτ]
  let h : ℝ → E →L[ℂ] E := fun t ↦ (τ : ℂ) • H t + Complex.I • (p₁ t * p t - p t * p₁ t)
  let k : ℝ → ℝ := fun t ↦ ‖(1 - p t) * Z₁ t * p t‖ + ‖Z t‖ * ‖p₁ t‖
  let r : ℝ → E := fun t ↦ c • ((1 - p t) * Z₁ t * p t + Z t * p₁ t * (1 - p t)) (ψ t)
  let x : ℝ → E := fun t ↦ (1 - p t) (ψ t) + c • Z t (ψ t)
  have hpc : ContinuousOn p J := fun t ht ↦ (hd t ht).continuousWithinAt
  have hZc : ContinuousOn Z J := fun t ht ↦ (hdZ t ht).continuousWithinAt
  have hkc : ContinuousOn k J :=
    ((((continuousOn_const.sub hpc).mul hcZ).mul hpc).norm).add (hZc.norm.mul hc.norm)
  have hp1 : ∀ t ∈ J, star (p₁ t) = p₁ t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun u ↦ star (p u)) (star (p₁ t)) J t := (hd t ht).star
    refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (h1.congr (fun u hu ↦ ?_) ?_) (hd t ht)
    · exact (hp u hu).isSelfAdjoint.star_eq.symm
    · exact (hp t ht).isSelfAdjoint.star_eq.symm
  have hhs : ∀ t ∈ J, (h t : E →ₗ[ℂ] E).IsSymmetric := fun t ht ↦ by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_
    have hps := (hp t ht).isSelfAdjoint.star_eq
    change star _ = _
    simp only [h, star_add, star_smul, star_sub, star_mul, hps, hp1 t ht, (hH t ht).star_eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hψn : ∀ t ∈ J, ‖ψ t‖ = ‖ψ 0‖ := fun t ht ↦
    LinearEvolution.norm_eq_of_selfAdjoint (h := fun t ↦ (τ : ℂ) • H t) (fun u hu ↦ by
      refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_
      change star _ = _
      rw [star_smul, (hH u hu).star_eq, Complex.star_def, Complex.conj_ofReal]) hψ ht
  have hdx : ∀ t ∈ J, HasDerivWithinAt x (-Complex.I • h t (x t) + r t) J t := fun t ht ↦ by
    have h1 := (hasDerivWithinAt_apply ((hasDerivWithinAt_const t J (1 : E →L[ℂ] E)).sub (hd t ht))
      (hψ t ht)).add ((hasDerivWithinAt_apply (hdZ t ht) (hψ t ht)).const_smul c)
    refine h1.congr_deriv ?_
    set P := p t
    set Q := 1 - P with hQ
    have hpp : P * P = P := (hp t ht).isIdempotentElem
    have hqq : Q * Q = Q := (hp t ht).one_sub.isIdempotentElem
    have hqp : Q * P = 0 := by rw [hQ, sub_mul, one_mul, hpp, sub_self]
    have hpq : P * Q = 0 := by rw [hQ, mul_sub, mul_one, hpp, sub_self]
    obtain ⟨o1, o2⟩ := offDiagonal_of_idempotent (A := E →L[ℂ] E) hpp (hoff t ht)
    have hPZ : P * Z t = 0 := by rw [← hb t ht, ← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul]
    have hZP : Z t * P = Z t := by
      conv_lhs => rw [← hb t ht, mul_assoc _ P P, hpp]
      exact hb t ht
    have hHQ : H t * Q = Q * H t := by rw [hQ, mul_sub, sub_mul, hcomm t ht, one_mul, mul_one]
    -- the block of the derivative of `Z`
    have hZ1 : Z₁ t = -(p₁ t * Z t) + Q * Z₁ t * P + Z t * p₁ t := by
      have e1 := (((hasDerivWithinAt_const t J (1 : E →L[ℂ] E)).sub (hd t ht)).mul (hdZ t ht)).mul
        (hd t ht)
      have e2 := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
        (e1.congr (fun u hu ↦ (hb u hu).symm) (hb t ht).symm) (hdZ t ht)
      refine e2.symm.trans ?_
      have hQZ : Q * Z t = Z t := by rw [hQ, sub_mul, one_mul, hPZ, sub_zero]
      change ((0 - p₁ t) * Z t + Q * Z₁ t) * P + Q * Z t * p₁ t = _
      rw [hQZ, add_mul, zero_sub, neg_mul, neg_mul, mul_assoc (p₁ t), hZP]
    have hZp : Z t * p₁ t = Z t * p₁ t * Q := by
      have : Z t * p₁ t * P = 0 := by rw [← hZP, mul_assoc (Z t), mul_assoc, o1, mul_zero]
      rw [hQ, mul_sub, mul_one, this, sub_zero]
    have hop : (0 - p₁ t) - (Complex.I * τ) • (Q * H t) +
        c • (Z₁ t - (Complex.I * τ) • (Z t * H t)) =
        -((Complex.I * τ) • (H t * (Q + c • Z t))) +
          (p₁ t * P - P * p₁ t) * (Q + c • Z t) +
          c • (Q * Z₁ t * P + Z t * p₁ t * Q) := by
      have hcI : c * (Complex.I * τ) = 1 := inv_mul_cancel₀ hIτ
      have hcI' : (Complex.I * τ) * c = 1 := mul_inv_cancel₀ hIτ
      have e3 : (p₁ t * P - P * p₁ t) * Z t = -(p₁ t * Z t) := by
        have : p₁ t * Z t = P * p₁ t * Z t := by
          conv_lhs => rw [← hoff t ht, add_mul, mul_assoc (p₁ t), hPZ, mul_zero, zero_add]
        rw [sub_mul, mul_assoc (p₁ t), hPZ, mul_zero, zero_sub, ← this]
      have e4 : (p₁ t * P - P * p₁ t) * Q = -(P * p₁ t) := by
        rw [sub_mul, mul_assoc, hpq, mul_zero, zero_sub, hQ, mul_sub, mul_one, o1, sub_zero]
      have e5 : p₁ t = Q * p₁ t * P + P * p₁ t := by
        rw [hQ, sub_mul, sub_mul, one_mul, o1, sub_zero, hoff t ht]
      have e6 : H t * Z t = Z t * H t + Q * p₁ t * P := by rw [← he t ht]; abel
      rw [mul_add, mul_add, e4, mul_smul_comm, mul_smul_comm, e3, hHQ, e6, smul_sub, smul_smul, hcI,
        one_smul, smul_add, smul_smul, hcI', one_smul, ← hZp]
      nth_rewrite 1 [e5]
      nth_rewrite 1 [hZ1]
      simp only [smul_add, smul_neg]
      abel
    have hv := congrArg (fun T : E →L[ℂ] E ↦ T (ψ t)) hop
    have hL (T : E →L[ℂ] E) (v : E) : T (-Complex.I • (τ : ℂ) • v) = -((Complex.I * τ) • T v) := by
      rw [map_smul, map_smul, neg_smul, mul_smul]
    refine Eq.trans ?_ (hv.trans ?_)
    · change (0 - p₁ t) (ψ t) + Q (-Complex.I • (τ : ℂ) • H t (ψ t)) +
        c • (Z₁ t (ψ t) + Z t (-Complex.I • (τ : ℂ) • H t (ψ t))) = _
      rw [hL, hL, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rfl
    · change -((Complex.I * τ) • H t (x t)) + (p₁ t * P - P * p₁ t) (x t) + r t =
        -Complex.I • ((τ : ℂ) • H t (x t) + Complex.I • (p₁ t * P - P * p₁ t) (x t)) + r t
      rw [smul_add, smul_smul (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        neg_smul, mul_smul]
  have hkpos : ∀ t, 0 ≤ k t := fun t ↦ by positivity
  have hr : ∀ t ∈ J, ‖r t‖ ≤ 1 / τ * k t * ‖ψ 0‖ := fun t ht ↦ by
    rw [norm_smul, hcn, mul_assoc (1 / τ)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hτ).le
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hψn t ht]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ ‖Z t‖ * ‖p₁ t‖ * ‖1 - p t‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ‖Z t‖ * ‖p₁ t‖ * 1 := by gcongr; exact norm_proj_le (hp t ht).one_sub
      _ = _ := mul_one _
  let k' : ℝ → ℝ := fun t ↦ k (projIcc 0 1 zero_le_one t)
  have hk'c : Continuous k' := hkc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t ↦ (projIcc 0 1 zero_le_one t).property
  have hk' : ∀ t ∈ J, k' t = k t := fun t ht ↦ by simp only [k', projIcc_of_mem zero_le_one ht]
  let F : ℝ → ℝ := fun t ↦ 1 / τ * (∫ u in (0 : ℝ)..t, k' u) * ‖ψ 0‖
  have hF : ∀ t ∈ J, HasDerivWithinAt F (1 / τ * k t * ‖ψ 0‖) J t := fun t ht ↦ by
    rw [← hk' t ht]
    exact (((hk'c.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul _).mul_const
      _).hasDerivWithinAt
  have hx := LinearEvolution.norm_le_of_forced_deriv (b := 1) hhs hdx hF hr hs
  have hx0 : x 0 = c • Z 0 (ψ 0) := by
    simp only [x]
    rw [sub_apply, h0]; simp
  have hF0 : F 0 = 0 := by simp [F]
  have hFs : F s = 1 / τ * (∫ u in (0 : ℝ)..s, k u) * ‖ψ 0‖ := by
    simp only [F]
    rw [intervalIntegral.integral_congr fun u hu ↦ hk' u ?_]
    rw [uIcc_of_le hs.1] at hu
    exact ⟨hu.1, hu.2.trans hs.2⟩
  have hcZn (t : ℝ) (ht : t ∈ J) : ‖c • Z t (ψ t)‖ ≤ 1 / τ * ‖Z t‖ * ‖ψ 0‖ := by
    rw [norm_smul, hcn, mul_assoc, ← hψn t ht]
    gcongr
    exact (Z t).le_opNorm _
  have hfin : ‖(1 - p s) (ψ s)‖ ≤ ‖x s‖ + ‖c • Z s (ψ s)‖ := by
    have : (1 - p s) (ψ s) = x s - c • Z s (ψ s) := by simp only [x]; abel
    rw [this]; exact norm_sub_le _ _
  rw [hx0, hF0, hFs, sub_zero] at hx
  calc _ ≤ 1 / τ * ‖Z 0‖ * ‖ψ 0‖ + 1 / τ * (∫ u in (0 : ℝ)..s, k u) * ‖ψ 0‖ +
        1 / τ * ‖Z s‖ * ‖ψ 0‖ := by linarith [hcZn 0 h0J, hcZn s hs]
    _ = _ := by simp only [k]; ring

theorem star_mul_self_apply_norm {U : E →L[ℂ] E} (h : star U * U = 1) (x : E) : ‖U x‖ = ‖x‖ := by
  have h1 : (inner ℂ (U x) (U x) : ℂ) = inner ℂ x x := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun T : E →L[ℂ] E ↦ (inner ℂ x (T x) : ℂ)) h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- The propagator of a self-adjoint generator is unitary. -/
theorem propagator_unitary {H U : ℝ → E →L[ℂ] E} {τ : ℝ} (hH : ∀ s ∈ J, IsSelfAdjoint (H s))
    (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s) (hU0 : U 0 = 1) {s : ℝ}
    (hs : s ∈ J) : star (U s) * U s = 1 := by
  have h1 : ∀ t ∈ J, HasDerivWithinAt (fun t ↦ star (U t) * U t) 0 J t := fun t ht ↦ by
    refine ((hU t ht).star.mul (hU t ht)).congr_deriv ?_
    rw [star_smul, star_mul, (hH t ht).star_eq, smul_mul_assoc, mul_smul_comm, mul_assoc,
      ← add_smul]
    simp
  have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1
    (fun _ _ ↦ by simp) (x := 0) (y := s) ⟨le_rfl, zero_le_one⟩ hs
  rw [zero_mul, hU0, star_one, one_mul] at h2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- The propagator of a self-adjoint generator is surjective. -/
theorem propagator_unitary' {H U : ℝ → E →L[ℂ] E} {τ : ℝ} (hH : ∀ s ∈ J, IsSelfAdjoint (H s))
    (hHc : ContinuousOn H J)
    (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s) (hU0 : U 0 = 1) {s : ℝ}
    (hs : s ∈ J) : U s * star (U s) = 1 := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hHc
  let V : ℝ → E →L[ℂ] E := fun t ↦ U t * star (U t) - 1
  have h1 : ∀ t ∈ J, HasDerivWithinAt V (-(Complex.I * τ) • (H t * V t - V t * H t)) J t :=
    fun t ht ↦ by
      refine (((hU t ht).mul (hU t ht).star).sub_const 1).congr_deriv ?_
      rw [star_smul, star_mul, (hH t ht).star_eq, smul_mul_assoc, mul_smul_comm]
      have : star (-(Complex.I * (τ : ℂ))) = Complex.I * τ := by simp
      rw [this, neg_smul, neg_smul, neg_add_eq_sub, ← smul_sub, ← smul_neg]
      congr 1
      simp only [V]
      noncomm_ring
  have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := ‖τ‖ * (2 * R)) (ε := 0)
    (a := 0) (b := 1) (f := V) (fun t ht ↦ (h1 t ht).continuousWithinAt)
    (fun t ht ↦ (h1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by simp [V, hU0]) (fun t ht ↦ by
        rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, add_zero,
          mul_assoc]
        gcongr
        have hRt := hR t (Ico_subset_Icc_self ht)
        calc _ ≤ ‖H t‖ * ‖V t‖ + ‖V t‖ * ‖H t‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ R * ‖V t‖ + ‖V t‖ * R := by gcongr
          _ = _ := by ring) s hs
  rw [gronwallBound_ε0_δ0] at h2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- The difference of two projections is at most the larger of its two off-diagonal blocks. -/
theorem norm_proj_sub_le {A : Type*} [CStarAlgebra A] {p q : A} {c : ℝ} (hc : 0 ≤ c)
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h1 : ‖(1 - q) * p‖ ≤ c)
    (h2 : ‖q * (1 - p)‖ ≤ c) : ‖p - q‖ ≤ c := by
  have hpp := hp.isIdempotentElem
  have hqq := hq.isIdempotentElem
  have h3 : p - q = (1 - q) * p + -(q * (1 - p)) := by noncomm_ring
  rw [h3]
  refine norm_add_le_of_orthogonal hc hp h1 (by rwa [norm_neg]) ?_ ?_ ?_
  · rw [mul_assoc, hpp]
  · rw [neg_mul, mul_assoc, hp.one_sub.isIdempotentElem]
  · rw [star_mul, hq.one_sub.isSelfAdjoint.star_eq, mul_neg, mul_assoc, ← mul_assoc (1 - q),
      sub_mul, one_mul, hqq, sub_self, zero_mul, mul_zero, neg_zero]

/-- Both off-diagonal blocks of the evolved projection, in terms of a solution `Z` of the
commutator equation. -/
theorem norm_evolved_sub_le {H p p₁ Z Z₁ U : ℝ → E →L[ℂ] E} {τ : ℝ} (hτ : 0 < τ)
    (hH : ∀ s ∈ J, IsSelfAdjoint (H s)) (hp : ∀ s ∈ J, IsStarProjection (p s))
    (hcomm : ∀ s ∈ J, H s * p s = p s * H s) (hd : ∀ s ∈ J, HasDerivWithinAt p (p₁ s) J s)
    (hc : ContinuousOn p₁ J) (hoff : ∀ s ∈ J, p₁ s * p s + p s * p₁ s = p₁ s)
    (hdZ : ∀ s ∈ J, HasDerivWithinAt Z (Z₁ s) J s) (hcZ : ContinuousOn Z₁ J)
    (hb : ∀ s ∈ J, (1 - p s) * Z s * p s = Z s)
    (he : ∀ s ∈ J, H s * Z s - Z s * H s = (1 - p s) * p₁ s * p s)
    (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s) (hU0 : U 0 = 1)
    (hHc : ContinuousOn H J) {s : ℝ} (hs : s ∈ J) :
    ‖U s * p 0 * star (U s) - p s‖ ≤ 1 / τ * (‖Z 0‖ + ‖Z s‖ +
      ∫ t in (0 : ℝ)..s, (‖(1 - p t) * Z₁ t * p t‖ + ‖Z t‖ * ‖p₁ t‖)) := by
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  set c := 1 / τ * (‖Z 0‖ + ‖Z s‖ +
      ∫ t in (0 : ℝ)..s, (‖(1 - p t) * Z₁ t * p t‖ + ‖Z t‖ * ‖p₁ t‖)) with hcdef
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ t in (0 : ℝ)..s, (‖(1 - p t) * Z₁ t * p t‖ + ‖Z t‖ * ‖p₁ t‖) :=
      intervalIntegral.integral_nonneg hs.1 fun t _ ↦ by positivity
    positivity
  have hUu := propagator_unitary hH hU hU0 hs
  have hdψ (φ : E) : ∀ t ∈ J, HasDerivWithinAt (fun t ↦ U t φ)
      (-Complex.I • (τ : ℂ) • H t (U t φ)) J t := fun t ht ↦ by
    refine (hasDerivWithinAt_apply (hU t ht) (hasDerivWithinAt_const t J φ)).congr_deriv ?_
    rw [map_zero, add_zero, smul_smul]
    simp
  have hUs : ‖star (U s)‖ ≤ 1 := by
    rw [norm_star]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [star_mul_self_apply_norm hUu, one_mul]
  -- the block `(1 - p(s)) U(s) p(0)`
  have hA : ‖(1 - p s) * U s * p 0‖ ≤ c :=
    ContinuousLinearMap.opNorm_le_bound _ hc0 fun x ↦ by
      have h1 := norm_complement_le hτ hH hp hcomm hd hc hoff hdZ hcZ hb he (hdψ (p 0 x)) (by
        rw [hU0]
        change p 0 (p 0 x) = p 0 x
        exact congrArg (fun T : E →L[ℂ] E ↦ T x) (hp 0 h0J).isIdempotentElem) hs
      rw [hU0] at h1
      refine h1.trans ?_
      have h2 : ‖(1 : E →L[ℂ] E) (p 0 x)‖ ≤ ‖x‖ :=
        ((p 0).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le (hp 0 h0J)))
      exact mul_le_mul_of_nonneg_left h2 hc0
  -- the block `p(s) U(s) (1 - p(0))`
  have hB : ‖p s * U s * (1 - p 0)‖ ≤ c :=
    ContinuousLinearMap.opNorm_le_bound _ hc0 fun x ↦ by
      have hbs : ∀ t ∈ J, p t * star (Z t) * (1 - p t) = star (Z t) := fun t ht ↦ by
        have := congrArg star (hb t ht)
        rwa [star_mul, star_mul, (hp t ht).isSelfAdjoint.star_eq,
          (hp t ht).one_sub.isSelfAdjoint.star_eq, ← mul_assoc] at this
      have hp1 : ∀ t ∈ J, star (p₁ t) = p₁ t := fun t ht ↦ by
        have h1 : HasDerivWithinAt (fun u ↦ star (p u)) (star (p₁ t)) J t := (hd t ht).star
        refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (h1.congr (fun u hu ↦ ?_) ?_)
          (hd t ht)
        · exact (hp u hu).isSelfAdjoint.star_eq.symm
        · exact (hp t ht).isSelfAdjoint.star_eq.symm
      have h1 := norm_complement_le (p := fun t ↦ 1 - p t) (p₁ := fun t ↦ -p₁ t)
        (Z := fun t ↦ star (Z t)) (Z₁ := fun t ↦ star (Z₁ t)) hτ hH (fun t ht ↦ (hp t ht).one_sub)
        (fun t ht ↦ by rw [mul_sub, sub_mul, hcomm t ht, one_mul, mul_one])
        (fun t ht ↦ (hd t ht).const_sub 1) hc.neg
        (fun t ht ↦ by
          have := hoff t ht
          calc _ = -(p₁ t + p₁ t) + (p₁ t * p t + p t * p₁ t) := by noncomm_ring
            _ = _ := by rw [this]; abel)
        (fun t ht ↦ (hdZ t ht).star) hcZ.star
        (fun t ht ↦ by rw [sub_sub_cancel]; exact hbs t ht)
        (fun t ht ↦ by
          have := congrArg star (he t ht)
          rw [star_sub, star_mul, star_mul, (hH t ht).star_eq, star_mul, star_mul, hp1 t ht,
            (hp t ht).isSelfAdjoint.star_eq, (hp t ht).one_sub.isSelfAdjoint.star_eq,
            ← mul_assoc] at this
          rw [sub_sub_cancel, mul_neg, neg_mul, ← this]; abel)
        (hdψ ((1 - p 0) x)) (by
          rw [hU0]
          change (1 - p 0) ((1 - p 0) x) = (1 - p 0) x
          exact congrArg (fun T : E →L[ℂ] E ↦ T x) (hp 0 h0J).one_sub.isIdempotentElem) hs
      rw [hU0] at h1
      have h3 : ∀ t ∈ J, ‖(1 - (1 - p t)) * star (Z₁ t) * (1 - p t)‖ =
          ‖(1 - p t) * Z₁ t * p t‖ := fun t ht ↦ by
        rw [sub_sub_cancel, ← norm_star ((1 - p t) * Z₁ t * p t), star_mul, star_mul,
          (hp t ht).isSelfAdjoint.star_eq, (hp t ht).one_sub.isSelfAdjoint.star_eq, ← mul_assoc]
      have h4 : (∫ t in (0 : ℝ)..s, (‖(1 - (1 - p t)) * star (Z₁ t) * (1 - p t)‖ +
          ‖star (Z t)‖ * ‖-p₁ t‖)) =
          ∫ t in (0 : ℝ)..s, (‖(1 - p t) * Z₁ t * p t‖ + ‖Z t‖ * ‖p₁ t‖) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hs.1] at ht
        rw [h3 t ⟨ht.1, ht.2.trans hs.2⟩, norm_star, norm_neg]
      rw [h4, norm_star, norm_star, sub_sub_cancel] at h1
      refine h1.trans ?_
      have h2 : ‖(1 : E →L[ℂ] E) ((1 - p 0) x)‖ ≤ ‖x‖ :=
        ((1 - p 0).le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le (hp 0 h0J).one_sub))
      exact mul_le_mul_of_nonneg_left h2 hc0
  have hUu' := propagator_unitary' hH hHc hU hU0 hs
  have hUs' (T : E →L[ℂ] E) : ‖T * star (U s)‖ ≤ ‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hUs)
  refine norm_proj_sub_le hc0 ⟨?_, ?_⟩ (hp s hs) ?_ ?_
  · change U s * p 0 * star (U s) * (U s * p 0 * star (U s)) = _
    calc _ = U s * (p 0 * (star (U s) * U s) * p 0) * star (U s) := by simp only [mul_assoc]
      _ = _ := by rw [hUu, mul_one, (hp 0 h0J).isIdempotentElem]
  · change star _ = _
    rw [star_mul, star_mul, star_star, (hp 0 h0J).isSelfAdjoint.star_eq, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc]
    exact (hUs' _).trans hA
  · have : p s * (1 - U s * p 0 * star (U s)) = p s * U s * (1 - p 0) * star (U s) := by
      conv_lhs => rw [← hUu']
      noncomm_ring
    rw [this]
    exact (hUs' _).trans hB

namespace BandPath

variable {H H₁ H₂ : ℝ → E →L[ℂ] E} {a b : ℝ → ℝ} {S : ℝ → Finset ℝ} {g : ℝ → ℝ}
  {U : ℝ → E →L[ℂ] E} {τ : ℝ}

/-- The propagator of `ψ' = -i τ H(s) ψ`. -/
theorem exists_propagator (h : BandPath H H₁ H₂ a b S g) (τ : ℝ) :
    ∃ U : ℝ → E →L[ℂ] E, U 0 = 1 ∧
      ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s := by
  let L : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) := ContinuousLinearMap.mul ℝ _
  obtain ⟨U, hU0, hU⟩ := LinearEvolution.exists_solution zero_le_one
    (T := fun s ↦ L (-(Complex.I * τ) • H s))
    (L.continuous.comp_continuousOn (h.contDiffOn.continuousOn.fun_const_smul _)) 1
  exact ⟨U, hU0, fun s hs ↦ (hU s hs).congr_deriv (smul_mul_assoc _ _ _)⟩

/-- The integrand `√m (‖(1 - P) P'' P‖ + ‖P'‖²) / g + 2 m ‖H'‖ ‖P'‖ / g²` of the first form of the
bound. -/
noncomputable def density (H H₁ : ℝ → E →L[ℂ] E) (a b : ℝ → ℝ) (S : ℝ → Finset ℝ) (g : ℝ → ℝ)
    (s : ℝ) : ℝ :=
  Real.sqrt (S s).card * (‖(1 - proj H a b s) * proj₂ H a b s * proj H a b s‖ +
    ‖proj₁ H a b s‖ ^ 2) / g s + 2 * (S s).card * ‖H₁ s‖ * ‖proj₁ H a b s‖ / g s ^ 2

/-- The integrand `m ‖H''‖ / g² + 7 m √m ‖H'‖² / g³` of the second form of the bound. -/
noncomputable def density' (H₁ H₂ : ℝ → E →L[ℂ] E) (S : ℝ → Finset ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (S s).card * ‖H₂ s‖ / g s ^ 2 +
    7 * (S s).card * Real.sqrt (S s).card * ‖H₁ s‖ ^ 2 / g s ^ 3

/-- The forcing term is at most the first integrand. -/
theorem forcing_le_density (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    ‖(1 - proj H a b s) * potential₁ H a b s * proj H a b s‖ +
      ‖potential H a b s‖ * ‖proj₁ H a b s‖ ≤ density H H₁ a b S g s := by
  have hg := (h.band s hs).gap_pos
  calc _ ≤ (Real.sqrt (S s).card * ‖(1 - proj H a b s) * proj₂ H a b s * proj H a b s‖ / g s +
        2 * (S s).card * ‖H₁ s‖ * ‖proj₁ H a b s‖ / g s ^ 2) +
        Real.sqrt (S s).card * ‖proj₁ H a b s‖ / g s * ‖proj₁ H a b s‖ := by
        gcongr
        exacts [h.norm_block_potential₁_le hs, h.norm_potential_le hs]
    _ = _ := by rw [density]; ring

/-- The first integrand is at most the second. -/
theorem density_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    density H H₁ a b S g s ≤ density' H₁ H₂ S g s := by
  have hg := (h.band s hs).gap_pos
  set r := Real.sqrt (S s).card with hr
  have hrr : r * r = (S s).card := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc density H H₁ a b S g s
      ≤ r * ((r * ‖H₂ s‖ / g s + 4 * (S s).card * ‖H₁ s‖ ^ 2 / g s ^ 2) +
          (r * ‖H₁ s‖ / g s) ^ 2) / g s +
          2 * (S s).card * ‖H₁ s‖ * (r * ‖H₁ s‖ / g s) / g s ^ 2 := by
        rw [density]
        gcongr
        exacts [h.norm_block_proj₂_le hs, h.norm_proj₁_le hs, h.norm_proj₁_le hs]
    _ = (r * r) * ‖H₂ s‖ / g s ^ 2 +
          (6 * (S s).card * r + (r * r) * r) * ‖H₁ s‖ ^ 2 / g s ^ 3 := by field_simp; ring
    _ = _ := by rw [hrr, density']; ring

/-- The boundary terms: `√m ‖P'‖ / g ≤ m ‖H'‖ / g²`. -/
theorem boundary_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    Real.sqrt (S s).card * ‖proj₁ H a b s‖ / g s ≤ (S s).card * ‖H₁ s‖ / g s ^ 2 := by
  have hg := (h.band s hs).gap_pos
  calc _ ≤ Real.sqrt (S s).card * (Real.sqrt (S s).card * ‖H₁ s‖ / g s) / g s := by
        gcongr; exact h.norm_proj₁_le hs
    _ = (Real.sqrt (S s).card * Real.sqrt (S s).card) * ‖H₁ s‖ / g s ^ 2 := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

private theorem forcing_continuousOn (h : BandPath H H₁ H₂ a b S g) :
    ContinuousOn (fun s ↦ ‖(1 - proj H a b s) * potential₁ H a b s * proj H a b s‖ +
      ‖potential H a b s‖ * ‖proj₁ H a b s‖) J :=
  ((((continuousOn_const.sub h.continuousOn_proj).mul h.continuousOn_potential₁).mul
    h.continuousOn_proj).norm).add
      (h.contDiffOn_potential.continuousOn.norm.mul h.contDiffOn_proj₁.continuousOn.norm)

private theorem forcing_integral_le (h : BandPath H H₁ H₂ a b S g) {κ : ℝ → ℝ} {s : ℝ} (hs : s ∈ J)
    (hκ : IntervalIntegrable κ volume 0 s) (hle : ∀ t ∈ J, density H H₁ a b S g t ≤ κ t) :
    (∫ t in (0 : ℝ)..s, (‖(1 - proj H a b t) * potential₁ H a b t * proj H a b t‖ +
      ‖potential H a b t‖ * ‖proj₁ H a b t‖)) ≤ ∫ t in (0 : ℝ)..s, κ t := by
  have hsub : Icc 0 s ⊆ J := Icc_subset_Icc_right hs.2
  refine intervalIntegral.integral_mono_on hs.1 ?_ hκ fun t ht ↦
    (h.forcing_le_density (hsub ht)).trans (hle t (hsub ht))
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hs.1]
  exact h.forcing_continuousOn.mono hsub

/-- The evolved projection, bounded by any integrable majorant of the density. -/
theorem norm_evolved_proj_sub_le_of_density_le (h : BandPath H H₁ H₂ a b S g) (hτ : 0 < τ)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s)
    {κ : ℝ → ℝ} {s : ℝ} (hs : s ∈ J) (hκ : IntervalIntegrable κ volume 0 s)
    (hle : ∀ t ∈ J, density H H₁ a b S g t ≤ κ t) :
    ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ ≤
      1 / τ * (Real.sqrt (S 0).card * ‖proj₁ H a b 0‖ / g 0 +
        Real.sqrt (S s).card * ‖proj₁ H a b s‖ / g s + ∫ t in (0 : ℝ)..s, κ t) := by
  refine (norm_evolved_sub_le (Z := potential H a b) hτ (fun t ht ↦ (h.band t ht).selfAdjoint)
    (fun t ht ↦ h.isStarProjection ht) (fun t _ ↦ IsBand.commute_bandProj)
    (fun t ht ↦ h.hasDerivWithinAt ht) h.contDiffOn_proj₁.continuousOn
    (fun t ht ↦ h.deriv_idempotent ht) (fun t ht ↦ h.hasDerivWithinAt_potential ht)
    h.continuousOn_potential₁ (fun t ht ↦ (h.potential_spec ht).1)
    (fun t ht ↦ (h.potential_spec ht).2) hU hU0 h.contDiffOn.continuousOn hs).trans ?_
  gcongr
  exacts [h.norm_potential_le ⟨le_rfl, zero_le_one⟩, h.norm_potential_le hs,
    h.forcing_integral_le hs hκ hle]

/-- **The adiabatic theorem of Jansen, Ruskai and Seiler** (arXiv:quant-ph/0603175, Theorem 3,
the bound on `P_τ - P`), first form of `A(s)`. -/
theorem norm_evolved_proj_sub_le (h : BandPath H H₁ H₂ a b S g) (hτ : 0 < τ)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s)
    {s : ℝ} (hs : s ∈ J) (hint : IntervalIntegrable (density H H₁ a b S g) volume 0 s) :
    ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ ≤
      1 / τ * (Real.sqrt (S 0).card * ‖proj₁ H a b 0‖ / g 0 +
        Real.sqrt (S s).card * ‖proj₁ H a b s‖ / g s +
        ∫ t in (0 : ℝ)..s, density H H₁ a b S g t) :=
  h.norm_evolved_proj_sub_le_of_density_le hτ hU0 hU hs hint fun _ _ ↦ le_rfl

/-- **The adiabatic theorem of Jansen, Ruskai and Seiler** (arXiv:quant-ph/0603175, Theorem 3,
the bound on `P_τ - P`), second form of `A(s)`. -/
theorem norm_evolved_proj_sub_le' (h : BandPath H H₁ H₂ a b S g) (hτ : 0 < τ)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s)
    {s : ℝ} (hs : s ∈ J) (hint : IntervalIntegrable (density' H₁ H₂ S g) volume 0 s) :
    ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ ≤
      1 / τ * ((S 0).card * ‖H₁ 0‖ / g 0 ^ 2 + (S s).card * ‖H₁ s‖ / g s ^ 2 +
        ∫ t in (0 : ℝ)..s, density' H₁ H₂ S g t) := by
  refine (h.norm_evolved_proj_sub_le_of_density_le hτ hU0 hU hs hint
    fun t ht ↦ h.density_le ht).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add
    (h.boundary_le ⟨le_rfl, zero_le_one⟩) (h.boundary_le hs)) _) (one_div_pos.mpr hτ).le

/-- The first form of `A(s)` is at most the second. -/
theorem bound_le (h : BandPath H H₁ H₂ a b S g) (hτ : 0 < τ) {s : ℝ} (hs : s ∈ J)
    (hint : IntervalIntegrable (density H H₁ a b S g) volume 0 s)
    (hint' : IntervalIntegrable (density' H₁ H₂ S g) volume 0 s) :
    1 / τ * (Real.sqrt (S 0).card * ‖proj₁ H a b 0‖ / g 0 +
        Real.sqrt (S s).card * ‖proj₁ H a b s‖ / g s +
        ∫ t in (0 : ℝ)..s, density H H₁ a b S g t) ≤
      1 / τ * ((S 0).card * ‖H₁ 0‖ / g 0 ^ 2 + (S s).card * ‖H₁ s‖ / g s ^ 2 +
        ∫ t in (0 : ℝ)..s, density' H₁ H₂ S g t) := by
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h.boundary_le ⟨le_rfl, zero_le_one⟩)
    (h.boundary_le hs)) (intervalIntegral.integral_mono_on hs.1 hint hint' fun t ht ↦
      h.density_le ⟨ht.1, ht.2.trans hs.2⟩)) (one_div_pos.mpr hτ).le

/-- A vector which starts in the range of `P(0)` is mapped to the range of `P(s)` up to the norm of
`P_τ(s) - P(s)`. -/
theorem norm_complement_apply_le (h : BandPath H H₁ H₂ a b S g)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s)
    {s : ℝ} (hs : s ∈ J) {ψ : E} (hψ : proj H a b 0 ψ = ψ) :
    ‖(1 - proj H a b s) (U s ψ)‖ ≤ ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ * ‖ψ‖ := by
  have hUu := propagator_unitary (fun t ht ↦ (h.band t ht).selfAdjoint) hU hU0 hs
  have h3 : (1 - proj H a b s) (U s ψ) =
      (U s * proj H a b 0 * star (U s) - proj H a b s) (U s ψ) := by
    have h4 : (U s * proj H a b 0 * star (U s)) (U s ψ) = U s ψ := by
      have := congrArg (fun T : E →L[ℂ] E ↦ U s (proj H a b 0 (T ψ))) hUu
      refine this.trans ?_
      change U s (proj H a b 0 ψ) = _
      rw [hψ]
    rw [sub_apply, sub_apply, h4]
    rfl
  rw [h3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [star_mul_self_apply_norm hUu]

/-- **The transition probability** (arXiv:quant-ph/0603175, Theorem 3): a unit vector `ψ` in the
range of `P(0)` is found outside the range of `P(s)` with probability at most the square of any
bound for `P_τ(s) - P(s)`. -/
theorem transition_le (h : BandPath H H₁ H₂ a b S g)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s)
    {s : ℝ} (hs : s ∈ J) {c : ℝ} (hc : ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ ≤ c)
    {ψ : E} (hψ : proj H a b 0 ψ = ψ) (hψ1 : ‖ψ‖ = 1) :
    ‖(inner ℂ (U s ψ) ((1 - proj H a b s) (U s ψ)) : ℂ)‖ ≤ c ^ 2 := by
  have hQ := (h.isStarProjection hs).one_sub
  have h5 := h.norm_complement_apply_le hU0 hU hs hψ
  rw [hψ1, mul_one] at h5
  set Q := 1 - proj H a b s
  have h1 : (inner ℂ (U s ψ) (Q (U s ψ)) : ℂ) = inner ℂ (Q (U s ψ)) (Q (U s ψ)) := by
    conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right]
    have h2 : star Q * Q = Q := by rw [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem]
    exact congrArg (fun T : E →L[ℂ] E ↦ (inner ℂ (U s ψ) (T (U s ψ)) : ℂ)) h2.symm
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp only [norm_pow, Complex.coe_algebraMap, Complex.norm_real, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (h5.trans hc) 2

/-- **The first adiabatic theorem** (arXiv:quant-ph/0603175, Theorem 1): `P_τ(s) - P(s)` is of order
`1/τ`, uniformly on the interval, for every number and separation of the points of the band. -/
theorem exists_norm_evolved_proj_sub_le (h : BandPath H H₁ H₂ a b S g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (U : ℝ → E →L[ℂ] E), 0 < τ → U 0 = 1 →
      (∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s) → ∀ s ∈ J,
        ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ ≤ C / τ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.contDiffOn_potential.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h.forcing_continuousOn
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0J)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0J)
  refine ⟨B + B + K, by positivity, fun τ U hτ hU0 hU s hs ↦ ?_⟩
  refine (norm_evolved_sub_le (Z := potential H a b) hτ (fun t ht ↦ (h.band t ht).selfAdjoint)
    (fun t ht ↦ h.isStarProjection ht) (fun t _ ↦ IsBand.commute_bandProj)
    (fun t ht ↦ h.hasDerivWithinAt ht) h.contDiffOn_proj₁.continuousOn
    (fun t ht ↦ h.deriv_idempotent ht) (fun t ht ↦ h.hasDerivWithinAt_potential ht)
    h.continuousOn_potential₁ (fun t ht ↦ (h.potential_spec ht).1)
    (fun t ht ↦ (h.potential_spec ht).2) hU hU0 h.contDiffOn.continuousOn hs).trans ?_
  rw [one_div, div_eq_inv_mul (B + B + K)]
  gcongr
  · exact hB 0 h0J
  · exact hB s hs
  · refine (Real.le_norm_self _).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun t ht ↦ ?_).trans ?_)
    · rw [uIoc_of_le hs.1] at ht
      exact hK t ⟨ht.1.le, ht.2.trans hs.2⟩
    · rw [sub_zero, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_right hK0 hs.2

/-- The bound for a band with at most `m` points and gap at least `Δ`, and `‖H'‖ ≤ B₁`,
`‖H''‖ ≤ B₂`: the runtime `τ ≥ (2 m B₁ / Δ² + m B₂ / Δ² + 7 m √m B₁² / Δ³) / ε` suffices for the
error `ε`. -/
theorem norm_evolved_proj_sub_le_of_gap (h : BandPath H H₁ H₂ a b S g) (hτ : 0 < τ)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ J, HasDerivWithinAt U (-(Complex.I * τ) • (H s * U s)) J s)
    {m : ℕ} {Δ B₁ B₂ : ℝ} (hΔ : 0 < Δ) (hm : ∀ s ∈ J, (S s).card ≤ m) (hg : ∀ s ∈ J, Δ ≤ g s)
    (hB₁ : ∀ s ∈ J, ‖H₁ s‖ ≤ B₁) (hB₂ : ∀ s ∈ J, ‖H₂ s‖ ≤ B₂) {s : ℝ} (hs : s ∈ J) :
    ‖U s * proj H a b 0 * star (U s) - proj H a b s‖ ≤
      (2 * m * B₁ / Δ ^ 2 + m * B₂ / Δ ^ 2 + 7 * m * Real.sqrt m * B₁ ^ 2 / Δ ^ 3) / τ := by
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have hB10 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 h0J)
  have hB20 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 h0J)
  let κ : ℝ := m * B₂ / Δ ^ 2 + 7 * m * Real.sqrt m * B₁ ^ 2 / Δ ^ 3
  have hκ0 : 0 ≤ κ := by positivity
  have hle : ∀ t ∈ J, density H H₁ a b S g t ≤ κ := fun t ht ↦ by
    have hmt : ((S t).card : ℝ) ≤ m := by exact_mod_cast hm t ht
    have := hB₁ t ht
    have := hB₂ t ht
    have := hg t ht
    refine (h.density_le ht).trans ?_
    rw [density']
    change _ ≤ m * B₂ / Δ ^ 2 + 7 * m * Real.sqrt m * B₁ ^ 2 / Δ ^ 3
    gcongr
  have hb : ∀ t ∈ J, Real.sqrt (S t).card * ‖proj₁ H a b t‖ / g t ≤ m * B₁ / Δ ^ 2 := fun t ht ↦ by
    have hmt : ((S t).card : ℝ) ≤ m := by exact_mod_cast hm t ht
    have := hB₁ t ht
    have := hg t ht
    refine (h.boundary_le ht).trans ?_
    gcongr
  refine (h.norm_evolved_proj_sub_le_of_density_le hτ hU0 hU hs intervalIntegrable_const
    hle).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc _ ≤ 1 / τ * (m * B₁ / Δ ^ 2 + m * B₁ / Δ ^ 2 + 1 * κ) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hb 0 h0J) (hb s hs))
          (mul_le_mul_of_nonneg_right hs.2 hκ0)) (one_div_pos.mpr hτ).le
    _ = _ := by simp only [κ]; ring

end BandPath

end Adiabatic
