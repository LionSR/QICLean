/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Adiabatic.GapBound
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Adiabatic evolution with an approximate Hamiltonian

Let `K` have the ground vector `v`, `K v = 0`, and the gap `δ`. A self-adjoint `G` with
`‖G - K‖ ≤ η ≤ δ / 16` has at most one point of the spectrum in `[-δ/2, δ/2]`; this point is at most
`2η` in absolute value, and every other point is at least `3δ/4` in absolute value. A vector in the
band of `G` is a multiple of `v` up to `3η/δ`.

Hence the evolution of a path `G(s)` that stays near a gapped path `K(s)` prepares the ground vector
of `K(1)`, although `G(1)` has another ground vector. This is the argument "because of the existence
of the gap, the ground state of `G^r` is a good approximation of the ground state of `G^{nl}`" of
Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, section on the non-commuting case,
together with the adiabatic theorem of Jansen, Ruskai and Seiler.

## Main results

* `Adiabatic.exists_isBand_of_near` — the band of `G`.
* `Adiabatic.exists_phase_norm_sub_le_of_near` — the adiabatic theorem for `G`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Adiabatic

local notation "J" => Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `v` is a unit vector with `K v = 0`, and `K` is at least `δ` on the orthogonal complement. -/
structure IsGroundVector (K : E →L[ℂ] E) (δ : ℝ) (v : E) : Prop where
  norm_eq : ‖v‖ = 1
  apply_eq : K v = 0
  gap : ∀ y, ⟪v, y⟫_ℂ = 0 → δ * ‖y‖ ≤ ‖K y‖

namespace IsGroundVector

variable {K : E →L[ℂ] E} {δ : ℝ} {v : E}

theorem residual (h : IsGroundVector K δ v) (x : E) :
    δ * ‖x - ⟪v, x⟫_ℂ • v‖ ≤ ‖K x‖ ∧
      ‖x‖ ^ 2 = ‖⟪v, x⟫_ℂ‖ ^ 2 + ‖x - ⟪v, x⟫_ℂ • v‖ ^ 2 := by
  have h0 : ⟪v, x - ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq]; simp
  constructor
  · have h1 := h.gap _ h0
    rwa [map_sub, map_smul, h.apply_eq, smul_zero, sub_zero] at h1
  · have h1 : ⟪⟪v, x⟫_ℂ • v, x - ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by rw [inner_smul_left, h0, mul_zero]
    have h2 := norm_add_pow_two (𝕜 := ℂ) (⟪v, x⟫_ℂ • v) (x - ⟪v, x⟫_ℂ • v)
    rw [h1, add_sub_cancel, norm_smul, h.norm_eq, mul_one] at h2
    simpa using h2

/-- A unit vector near the line of `v` is near `v` up to a phase. -/
theorem exists_phase (h : IsGroundVector K δ v) {u : E} (hu : ‖u‖ = 1) {r : ℝ}
    (hr : ‖u - ⟪v, u⟫_ℂ • v‖ ≤ r) (hr1 : r ≤ 1) :
    ∃ θ : ℝ, ‖u - Complex.exp (θ * Complex.I) • v‖ ≤ 2 * r := by
  set c := ⟪v, u⟫_ℂ with hc
  have h1 := (h.residual u).2
  rw [hu, ← hc] at h1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have hc1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c, sq_nonneg ‖u - c • v‖]
  have h2 : 1 - ‖c‖ ≤ r := by
    nlinarith [norm_nonneg c, norm_nonneg (u - c • v), mul_le_mul hr hr (norm_nonneg _) hr0]
  refine ⟨c.arg, ?_⟩
  have h3 : u - Complex.exp (c.arg * Complex.I) • v =
      (u - c • v) + ((‖c‖ - 1 : ℝ) : ℂ) • Complex.exp (c.arg * Complex.I) • v := by
    conv_lhs => rw [show u = (u - c • v) + c • v by abel]
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I c]
    rw [mul_smul]; push_cast; module
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, h.norm_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

end IsGroundVector

variable [FiniteDimensional ℂ E]

section Complete

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- A real point of the spectrum has a unit eigenvector. -/
theorem exists_eigenvector_of_mem_spectrum {G : E →L[ℂ] E} {x : ℝ} (hx : x ∈ spectrum ℝ G) :
    ∃ u : E, ‖u‖ = 1 ∧ G u = (x : ℂ) • u := by
  have h1 : (x : ℂ) ∈ spectrum ℂ G := (spectrum.algebraMap_mem_iff ℂ).mp hx
  have h2 : (x : ℂ) ∈ spectrum ℂ (G : E →ₗ[ℂ] E) := by
    rw [← AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm G] at h1
    exact h1
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h2).exists_hasEigenvector
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu.2
  have hu1 : G u = (x : ℂ) • u := hu.apply_eq_smul
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hu0]
  · rw [map_smul, hu1, smul_comm]

omit [FiniteDimensional ℂ E] in
/-- An eigenvalue of `G` is either at most `2η` or at least `3δ/4`; in the first case the
eigenvector is close to `v`. -/
theorem eigenvalue_near {K G : E →L[ℂ] E} {δ η : ℝ} {v : E} (hv : IsGroundVector K δ v)
    (hG : IsSelfAdjoint G) (hη : ‖G - K‖ ≤ η) (hηδ : 16 * η ≤ δ) (hδ : 0 < δ) {x : ℝ} {u : E}
    (hu : ‖u‖ = 1) (hx : G u = (x : ℂ) • u) :
    (|x| ≤ 2 * η ∧ 3 / 4 ≤ ‖⟪v, u⟫_ℂ‖ ^ 2) ∨ 3 / 4 * δ ≤ |x| := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  obtain ⟨h1, h2⟩ := hv.residual u
  set c := ⟪v, u⟫_ℂ with hc
  set r := ‖u - c • v‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  rw [hu] at h2
  have h3 : ‖K u‖ ≤ |x| + η := by
    have : K u = (x : ℂ) • u - (G - K) u := by rw [sub_apply, hx]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · refine ((G - K).le_opNorm u).trans ?_
      rwa [hu, mul_one]
  have h4 : |x| * ‖c‖ ≤ η := by
    have h5 : (x : ℂ) * c = ⟪(G - K) v, u⟫_ℂ := by
      have h6 : ⟪G v, u⟫_ℂ = ⟪v, G u⟫_ℂ := by
        conv_lhs => rw [← hG.star_eq]
        exact ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [sub_apply, hv.apply_eq, sub_zero, h6, hx, inner_smul_right]
    have h7 := congrArg norm h5
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h7
    rw [h7]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hu, mul_one]
    refine ((G - K).le_opNorm v).trans ?_
    rwa [hv.norm_eq, mul_one]
  have h8 : δ * r ≤ |x| + η := h1.trans h3
  by_cases hx2 : |x| ≤ 2 * η
  · refine .inl ⟨hx2, ?_⟩
    have h9 : r ≤ 1 / 4 := by
      by_contra h10
      nlinarith [not_le.mp h10]
    nlinarith
  · refine .inr ?_
    have hx2' := not_le.mp hx2
    have h9 : ‖c‖ ≤ 1 / 2 := by
      by_contra h10
      nlinarith [not_le.mp h10, norm_nonneg c]
    have h11 : 13 / 16 ≤ r := by
      by_contra h10
      nlinarith [not_le.mp h10, norm_nonneg c]
    nlinarith

/-- The band of an operator near a gapped operator has at most one point. -/
theorem exists_isBand_of_near {K G : E →L[ℂ] E} {δ η : ℝ} {v : E} (hv : IsGroundVector K δ v)
    (hG : IsSelfAdjoint G) (hη : ‖G - K‖ ≤ η) (hηδ : 16 * η ≤ δ) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, S.card ≤ 1 ∧ IsBand G (-(δ / 2)) (δ / 2) S (δ / 2) ∧
      ∀ x ∈ spectrum ℝ G, |x| ≤ 2 * η ∨ 3 / 4 * δ ≤ |x| := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hdich : ∀ x ∈ spectrum ℝ G, |x| ≤ 2 * η ∨ 3 / 4 * δ ≤ |x| := fun x hx ↦ by
    obtain ⟨u, hu, hxu⟩ := exists_eigenvector_of_mem_spectrum hx
    exact (eigenvalue_near hv hG hη hηδ hδ hu hxu).imp And.left id
  have huniq : ∀ x ∈ spectrum ℝ G, ∀ y ∈ spectrum ℝ G, |x| ≤ δ / 2 → |y| ≤ δ / 2 → x = y := by
    intro x hx y hy hx1 hy1
    by_contra hne
    obtain ⟨u, hu, hxu⟩ := exists_eigenvector_of_mem_spectrum hx
    obtain ⟨w, hw, hyw⟩ := exists_eigenvector_of_mem_spectrum hy
    have h1 := ((eigenvalue_near hv hG hη hηδ hδ hu hxu).resolve_right (by linarith)).2
    have h2 := ((eigenvalue_near hv hG hη hηδ hδ hw hyw).resolve_right (by linarith)).2
    have h3 : ⟪u, w⟫_ℂ = 0 := by
      have h4 : ⟪G u, w⟫_ℂ = ⟪u, G w⟫_ℂ := by
        conv_lhs => rw [← hG.star_eq]
        exact ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [hxu, hyw, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero,
        ← sub_mul, mul_eq_zero] at h4
      refine h4.resolve_left ?_
      rw [← Complex.ofReal_sub]
      exact_mod_cast sub_ne_zero.mpr hne
    have h5 : Orthonormal ℂ ![u, w] := by
      rw [orthonormal_vecCons_iff]
      simp [hu, h3, hw]
    have h6 := h5.sum_inner_products_le v (s := Finset.univ)
    rw [Fin.sum_univ_two, hv.norm_eq] at h6
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h6
    rw [norm_inner_symm, norm_inner_symm w] at h6
    linarith
  classical
  have hfin : (spectrum ℝ G ∩ Icc (-(δ / 2)) (δ / 2)).Subsingleton := fun x hx y hy ↦
    huniq x hx.1 y hy.1 (abs_le.mpr hx.2) (abs_le.mpr hy.2)
  refine ⟨hfin.finite.toFinset, ?_, ⟨hG, fun x ↦ by simp, by positivity, fun x hx y hy hyI ↦ ?_⟩,
    hdich⟩
  · refine Finset.card_le_one.mpr fun x hx y hy ↦ hfin ?_ ?_
    · simpa using hx
    · simpa using hy
  · have hx' : x ∈ spectrum ℝ G ∩ Icc (-(δ / 2)) (δ / 2) := by simpa using hx
    have h1 : |x| ≤ 2 * η := (hdich x hx'.1).resolve_right (by
      have := abs_le.mpr hx'.2
      linarith)
    have h2 : 3 / 4 * δ ≤ |y| := (hdich y hy).resolve_left fun h ↦
      hyI (abs_le.mp (by linarith))
    have h3 : |y| - |x| ≤ |y - x| := abs_sub_abs_le_abs_sub _ _
    linarith

omit [FiniteDimensional ℂ E] in
/-- A vector near the band of `G` is near the line of the ground vector of `K`. -/
theorem norm_residual_le {K G : E →L[ℂ] E} {δ η : ℝ} {v : E} (hv : IsGroundVector K δ v)
    (hη : ‖G - K‖ ≤ η) (hδ : 0 < δ) {S : Finset ℝ} {g : ℝ}
    (hB : IsBand G (-(δ / 2)) (δ / 2) S g)
    (hS : ∀ x ∈ spectrum ℝ G, |x| ≤ 2 * η ∨ 3 / 4 * δ ≤ |x|) {u : E} (hu : ‖u‖ = 1) :
    ‖u - ⟪v, u⟫_ℂ • v‖ ≤
      ‖(1 - bandProj G (-(δ / 2)) (δ / 2)) u‖ + 3 * η / δ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  set P := bandProj G (-(δ / 2)) (δ / 2) with hP
  let Q : E →L[ℂ] E := 1 - InnerProductSpace.rankOne ℂ v v
  have hQ : IsStarProjection Q :=
    (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) hv.norm_eq).one_sub
  have hQa (x : E) : Q x = x - ⟪v, x⟫_ℂ • v := rfl
  have hPn : ‖P u‖ ≤ 1 := by
    refine (P.le_opNorm u).trans ?_
    rw [hu, mul_one]
    exact norm_proj_le hB.isStarProjection
  have hGP : ‖G * P‖ ≤ 2 * η := by
    have h1 : G * P = cfc (fun x ↦ x * indicator (Icc (-(δ / 2)) (δ / 2)) (1 : ℝ → ℝ) x) G := by
      rw [cfc_mul _ _ G (continuousOn_id' _) hB.continuousOn_band, cfc_id' ℝ G hB.selfAdjoint]
      rfl
    rw [h1]
    refine norm_cfc_le (by positivity) fun x hx ↦ ?_
    by_cases hxI : x ∈ Icc (-(δ / 2)) (δ / 2)
    · rw [indicator_of_mem hxI, Pi.one_apply, mul_one, Real.norm_eq_abs]
      refine (hS x hx).resolve_right ?_
      have := abs_le.mpr hxI
      linarith
    · rw [indicator_of_notMem hxI, mul_zero, norm_zero]; positivity
  have h2 : ‖Q (P u)‖ ≤ 3 * η / δ := by
    rw [le_div_iff₀ hδ, mul_comm, hQa]
    refine (hv.residual (P u)).1.trans ?_
    have h3 : K (P u) = (G * P) u - (G - K) (P u) := by
      rw [sub_apply]
      change _ = G (P u) - _
      abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have h4 : ‖(G * P) u‖ ≤ 2 * η := by
      refine ((G * P).le_opNorm u).trans ?_
      rwa [hu, mul_one]
    have h5 : ‖(G - K) (P u)‖ ≤ η * 1 :=
      ((G - K).le_opNorm _).trans (mul_le_mul hη hPn (norm_nonneg _) hη0)
    linarith
  have h6 : u - ⟪v, u⟫_ℂ • v = Q ((1 - P) u) + Q (P u) := by
    rw [← map_add, ← hQa, sub_apply]
    exact congrArg Q (sub_add_cancel u (P u)).symm
  rw [h6]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  refine (Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le hQ))

/-- **The adiabatic theorem near a gapped path.** Let `K(s)` have the ground vector `v(s)`,
`K(s) v(s) = 0`, and the gap `δ`, and let `G` be a twice continuously differentiable path of
self-adjoint operators with `‖G(s) - K(s)‖ ≤ η ≤ δ/16`, `‖G'‖ ≤ B₁`, `‖G''‖ ≤ B₂` and
`G(0) φ₀ = 0`. The solution of `ψ' = -i τ G ψ`, `ψ(0) = φ₀`, ends near `v(1)`. -/
theorem exists_phase_norm_sub_le_of_near {K G G₁ G₂ : ℝ → E →L[ℂ] E} {v : ℝ → E}
    {δ η τ B₁ B₂ : ℝ} (hv : ∀ s ∈ J, IsGroundVector (K s) δ (v s)) (hδ : 0 < δ)
    (hηδ : 16 * η ≤ δ) (hG : ∀ s ∈ J, IsSelfAdjoint (G s)) (hη : ∀ s ∈ J, ‖G s - K s‖ ≤ η)
    (hd : ∀ s ∈ J, HasDerivWithinAt G (G₁ s) J s) (hd₁ : ∀ s ∈ J, HasDerivWithinAt G₁ (G₂ s) J s)
    (hc : ContinuousOn G₂ J) (hB₁ : ∀ s ∈ J, ‖G₁ s‖ ≤ B₁) (hB₂ : ∀ s ∈ J, ‖G₂ s‖ ≤ B₂)
    (hτ : 0 < τ) {φ₀ : E} (hφ₀ : ‖φ₀‖ = 1) (hφ₀' : G 0 φ₀ = 0) {ψ : ℝ → E} (hψ0 : ψ 0 = φ₀)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • G s (ψ s)) J s)
    (hsmall : ((8 * B₁ + 4 * B₂) / δ ^ 2 + 56 * B₁ ^ 2 / δ ^ 3) / τ + 3 * η / δ ≤ 1) :
    ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • v 1‖ ≤
      2 * (((8 * B₁ + 4 * B₂) / δ ^ 2 + 56 * B₁ ^ 2 / δ ^ 3) / τ + 3 * η / δ) := by
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h1J : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 h0J)
  choose! S hS1 hS2 hS3 using fun s hs ↦
    exists_isBand_of_near (hv s hs) (hG s hs) (hη s hs) hηδ hδ
  have hpath : BandPath G G₁ G₂ (fun _ ↦ -(δ / 2)) (fun _ ↦ δ / 2) S (fun _ ↦ δ / 2) :=
    { deriv := hd
      deriv2 := hd₁
      cont := hc
      band := hS2
      cont_left := continuousOn_const
      cont_right := continuousOn_const
      separated := ⟨δ / 4, by positivity, fun s hs x hx ↦ by
        rcases hS3 s hs x hx with h | h
        · have h1 := abs_le.mp h
          exact ⟨le_abs.mpr (.inl (by linarith)), le_abs.mpr (.inr (by linarith))⟩
        · rcases le_abs.mp h with h | h
          · exact ⟨le_abs.mpr (.inl (by linarith)), le_abs.mpr (.inl (by linarith))⟩
          · exact ⟨le_abs.mpr (.inr (by linarith)), le_abs.mpr (.inr (by linarith))⟩⟩ }
  obtain ⟨U, hU0, hU⟩ := hpath.exists_propagator τ
  have hsym : ∀ t ∈ J, (((τ : ℂ) • G t : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := fun t ht ↦ by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_
    change star _ = _
    rw [star_smul, (hG t ht).star_eq]
    simp
  have hψU : ψ 1 = U 1 φ₀ := by
    refine LinearEvolution.eq_of_selfAdjoint (h := fun t ↦ (τ : ℂ) • G t) hsym hψ
      (y := fun t ↦ U t φ₀) (fun t ht ↦ ?_) (by rw [hU0, hψ0]; rfl) h1J
    refine (hasDerivWithinAt_apply (hU t ht) (hasDerivWithinAt_const t J φ₀)).congr_deriv ?_
    rw [map_zero, add_zero, neg_smul, neg_smul, mul_smul]
    rfl
  have hψn : ‖ψ 1‖ = 1 := by
    rw [hψU, star_mul_self_apply_norm (propagator_unitary hG hU hU0 h1J), hφ₀]
  -- the initial vector is in the band
  have hP0 : BandPath.proj G (fun _ ↦ -(δ / 2)) (fun _ ↦ δ / 2) 0 φ₀ = φ₀ := by
    have h0S : (0 : ℝ) ∈ S 0 := by
      refine ((hS2 0 h0J).mem_iff 0).mpr ⟨?_, by constructor <;> linarith⟩
      rw [spectrum.zero_mem_iff]
      intro hunit
      have h1 := congrArg (fun T : E →L[ℂ] E ↦ T φ₀) (hunit.unit.inv_mul)
      have h2 : (↑hunit.unit⁻¹ : E →L[ℂ] E) (G 0 φ₀) = φ₀ := h1
      rw [hφ₀', map_zero] at h2
      rw [← h2, norm_zero] at hφ₀
      exact zero_ne_one hφ₀
    have h1 := congrArg (fun T : E →L[ℂ] E ↦ T φ₀) ((hS2 0 h0J).outerResolvent_mul h0S)
    have h2 : (outerResolvent (G 0) (-(δ / 2)) (δ / 2) 0) ((G 0 - ((0 : ℝ) : ℂ) • 1) φ₀) =
      (1 - bandProj (G 0) (-(δ / 2)) (δ / 2)) φ₀ := h1
    rw [Complex.ofReal_zero, zero_smul, sub_zero, hφ₀', map_zero, sub_apply] at h2
    exact (sub_eq_zero.mp h2.symm).symm
  have h1 := hpath.norm_complement_apply_le hU0 hU h1J hP0
  have h2 := hpath.norm_evolved_proj_sub_le_of_gap (m := 1) (Δ := δ / 2) hτ hU0 hU (by positivity)
    hS1 (fun _ _ ↦ le_rfl) hB₁ hB₂ h1J
  rw [hφ₀, mul_one] at h1
  have h3 := h1.trans h2
  rw [← hψU] at h3
  have h4 := norm_residual_le (hv 1 h1J) (hη 1 h1J) hδ (hS2 1 h1J) (hS3 1 h1J) hψn
  have h5 : (2 * ((1 : ℕ) : ℝ) * B₁ / (δ / 2) ^ 2 + ((1 : ℕ) : ℝ) * B₂ / (δ / 2) ^ 2 +
      7 * ((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) * B₁ ^ 2 / (δ / 2) ^ 3) =
      (8 * B₁ + 4 * B₂) / δ ^ 2 + 56 * B₁ ^ 2 / δ ^ 3 := by
    rw [Nat.cast_one, Real.sqrt_one]; field_simp; ring
  rw [h5] at h3
  exact (hv 1 h1J).exists_phase hψn (h4.trans (add_le_add h3 le_rfl)) hsmall

end Complete

end Adiabatic
