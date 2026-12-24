/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Adiabatic.SpectralBand
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Tactic.NoncommRing

/-!
# Derivatives of the spectral projection of a band

Let `H(s)`, `0 ≤ s ≤ 1`, be a twice continuously differentiable path of self-adjoint elements of a
C⋆-algebra, and let `P(s)` be the spectral projection of a band `[a(s), b(s)]` which is separated
from the rest of the spectrum by a positive distance and contains `m(s)` points of the spectrum,
at distance at least `g(s)` from the others. Then `P` is twice continuously differentiable, with
`‖P'‖ ≤ √m ‖H'‖ / g` and `‖(1 - P) P'' P‖ ≤ √m ‖H''‖ / g + 4 m ‖H'‖² / g²`.

The solution `Z` of `H Z - Z H = (1 - P) P' P` in the block `(1 - P) A P` is continuously
differentiable, `‖Z‖ ≤ √m ‖P'‖ / g`, and the block of its derivative is at most
`√m ‖(1 - P) P'' P‖ / g + 2 m ‖H'‖ ‖P'‖ / g²`.

## Main results

* `Adiabatic.BandPath.contDiffOn_proj` — smoothness of `P`.
* `Adiabatic.BandPath.norm_deriv_proj_le`, `Adiabatic.BandPath.norm_block_deriv2_le`.
* `Adiabatic.BandPath.norm_potential_le`, `Adiabatic.BandPath.norm_block_deriv_potential_le`.

## References

* S. Jansen, M.-B. Ruskai, R. Seiler, *Bounds for the adiabatic approximation with applications to
  quantum computation*, J. Math. Phys. 48, 102111 (2007), arXiv:quant-ph/0603175, Section V.
-/

@[expose] public section

open Set Filter Topology

namespace Adiabatic

local notation "J" => Icc (0 : ℝ) 1

variable {A : Type*} [CStarAlgebra A]

/-- Two elements with orthogonal ranges and orthogonal supports. -/
theorem norm_add_le_of_orthogonal {x y f : A} {c : ℝ} (hc : 0 ≤ c) (hf : IsStarProjection f)
    (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) (hxf : x * f = x) (hyf : y * (1 - f) = y)
    (hxy : star x * y = 0) : ‖x + y‖ ≤ c := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hyx : star y * x = 0 := by
    have := congrArg star hxy
    rwa [star_mul, star_star, star_zero] at this
  have key {z e : A} (he : IsStarProjection e) (hz : ‖z‖ ≤ c) (hze : z * e = z) :
      star z * z ≤ algebraMap ℝ A (c ^ 2) * e := by
    have h1 : star z * z ≤ algebraMap ℝ A (c ^ 2) := by
      refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
        (star_mul_self_nonneg z)).mp ?_
      rw [CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h2 := star_left_conjugate_le_conjugate h1 e
    have h3 : star e * (star z * z) * e = star z * z := by
      rw [← mul_assoc, ← star_mul, hze, mul_assoc, hze]
    rw [h3, he.isSelfAdjoint.star_eq, ← Algebra.commutes, mul_assoc, he.isIdempotentElem] at h2
    exact h2
  have h1 : star (x + y) * (x + y) ≤ algebraMap ℝ A (c ^ 2) := by
    have h2 : star (x + y) * (x + y) = star x * x + star y * y := by
      rw [star_add, add_mul, mul_add, mul_add, hxy, hyx]; abel
    rw [h2]
    calc _ ≤ algebraMap ℝ A (c ^ 2) * f + algebraMap ℝ A (c ^ 2) * (1 - f) :=
          add_le_add (key hf hx hxf) (key hf.one_sub hy hyf)
      _ = _ := by rw [← mul_add]; simp
  have h3 := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
    (star_mul_self_nonneg (x + y))).mpr h1
  rw [CStarRing.norm_star_mul_self, ← sq] at h3
  exact le_of_sq_le_sq h3 hc

/-- The solution `z` of `h z - z h = (1 - p) x p` in the block `(1 - p) A p`. -/
noncomputable def blockSolve (h p x : A) : A :=
  Ring.inverse (blockCommutator h (1 - p) h p) ((1 - p) * x * p)

namespace IsBand

variable {h : A} {a b g : ℝ} {S : Finset ℝ}

theorem isStarProjection (hB : IsBand h a b S g) : IsStarProjection (bandProj h a b) :=
  ⟨hB.bandProj_mul_self, bandProj_selfAdjoint⟩

theorem blockSolve_spec (hB : IsBand h a b S g) (x : A) :
    let p := bandProj h a b
    let z := blockSolve h p x
    (1 - p) * z * p = z ∧ h * z - z * h = (1 - p) * x * p := by
  intro p z
  have hpp : p * p = p := hB.bandProj_mul_self
  set q := 1 - p with hq
  have hqq : q * q = q := hB.isStarProjection.one_sub.isIdempotentElem
  have hhp : h * p = p * h := IsBand.commute_bandProj
  have hhq : h * q = q * h := by rw [hq, mul_sub, sub_mul, hhp, one_mul, mul_one]
  have h1 : blockCommutator h q h p z = q * x * p := by
    have h2 := Ring.mul_inverse_cancel _ hB.isUnit_blockCommutator
    exact congrArg (fun T : A →L[ℂ] A ↦ T (q * x * p)) h2
  rw [blockCommutator_apply] at h1
  have h3 : q * (h * z - z * h) * p = q * x * p := by
    have h4 := congrArg (fun y ↦ q * y * p) h1
    simp only [mul_add, mul_sub, add_mul, sub_mul, ← mul_assoc, hqq] at h4 ⊢
    simp only [mul_assoc, hpp] at h4 ⊢
    simpa using h4
  have h5 : q * z * p = z := by
    rw [h3] at h1
    have : z - q * z * p = 0 := by simpa using h1
    exact (sub_eq_zero.mp this).symm
  refine ⟨h5, ?_⟩
  rw [← h3]
  conv_lhs => rw [← h5]
  simp only [mul_sub, sub_mul, mul_assoc, ← hhp]
  simp only [← mul_assoc, hhq]

theorem norm_blockSolve_le (hB : IsBand h a b S g) (x : A) :
    ‖blockSolve h (bandProj h a b) x‖ ≤
      Real.sqrt S.card * ‖(1 - bandProj h a b) * x * bandProj h a b‖ / g := by
  have h1 := hB.blockSolve_spec x
  have h2 := hB.norm_le_of_commutator h1.1
  rwa [h1.2] at h2

end IsBand

theorem norm_proj_le {p : A} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := hp.norm_le

theorem norm_block_le {p : A} (hp : IsStarProjection p) (x : A) :
    ‖(1 - p) * x * p‖ ≤ ‖x‖ := by
  calc _ ≤ ‖1 - p‖ * ‖x‖ * ‖p‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖x‖ * 1 := by gcongr; exacts [norm_proj_le hp.one_sub, norm_proj_le hp]
    _ = ‖x‖ := by ring

private theorem tendsto_apply {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {l : Filter X} {T : X → E →L[ℂ] F} {x : X → E}
    {T₀ : E →L[ℂ] F} {x₀ : E} (hT : Tendsto T l (𝓝 T₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun t ↦ T t (x t)) l (𝓝 (T₀ x₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (T₀, x₀)).comp (hT.prodMk_nhds hx)

section Smooth

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem contDiffOn_one_of {f f' : ℝ → B} (h : ∀ s ∈ J, HasDerivWithinAt f (f' s) J s)
    (hc : ContinuousOn f' J) : ContDiffOn ℝ 1 f J := by
  have hJ := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  exact (contDiffOn_one_iff_derivWithin hJ).mpr ⟨fun s hs ↦ (h s hs).differentiableWithinAt,
    hc.congr fun s hs ↦ (h s hs).derivWithin (hJ s hs)⟩

theorem contDiffOn_mul {f g : ℝ → A} (hf : ContDiffOn ℝ 1 f J) (hg : ContDiffOn ℝ 1 g J) :
    ContDiffOn ℝ 1 (fun s ↦ f s * g s) J := hf.mul hg

private noncomputable def mlr : A →L[ℝ] A →L[ℝ] A →L[ℂ] A :=
  (ContinuousLinearMap.mulLeftRight ℂ A).bilinearRestrictScalars ℝ ℝ

theorem contDiffOn_blockSolve {h p x : ℝ → A} (hh : ContDiffOn ℝ 1 h J) (hp : ContDiffOn ℝ 1 p J)
    (hx : ContDiffOn ℝ 1 x J)
    (hu : ∀ s ∈ J, IsUnit (blockCommutator (h s) (1 - p s) (h s) (p s))) :
    ContDiffOn ℝ 1 (fun s ↦ blockSolve (h s) (p s) (x s)) J := by
  have hq : ContDiffOn ℝ 1 (fun s ↦ 1 - p s) J := contDiffOn_const.sub hp
  have hm {u v : ℝ → A} (hu : ContDiffOn ℝ 1 u J) (hv : ContDiffOn ℝ 1 v J) :
      ContDiffOn ℝ 1 (fun s ↦ ContinuousLinearMap.mulLeftRight ℂ A (u s) (v s)) J := by
    refine ((mlr (A := A)).isBoundedBilinearMap.contDiff.comp_contDiffOn (hu.prodMk hv)).congr ?_
    exact fun s _ ↦ rfl
  have hM : ContDiffOn ℝ 1 (fun s ↦ blockCommutator (h s) (1 - p s) (h s) (p s)) J :=
    (contDiffOn_const.sub (hm hq hp)).add
      ((hm (contDiffOn_mul hq hh) hp).sub (hm hq (contDiffOn_mul hh hp)))
  have hI : ContDiffOn ℝ 1
      (fun s ↦ Ring.inverse (blockCommutator (h s) (1 - p s) (h s) (p s))) J := fun s hs ↦ by
    obtain ⟨u, hu⟩ := hu s hs
    have h1 : ContDiffAt ℝ 1 Ring.inverse (blockCommutator (h s) (1 - p s) (h s) (p s)) := by
      rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact h1.comp_contDiffWithinAt s (hM s hs)
  exact (ContinuousLinearMap.apply ℝ A).flip.isBoundedBilinearMap.contDiff.comp_contDiffOn
    (((ContinuousLinearMap.restrictScalarsL ℂ A A ℝ ℝ).contDiff.comp_contDiffOn hI).prodMk
      (contDiffOn_mul (contDiffOn_mul hq hx) hp))

end Smooth

/-- A path of self-adjoint elements with a band of the spectrum bordered by gaps, conditions
(i)--(iii) of Section II of arXiv:quant-ph/0603175 for bounded operators and the interval `[0, 1]`.
The band contains the finite set `S s` of points of the spectrum, at distance at least `g s` from
the rest. -/
structure BandPath (H H₁ H₂ : ℝ → A) (a b : ℝ → ℝ) (S : ℝ → Finset ℝ) (g : ℝ → ℝ) : Prop where
  deriv : ∀ s ∈ J, HasDerivWithinAt H (H₁ s) J s
  deriv2 : ∀ s ∈ J, HasDerivWithinAt H₁ (H₂ s) J s
  cont : ContinuousOn H₂ J
  band : ∀ s ∈ J, IsBand (H s) (a s) (b s) (S s) (g s)
  cont_left : ContinuousOn a J
  cont_right : ContinuousOn b J
  separated : ∃ d : ℝ, 0 < d ∧ ∀ s ∈ J, ∀ x ∈ spectrum ℝ (H s), d ≤ |x - a s| ∧ d ≤ |x - b s|

namespace BandPath

variable {H H₁ H₂ : ℝ → A} {a b : ℝ → ℝ} {S : ℝ → Finset ℝ} {g : ℝ → ℝ}

/-- The spectral projection of the band. -/
noncomputable def proj (H : ℝ → A) (a b : ℝ → ℝ) (s : ℝ) : A := bandProj (H s) (a s) (b s)

theorem contDiffOn (h : BandPath H H₁ H₂ a b S g) : ContDiffOn ℝ 1 H J :=
  contDiffOn_one_of h.deriv fun s hs ↦ (h.deriv2 s hs).continuousWithinAt

theorem contDiffOn_deriv (h : BandPath H H₁ H₂ a b S g) : ContDiffOn ℝ 1 H₁ J :=
  contDiffOn_one_of h.deriv2 h.cont

theorem isStarProjection (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    IsStarProjection (proj H a b s) := (h.band s hs).isStarProjection

theorem continuousOn_proj (h : BandPath H H₁ H₂ a b S g) : ContinuousOn (proj H a b) J := by
  intro s hs
  obtain ⟨d, hd, hsep⟩ := h.separated
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn h.contDiffOn.continuousOn
  let cl : ℝ → ℝ := fun y ↦ max 0 (min 1 y)
  have hcl1 {y : ℝ} (hy : 1 ≤ y) : cl y = 1 := by simp [cl, hy]
  have hcl0 {y : ℝ} (hy : y ≤ 0) : cl y = 0 := by
    simp [cl, min_eq_right (hy.trans zero_le_one), hy]
  let f : ℝ → ℝ := fun y ↦ cl ((y - a s) / d + 1 / 2) * cl ((b s - y) / d + 1 / 2)
  have hf : Continuous f := by fun_prop
  have hball : ∀ t ∈ J, spectrum ℝ (H t) ⊆ Metric.closedBall 0 R :=
    fun t ht y hy ↦ by
      rw [mem_closedBall_zero_iff]
      exact (spectrum.norm_le_norm_of_mem hy).trans (hR t ht)
  have h1 : ContinuousWithinAt (fun t ↦ cfc f (H t)) J s :=
    ContinuousWithinAt.cfc (isCompact_closedBall _ _) f hs (h.contDiffOn.continuousOn s hs)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hball t ht)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using (h.band t ht).selfAdjoint)
      hf.continuousOn
  have ha := Metric.continuousWithinAt_iff'.mp (h.cont_left s hs) (d / 2) (by positivity)
  have hb := Metric.continuousWithinAt_iff'.mp (h.cont_right s hs) (d / 2) (by positivity)
  have h2 : ∀ᶠ t in 𝓝[J] s, cfc f (H t) = proj H a b t := by
    filter_upwards [ha, hb, self_mem_nhdsWithin] with t hta htb htJ
    rw [Real.dist_eq, abs_lt] at hta htb
    refine cfc_congr fun y hy ↦ ?_
    obtain ⟨hya, hyb⟩ := hsep t htJ y hy
    have hd2 {u : ℝ} (hu : d / 2 ≤ u) : 1 ≤ u / d + 1 / 2 := by
      have : 1 / 2 ≤ u / d := by rw [le_div_iff₀ hd]; linarith
      linarith
    have hd3 {u : ℝ} (hu : u ≤ -(d / 2)) : u / d + 1 / 2 ≤ 0 := by
      have : u / d ≤ -(1 / 2) := by rw [div_le_iff₀ hd]; linarith
      linarith
    change cl _ * cl _ = _
    by_cases hyI : y ∈ Icc (a t) (b t)
    · rw [abs_of_nonneg (by linarith [hyI.1])] at hya
      rw [abs_of_nonpos (by linarith [hyI.2])] at hyb
      rw [hcl1 (hd2 (by linarith)), hcl1 (hd2 (by linarith)), indicator_of_mem hyI]
      simp
    · rw [indicator_of_notMem hyI]
      by_cases hlt : y < a t
      · rw [abs_of_neg (by linarith)] at hya
        rw [hcl0 (hd3 (by linarith)), zero_mul]
      · have hgt : b t < y := by
          by_contra hle
          exact hyI ⟨not_lt.mp hlt, not_lt.mp hle⟩
        rw [abs_of_pos (by linarith)] at hyb
        rw [hcl0 (y := (b s - y) / d + 1 / 2) (hd3 (by linarith)), mul_zero]
  exact h1.congr_of_eventuallyEq_of_mem (h2.mono fun t ht ↦ ht.symm) hs

theorem isUnit (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    IsUnit (blockCommutator (H s) (1 - proj H a b s) (H s) (proj H a b s)) :=
  (h.band s hs).isUnit_blockCommutator

private theorem tendsto_inverse (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J)
    {u u' v v' : ℝ → A} (hu : Tendsto u (𝓝[J] s) (𝓝 (H s)))
    (hu' : Tendsto u' (𝓝[J] s) (𝓝 (proj H a b s))) (hv : Tendsto v (𝓝[J] s) (𝓝 (H s)))
    (hv' : Tendsto v' (𝓝[J] s) (𝓝 (proj H a b s))) :
    (∀ᶠ t in 𝓝[J] s, IsUnit (blockCommutator (u t) (1 - u' t) (v t) (v' t))) ∧
    Tendsto (fun t ↦ Ring.inverse (blockCommutator (u t) (1 - u' t) (v t) (v' t))) (𝓝[J] s)
      (𝓝 (Ring.inverse (blockCommutator (H s) (1 - proj H a b s) (H s) (proj H a b s)))) := by
  have hm {x y : ℝ → A} {x₀ y₀ : A} (hx : Tendsto x (𝓝[J] s) (𝓝 x₀))
      (hy : Tendsto y (𝓝[J] s) (𝓝 y₀)) :
      Tendsto (fun t ↦ ContinuousLinearMap.mulLeftRight ℂ A (x t) (y t)) (𝓝[J] s)
        (𝓝 (ContinuousLinearMap.mulLeftRight ℂ A x₀ y₀)) :=
    tendsto_apply (((ContinuousLinearMap.mulLeftRight ℂ A).continuous.tendsto x₀).comp hx) hy
  have hq := (tendsto_const_nhds (x := (1 : A))).sub hu'
  have hM : Tendsto (fun t ↦ blockCommutator (u t) (1 - u' t) (v t) (v' t)) (𝓝[J] s)
      (𝓝 (blockCommutator (H s) (1 - proj H a b s) (H s) (proj H a b s))) :=
    (tendsto_const_nhds.sub (hm hq hv')).add ((hm (hq.mul hu) hv').sub (hm hq (hv.mul hv')))
  obtain ⟨w, hw⟩ := h.isUnit hs
  refine ⟨hM.eventually ?_, ?_⟩
  · rw [← hw]; exact Units.nhds w
  · have h1 : ContinuousAt Ring.inverse
        (blockCommutator (H s) (1 - proj H a b s) (H s) (proj H a b s)) := by
      rw [← hw]; exact NormedRing.inverse_continuousAt w
    exact h1.tendsto.comp hM

private theorem mixed {u p v r : A} (hp : p * p = p) (hr : r * r = r) (hup : u * p = p * u)
    (hvr : v * r = r * v)
    (hU : IsUnit (blockCommutator u (1 - p) v r)) :
    (1 - p) * r = Ring.inverse (blockCommutator u (1 - p) v r) ((1 - p) * (u - v) * r) := by
  set q := 1 - p with hq
  have hqq : q * q = q := by rw [hq, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hp]; abel
  have huq : u * q = q * u := by rw [hq, mul_sub, sub_mul, hup, one_mul, mul_one]
  have h1 : blockCommutator u q v r (q * r) = q * (u - v) * r := by
    rw [blockCommutator_apply]
    have h2 : q * (q * r) * r = q * r := by rw [← mul_assoc, hqq, mul_assoc, hr]
    have h3 : q * (u * (q * r) - q * r * v) * r = q * (u - v) * r := by
      have e1 : q * (u * (q * r)) * r = q * u * r := by
        rw [← mul_assoc u, huq, ← mul_assoc, ← mul_assoc, hqq, mul_assoc _ r r, hr]
      have e2 : q * (q * r * v) * r = q * v * r := by
        rw [mul_assoc q r v, ← hvr, ← mul_assoc q q, hqq, ← mul_assoc, mul_assoc _ r r, hr]
      rw [mul_sub, sub_mul, e1, e2, mul_sub q u v, sub_mul (q * u)]
    rw [h2, h3, sub_self, zero_add]
  rw [← h1]
  exact (congrArg (fun T : A →L[ℂ] A ↦ T (q * r)) (Ring.inverse_mul_cancel _ hU)).symm

/-- The derivative of the spectral projection. -/
theorem hasDerivWithinAt_proj (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (proj H a b) (-(blockSolve (H s) (proj H a b s) (H₁ s) +
      star (blockSolve (H s) (proj H a b s) (H₁ s)))) J s := by
  set P := proj H a b with hP
  set W := blockSolve (H s) (P s) (H₁ s) with hW
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmono : 𝓝[J \ {s}] s ≤ 𝓝[J] s := nhdsWithin_mono s sdiff_subset
  have hHs : Tendsto H (𝓝[J] s) (𝓝 (H s)) := (h.deriv s hs).continuousWithinAt
  have hPs : Tendsto P (𝓝[J] s) (𝓝 (P s)) := h.continuousOn_proj s hs
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (h.deriv s hs)
  have hpp {t : ℝ} (ht : t ∈ J) : P t * P t = P t := (h.isStarProjection ht).isIdempotentElem
  have hcomm {t : ℝ} : H t * P t = P t * H t := IsBand.commute_bandProj
  obtain ⟨hU1, hI1⟩ := h.tendsto_inverse hs hHs hPs (tendsto_const_nhds (x := H s))
    (tendsto_const_nhds (x := P s))
  obtain ⟨hU2, hI2⟩ := h.tendsto_inverse hs (tendsto_const_nhds (x := H s))
    (tendsto_const_nhds (x := P s)) hHs hPs
  have hev {T : ℝ → A →L[ℂ] A} {y : ℝ → A} {T₀ : A →L[ℂ] A} {y₀ : A}
      (hT : Tendsto T (𝓝[J \ {s}] s) (𝓝 T₀)) (hy : Tendsto y (𝓝[J \ {s}] s) (𝓝 y₀)) :
      Tendsto (fun t ↦ T t (y t)) (𝓝[J \ {s}] s) (𝓝 (T₀ y₀)) := tendsto_apply hT hy
  have h1 : Tendsto (fun t ↦ (t - s)⁻¹ • ((1 - P t) * P s)) (𝓝[J \ {s}] s) (𝓝 W) := by
    have h2 := hev (hI1.mono_left hmono)
      ((((tendsto_const_nhds (x := (1 : A))).sub (hPs.mono_left hmono)).mul hslope).mul
        (tendsto_const_nhds (x := P s)))
    refine h2.congr' ?_
    filter_upwards [hU1.filter_mono hmono, self_mem_nhdsWithin] with t ht1 ht2
    rw [mixed (hpp ht2.1) (hpp hs) hcomm hcomm ht1, slope_def_module, mul_smul_comm,
      smul_mul_assoc, ← Complex.coe_smul, map_smul, Complex.coe_smul]
  have h3 : Tendsto (fun t ↦ (t - s)⁻¹ • ((1 - P s) * P t)) (𝓝[J \ {s}] s) (𝓝 (-W)) := by
    have h4 := (hev (hI2.mono_left hmono)
      (((tendsto_const_nhds (x := (1 - P s : A))).mul hslope).mul (hPs.mono_left hmono))).neg
    refine h4.congr' ?_
    filter_upwards [hU2.filter_mono hmono, self_mem_nhdsWithin] with t ht1 ht2
    rw [mixed (hpp hs) (hpp ht2.1) hcomm hcomm ht1, slope_def_module, mul_smul_comm,
      smul_mul_assoc, ← Complex.coe_smul, map_smul, Complex.coe_smul, ← smul_neg, ← map_neg,
      ← neg_mul, ← mul_neg, neg_sub]
  have h5 := ((continuous_star.tendsto _).comp h3).sub h1
  have h6 : star (-W) - W = -(W + star W) := by rw [star_neg]; abel
  rw [h6] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e1 : star (P s) = P s := (h.isStarProjection hs).isSelfAdjoint.star_eq
  have e2 : star (P t) = P t := (h.isStarProjection ht.1).isSelfAdjoint.star_eq
  rw [slope_def_module, Function.comp_apply, star_smul, star_mul, star_sub, star_one, e1, e2,
    star_trivial, ← smul_sub]
  congr 1
  rw [mul_sub, sub_mul, mul_one, one_mul]
  abel

/-- The spectral projection is continuously differentiable. -/
theorem contDiffOn_proj_one (h : BandPath H H₁ H₂ a b S g) : ContDiffOn ℝ 1 (proj H a b) J := by
  refine contDiffOn_one_of (fun s hs ↦ h.hasDerivWithinAt_proj hs) fun s hs ↦ ?_
  have hHs : Tendsto H (𝓝[J] s) (𝓝 (H s)) := (h.deriv s hs).continuousWithinAt
  have hPs := h.continuousOn_proj s hs
  have h1 := tendsto_apply (h.tendsto_inverse hs hHs hPs hHs hPs).2
    ((((tendsto_const_nhds (x := (1 : A))).sub hPs).mul
      (h.deriv2 s hs).continuousWithinAt).mul hPs)
  exact (h1.add ((continuous_star.tendsto _).comp h1)).neg

/-- The derivative of the spectral projection. -/
noncomputable def proj₁ (H : ℝ → A) (a b : ℝ → ℝ) : ℝ → A := derivWithin (proj H a b) J

/-- The second derivative of the spectral projection. -/
noncomputable def proj₂ (H : ℝ → A) (a b : ℝ → ℝ) : ℝ → A := derivWithin (proj₁ H a b) J

theorem proj₁_eq (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    proj₁ H a b s = -(blockSolve (H s) (proj H a b s) (H₁ s) +
      star (blockSolve (H s) (proj H a b s) (H₁ s))) :=
  (h.hasDerivWithinAt_proj hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

theorem contDiffOn_proj₁ (h : BandPath H H₁ H₂ a b S g) : ContDiffOn ℝ 1 (proj₁ H a b) J := by
  have h1 := contDiffOn_blockSolve h.contDiffOn h.contDiffOn_proj_one h.contDiffOn_deriv
    fun s hs ↦ h.isUnit hs
  refine ContDiffOn.congr ?_ fun s hs ↦ h.proj₁_eq hs
  exact (h1.add ((starL' ℝ (A := A)).contDiff.comp_contDiffOn h1)).neg

theorem hasDerivWithinAt (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (proj H a b) (proj₁ H a b s) J s :=
  (h.hasDerivWithinAt_proj hs).differentiableWithinAt.hasDerivWithinAt

theorem hasDerivWithinAt₁ (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (proj₁ H a b) (proj₂ H a b s) J s :=
  ((h.contDiffOn_proj₁.differentiableOn one_ne_zero) s hs).hasDerivWithinAt

theorem continuousOn_proj₂ (h : BandPath H H₁ H₂ a b S g) : ContinuousOn (proj₂ H a b) J :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h.contDiffOn_proj₁).2

/-- The solution `Z` of `H Z - Z H = (1 - P) P' P` in the block `(1 - P) A P`. -/
noncomputable def potential (H : ℝ → A) (a b : ℝ → ℝ) (s : ℝ) : A :=
  blockSolve (H s) (proj H a b s) (proj₁ H a b s)

/-- The derivative of `BandPath.potential`. -/
noncomputable def potential₁ (H : ℝ → A) (a b : ℝ → ℝ) : ℝ → A := derivWithin (potential H a b) J

theorem contDiffOn_potential (h : BandPath H H₁ H₂ a b S g) :
    ContDiffOn ℝ 1 (potential H a b) J :=
  contDiffOn_blockSolve h.contDiffOn h.contDiffOn_proj_one h.contDiffOn_proj₁ fun _ hs ↦ h.isUnit hs

theorem hasDerivWithinAt_potential (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (potential H a b) (potential₁ H a b s) J s :=
  ((h.contDiffOn_potential.differentiableOn one_ne_zero) s hs).hasDerivWithinAt

theorem continuousOn_potential₁ (h : BandPath H H₁ H₂ a b S g) :
    ContinuousOn (potential₁ H a b) J :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h.contDiffOn_potential).2

end BandPath

/-- The derivative of a path of projections is off-diagonal. -/
theorem offDiagonal_of_idempotent {p p₁ : A} (hp : p * p = p) (h : p₁ * p + p * p₁ = p₁) :
    p * p₁ * p = 0 ∧ (1 - p) * p₁ * (1 - p) = 0 := by
  have h1 : p * p₁ * p = 0 := by
    have h2 := congrArg (fun y ↦ p * y * p) h
    simp only [mul_add, add_mul] at h2
    have e1 : p * (p₁ * p) * p = p * p₁ * p := by rw [← mul_assoc, mul_assoc _ p p, hp]
    have e2 : p * (p * p₁) * p = p * p₁ * p := by rw [← mul_assoc, hp]
    rw [e1, e2] at h2
    simpa using h2
  refine ⟨h1, ?_⟩
  have h3 : (1 - p) * p₁ * (1 - p) = p₁ - (p₁ * p + p * p₁) + p * p₁ * p := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
  rw [h3, h, h1]; simp

namespace BandPath

variable {H H₁ H₂ : ℝ → A} {a b : ℝ → ℝ} {S : ℝ → Finset ℝ} {g : ℝ → ℝ}

private theorem uniq {f : ℝ → A} {x y : A} {s : ℝ} (hs : s ∈ J) (hx : HasDerivWithinAt f x J s)
    (hy : HasDerivWithinAt f y J s) : x = y :=
  (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hx hy

theorem deriv_idempotent (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    proj₁ H a b s * proj H a b s + proj H a b s * proj₁ H a b s = proj₁ H a b s := by
  have h1 := (h.hasDerivWithinAt hs).mul (h.hasDerivWithinAt hs)
  exact uniq hs (h1.congr (fun t ht ↦ ((h.isStarProjection ht).isIdempotentElem).symm)
    ((h.isStarProjection hs).isIdempotentElem).symm) (h.hasDerivWithinAt hs)

theorem potential_spec (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    (1 - proj H a b s) * potential H a b s * proj H a b s = potential H a b s ∧
    H s * potential H a b s - potential H a b s * H s =
      (1 - proj H a b s) * proj₁ H a b s * proj H a b s := (h.band s hs).blockSolve_spec _

/-- `‖Z‖ ≤ √m ‖P'‖ / g`. -/
theorem norm_potential_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    ‖potential H a b s‖ ≤ Real.sqrt (S s).card * ‖proj₁ H a b s‖ / g s := by
  refine ((h.band s hs).norm_blockSolve_le _).trans ?_
  have := (h.band s hs).gap_pos
  gcongr
  exact norm_block_le (h.isStarProjection hs) _

/-- `‖P'‖ ≤ √m ‖H'‖ / g`. -/
theorem norm_proj₁_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    ‖proj₁ H a b s‖ ≤ Real.sqrt (S s).card * ‖H₁ s‖ / g s := by
  have hg := (h.band s hs).gap_pos
  have hP := h.isStarProjection hs
  have hpp := hP.isIdempotentElem
  rw [h.proj₁_eq hs, norm_neg]
  set W := blockSolve (H s) (proj H a b s) (H₁ s) with hW
  have hWn : ‖W‖ ≤ Real.sqrt (S s).card * ‖H₁ s‖ / g s := by
    refine ((h.band s hs).norm_blockSolve_le _).trans ?_
    gcongr
    exact norm_block_le hP _
  have hWb : (1 - proj H a b s) * W * proj H a b s = W := ((h.band s hs).blockSolve_spec _).1
  have hqW : (1 - proj H a b s) * W = W := by
    conv_lhs => rw [← hWb, ← mul_assoc, ← mul_assoc, hP.one_sub.isIdempotentElem]
    exact hWb
  have hpW : proj H a b s * W = 0 := by
    have : proj H a b s * W = W - (1 - proj H a b s) * W := by rw [sub_mul, one_mul]; abel
    rw [this, hqW, sub_self]
  have hWp : W * proj H a b s = W := by
    conv_lhs => rw [← hWb, mul_assoc _ (proj H a b s) (proj H a b s), hpp]
    exact hWb
  refine norm_add_le_of_orthogonal (f := proj H a b s) (by positivity) hP hWn
    ((norm_star _).trans_le hWn) hWp ?_ ?_
  · have := congrArg star hqW
    rwa [star_mul, hP.one_sub.isSelfAdjoint.star_eq] at this
  · have hWW : W * W = 0 := by
      nth_rewrite 1 [← hWp]
      rw [mul_assoc, hpW, mul_zero]
    rw [← star_mul, hWW, star_zero]

private theorem norm_comm_le {p : A} (hp : IsStarProjection p) (x y : A) :
    ‖(1 - p) * (x * y - y * x) * p‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  refine (norm_block_le hp _).trans ((norm_sub_le _ _).trans ?_)
  linarith [norm_mul_le x y, norm_mul_le y x]

private theorem norm_block_solution_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J)
    {y r : A} (hy : (1 - proj H a b s) * (H s * y - y * H s) * proj H a b s = r) :
    ‖(1 - proj H a b s) * y * proj H a b s‖ ≤ Real.sqrt (S s).card * ‖r‖ / g s := by
  set p := proj H a b s with hp
  have hpp : p * p = p := (h.isStarProjection hs).isIdempotentElem
  have hqq : (1 - p) * (1 - p) = 1 - p := (h.isStarProjection hs).one_sub.isIdempotentElem
  have hhp : H s * p = p * H s := IsBand.commute_bandProj
  have hhq : H s * (1 - p) = (1 - p) * H s := by rw [mul_sub, sub_mul, hhp, one_mul, mul_one]
  have h1 := (h.band s hs).norm_le_of_commutator (z := (1 - p) * y * p) (by
    change (1 - p) * ((1 - p) * y * p) * p = _
    rw [← mul_assoc, ← mul_assoc, hqq, mul_assoc _ p p, hpp])
  have h2 : H s * ((1 - p) * y * p) - (1 - p) * y * p * H s = r := by
    rw [← hy, mul_assoc _ p, ← hhp, ← mul_assoc, ← mul_assoc, hhq]
    noncomm_ring
  rwa [h2] at h1

/-- `‖(1 - P) P'' P‖ ≤ √m ‖H''‖ / g + 4 m ‖H'‖² / g²`. -/
theorem norm_block_proj₂_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    ‖(1 - proj H a b s) * proj₂ H a b s * proj H a b s‖ ≤
      Real.sqrt (S s).card * ‖H₂ s‖ / g s + 4 * (S s).card * ‖H₁ s‖ ^ 2 / g s ^ 2 := by
  have hg := (h.band s hs).gap_pos
  set p := proj H a b s with hp
  have hP := h.isStarProjection hs
  have hpp : p * p = p := hP.isIdempotentElem
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  have h1 {t : ℝ} (ht : t ∈ J) : H₁ t * proj H a b t + H t * proj₁ H a b t -
      (proj₁ H a b t * H t + proj H a b t * H₁ t) = 0 := by
    have h2 := ((h.deriv t ht).mul (h.hasDerivWithinAt ht)).sub
      ((h.hasDerivWithinAt ht).mul (h.deriv t ht))
    refine uniq ht h2 ((hasDerivWithinAt_const t J (0 : A)).congr (fun u _ ↦ ?_) ?_) <;>
      exact sub_eq_zero.mpr IsBand.commute_bandProj
  have h3 : H₂ s * p + H₁ s * proj₁ H a b s + (H₁ s * proj₁ H a b s + H s * proj₂ H a b s) -
      (proj₂ H a b s * H s + proj₁ H a b s * H₁ s + (proj₁ H a b s * H₁ s + p * H₂ s)) = 0 := by
    have h2 := (((h.deriv2 s hs).mul (h.hasDerivWithinAt hs)).add
      ((h.deriv s hs).mul (h.hasDerivWithinAt₁ hs))).sub
      (((h.hasDerivWithinAt₁ hs).mul (h.deriv s hs)).add
        ((h.hasDerivWithinAt hs).mul (h.deriv2 s hs)))
    exact uniq hs h2 ((hasDerivWithinAt_const s J (0 : A)).congr (fun u hu ↦ h1 hu) (h1 hs))
  have h4 : (1 - p) * (H s * proj₂ H a b s - proj₂ H a b s * H s) * p =
      -((1 - p) * H₂ s * p +
        (2 : ℂ) • ((1 - p) * (H₁ s * proj₁ H a b s - proj₁ H a b s * H₁ s) * p)) := by
    have h5 : H s * proj₂ H a b s - proj₂ H a b s * H s = p * H₂ s - H₂ s * p -
        (2 : ℂ) • (H₁ s * proj₁ H a b s - proj₁ H a b s * H₁ s) := by
      rw [← sub_eq_zero, ← h3, two_smul]; abel
    rw [h5, mul_sub, mul_sub, ← mul_assoc, hqp, zero_mul, zero_sub, sub_mul, neg_mul,
      ← mul_assoc _ (H₂ s) p, mul_assoc _ p p, hpp, mul_smul_comm, smul_mul_assoc]
    abel
  have h6 := h.norm_block_solution_le hs h4
  have h7 : ‖-((1 - p) * H₂ s * p +
      (2 : ℂ) • ((1 - p) * (H₁ s * proj₁ H a b s - proj₁ H a b s * H₁ s) * p))‖ ≤
      ‖H₂ s‖ + 4 * ‖H₁ s‖ * (Real.sqrt (S s).card * ‖H₁ s‖ / g s) := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans (add_le_add (norm_block_le hP _) ?_)
    rw [norm_smul, Complex.norm_two]
    calc _ ≤ 2 * (2 * ‖H₁ s‖ * ‖proj₁ H a b s‖) := by gcongr; exact norm_comm_le hP _ _
      _ ≤ 2 * (2 * ‖H₁ s‖ * (Real.sqrt (S s).card * ‖H₁ s‖ / g s)) := by
          gcongr; exact h.norm_proj₁_le hs
      _ = _ := by ring
  refine h6.trans ?_
  calc _ ≤ Real.sqrt (S s).card *
        (‖H₂ s‖ + 4 * ‖H₁ s‖ * (Real.sqrt (S s).card * ‖H₁ s‖ / g s)) / g s := by gcongr
    _ = Real.sqrt (S s).card * ‖H₂ s‖ / g s +
        4 * (Real.sqrt (S s).card * Real.sqrt (S s).card) * ‖H₁ s‖ ^ 2 / g s ^ 2 := by
        field_simp
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- `‖(1 - P) Z' P‖ ≤ √m ‖(1 - P) P'' P‖ / g + 2 m ‖H'‖ ‖P'‖ / g²`. -/
theorem norm_block_potential₁_le (h : BandPath H H₁ H₂ a b S g) {s : ℝ} (hs : s ∈ J) :
    ‖(1 - proj H a b s) * potential₁ H a b s * proj H a b s‖ ≤
      Real.sqrt (S s).card * ‖(1 - proj H a b s) * proj₂ H a b s * proj H a b s‖ / g s +
        2 * (S s).card * ‖H₁ s‖ * ‖proj₁ H a b s‖ / g s ^ 2 := by
  have hg := (h.band s hs).gap_pos
  set p := proj H a b s with hp
  set p₁ := proj₁ H a b s with hp1
  set Z := potential H a b s with hZ
  have hP := h.isStarProjection hs
  have hpp : p * p = p := hP.isIdempotentElem
  have hqq : (1 - p) * (1 - p) = 1 - p := hP.one_sub.isIdempotentElem
  obtain ⟨hd1, hd2⟩ := offDiagonal_of_idempotent hpp (h.deriv_idempotent hs)
  have h1 : H₁ s * Z + H s * potential₁ H a b s - (potential₁ H a b s * H s + Z * H₁ s) =
      ((0 - p₁) * p₁ + (1 - p) * proj₂ H a b s) * p + (1 - p) * p₁ * p₁ := by
    have h2 := ((h.deriv s hs).mul (h.hasDerivWithinAt_potential hs)).sub
      ((h.hasDerivWithinAt_potential hs).mul (h.deriv s hs))
    have h3 := ((((hasDerivWithinAt_const s J (1 : A)).sub (h.hasDerivWithinAt hs)).mul
      (h.hasDerivWithinAt₁ hs)).mul (h.hasDerivWithinAt hs))
    exact uniq hs h2 (h3.congr (fun t ht ↦ (h.potential_spec ht).2) (h.potential_spec hs).2)
  have h4 : (1 - p) * (H s * potential₁ H a b s - potential₁ H a b s * H s) * p =
      (1 - p) * proj₂ H a b s * p - (1 - p) * (H₁ s * Z - Z * H₁ s) * p := by
    have h5 : H s * potential₁ H a b s - potential₁ H a b s * H s =
        ((0 - p₁) * p₁ + (1 - p) * proj₂ H a b s) * p + (1 - p) * p₁ * p₁ -
          (H₁ s * Z - Z * H₁ s) := by rw [← h1]; abel
    have e1 : (1 - p) * p₁ * p₁ * p = 0 := by
      have : p₁ * p = (1 - p) * p₁ * p := by rw [sub_mul, sub_mul, one_mul, hd1, sub_zero]
      rw [mul_assoc _ p₁ p, this, ← mul_assoc, ← mul_assoc, hd2, zero_mul, zero_mul]
    have e2 : (1 - p) * (((0 - p₁) * p₁ + (1 - p) * proj₂ H a b s) * p) * p =
        (1 - p) * proj₂ H a b s * p := by
      rw [mul_assoc, mul_assoc _ p p, hpp, add_mul, mul_add, zero_sub, neg_mul, neg_mul, mul_neg,
        ← mul_assoc, ← mul_assoc, e1, neg_zero, zero_add, ← mul_assoc, ← mul_assoc, hqq]
    have e3 : (1 - p) * ((1 - p) * p₁ * p₁) * p = 0 := by
      rw [← mul_assoc, ← mul_assoc, hqq, e1]
    rw [h5, mul_sub, sub_mul, mul_add, add_mul, e2, e3, add_zero]
  have h6 := h.norm_block_solution_le hs h4
  have hZn := h.norm_potential_le hs
  refine h6.trans ?_
  calc _ ≤ Real.sqrt (S s).card * (‖(1 - p) * proj₂ H a b s * p‖ +
        2 * ‖H₁ s‖ * (Real.sqrt (S s).card * ‖p₁‖ / g s)) / g s := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_comm_le hP _ _).trans ?_
        gcongr
    _ = Real.sqrt (S s).card * ‖(1 - p) * proj₂ H a b s * p‖ / g s +
        2 * (Real.sqrt (S s).card * Real.sqrt (S s).card) * ‖H₁ s‖ * ‖p₁‖ / g s ^ 2 := by
        field_simp
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

end BandPath

end Adiabatic
