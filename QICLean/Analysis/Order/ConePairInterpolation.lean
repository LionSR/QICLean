/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import QICLean.Analysis.Order.ConeNormBound
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Order.ConeDualRatios

/-!
# Rank-two interpolation of cone pairs

A pair whose order interval is strictly contained in the order interval
of another pair is the image of the latter under a strictly positive
continuous linear map built from two dual functionals. Finite-dimensional
salient closed cones admit a functional strictly positive away from zero.
This yields the strict interpolation step behind Wolf, Theorem 8.19.
-/

@[expose] public section

open scoped Pointwise

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {C : ProperCone ℝ E} {K : ProperCone ℝ F}

/-- A salient closed cone with compact unit section admits a continuous
functional strictly positive on every nonzero cone vector. -/
theorem exists_strictlyPositive_functional_of_compact
    (hC : (C : ConvexCone ℝ E).Salient)
    (hcompact : IsCompact ((C : Set E) ∩ Metric.sphere 0 1)) :
    ∃ h : StrongDual ℝ E, ∀ z ∈ C, z ≠ 0 → 0 < h z := by
  classical
  let S : Set E := (C : Set E) ∩ Metric.sphere 0 1
  have hw (x : S) : ∃ f : StrongDual ℝ E, (∀ z ∈ C, 0 ≤ f z) ∧ 0 < f x := by
    refine exists_positive_functional_of_salient hC x.property.1 ?_
    have hx : ‖(x : E)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using x.property.2
    exact norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  choose f hf hfpos using hw
  let U (x : S) : Set E := {z | 0 < f x z}
  have hU (x : S) : IsOpen (U x) := isOpen_lt continuous_const (f x).continuous
  have hcov : S ⊆ ⋃ x, U x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfpos ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover U hU hcov
  refine ⟨∑ x ∈ t, f x, ?_⟩
  intro z hz hz0
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let v := ‖z‖⁻¹ • z
  have hv : v ∈ S := ⟨C.smul_mem hz (inv_nonneg.mpr hn.le), by
    simp [v, norm_smul, hn.ne']⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hv)
  obtain ⟨hit, hi'⟩ := Set.mem_iUnion.mp hi
  have hp : 0 < f i z := by
    change 0 < f i (‖z‖⁻¹ • z) at hi'
    rw [map_smul, smul_eq_mul] at hi'
    exact pos_of_mul_pos_right hi' (inv_nonneg.mpr hn.le)
  rw [sum_apply]
  exact Finset.sum_pos' (fun j _ => hf j z hz) ⟨i, hit, hp⟩

/-- In finite dimensions the unit section is compact, so a salient closed
cone has a dual functional strictly positive away from zero. -/
theorem exists_strictlyPositive_functional [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) :
    ∃ h : StrongDual ℝ E, ∀ z ∈ C, z ≠ 0 → 0 < h z :=
  exists_strictlyPositive_functional_of_compact hC
    ((isCompact_sphere (0 : E) 1).inter_left C.isClosed)

/-- Translation by a cone vector preserves interior membership. -/
private theorem cone_add_mem_interior (z : F) (hz : z ∈ K)
    {w : F} (hw : w ∈ interior (K : Set F)) : z + w ∈ interior (K : Set F) := by
  apply interior_maximal (t := (z + ·) '' interior (K : Set F)) _ _ ⟨w, hw, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact K.add_mem hz (interior_subset hu)
  · exact (isOpenMap_add_left z) _ isOpen_interior

/-- Positive scaling preserves interior membership of cone vectors. -/
private theorem cone_pos_smul_mem_interior {w : F} (hw : w ∈ interior (K : Set F))
    {r : ℝ} (hr : 0 < r) : r • w ∈ interior (K : Set F) := by
  have h : r • (K : Set F) ⊆ (K : Set F) := by
    rintro _ ⟨u, hu, rfl⟩
    exact K.smul_mem hu hr.le
  apply interior_mono h
  rw [interior_smul₀ hr.ne']
  exact ⟨w, hw, rfl⟩

/-- A nonnegative functional with a strict linear inequality can be made
strictly positive on the cone by adding a small multiple of a fixed
strictly positive functional. -/
private theorem exists_strictFunctional_of_linear_lt {v : E}
    (h : StrongDual ℝ E) (hh : ∀ z ∈ C, z ≠ 0 → 0 < h z)
    (f : StrongDual ℝ E) (hf : ∀ z ∈ C, 0 ≤ f z) (hfneg : f v < 0) :
    ∃ g : StrongDual ℝ E, (∀ z ∈ C, z ≠ 0 → 0 < g z) ∧ g v < 0 := by
  let e := -f v / (2 * (|h v| + 1))
  have he : 0 < e := div_pos (neg_pos.mpr hfneg) (by positivity)
  refine ⟨f + e • h, fun z hz hz0 => ?_, ?_⟩
  · change 0 < f z + e * h z
    exact add_pos_of_nonneg_of_pos (hf z hz) (mul_pos he (hh z hz hz0))
  · change f v + e * h v < 0
    have hupper : e * h v ≤ -f v / 2 := by
      calc
        e * h v ≤ e * (|h v| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (h v)]) he.le
        _ = -f v / 2 := by
          dsimp [e]
          have hne : |h v| + 1 ≠ 0 := by positivity
          field_simp
    linarith

/-- A strictly nested order interval gives a strictly positive two-term
interpolant. The target pair may be proportional. Only its second vector
is assumed interior; the residuals also force the first image to be
interior. -/
theorem exists_strictlyPositive_map_pair_of_nested_scales
    (hC : (C : ConvexCone ℝ E).Salient)
    (h : StrongDual ℝ E) (hh : ∀ z ∈ C, z ≠ 0 → 0 < h z)
    {x y : E} (hx : x ∈ C) (hx₀ : x ≠ 0) (hy : y ∈ C) (hy₀ : y ≠ 0)
    {u v : F} (hv : v ∈ interior (K : Set F))
    {a b : ℝ} (ha : C.lowerRatio x y < a) (hab : a ≤ b)
    (hb : b < (C.lowerRatio y x)⁻¹)
    (hlo : u - a • v ∈ K) (hhi : b • v - u ∈ K) :
    ∃ f g : StrongDual ℝ E, ∃ p q : F,
      let T := f.smulRight p + g.smulRight q
      T x = u ∧ T y = v ∧ ∀ z ∈ C, z ≠ 0 → T z ∈ interior (K : Set F) := by
  have ha₀ := (lowerRatio_mem_of_salient hC hx hy hy₀).1.trans_lt ha
  have hb₀ := ha₀.trans_le hab
  have hn₀ := (lowerRatio_mem_of_salient hC hy hx hx₀).1
  have hn : 0 < C.lowerRatio y x := by
    rcases hn₀.lt_or_eq with hpos | hz
    · exact hpos
    · rw [← hz, inv_zero] at hb
      exact (hb₀.trans hb).false.elim
  have hnl : x - a • y ∉ C := fun hm =>
    ha.not_ge (le_csSup (lowerRatio_bddAbove_of_salient hC hy hy₀) ⟨ha₀.le, hm⟩)
  have hnh : b • y - x ∉ C := fun hm =>
    hb.not_ge ((inv_lowerRatio_isLeast_upperScale_of_salient hC hx hy hx₀ hn).2
      ⟨hb₀, hm⟩)
  obtain ⟨f₀, hf₀, hf₀lt⟩ := C.hyperplane_separation_point hnl
  obtain ⟨g₀, hg₀, hg₀lt⟩ := C.hyperplane_separation_point hnh
  obtain ⟨f, hf, hflt⟩ := exists_strictFunctional_of_linear_lt h hh f₀ hf₀ hf₀lt
  obtain ⟨g, hg, hglt⟩ := exists_strictFunctional_of_linear_lt h hh g₀ hg₀ hg₀lt
  have hfy := hf y hy hy₀
  have hgy := hg y hy hy₀
  let r := f x / f y
  let s := g x / g y
  have hr : r < a := by
    rw [map_sub, map_smul, smul_eq_mul] at hflt
    exact (div_lt_iff₀ hfy).2 (sub_neg.mp hflt)
  have hs : b < s := by
    rw [map_sub, map_smul, smul_eq_mul] at hglt
    exact (lt_div_iff₀ hgy).2 (sub_neg.mp hglt)
  have hgap : 0 < s - r := sub_pos.mpr ((hr.trans_le hab).trans hs)
  have hp : s • v - u ∈ interior (K : Set F) := by
    rw [show s • v - u = (b • v - u) + (s - b) • v by rw [sub_smul]; abel]
    exact cone_add_mem_interior _ hhi (cone_pos_smul_mem_interior hv (sub_pos.mpr hs))
  have hq : u - r • v ∈ interior (K : Set F) := by
    rw [show u - r • v = (u - a • v) + (a - r) • v by rw [sub_smul]; abel]
    exact cone_add_mem_interior _ hlo (cone_pos_smul_mem_interior hv (sub_pos.mpr hr))
  let p := ((s - r) * f y)⁻¹ • (s • v - u)
  let q := ((s - r) * g y)⁻¹ • (u - r • v)
  refine ⟨f, g, p, q, ?_, ?_, ?_⟩
  · have hfx : f x * ((s - r) * f y)⁻¹ = r / (s - r) := by
      dsimp only [r]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hgx : g x * ((s - r) * g y)⁻¹ = s / (s - r) := by
      dsimp only [s]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, p, q]
    rw [smul_smul, hfx, smul_smul, hgx]
    simp only [smul_sub, smul_smul]
    rw [show r / (s - r) * s = s / (s - r) * r by ring]
    have hcancel : s / (s - r) - r / (s - r) = 1 := by
      rw [← sub_div, div_self hgap.ne']
    conv_rhs => rw [← one_smul ℝ u, ← hcancel, sub_smul]
    abel
  · have hfy' : f y * ((s - r) * f y)⁻¹ = (s - r)⁻¹ := by
      field_simp [hgap.ne', hfy.ne']
    have hgy' : g y * ((s - r) * g y)⁻¹ = (s - r)⁻¹ := by
      field_simp [hgap.ne', hgy.ne']
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, p, q]
    rw [smul_smul, hfy', smul_smul, hgy']
    simp only [smul_sub, smul_smul]
    have hcancel : (s - r)⁻¹ * s - (s - r)⁻¹ * r = 1 := by
      rw [← mul_sub, inv_mul_cancel₀ hgap.ne']
    conv_rhs => rw [← one_smul ℝ v, ← hcancel, sub_smul]
    abel
  · intro z hz hz₀
    simp only [add_apply, ContinuousLinearMap.smulRight_apply]
    exact cone_add_mem_interior _
      (interior_subset (cone_pos_smul_mem_interior
        (cone_pos_smul_mem_interior hp (inv_pos.mpr (mul_pos hgap hfy))) (hf z hz hz₀)))
      (cone_pos_smul_mem_interior
        (cone_pos_smul_mem_interior hq (inv_pos.mpr (mul_pos hgap hgy))) (hg z hz hz₀))

/-- For two finite projective distances, the strictly shorter pair can be
reached by a strictly positive continuous linear map, up to rescaling its
first vector. The product of the two lower ratios is the exponential of
the negative Hilbert distance, so the premise orders the distances in the
opposite direction. -/
theorem exists_strictlyPositive_map_pair_of_lowerRatio_mul_lt [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {x y : E} (hx : x ∈ C) (hx₀ : x ≠ 0) (hy : y ∈ C) (hy₀ : y ≠ 0)
    {u v : F} (hu : u ∈ interior (K : Set F)) (hu₀ : u ≠ 0)
    (hv : v ∈ interior (K : Set F)) (hv₀ : v ≠ 0)
    (hn : 0 < C.lowerRatio y x)
    (hlen : C.lowerRatio x y * C.lowerRatio y x < K.lowerRatio u v * K.lowerRatio v u) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : E →L[ℝ] F,
      T x = c • u ∧ T y = v ∧ ∀ z ∈ C, z ≠ 0 → T z ∈ interior (K : Set F) := by
  let m := C.lowerRatio x y
  let n := C.lowerRatio y x
  let l := K.lowerRatio u v
  let k := K.lowerRatio v u
  have hm : 0 ≤ m := (lowerRatio_mem_of_salient hC hx hy hy₀).1
  have hl : 0 < l := lowerRatio_pos_of_mem_interior hK hu (interior_subset hv) hv₀
  have hk : 0 < k := lowerRatio_pos_of_mem_interior hK hv (interior_subset hu) hu₀
  have hs : m / l < k / n := by
    rw [div_lt_div_iff₀ hl hn, mul_comm k l]
    exact hlen
  let c := (m / l + k / n) / 2
  have hcl : m / l < c := by dsimp [c]; linarith only [hs]
  have hcr : c < k / n := by dsimp [c]; linarith only [hs]
  have hc : 0 < c := (div_nonneg hm hl.le).trans_lt hcl
  have ha : m < c * l := (div_lt_iff₀ hl).1 hcl
  have hb : c * k⁻¹ < n⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_lt_div_iff₀ hk hn).2
    simpa only [one_mul] using (lt_div_iff₀ hn).1 hcr
  have hle : l ≤ k⁻¹ := by
    rw [← one_div, le_div_iff₀ hk]
    exact lowerRatio_mul_le_one_of_salient hK (interior_subset hu) (interior_subset hv) hu₀ hv₀
  have hlow : c • u - (c * l) • v ∈ K := by
    rw [← smul_smul, ← smul_sub]
    exact K.smul_mem (lowerRatio_mem_of_salient hK (interior_subset hu) (interior_subset hv) hv₀).2
      hc.le
  have hhigh : (c * k⁻¹) • v - c • u ∈ K := by
    rw [← smul_smul, ← smul_sub]
    exact K.smul_mem
      (inv_lowerRatio_isLeast_upperScale_of_salient hK (interior_subset hu)
        (interior_subset hv) hu₀ hk).1.2 hc.le
  obtain ⟨h, hh⟩ := exists_strictlyPositive_functional hC
  obtain ⟨f, g, p, q, hT⟩ :=
    exists_strictlyPositive_map_pair_of_nested_scales hC h hh hx hx₀ hy hy₀ hv ha
      (mul_le_mul_of_nonneg_left hle hc.le) hb hlow hhigh
  exact ⟨c, hc, f.smulRight p + g.smulRight q, hT⟩

end ProperCone
