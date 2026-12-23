/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Order.ConePairInterpolation
import QICLean.Analysis.Real.BirkhoffOrderTransport
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Real.BirkhoffProjectiveSegment

/-!
# Uniqueness of Hilbert's projective metric

We formalize Wolf, *Quantum Channels & Operations*, Chapter 8, Theorem 8.19 and
Equation (8.90) (`Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 1011–1024), following Kohlberg and Pratt (1982), *Contraction mappings in
the Hilbert projective metric*, Math. Oper. Res. 7(2), 198–210.

**Scope restriction (interior domain and uniform contraction):** Wolf prints
Theorem 8.19 on `C × C` under "strict contraction w.r.t. `D'`" without
restricting the representation `D' = f(D)` to the interior `C° × C°` and
without distinguishing uniform Banach contraction (`∃ k < 1, D'(Tx, Ty) ≤ k *
D'(x, y)` with strict decrease on non-proportional interior pairs) from
pointwise decrease (`D'(Tx, Ty) < D'(x, y)`). Documented in
`docs/paper-gaps/wolf_thm819_uniqueness_boundary_and_contraction_gap.tex`.
Counterexamples refuting both literal readings are formalized in
`QICLean.Analysis.Real.HilbertMetricCounterexamples`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace ProperCone

section InteriorProjectiveMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A projective metric on the interior of a cone `C`: symmetric, obeying the
triangle inequality, and vanishing on interior pairs precisely along positive
rays (Wolf, Chapter 8, lines 1012–1013, restricted to `C°`). -/
structure InteriorProjectiveMetric (C : ProperCone ℝ E) where
  /-- The extended-real distance between interior cone elements. -/
  edist : E → E → ℝ≥0∞
  /-- Symmetry on interior points. -/
  symm : ∀ ⦃x y : E⦄, x ∈ interior (C : Set E) → y ∈ interior (C : Set E) →
    edist x y = edist y x
  /-- Triangle inequality on interior points. -/
  triangle : ∀ ⦃x y z : E⦄, x ∈ interior (C : Set E) → y ∈ interior (C : Set E) →
    z ∈ interior (C : Set E) → edist x z ≤ edist x y + edist y z
  /-- Zero distance characterizes positive proportionality on interior points. -/
  eq_zero_iff : ∀ ⦃x y : E⦄, x ∈ interior (C : Set E) → y ∈ interior (C : Set E) →
    (edist x y = 0 ↔ ∃ t : ℝ, 0 < t ∧ x = t • y)

namespace InteriorProjectiveMetric

variable {C : ProperCone ℝ E} (D' : C.InteriorProjectiveMetric)

/-- The projective distance from any interior point to itself vanishes. -/
theorem edist_self {x : E} (hx : x ∈ interior (C : Set E)) : D'.edist x x = 0 :=
  (D'.eq_zero_iff hx hx).2 ⟨1, zero_lt_one, by simp⟩

private theorem pos_smul_mem_interior {x : E} (hx : x ∈ interior (C : Set E))
    {a : ℝ} (ha : 0 < a) : a • x ∈ interior (C : Set E) := by
  have hsub : (a • ·) '' (C : Set E) ⊆ (C : Set E) := by
    rintro _ ⟨u, hu, rfl⟩
    exact C.smul_mem hu ha.le
  refine interior_maximal (hsub.trans' (image_mono interior_subset)) ?_ ⟨x, hx, rfl⟩
  exact (Homeomorph.smulOfNeZero a ha.ne').isOpenMap _ isOpen_interior

/-- Positive rescaling of either interior argument preserves a projective metric. -/
theorem edist_pos_smul_pos_smul {x y : E}
    (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    D'.edist (a • x) (b • y) = D'.edist x y := by
  have hax := pos_smul_mem_interior hx ha
  have hby := pos_smul_mem_interior hy hb
  have h₁ : D'.edist (a • x) x = 0 := (D'.eq_zero_iff hax hx).2 ⟨a, ha, rfl⟩
  have h₂ : D'.edist (b • y) y = 0 := (D'.eq_zero_iff hby hy).2 ⟨b, hb, rfl⟩
  have h₁' : D'.edist x (a • x) = 0 := (D'.symm hx hax).trans h₁
  have h₂' : D'.edist y (b • y) = 0 := (D'.symm hy hby).trans h₂
  apply le_antisymm
  · exact ((D'.triangle hax hx hby).trans (by rw [h₁, zero_add])).trans
      ((D'.triangle hx hy hby).trans (by rw [h₂', add_zero]))
  · exact ((D'.triangle hx hax hy).trans (by rw [h₁', zero_add])).trans
      ((D'.triangle hax hby hy).trans (by rw [h₂, add_zero]))

end InteriorProjectiveMetric

end InteriorProjectiveMetric

section Surjectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

/-- In a salient cone, if `0` lies in the interior then the ambient space is trivial. -/
theorem eq_zero_of_zero_mem_interior
    (hC : (C : ConvexCone ℝ E).Salient) (h0 : (0 : E) ∈ interior (C : Set E)) (v : E) :
    v = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  by_contra hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht : 0 < r / (2 * ‖v‖) := div_pos hr (by positivity)
  have hnorm : ‖(r / (2 * ‖v‖)) • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_pos hr hnv]
  have hpos : (r / (2 * ‖v‖)) • v ∈ C :=
    hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
  have hneg : -((r / (2 * ‖v‖)) • v) ∈ C :=
    hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
  exact hC _ hpos (smul_ne_zero ht.ne' hv) hneg

private theorem ne_zero_of_mem_interior_of_exists_nonprop
    (hC : (C : ConvexCone ℝ E).Salient)
    {x₀ y₀ : E} (hnp : ¬ ∃ t : ℝ, 0 < t ∧ x₀ = t • y₀)
    {z : E} (hz : z ∈ interior (C : Set E)) :
    z ≠ 0 := by
  intro hz0
  subst hz0
  have h1 := eq_zero_of_zero_mem_interior hC hz x₀
  have h2 := eq_zero_of_zero_mem_interior hC hz y₀
  exact hnp ⟨1, zero_lt_one, by simp [h1, h2]⟩

private theorem lowerRatio_sub_lowerRatio_eq_zero
    (hC : (C : ConvexCone ℝ E).Salient) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) (hy₀ : y ≠ 0) :
    C.lowerRatio (x - C.lowerRatio x y • y) y = 0 := by
  obtain ⟨hm, hxm⟩ := lowerRatio_mem_of_salient hC hx hy hy₀
  apply le_antisymm
  · by_contra! hpos
    have hmem := (lowerRatio_mem_of_salient hC hxm hy hy₀).2
    have heq : x - C.lowerRatio x y • y -
        C.lowerRatio (x - C.lowerRatio x y • y) y • y =
        x - (C.lowerRatio x y + C.lowerRatio (x - C.lowerRatio x y • y) y) • y := by
      module
    rw [heq] at hmem
    have hle : C.lowerRatio x y + C.lowerRatio (x - C.lowerRatio x y • y) y ≤ C.lowerRatio x y :=
      le_csSup (lowerRatio_bddAbove_of_salient hC hy hy₀) ⟨add_nonneg hm hpos.le, hmem⟩
    linarith
  · exact (lowerRatio_mem_of_salient hC hxm hy hy₀).1

/-- Whenever the interior of a closed salient cone contains two non-proportional
points, Hilbert's projective distance assumes every nonnegative real value on
pairs of interior points. -/
theorem exists_mem_interior_finiteProjectiveDistance_eq
    (hC : (C : ConvexCone ℝ E).Salient)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) (hy₀ : y₀ ∈ interior (C : Set E))
    (hnp : ¬ ∃ t : ℝ, 0 < t ∧ x₀ = t • y₀) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u ∈ interior (C : Set E), ∃ v ∈ interior (C : Set E),
      C.projectiveEDist u v = ENNReal.ofReal d := by
  have hy₀ne := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hy₀
  rcases hd.eq_or_lt with rfl | hdpos
  · exact ⟨y₀, hy₀, y₀, hy₀, by simp [projectiveEDist_self hC (interior_subset hy₀)]⟩
  · let m := C.lowerRatio x₀ y₀
    have hm_pos : 0 < m := lowerRatio_pos_of_mem_interior hC hx₀ (interior_subset hy₀) hy₀ne
    let b := x₀ - m • y₀
    have hbC : b ∈ C :=
      (lowerRatio_mem_of_salient hC (interior_subset hx₀) (interior_subset hy₀) hy₀ne).2
    have hb₀ : b ≠ 0 := fun hb => hnp ⟨m, hm_pos, sub_eq_zero.mp hb⟩
    have hby : C.lowerRatio b y₀ = 0 :=
      lowerRatio_sub_lowerRatio_eq_zero hC (interior_subset hx₀) (interior_subset hy₀) hy₀ne
    have hn₀ : 0 < C.lowerRatio y₀ b := lowerRatio_pos_of_mem_interior hC hy₀ hbC hb₀
    have hexp : 0 < Real.exp d - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hdpos)
    let ε := (C.lowerRatio y₀ b * (Real.exp d - 1))⁻¹
    have hε : 0 < ε := inv_pos.mpr (mul_pos hn₀ hexp)
    let u := b + ε • y₀
    have hu : u ∈ interior (C : Set E) := C.add_pos_smul_mem_interior hbC hy₀ hε
    have hu₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hu
    obtain ⟨huy, _, _, hyu⟩ :=
      lowerRatios_projectiveSegment hC hbC (interior_subset hy₀) hb₀ hy₀ne hε
    have huy' : C.lowerRatio u y₀ = ε := by simpa only [u, hby, zero_add] using huy
    have hyu' : C.lowerRatio y₀ u = C.lowerRatio y₀ b / (1 + ε * C.lowerRatio y₀ b) := by
      simpa only [u] using hyu
    have hprod : C.lowerRatio u y₀ * C.lowerRatio y₀ u = (Real.exp d)⁻¹ := by
      rw [huy', hyu', ← mul_div_assoc]
      have hεn : ε * C.lowerRatio y₀ b = (Real.exp d - 1)⁻¹ := by
        dsimp only [ε]
        field_simp [hn₀.ne', hexp.ne']
      rw [hεn]
      have h1 : (1 : ℝ) + (Real.exp d - 1)⁻¹ ≠ 0 := by positivity
      field_simp [hexp.ne', (Real.exp_pos d).ne', h1]
      ring
    have hpos₁ : 0 < C.lowerRatio u y₀ := huy' ▸ hε
    have hpos₂ : 0 < C.lowerRatio y₀ u := by
      rw [hyu']
      exact div_pos hn₀ (by positivity)
    refine ⟨u, hu, y₀, hy₀, ?_⟩
    rw [projectiveEDist_eq_ofReal hu₀ hy₀ne hpos₁ hpos₂, finiteProjectiveDistance, hprod,
      Real.log_inv, neg_neg, Real.log_exp]

private theorem exists_injective_strictlyPositive_linearMap [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) {u₀ : E} (hu₀ : u₀ ∈ interior (C : Set E))
    (hu₀ne : u₀ ≠ 0) :
    ∃ T : E →ₗ[ℝ] E, Function.Injective T ∧ ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E) := by
  obtain ⟨h, hh⟩ := exists_strictlyPositive_functional hC
  let T : E →ₗ[ℝ] E := LinearMap.id + h.toLinearMap.smulRight u₀
  refine ⟨T, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hTv : v + h v • u₀ = 0 := by simpa [T] using hv
    have hv_eq : v = -(h v • u₀) := eq_neg_of_add_eq_zero_left hTv
    have hhv : h v = -(h v * h u₀) := by
      conv_lhs => rw [hv_eq]
      rw [map_neg, map_smul, smul_eq_mul]
    have hhu₀ : 0 < h u₀ := hh u₀ (interior_subset hu₀) hu₀ne
    have hhv0 : h v = 0 := by nlinarith
    rw [hv_eq, hhv0, zero_smul, neg_zero]
  · intro z hz hz0
    simpa [T] using C.add_pos_smul_mem_interior hz hu₀ (hh z hz hz0)

end Surjectivity

section UniquenessTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : ProperCone ℝ E}

private theorem edist_lt_of_projectiveEDist_lt
    (hC : (C : ConvexCone ℝ E).Salient) (D' : C.InteriorProjectiveMetric)
    (hcontr : ∀ T : E →ₗ[ℝ] E, (∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) →
      ∃ k : ℝ≥0∞, k < 1 ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist (T x) (T y) ≤ k * D'.edist x y) ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist x y ≠ 0 → D'.edist (T x) (T y) < D'.edist x y))
    {u v x y : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E))
    (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E))
    (hlt : C.projectiveEDist u v < C.projectiveEDist x y) :
    D'.edist u v < D'.edist x y := by
  have hnp : ¬ ∃ t : ℝ, 0 < t ∧ x = t • y := by
    rintro ⟨t, ht, hxy⟩
    have hx₀ : x ≠ 0 := by
      intro h0
      have hy0 := eq_zero_of_zero_mem_interior hC (h0 ▸ hx) y
      have h1 := eq_zero_of_zero_mem_interior hC (h0 ▸ hx) u
      have h2 := eq_zero_of_zero_mem_interior hC (h0 ▸ hx) v
      rw [h0, hy0, h1, h2] at hlt
      exact lt_irrefl _ hlt
    have hy₀ : y ≠ 0 := fun h0 => hx₀ (by simp [hxy, h0])
    have hz : C.projectiveEDist x y = 0 :=
      (projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hx)
        (interior_subset hy) hx₀ hy₀).2 ⟨t, ht, hxy⟩
    rw [hz] at hlt
    exact not_lt_bot hlt
  have hx₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hx
  have hy₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hy
  have hu₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hu
  have hv₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hv
  have hxy := lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) hy₀
  have hyx := lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) hx₀
  have huv := lowerRatio_pos_of_mem_interior hC hu (interior_subset hv) hv₀
  have hvu := lowerRatio_pos_of_mem_interior hC hv (interior_subset hu) hu₀
  rw [projectiveEDist_eq_ofReal hu₀ hv₀ huv hvu,
    projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx] at hlt
  have hfin_lt : C.finiteProjectiveDistance u v < C.finiteProjectiveDistance x y :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (finiteProjectiveDistance_nonneg_of_salient hC (interior_subset hu)
        (interior_subset hv) hu₀ hv₀ huv hvu)).1 hlt
  have hprod_lt : C.lowerRatio x y * C.lowerRatio y x < C.lowerRatio u v * C.lowerRatio v u := by
    have hlog : Real.log (C.lowerRatio x y * C.lowerRatio y x) <
        Real.log (C.lowerRatio u v * C.lowerRatio v u) := by
      unfold finiteProjectiveDistance at hfin_lt
      linarith
    exact (Real.log_lt_log_iff (mul_pos hxy hyx) (mul_pos huv hvu)).1 hlog
  obtain ⟨c, hc, T, hTx, hTy, hTpos⟩ :=
    exists_strictlyPositive_map_pair_of_lowerRatio_mul_lt hC hC
      (interior_subset hx) hx₀ (interior_subset hy) hy₀ hu hu₀ hv hv₀ hyx hprod_lt
  obtain ⟨_, _, _, hstrict⟩ := hcontr T.toLinearMap hTpos
  have hD'ne : D'.edist x y ≠ 0 := fun h0 => hnp ((D'.eq_zero_iff hx hy).1 h0)
  have hsc : D'.edist (T x) (T y) = D'.edist u v := by
    rw [hTx, hTy]
    simpa only [one_smul] using D'.edist_pos_smul_pos_smul hu hv hc one_pos
  rw [← hsc]
  exact hstrict x hx y hy hD'ne

omit [FiniteDimensional ℝ E] in
private theorem projectiveEDist_eq_ofReal_of_finiteProjectiveDistance
    (hC : (C : ConvexCone ℝ E).Salient) {u v : E}
    (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E))
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    C.projectiveEDist u v = ENNReal.ofReal (C.finiteProjectiveDistance u v) ∧
      0 ≤ C.finiteProjectiveDistance u v := by
  have huv := lowerRatio_pos_of_mem_interior hC hu (interior_subset hv) hv₀
  have hvu := lowerRatio_pos_of_mem_interior hC hv (interior_subset hu) hu₀
  exact ⟨projectiveEDist_eq_ofReal hu₀ hv₀ huv hvu,
    finiteProjectiveDistance_nonneg_of_salient hC (interior_subset hu) (interior_subset hv)
      hu₀ hv₀ huv hvu⟩

omit [FiniteDimensional ℝ E] in
private theorem projectiveEDist_ne_top_of_mem_interior
    (hC : (C : ConvexCone ℝ E).Salient) {u v : E}
    (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E))
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    C.projectiveEDist u v ≠ ⊤ :=
  (projectiveEDist_ne_top_iff hu₀ hv₀).2
    ⟨lowerRatio_pos_of_mem_interior hC hu (interior_subset hv) hv₀,
     lowerRatio_pos_of_mem_interior hC hv (interior_subset hu) hu₀⟩

set_option linter.longDeclaration false in
/-- **Wolf Theorem 8.19 (Uniqueness of Hilbert's projective metric), first part**:
on the interior of a proper cone in a finite-dimensional real normed space, if
every strictly positive linear map is a uniform strict contraction for an
interior projective metric `D'`, then `D' = f(D)` on `C° × C°` for a continuous,
strictly increasing, subadditive function `f : ℝ → ℝ` with `f 0 = 0`. -/
theorem exists_continuous_strictMono_edist_eq_projectiveEDist
    (hC : (C : ConvexCone ℝ E).Salient) (D' : C.InteriorProjectiveMetric)
    (hcontr : ∀ T : E →ₗ[ℝ] E, (∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) →
      ∃ k : ℝ≥0∞, k < 1 ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist (T x) (T y) ≤ k * D'.edist x y) ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist x y ≠ 0 → D'.edist (T x) (T y) < D'.edist x y)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧
      (∀ s ≥ 0, ∀ t ≥ 0, f (s + t) ≤ f s + f t) ∧
      ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
        D'.edist x y = ENNReal.ofReal (f (C.projectiveEDist x y).toReal) := by
  by_cases htwo : ∃ x₀ ∈ interior (C : Set E), ∃ y₀ ∈ interior (C : Set E),
      ¬ ∃ t : ℝ, 0 < t ∧ x₀ = t • y₀
  · obtain ⟨x₀, hx₀, y₀, hy₀, hnp⟩ := htwo
    have hne : ∀ z ∈ interior (C : Set E), z ≠ 0 :=
      fun z hz => ne_zero_of_mem_interior_of_exists_nonprop hC hnp hz
    have hD_fin : ∀ u ∈ interior (C : Set E), ∀ v ∈ interior (C : Set E),
        C.projectiveEDist u v ≠ ⊤ := fun u hu v hv =>
      projectiveEDist_ne_top_of_mem_interior hC hu hv (hne u hu) (hne v hv)
    have hD'_fin : ∀ u ∈ interior (C : Set E), ∀ v ∈ interior (C : Set E),
        D'.edist u v ≠ ⊤ := by
      intro u hu v hv
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp
        (d := (C.projectiveEDist u v).toReal + 1) (by positivity)
      have hlt : C.projectiveEDist u v < C.projectiveEDist x y := by
        rw [hxy]
        conv_lhs => rw [← ENNReal.ofReal_toReal (hD_fin u hu v hv)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      exact (edist_lt_of_projectiveEDist_lt hC D' hcontr hu hv hx hy hlt).ne_top
    let d' (u v : E) : ℝ := (D'.edist u v).toReal
    have hd'_ofReal {u v : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E)) :
        ENNReal.ofReal (d' u v) = D'.edist u v :=
      ENNReal.ofReal_toReal (hD'_fin u hu v hv)
    have hd'_lt {u v x y : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E))
        (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E))
        (hlt : C.projectiveEDist u v < C.projectiveEDist x y) :
        d' u v < d' x y :=
      (ENNReal.toReal_lt_toReal (hD'_fin u hu v hv) (hD'_fin x hx y hy)).2
        (edist_lt_of_projectiveEDist_lt hC D' hcontr hu hv hx hy hlt)
    have hd'_tri {u v w : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E))
        (hw : w ∈ interior (C : Set E)) :
        d' u w ≤ d' u v + d' v w := by
      have h := D'.triangle hu hv hw
      rw [← hd'_ofReal hu hw, ← hd'_ofReal hu hv, ← hd'_ofReal hv hw,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at h
      exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).1 h
    let Splus (t : ℝ) : Set ℝ :=
      {r | ∃ u ∈ interior (C : Set E), ∃ v ∈ interior (C : Set E),
        ENNReal.ofReal t < C.projectiveEDist u v ∧ r = d' u v}
    let Sminus (t : ℝ) : Set ℝ :=
      {r | ∃ u ∈ interior (C : Set E), ∃ v ∈ interior (C : Set E),
        C.projectiveEDist u v < ENNReal.ofReal t ∧ r = d' u v}
    let fPlus (t : ℝ) : ℝ := sInf (Splus t)
    let fMinus (t : ℝ) : ℝ := sSup (Sminus t)
    have hSplus_nonempty (t : ℝ) (ht : 0 ≤ t) : (Splus t).Nonempty := by
      obtain ⟨u, hu, v, hv, huv⟩ := exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp
        (d := t + 1) (by linarith)
      refine ⟨d' u v, u, hu, v, hv, ?_, rfl⟩
      rw [huv]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have hSplus_bddBelow (t : ℝ) : BddBelow (Splus t) :=
      ⟨0, fun _ hr => by rcases hr with ⟨_, _, _, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hSminus_nonempty (t : ℝ) (ht : 0 < t) : (Sminus t).Nonempty :=
      ⟨d' y₀ y₀, y₀, hy₀, y₀, hy₀, by
        rw [projectiveEDist_self hC (interior_subset hy₀)]
        exact ENNReal.ofReal_pos.2 ht, rfl⟩
    have hSminus_bddAbove (t : ℝ) (ht : 0 ≤ t) : BddAbove (Sminus t) := by
      obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp ht
      refine ⟨d' u v, fun _ hr => ?_⟩
      rcases hr with ⟨a, ha, b, hb, hab, rfl⟩
      exact (hd'_lt ha hb hu hv (hab.trans_eq huv.symm)).le
    have hfPlus_zero : fPlus 0 = 0 := by
      apply le_antisymm _ (Real.sInf_nonneg fun _ hr => by
        rcases hr with ⟨_, _, _, _, _, rfl⟩; exact ENNReal.toReal_nonneg)
      by_contra! hpos
      obtain ⟨T, hTinj, hTpos⟩ :=
        exists_injective_strictlyPositive_linearMap hC hx₀ (hne x₀ hx₀)
      obtain ⟨k, hk1, hk_le, _⟩ := hcontr T hTpos
      have hk_ne_top : k ≠ ⊤ := hk1.ne_top
      have hk_real_lt : k.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal hk_ne_top ENNReal.one_ne_top).2 hk1
      have hTDpos {a b : E} (ha : a ∈ interior (C : Set E)) (hb : b ∈ interior (C : Set E))
          (hab : ENNReal.ofReal 0 < C.projectiveEDist a b) :
          ENNReal.ofReal 0 < C.projectiveEDist (T a) (T b) := by
        have hTa := hTpos a (interior_subset ha) (hne a ha)
        have hTb := hTpos b (interior_subset hb) (hne b hb)
        rw [ENNReal.ofReal_zero, pos_iff_ne_zero] at hab ⊢
        intro hz
        obtain ⟨t, ht, heq⟩ := (projectiveEDist_eq_zero_iff_exists_pos_smul hC
          (interior_subset hTa) (interior_subset hTb) (hne _ hTa) (hne _ hTb)).1 hz
        exact hab ((projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset ha)
          (interior_subset hb) (hne a ha) (hne b hb)).2
            ⟨t, ht, hTinj (by simpa [map_smul] using heq)⟩)
      rcases ENNReal.toReal_nonneg (a := k) |>.eq_or_lt with hk0 | hk_pos
      · have hx₀y₀_pos : ENNReal.ofReal 0 < C.projectiveEDist x₀ y₀ := by
          rw [ENNReal.ofReal_zero, pos_iff_ne_zero]
          exact fun hz => hnp ((projectiveEDist_eq_zero_iff_exists_pos_smul hC
            (interior_subset hx₀) (interior_subset hy₀) (hne x₀ hx₀) (hne y₀ hy₀)).1 hz)
        have hTd0 : d' (T x₀) (T y₀) = 0 := by
          have h := hk_le x₀ hx₀ y₀ hy₀
          have hk_eq0 : k = 0 :=
            (ENNReal.toReal_eq_zero_iff k).1 hk0.symm |>.resolve_right hk_ne_top
          rw [hk_eq0, zero_mul, nonpos_iff_eq_zero] at h
          simp [d', h]
        have hle : fPlus 0 ≤ d' (T x₀) (T y₀) := csInf_le (hSplus_bddBelow 0)
          ⟨T x₀, hTpos x₀ (interior_subset hx₀) (hne x₀ hx₀),
           T y₀, hTpos y₀ (interior_subset hy₀) (hne y₀ hy₀), hTDpos hx₀ hy₀ hx₀y₀_pos, rfl⟩
        linarith
      · have hlt : fPlus 0 < fPlus 0 / k.toReal := (lt_div_iff₀ hk_pos).2 (by nlinarith)
        obtain ⟨r, ⟨a, ha, b, hb, hab, rfl⟩, hrlt⟩ :=
          (csInf_lt_iff (hSplus_bddBelow 0) (hSplus_nonempty 0 le_rfl)).1 hlt
        have hle1 : fPlus 0 ≤ d' (T a) (T b) := csInf_le (hSplus_bddBelow 0)
          ⟨T a, hTpos a (interior_subset ha) (hne a ha),
           T b, hTpos b (interior_subset hb) (hne b hb), hTDpos ha hb hab, rfl⟩
        have hle2 : d' (T a) (T b) ≤ k.toReal * d' a b := by
          rw [← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top hk_ne_top (hD'_fin a ha b hb))
            (hk_le a ha b hb)
        have hle3 : k.toReal * d' a b < fPlus 0 :=
          (mul_lt_mul_of_pos_left hrlt hk_pos).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
        linarith
    have hfPlus_le_fMinus (t : ℝ) (ht : 0 < t) : fPlus t ≤ fMinus t := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hε' : fPlus 0 < ε := by rwa [hfPlus_zero]
      obtain ⟨_, ⟨w₁, hw₁, w₂, hw₂, hwpos, rfl⟩, hwlt⟩ :=
        (csInf_lt_iff (hSplus_bddBelow 0) (hSplus_nonempty 0 le_rfl)).1 hε'
      have hw_real_pos : 0 < (C.projectiveEDist w₁ w₂).toReal := by
        rw [ENNReal.ofReal_zero] at hwpos
        exact ENNReal.toReal_pos hwpos.ne' (hD_fin w₁ hw₁ w₂ hw₂)
      let δ := min (t / 2) ((C.projectiveEDist w₁ w₂).toReal / 2)
      have hδpos : 0 < δ := lt_min (half_pos ht) (half_pos hw_real_pos)
      have hδt : δ ≤ t / 2 := min_le_left _ _
      have hδw : δ < (C.projectiveEDist w₁ w₂).toReal :=
        (min_le_right _ _).trans_lt (half_lt_self hw_real_pos)
      obtain ⟨u, hu, v, hv, huv⟩ := exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp
        (d := t + δ / 2) (by linarith)
      obtain ⟨huv_eq, huv_nn⟩ :=
        projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hu hv (hne u hu) (hne v hv)
      have hfin_uv : C.finiteProjectiveDistance u v = t + δ / 2 := by
        have h := congrArg ENNReal.toReal huv
        rwa [huv_eq, ENNReal.toReal_ofReal huv_nn, ENNReal.toReal_ofReal (by linarith)] at h
      obtain ⟨s, _, hz, hzv, huz⟩ := exists_mem_interior_projectiveSegment_at_distance hC hu hv
        (hne u hu) (hne v hv) hδpos (by linarith)
      let z := u + s • v
      have hD_zv : C.projectiveEDist z v = ENNReal.ofReal δ := by
        rw [(projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hz hv (hne z hz)
          (hne v hv)).1, hzv]
      have hD_uz : C.projectiveEDist u z = ENNReal.ofReal (t - δ / 2) := by
        rw [(projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hu hz (hne u hu)
          (hne z hz)).1, huz, hfin_uv]
        congr 1
        ring
      have h1 : fPlus t ≤ d' u v := csInf_le (hSplus_bddBelow t) ⟨u, hu, v, hv, by
        rw [huv]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith), rfl⟩
      have h2 : d' u z ≤ fMinus t := le_csSup (hSminus_bddAbove t ht.le) ⟨u, hu, z, hz, by
        rw [hD_uz]
        exact (ENNReal.ofReal_lt_ofReal_iff ht).2 (by linarith), rfl⟩
      have h3 : d' z v < ε := by
        have hlt_zw : C.projectiveEDist z v < C.projectiveEDist w₁ w₂ := by
          rw [hD_zv, ← ENNReal.ofReal_toReal (hD_fin w₁ hw₁ w₂ hw₂)]
          exact (ENNReal.ofReal_lt_ofReal_iff hw_real_pos).2 hδw
        exact (hd'_lt hz hv hw₁ hw₂ hlt_zw).trans hwlt
      linarith [hd'_tri hu hz hv]
    have hd'_eq_fPlus {u v : E} (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E))
        {t : ℝ} (ht : 0 < t) (huv : C.projectiveEDist u v = ENNReal.ofReal t) :
        d' u v = fPlus t := by
      have hge : fMinus t ≤ d' u v :=
        csSup_le (hSminus_nonempty t ht) fun r ⟨a, ha, b, hb, hab, hr⟩ =>
          hr ▸ (hd'_lt ha hb hu hv (hab.trans_eq huv.symm)).le
      have hle : d' u v ≤ fPlus t :=
        le_csInf (hSplus_nonempty t ht.le) fun r ⟨a, ha, b, hb, hab, hr⟩ =>
          hr ▸ (hd'_lt hu hv ha hb (huv.trans_lt hab)).le
      linarith [hfPlus_le_fMinus t ht]
    let f (t : ℝ) : ℝ := if 0 < t then fPlus t else t
    have hf_zero : f 0 = 0 := by simp [f]
    have hf_eq : ∀ u ∈ interior (C : Set E), ∀ v ∈ interior (C : Set E),
        D'.edist u v = ENNReal.ofReal (f (C.projectiveEDist u v).toReal) := by
      intro u hu v hv
      rw [← hd'_ofReal hu hv]
      congr 1
      rcases ENNReal.toReal_nonneg (a := C.projectiveEDist u v) |>.eq_or_lt with h0 | hpos
      · have hD0 : C.projectiveEDist u v = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right (hD_fin u hu v hv)
        have hprop := (projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hu)
          (interior_subset hv) (hne u hu) (hne v hv)).1 hD0
        have hD'0 : D'.edist u v = 0 := (D'.eq_zero_iff hu hv).2 hprop
        rw [← h0, hf_zero]
        simp [d', hD'0]
      · simp only [f, ite_eq_left hpos]
        exact hd'_eq_fPlus hu hv hpos (ENNReal.ofReal_toReal (hD_fin u hu v hv)).symm
    have hf_pos {t : ℝ} (ht : 0 < t) : 0 < f t := by
      obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp ht.le
      have hval : f t = d' u v := by
        simp only [f, ite_eq_left ht]
        exact (hd'_eq_fPlus hu hv ht huv).symm
      rw [hval]
      have hDne : C.projectiveEDist u v ≠ 0 := by
        rw [huv]
        exact (ENNReal.ofReal_pos.2 ht).ne'
      have hD'ne : D'.edist u v ≠ 0 := fun h0 =>
        hDne ((projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hu)
          (interior_subset hv) (hne u hu) (hne v hv)).2 ((D'.eq_zero_iff hu hv).1 h0))
      exact ENNReal.toReal_pos hD'ne (hD'_fin u hu v hv)
    have hf_strictMono : StrictMono f := by
      intro s t hst
      by_cases ht : 0 < t
      · by_cases hs : 0 < s
        · obtain ⟨u, hu, v, hv, huv⟩ :=
            exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp hs.le
          obtain ⟨x, hx, y, hy, hxy⟩ :=
            exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp ht.le
          simp only [f, ite_eq_left hs, ite_eq_left ht]
          rw [← hd'_eq_fPlus hu hv hs huv, ← hd'_eq_fPlus hx hy ht hxy]
          exact hd'_lt hu hv hx hy (by rw [huv, hxy]; exact (ENNReal.ofReal_lt_ofReal_iff ht).2 hst)
        · have hs' : f s = s := by simp [f, hs]
          rw [hs']
          exact (le_of_not_gt hs).trans_lt (hf_pos ht)
      · have hs : ¬ 0 < s := fun h => ht (h.trans hst)
        simpa [f, hs, ht] using hst
    have hf_subadd : ∀ s ≥ 0, ∀ t ≥ 0, f (s + t) ≤ f s + f t := by
      intro s hs t ht
      rcases hs.eq_or_lt with rfl | hspos
      · simp [hf_zero]
      rcases ht.eq_or_lt with rfl | htpos
      · simp [hf_zero]
      obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp
          (add_nonneg hspos.le htpos.le)
      obtain ⟨huv_eq, huv_nn⟩ :=
        projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hu hv (hne u hu) (hne v hv)
      have hfin_uv : C.finiteProjectiveDistance u v = s + t := by
        have h := congrArg ENNReal.toReal huv
        rwa [huv_eq, ENNReal.toReal_ofReal huv_nn,
          ENNReal.toReal_ofReal (add_nonneg hspos.le htpos.le)] at h
      obtain ⟨r, _, hz, hzv, huz⟩ := exists_mem_interior_projectiveSegment_at_distance hC hu hv
        (hne u hu) (hne v hv) htpos (by linarith)
      let z := u + r • v
      have hD_zv : C.projectiveEDist z v = ENNReal.ofReal t := by
        rw [(projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hz hv (hne z hz)
          (hne v hv)).1, hzv]
      have hD_uz : C.projectiveEDist u z = ENNReal.ofReal s := by
        rw [(projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hu hz (hne u hu)
          (hne z hz)).1, huz, hfin_uv]
        congr 1
        ring
      simp only [f, ite_eq_left (add_pos hspos htpos), ite_eq_left hspos, ite_eq_left htpos]
      rw [← hd'_eq_fPlus hu hv (add_pos hspos htpos) huv,
        ← hd'_eq_fPlus hu hz hspos hD_uz, ← hd'_eq_fPlus hz hv htpos hD_zv]
      exact hd'_tri hu hz hv
    have hf_small : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → f t < ε := by
      intro ε hε
      have hε' : fPlus 0 < ε := by rwa [hfPlus_zero]
      obtain ⟨_, ⟨w₁, hw₁, w₂, hw₂, hwpos, rfl⟩, hwlt⟩ :=
        (csInf_lt_iff (hSplus_bddBelow 0) (hSplus_nonempty 0 le_rfl)).1 hε'
      rw [ENNReal.ofReal_zero] at hwpos
      let δ := (C.projectiveEDist w₁ w₂).toReal
      have hδ : 0 < δ := ENNReal.toReal_pos hwpos.ne' (hD_fin w₁ hw₁ w₂ hw₂)
      refine ⟨δ, hδ, fun t _ htδ => ?_⟩
      have hfw : f δ = d' w₁ w₂ := by
        simp only [f, ite_eq_left hδ]
        exact (hd'_eq_fPlus hw₁ hw₂ hδ (ENNReal.ofReal_toReal (hD_fin w₁ hw₁ w₂ hw₂)).symm).symm
      exact (hf_strictMono htδ).trans (hfw ▸ hwlt)
    have hf_cont : Continuous f := by
      rw [Metric.continuous_iff]
      intro a ε hε
      obtain ⟨δ, hδ, hδf⟩ := hf_small (ε / 2) (half_pos hε)
      have hlip_le {x y : ℝ} (hx : 0 ≤ x) (hle : x ≤ y) (hxy : y - x < δ) :
          f y - f x < ε / 2 := by
        have h2 : f y ≤ f x + f (y - x) := by
          simpa only [add_sub_cancel] using hf_subadd x hx (y - x) (sub_nonneg.mpr hle)
        exact (by linarith : f y - f x ≤ f (y - x)).trans_lt (hδf _ (sub_nonneg.mpr hle) hxy)
      refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun b hab => ?_⟩
      rw [Real.dist_eq] at hab ⊢
      have hltδ : |b - a| < δ := hab.trans_le (min_le_left _ _)
      have hltε : |b - a| < ε / 2 := hab.trans_le (min_le_right _ _)
      by_cases ha : 0 ≤ a
      · by_cases hb : 0 ≤ b
        · rcases le_total a b with hle | hle
          · rw [abs_of_nonneg (sub_nonneg.mpr (hf_strictMono.monotone hle))]
            exact (hlip_le ha hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hltδ)).trans
              (half_lt_self hε)
          · rw [abs_of_nonpos (sub_nonpos.mpr (hf_strictMono.monotone hle)), neg_sub]
            exact (hlip_le hb hle (by
              rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hltδ)).trans (half_lt_self hε)
        · push Not at hb
          have hfb : f b = b := by simp [f, not_lt.mpr hb.le]
          have hba_abs : |b - a| = a - b := by rw [abs_of_nonpos (by linarith)]; ring
          have hfa_lt : f a < ε / 2 := hδf a ha (by linarith)
          have hfa_nn : 0 ≤ f a := hf_zero ▸ hf_strictMono.monotone ha
          rw [hfb, abs_of_nonpos (by linarith : b - f a ≤ 0)]; linarith
      · push Not at ha
        by_cases hb : 0 ≤ b
        · have hfa : f a = a := by simp [f, not_lt.mpr ha.le]
          have hba_abs : |b - a| = b - a := abs_of_nonneg (by linarith)
          have hfb_lt : f b < ε / 2 := hδf b hb (by linarith)
          have hfb_nn : 0 ≤ f b := hf_zero ▸ hf_strictMono.monotone hb
          rw [hfa, abs_of_nonneg (by linarith : 0 ≤ f b - a)]; linarith
        · push Not at hb
          rw [show f a = a by simp [f, not_lt.mpr ha.le],
            show f b = b by simp [f, not_lt.mpr hb.le]]
          exact hltε.trans (half_lt_self hε)
    exact ⟨f, hf_cont, hf_strictMono, hf_zero, hf_subadd, hf_eq⟩
  · push Not at htwo
    refine ⟨id, continuous_id, strictMono_id, rfl, fun _ _ _ _ => le_rfl, ?_⟩
    intro x hx y hy
    obtain ⟨t, ht, hxy⟩ := htwo x hx y hy
    have hD'0 : D'.edist x y = 0 := (D'.eq_zero_iff hx hy).2 ⟨t, ht, hxy⟩
    have hD0 : C.projectiveEDist x y = 0 := by
      by_cases hy₀ : y = 0
      · subst hy₀
        simp [hxy]
      · have hx₀ : x ≠ 0 := by rw [hxy]; exact smul_ne_zero ht.ne' hy₀
        exact (projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hx)
          (interior_subset hy) hx₀ hy₀).2 ⟨t, ht, hxy⟩
    simp [hD'0, hD0]

private theorem subadditive_nsmul_le {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hsub : ∀ s ≥ 0, ∀ t ≥ 0, f (s + t) ≤ f s + f t)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    f (n * x) ≤ n * f x := by
  induction n with
  | zero => simp [hf0]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (hsub (k * x) (by positivity) x hx).trans (by linarith)

private theorem alpha_le_of_subadditive_ratio {f : ℝ → ℝ}
    (hmono : StrictMono f) (hf0 : f 0 = 0)
    (hsub : ∀ s ≥ 0, ∀ t ≥ 0, f (s + t) ≤ f s + f t)
    {d α L : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL0 : 0 ≤ L)
    (hstep : ∀ n : ℕ, 0 < n → f (α * d / n) ≤ L * f (d / n)) :
    α ≤ L := by
  by_contra! hLlt
  have hL1 : L < 1 := hLlt.trans_le hα1
  have hpos {x : ℝ} (hx : 0 < x) : 0 < f x := hf0 ▸ hmono hx
  rcases hL0.eq_or_lt with rfl | hLpos
  · have h1 := hstep 1 one_pos
    simp only [Nat.cast_one, div_one, zero_mul] at h1
    exact (hpos (mul_pos hα0 hd)).not_ge h1
  · have hgap : 0 < 1 - L / α := sub_pos.mpr ((div_lt_one hα0).2 hLlt)
    obtain ⟨M, hM⟩ := exists_nat_gt (L / (1 - L / α))
    have hMpos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      rw [hM0, Nat.cast_zero] at hM
      exact (div_pos hLpos hgap).not_gt hM
    have hMreal : (0 : ℝ) < M := Nat.cast_pos.2 hMpos
    let r : ℝ := L * (α⁻¹ + (M : ℝ)⁻¹)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hLM : L / M < 1 - L / α := (div_lt_iff₀ hMreal).2 (by
        have := (div_lt_iff₀ hgap).1 hM
        linarith)
      have heq : r = L / α + L / M := by dsimp only [r]; ring
      linarith
    let seq : ℕ → ℕ := Nat.rec M (fun _ prev => Nat.ceil ((Nat.cast prev : ℝ) / α))
    have hseq_ge (k : ℕ) : M ≤ seq k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        change M ≤ Nat.ceil ((Nat.cast (seq k) : ℝ) / α)
        refine ih.trans ?_
        have h1 : (Nat.cast (seq k) : ℝ) ≤ (Nat.cast (seq k) : ℝ) / α :=
          (le_div_iff₀ hα0).2 (mul_le_of_le_one_right (Nat.cast_nonneg _) hα1)
        exact_mod_cast h1.trans (Nat.le_ceil _)
    have hseq_pos (k : ℕ) : 0 < seq k := hMpos.trans_le (hseq_ge k)
    have hseq_f (k : ℕ) : f (d / (Nat.cast (seq k) : ℝ)) ≤ L ^ k * f (d / M) := by
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        have hnk : (0 : ℝ) < Nat.cast (seq k) := Nat.cast_pos.2 (hseq_pos k)
        have hnk1 : (0 : ℝ) < Nat.cast (seq (k + 1)) := Nat.cast_pos.2 (hseq_pos (k + 1))
        have hle_arg : d / (Nat.cast (seq (k + 1)) : ℝ) ≤ α * d / (Nat.cast (seq k) : ℝ) := by
          rw [div_le_div_iff₀ hnk1 hnk]
          have hceil : (Nat.cast (seq k) : ℝ) / α ≤ (Nat.cast (seq (k + 1)) : ℝ) := Nat.le_ceil _
          have := (div_le_iff₀ hα0).1 hceil
          nlinarith
        calc
          f (d / (Nat.cast (seq (k + 1)) : ℝ)) ≤ f (α * d / (Nat.cast (seq k) : ℝ)) :=
            hmono.monotone hle_arg
          _ ≤ L * f (d / (Nat.cast (seq k) : ℝ)) := hstep (seq k) (hseq_pos k)
          _ ≤ L * (L ^ k * f (d / M)) := mul_le_mul_of_nonneg_left ih hL0
          _ = L ^ (k + 1) * f (d / M) := by ring
    have hseq_grow (k : ℕ) : (Nat.cast (seq k) : ℝ) ≤ M * (α⁻¹ + (M : ℝ)⁻¹) ^ k := by
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        have hceil : (Nat.cast (seq (k + 1)) : ℝ) < (Nat.cast (seq k) : ℝ) / α + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1le : (1 : ℝ) ≤ (Nat.cast (seq k) : ℝ) / M :=
          (one_le_div hMreal).2 (Nat.cast_le.2 (hseq_ge k))
        calc
          (Nat.cast (seq (k + 1)) : ℝ)
              ≤ (Nat.cast (seq k) : ℝ) / α + (Nat.cast (seq k) : ℝ) / M := by linarith
          _ = (Nat.cast (seq k) : ℝ) * (α⁻¹ + (M : ℝ)⁻¹) := by ring
          _ ≤ M * (α⁻¹ + (M : ℝ)⁻¹) ^ k * (α⁻¹ + (M : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
          _ = M * (α⁻¹ + (M : ℝ)⁻¹) ^ (k + 1) := by ring
    have hone_le (k : ℕ) : (1 : ℝ) ≤ r ^ k + L ^ k := by
      let q := Nat.ceil ((Nat.cast (seq k) : ℝ) / M)
      have hnk : (0 : ℝ) < Nat.cast (seq k) := Nat.cast_pos.2 (hseq_pos k)
      have harg : d / M ≤ q * (d / (Nat.cast (seq k) : ℝ)) := by
        have hq : (Nat.cast (seq k) : ℝ) / M ≤ q := Nat.le_ceil _
        rw [div_le_iff₀ hMreal] at hq
        rw [← mul_div_assoc, div_le_div_iff₀ hMreal hnk]
        nlinarith
      have hfdM : f (d / M) ≤ q * L ^ k * f (d / M) := by
        calc
          f (d / M) ≤ f (q * (d / (Nat.cast (seq k) : ℝ))) := hmono.monotone harg
          _ ≤ q * f (d / (Nat.cast (seq k) : ℝ)) := subadditive_nsmul_le hf0 hsub (by positivity) q
          _ ≤ q * (L ^ k * f (d / M)) :=
            mul_le_mul_of_nonneg_left (hseq_f k) (Nat.cast_nonneg _)
          _ = q * L ^ k * f (d / M) := by ring
      have h1 : (1 : ℝ) ≤ q * L ^ k := by
        have hfdM_pos : 0 < f (d / M) := hpos (div_pos hd hMreal)
        nlinarith
      have hq_le : (q : ℝ) ≤ (α⁻¹ + (M : ℝ)⁻¹) ^ k + 1 := by
        have hcl : (q : ℝ) < (Nat.cast (seq k) : ℝ) / M + 1 := Nat.ceil_lt_add_one (by positivity)
        have hdiv : (Nat.cast (seq k) : ℝ) / M ≤ (α⁻¹ + (M : ℝ)⁻¹) ^ k :=
          (div_le_iff₀ hMreal).2 (by linarith [hseq_grow k])
        linarith
      calc
        (1 : ℝ) ≤ q * L ^ k := h1
        _ ≤ ((α⁻¹ + (M : ℝ)⁻¹) ^ k + 1) * L ^ k :=
          mul_le_mul_of_nonneg_right hq_le (pow_nonneg hL0 k)
        _ = r ^ k + L ^ k := by
          dsimp only [r]
          rw [add_mul, one_mul, mul_pow, mul_comm (L ^ k)]
    have hlim : Tendsto (fun k : ℕ => r ^ k + L ^ k) atTop (𝓝 (0 + 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1)
    rw [add_zero] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
    exact (hone_le k).not_gt hk

omit [FiniteDimensional ℝ E] in
private theorem exists_subdivision_step_ge
    (hC : (C : ConvexCone ℝ E).Salient)
    {T : E →ₗ[ℝ] E} (hT : ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E))
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (hk : 0 < k) :
    ∀ {a b : E}, a ∈ interior (C : Set E) → b ∈ interior (C : Set E) →
      a ≠ 0 → b ≠ 0 → C.projectiveEDist a b = ENNReal.ofReal (k * δ) →
      ∃ u ∈ interior (C : Set E), ∃ v ∈ interior (C : Set E),
        C.projectiveEDist u v = ENNReal.ofReal δ ∧
        (C.projectiveEDist (T a) (T b)).toReal ≤ k * (C.projectiveEDist (T u) (T v)).toReal := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m ih =>
    intro a b ha hb ha₀ hb₀ hab
    rcases m with _ | m
    · refine ⟨a, ha, b, hb, by simpa using hab, by simp⟩
    · have hm1 : 0 < m + 1 := Nat.succ_pos m
      obtain ⟨hab_eq, hab_nn⟩ :=
        projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC ha hb ha₀ hb₀
      have hfin_ab : C.finiteProjectiveDistance a b = ((m + 2 : ℕ) : ℝ) * δ := by
        have h := congrArg ENNReal.toReal hab
        rwa [hab_eq, ENNReal.toReal_ofReal hab_nn, ENNReal.toReal_ofReal (by positivity)] at h
      have hδlt : δ < C.finiteProjectiveDistance a b := by
        rw [hfin_ab]
        have h2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_lt_succ_succ m
        nlinarith
      obtain ⟨s, _, hz, hzb, haz⟩ :=
        exists_mem_interior_projectiveSegment_at_distance hC ha hb ha₀ hb₀ hδ hδlt
      let z := a + s • b
      have hz₀ : z ≠ 0 := fun hz0 => ha₀ (eq_zero_of_zero_mem_interior hC (hz0 ▸ hz) a)
      have hD_az : C.projectiveEDist a z = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * δ) := by
        rw [(projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC ha hz ha₀ hz₀).1,
          haz, hfin_ab]
        congr 1
        push_cast
        ring
      have hD_zb : C.projectiveEDist z b = ENNReal.ofReal δ := by
        rw [(projectiveEDist_eq_ofReal_of_finiteProjectiveDistance hC hz hb hz₀ hb₀).1, hzb]
      obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, hstep₁⟩ := ih hm1 ha hz ha₀ hz₀ hD_az
      have hTa := hT a (interior_subset ha) ha₀
      have hTb := hT b (interior_subset hb) hb₀
      have hTz := hT z (interior_subset hz) hz₀
      have hTa₀ : T a ≠ 0 := fun h0 => ha₀ (eq_zero_of_zero_mem_interior hC (h0 ▸ hTa) a)
      have hTb₀ : T b ≠ 0 := fun h0 => ha₀ (eq_zero_of_zero_mem_interior hC (h0 ▸ hTb) a)
      have hTz₀ : T z ≠ 0 := fun h0 => ha₀ (eq_zero_of_zero_mem_interior hC (h0 ▸ hTz) a)
      have hfin_TaTz : C.projectiveEDist (T a) (T z) ≠ ⊤ :=
        projectiveEDist_ne_top_of_mem_interior hC hTa hTz hTa₀ hTz₀
      have hfin_TzTb : C.projectiveEDist (T z) (T b) ≠ ⊤ :=
        projectiveEDist_ne_top_of_mem_interior hC hTz hTb hTz₀ hTb₀
      have htri : (C.projectiveEDist (T a) (T b)).toReal ≤
          (C.projectiveEDist (T a) (T z)).toReal + (C.projectiveEDist (T z) (T b)).toReal := by
        have h := projectiveEDist_triangle hC (interior_subset hTa) (interior_subset hTz)
          (interior_subset hTb)
        rw [← ENNReal.toReal_add hfin_TaTz hfin_TzTb]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_TaTz, hfin_TzTb⟩) h
      rcases le_total (C.projectiveEDist (T z) (T b)).toReal
          (C.projectiveEDist (T u₁) (T v₁)).toReal with hle | hle
      · refine ⟨u₁, hu₁, v₁, hv₁, huv₁, ?_⟩
        push_cast at hstep₁ ⊢
        linarith
      · refine ⟨z, hz, b, hb, hD_zb, ?_⟩
        push_cast at hstep₁ ⊢
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        nlinarith

omit [FiniteDimensional ℝ E] in
private theorem projectiveEDist_map_eq_zero_of_eq_zero
    (hC : (C : ConvexCone ℝ E).Salient)
    {T : E →ₗ[ℝ] E} (hT : ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E))
    {a b : E} (ha : a ∈ interior (C : Set E)) (hb : b ∈ interior (C : Set E))
    (hD0 : C.projectiveEDist a b = 0) :
    C.projectiveEDist (T a) (T b) = 0 := by
  by_cases ha₀ : a = 0
  · have hb₀ : b = 0 := by
      by_contra hbne
      rw [ha₀, projectiveEDist_zero_left C hbne] at hD0
      exact ENNReal.top_ne_zero hD0
    simp [ha₀, hb₀]
  · have hb₀ : b ≠ 0 := by
      intro h0
      rw [h0, projectiveEDist_zero_right C ha₀] at hD0
      exact ENNReal.top_ne_zero hD0
    obtain ⟨t, ht, hab⟩ := (projectiveEDist_eq_zero_iff_exists_pos_smul hC
      (interior_subset ha) (interior_subset hb) ha₀ hb₀).1 hD0
    have hTa := hT a (interior_subset ha) ha₀
    have hTb := hT b (interior_subset hb) hb₀
    have hTa₀ : T a ≠ 0 := fun h0 => ha₀ (eq_zero_of_zero_mem_interior hC (h0 ▸ hTa) a)
    have hTb₀ : T b ≠ 0 := fun h0 => ha₀ (eq_zero_of_zero_mem_interior hC (h0 ▸ hTb) a)
    exact (projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hTa)
      (interior_subset hTb) hTa₀ hTb₀).2 ⟨t, ht, by rw [hab, map_smul]⟩

omit [FiniteDimensional ℝ E] in
private theorem not_pos_smul_of_projectiveEDist_ne_zero
    (hC : (C : ConvexCone ℝ E).Salient) {a b : E}
    (ha : a ∈ interior (C : Set E)) (hb : b ∈ interior (C : Set E))
    (hD0 : C.projectiveEDist a b ≠ 0) :
    ¬ ∃ t : ℝ, 0 < t ∧ a = t • b := by
  rintro ⟨t, ht, hab⟩
  by_cases ha₀ : a = 0
  · have hb₀ := eq_zero_of_zero_mem_interior hC (ha₀ ▸ ha) b
    simp [ha₀, hb₀] at hD0
  · have hb₀ : b ≠ 0 := fun h0 => ha₀ (by simp [hab, h0])
    exact hD0 ((projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset ha)
      (interior_subset hb) ha₀ hb₀).2 ⟨t, ht, hab⟩)

/-- Lipschitz transfer for Wolf Theorem 8.19, Eq. (8.90): any contraction
constant valid for `D'` on `C° × C°` under a strictly positive linear map
`T : C \ {0} → C°` is also valid for Hilbert's projective metric `D`. -/
theorem projectiveEDist_map_le_of_edist_map_le
    (hC : (C : ConvexCone ℝ E).Salient) (D' : C.InteriorProjectiveMetric)
    (hcontr : ∀ T : E →ₗ[ℝ] E, (∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) →
      ∃ k : ℝ≥0∞, k < 1 ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist (T x) (T y) ≤ k * D'.edist x y) ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist x y ≠ 0 → D'.edist (T x) (T y) < D'.edist x y))
    {T : E →ₗ[ℝ] E} (hT : ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E))
    {L : ℝ≥0∞}
    (hL : ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
      D'.edist (T x) (T y) ≤ L * D'.edist x y)
    {a b : E} (ha : a ∈ interior (C : Set E)) (hb : b ∈ interior (C : Set E)) :
    C.projectiveEDist (T a) (T b) ≤ L * C.projectiveEDist a b := by
  by_cases hD0 : C.projectiveEDist a b = 0
  · rw [projectiveEDist_map_eq_zero_of_eq_zero hC hT ha hb hD0]
    exact bot_le
  by_cases hLtop : L = ⊤
  · rw [hLtop, ENNReal.top_mul hD0]
    exact le_top
  obtain ⟨f, _, hf_strict, hf0, hf_subadd, hf_eq⟩ :=
    exists_continuous_strictMono_edist_eq_projectiveEDist hC D' hcontr
  have hnp := not_pos_smul_of_projectiveEDist_ne_zero hC ha hb hD0
  have ha₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp ha
  have hb₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hb
  have hTa := hT a (interior_subset ha) ha₀
  have hTb := hT b (interior_subset hb) hb₀
  have hTa₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hTa
  have hTb₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hTb
  have hD_ab_fin := projectiveEDist_ne_top_of_mem_interior hC ha hb ha₀ hb₀
  have hD_Tab_fin := projectiveEDist_ne_top_of_mem_interior hC hTa hTb hTa₀ hTb₀
  let d := (C.projectiveEDist a b).toReal
  let dT := (C.projectiveEDist (T a) (T b)).toReal
  have hd : 0 < d := ENNReal.toReal_pos hD0 hD_ab_fin
  rcases ENNReal.toReal_nonneg (a := C.projectiveEDist (T a) (T b)) |>.eq_or_lt with
      hdT0 | hdTpos
  · have h0 : C.projectiveEDist (T a) (T b) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hdT0.symm |>.resolve_right hD_Tab_fin
    rw [h0]
    exact bot_le
  · have hTcone : ∀ z ∈ C, T z ∈ C := fun z hz => by
      by_cases hz₀ : z = 0
      · rw [hz₀, map_zero]
        simpa only [zero_smul] using C.smul_mem hz (le_refl (0 : ℝ))
      · exact interior_subset (hT z hz hz₀)
    have hnonexp : dT ≤ d :=
      ENNReal.toReal_mono hD_ab_fin
        (projectiveEDist_map_le hC hC hTcone (interior_subset ha) (interior_subset hb))
    let α := dT / d
    have hα0 : 0 < α := div_pos hdTpos hd
    have hα1 : α ≤ 1 := (div_le_one hd).2 hnonexp
    have hstep : ∀ n : ℕ, 0 < n → f (α * d / n) ≤ L.toReal * f (d / n) := by
      intro n hn
      have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hEq : C.projectiveEDist a b = ENNReal.ofReal ((n : ℝ) * (d / n)) := by
        rw [mul_div_cancel₀ _ hnr.ne']
        exact (ENNReal.ofReal_toReal hD_ab_fin).symm
      obtain ⟨u, hu, v, hv, huv, hge⟩ :=
        exists_subdivision_step_ge hC hT (div_pos hd hnr) n hn ha hb ha₀ hb₀ hEq
      have hdiv : α * d / n ≤ (C.projectiveEDist (T u) (T v)).toReal := by
        have hαd : α * d = dT := div_mul_cancel₀ dT hd.ne'
        rw [hαd, div_le_iff₀ hnr, mul_comm]
        exact hge
      have hu₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hu
      have hv₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hv
      have hTu := hT u (interior_subset hu) hu₀
      have hTv := hT v (interior_subset hv) hv₀
      have hLuv := hL u hu v hv
      rw [hf_eq (T u) hTu (T v) hTv, hf_eq u hu v hv, huv,
        ENNReal.toReal_ofReal (by positivity)] at hLuv
      have hf_nn_dn : 0 ≤ f (d / n) := hf0 ▸ hf_strict.monotone (by positivity)
      have hLuv_real : f (C.projectiveEDist (T u) (T v)).toReal ≤ L.toReal * f (d / n) := by
        rw [← ENNReal.ofReal_toReal hLtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hLuv
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hf_nn_dn)).1 hLuv
      exact (hf_strict.monotone hdiv).trans hLuv_real
    have hαL : α ≤ L.toReal :=
      alpha_le_of_subadditive_ratio hf_strict hf0 hf_subadd hd hα0 hα1
        ENNReal.toReal_nonneg hstep
    have hdT_le : dT ≤ L.toReal * d := (div_le_iff₀ hd).1 hαL
    rw [← ENNReal.ofReal_toReal hD_Tab_fin, ← ENNReal.ofReal_toReal hLtop,
      ← ENNReal.ofReal_toReal hD_ab_fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hdT_le

/-- **Wolf Theorem 8.19, Equation (8.90)**: among all projective metrics on `C°`
for which every strictly positive linear map is a uniform strict contraction,
Hilbert's projective metric `D` achieves the smallest contraction coefficient
for every strictly positive linear map `T : C \ {0} → C°`. -/
theorem projectiveEDist_contractionCoeff_le
    (hC : (C : ConvexCone ℝ E).Salient) (D' : C.InteriorProjectiveMetric)
    (hcontr : ∀ T : E →ₗ[ℝ] E, (∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) →
      ∃ k : ℝ≥0∞, k < 1 ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist (T x) (T y) ≤ k * D'.edist x y) ∧
        (∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist x y ≠ 0 → D'.edist (T x) (T y) < D'.edist x y))
    {T : E →ₗ[ℝ] E} (hT : ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) :
    (⨆ x : {x // x ∈ interior (C : Set E)}, ⨆ y : {y // y ∈ interior (C : Set E)},
        ⨆ (_ : C.projectiveEDist x y ≠ 0), C.projectiveEDist (T x) (T y) / C.projectiveEDist x y) ≤
      ⨆ x : {x // x ∈ interior (C : Set E)}, ⨆ y : {y // y ∈ interior (C : Set E)},
        ⨆ (_ : D'.edist x y ≠ 0), D'.edist (T x) (T y) / D'.edist x y := by
  let L := ⨆ x : {x // x ∈ interior (C : Set E)}, ⨆ y : {y // y ∈ interior (C : Set E)},
    ⨆ (_ : D'.edist x y ≠ 0), D'.edist (T x) (T y) / D'.edist x y
  change _ ≤ L
  have hL : ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
      D'.edist (T x) (T y) ≤ L * D'.edist x y := by
    intro x hx y hy
    by_cases h0 : D'.edist x y = 0
    · obtain ⟨t, ht, hxy⟩ := (D'.eq_zero_iff hx hy).1 h0
      by_cases hx₀ : x = 0
      · have hy₀ := eq_zero_of_zero_mem_interior hC (hx₀ ▸ hx) y
        rw [hx₀, hy₀, map_zero, D'.edist_self (hx₀ ▸ hx)]
        exact bot_le
      · have hy₀ : y ≠ 0 := fun h0 => hx₀ (by simp [hxy, h0])
        have hTx := hT x (interior_subset hx) hx₀
        have hTy := hT y (interior_subset hy) hy₀
        have hT0 : D'.edist (T x) (T y) = 0 :=
          (D'.eq_zero_iff hTx hTy).2 ⟨t, ht, by rw [hxy, map_smul]⟩
        rw [hT0]
        exact bot_le
    · by_cases htop : D'.edist x y = ⊤
      · have hnp : ¬ ∃ t : ℝ, 0 < t ∧ x = t • y := fun hp => h0 ((D'.eq_zero_iff hx hy).2 hp)
        obtain ⟨u, hu, v, hv, huv⟩ := exists_mem_interior_finiteProjectiveDistance_eq hC hx hy hnp
          (d := (C.projectiveEDist x y).toReal + 1) (by positivity)
        have hx₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hx
        have hy₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp hy
        have hfin_xy := projectiveEDist_ne_top_of_mem_interior hC hx hy hx₀ hy₀
        have hlt : C.projectiveEDist x y < C.projectiveEDist u v := by
          rw [huv]
          conv_lhs => rw [← ENNReal.ofReal_toReal hfin_xy]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
        exact absurd htop (edist_lt_of_projectiveEDist_lt hC D' hcontr hx hy hu hv hlt).ne_top
      · have hle : D'.edist (T x) (T y) / D'.edist x y ≤ L :=
          le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ (le_iSup_of_le h0 le_rfl))
        exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)).1 hle
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hD0 => ?_
  have hnp := not_pos_smul_of_projectiveEDist_ne_zero hC x.property y.property hD0
  have hx₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp x.property
  have hy₀ := ne_zero_of_mem_interior_of_exists_nonprop hC hnp y.property
  have hfin := projectiveEDist_ne_top_of_mem_interior hC x.property y.property hx₀ hy₀
  exact (ENNReal.div_le_iff_le_mul (Or.inl hD0) (Or.inl hfin)).2
    (projectiveEDist_map_le_of_edist_map_le hC D' hcontr hT hL x.property y.property)

end UniquenessTheorem

end ProperCone
