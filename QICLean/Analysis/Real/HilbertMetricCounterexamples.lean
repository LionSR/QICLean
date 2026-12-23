/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.HilbertMetricUniqueness
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.BirkhoffOrderTransport
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry

/-!
# Counterexamples to the literal boundary and pointwise readings of Wolf Theorem 8.19

Companion counterexamples for `QICLean.Analysis.Real.HilbertMetricUniqueness`
and `docs/paper-gaps/wolf_thm819_uniqueness_boundary_and_contraction_gap.tex`:
- `ProperCone.projectiveDiameter_lt_top_of_strictlyPositive`: every strictly
  positive linear map on a finite-dimensional closed salient cone has finite
  projective diameter.
- `ProperCone.pointwise_strictContraction_not_continuous_at_zero`: pointwise
  strict decrease (`D'(Tx, Ty) < D'(x, y)`) does not force continuity of `f`
  at `0` (`D' = 1 + D` on non-proportional pairs).
- `ProperCone.boundary_uniformContraction_not_function_of_projectiveEDist`:
  on the nonnegative orthant of `ℝ³`, uniform contraction of all strictly
  positive linear maps on `C \ {0}` does not force `D' = f(D)` on boundary
  faces (`D' = 2 * D` on `∂C \ {0}` vs `D' = D` on `C°`).
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace ProperCone

section FiniteDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : ProperCone ℝ E}

/-- Every strictly positive linear map on a finite-dimensional closed salient
cone with nonempty interior has finite projective diameter. -/
theorem projectiveDiameter_lt_top_of_strictlyPositive
    (hC : (C : ConvexCone ℝ E).Salient) {u₀ : E} (hu₀ : u₀ ∈ interior (C : Set E))
    (hu₀ne : u₀ ≠ 0) {T : E →ₗ[ℝ] E} (hT : ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) :
    C.projectiveDiameter C T < ⊤ := by
  classical
  let Tc : E →L[ℝ] E := T.toContinuousLinearMap
  have hTu₀ : T u₀ ∈ interior (C : Set E) := hT u₀ (interior_subset hu₀) hu₀ne
  have hTu₀ne : T u₀ ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior hC (h0 ▸ hTu₀) u₀)
  let S : Set E := (C : Set E) ∩ Metric.sphere 0 1
  have hScomp : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left C.isClosed
  have hmem_open (x : S) :
      ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
        T x - m • T u₀ ∈ interior (C : Set E) ∧ M • T u₀ - T x ∈ interior (C : Set E) := by
    have hxC : (x : E) ∈ C := x.property.1
    have hx₀ : (x : E) ≠ 0 := by
      have hn : ‖(x : E)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using x.property.2
      exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    have hTx : T x ∈ interior (C : Set E) := hT x hxC hx₀
    have hTx₀ : T x ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior hC (h0 ▸ hTx) u₀)
    have hm_pos : 0 < C.lowerRatio (T x) (T u₀) :=
      lowerRatio_pos_of_mem_interior hC hTx (interior_subset hTu₀) hTu₀ne
    have hn_pos : 0 < C.lowerRatio (T u₀) (T x) :=
      lowerRatio_pos_of_mem_interior hC hTu₀ (interior_subset hTx) hTx₀
    let m := C.lowerRatio (T x) (T u₀) / 2
    let M := (C.lowerRatio (T u₀) (T x))⁻¹ * 2
    have hm : 0 < m := half_pos hm_pos
    have hle1 := lowerRatio_mul_le_one_of_salient hC (interior_subset hTx)
      (interior_subset hTu₀) hTx₀ hTu₀ne
    have hmM : m ≤ M := by
      have h1 : C.lowerRatio (T x) (T u₀) ≤ (C.lowerRatio (T u₀) (T x))⁻¹ := by
        rw [← one_div, le_div_iff₀ hn_pos]
        exact hle1
      dsimp only [m, M]
      linarith
    have h1 : T x - m • T u₀ ∈ interior (C : Set E) := by
      have hres := (lowerRatio_mem_of_salient hC (interior_subset hTx)
        (interior_subset hTu₀) hTu₀ne).2
      have heq : T x - m • T u₀ =
          (T x - C.lowerRatio (T x) (T u₀) • T u₀) + m • T u₀ := by
        dsimp only [m]
        module
      rw [heq]
      exact C.add_pos_smul_mem_interior hres hTu₀ hm
    have h2 : M • T u₀ - T x ∈ interior (C : Set E) := by
      have hres := (inv_lowerRatio_isLeast_upperScale_of_salient hC (interior_subset hTx)
        (interior_subset hTu₀) hTx₀ hn_pos).1.2
      have hinv : 0 < (C.lowerRatio (T u₀) (T x))⁻¹ := inv_pos.mpr hn_pos
      have heq : M • T u₀ - T x =
          ((C.lowerRatio (T u₀) (T x))⁻¹ • T u₀ - T x) +
            (C.lowerRatio (T u₀) (T x))⁻¹ • T u₀ := by
        dsimp only [M]
        module
      rw [heq]
      exact C.add_pos_smul_mem_interior hres hTu₀ hinv
    exact ⟨m, M, hm, hmM, h1, h2⟩
  choose m M hm_pos hmM h1 h2 using hmem_open
  let U (x : S) : Set E :=
    {z | T z - m x • T u₀ ∈ interior (C : Set E) ∧ M x • T u₀ - T z ∈ interior (C : Set E)}
  have hUopen (x : S) : IsOpen (U x) :=
    (isOpen_interior.preimage (Tc.continuous.sub continuous_const)).inter
      (isOpen_interior.preimage (continuous_const.sub Tc.continuous))
  have hcov : S ⊆ ⋃ x, U x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, h1 ⟨x, hx⟩, h2 ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover U hUopen hcov
  have hSnon : S.Nonempty := by
    have hn : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀ne
    refine ⟨‖u₀‖⁻¹ • u₀, C.smul_mem (interior_subset hu₀) (inv_nonneg.mpr hn.le), ?_⟩
    simp [norm_smul, hn.ne']
  have htne : t.Nonempty := by
    obtain ⟨w, hw⟩ := hSnon
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hw)
    obtain ⟨hxt, _⟩ := Set.mem_iUnion.mp hx
    exact ⟨x, hxt⟩
  let m₀ : ℝ := t.inf' htne m
  let M₀ : ℝ := t.sup' htne M
  have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff htne).2 fun x _ => hm_pos x
  have hM₀ : m₀ ≤ M₀ := by
    obtain ⟨x, hxt⟩ := htne
    exact (Finset.inf'_le m hxt).trans ((hmM x).trans (Finset.le_sup' M hxt))
  have hM₀pos : 0 < M₀ := hm₀.trans_le hM₀
  have hbound : ∀ z ∈ C, z ≠ 0 →
      T z - (m₀ * ‖z‖) • T u₀ ∈ C ∧ (M₀ * ‖z‖) • T u₀ - T z ∈ C := by
    intro z hz hz₀
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
    let v := ‖z‖⁻¹ • z
    have hv : v ∈ S := ⟨C.smul_mem hz (inv_nonneg.mpr hn.le), by
      simp [v, norm_smul, hn.ne']⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hv)
    obtain ⟨hxt, hxv₁, hxv₂⟩ := Set.mem_iUnion.mp hx
    have hmx : m₀ ≤ m x := Finset.inf'_le m hxt
    have hMx : M x ≤ M₀ := Finset.le_sup' M hxt
    have hlo_v : T v - m₀ • T u₀ ∈ C := by
      have heq : T v - m₀ • T u₀ = (T v - m x • T u₀) + (m x - m₀) • T u₀ := by module
      rw [heq]
      exact C.add_mem (interior_subset hxv₁)
        (C.smul_mem (interior_subset hTu₀) (sub_nonneg.mpr hmx))
    have hhi_v : M₀ • T u₀ - T v ∈ C := by
      have heq : M₀ • T u₀ - T v = (M x • T u₀ - T v) + (M₀ - M x) • T u₀ := by module
      rw [heq]
      exact C.add_mem (interior_subset hxv₂)
        (C.smul_mem (interior_subset hTu₀) (sub_nonneg.mpr hMx))
    have hTv : ‖z‖ • T v = T z := by
      simp [v, map_smul, smul_smul, mul_inv_cancel₀ hn.ne']
    refine ⟨?_, ?_⟩
    · have hsc := C.smul_mem hlo_v hn.le
      rw [smul_sub, hTv, smul_smul, mul_comm ‖z‖ m₀] at hsc
      exact hsc
    · have hsc := C.smul_mem hhi_v hn.le
      rw [smul_sub, hTv, smul_smul, mul_comm ‖z‖ M₀] at hsc
      exact hsc
  have hdiam_le : C.projectiveDiameter C T ≤ ENNReal.ofReal (2 * Real.log (M₀ / m₀)) := by
    refine iSup_le fun x => iSup_le fun y => ?_
    have hx₀ : (x : E) ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior hC (h0 ▸ x.property) u₀)
    have hy₀ : (y : E) ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior hC (h0 ▸ y.property) u₀)
    have hTx := hT x (interior_subset x.property) hx₀
    have hTy := hT y (interior_subset y.property) hy₀
    have hTx₀ : T x ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior hC (h0 ▸ hTx) u₀)
    have hTy₀ : T y ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior hC (h0 ▸ hTy) u₀)
    obtain ⟨hxlo, hxhi⟩ := hbound x (interior_subset x.property) hx₀
    obtain ⟨hylo, hyhi⟩ := hbound y (interior_subset y.property) hy₀
    have hnx : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx₀
    have hny : 0 < ‖(y : E)‖ := norm_pos_iff.mpr hy₀
    have hlo_xy : T x - (m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖)) • T y ∈ C := by
      have hc : 0 < m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖) := by positivity
      have heq : T x - (m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖)) • T y =
          (T x - (m₀ * ‖(x : E)‖) • T u₀) +
            (m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖)) • ((M₀ * ‖(y : E)‖) • T u₀ - T y) := by
        rw [smul_sub, smul_smul, div_mul_cancel₀ _ (by positivity)]
        abel
      rw [heq]
      exact C.add_mem hxlo (C.smul_mem hyhi hc.le)
    have hhi_xy : (M₀ * ‖(x : E)‖ / (m₀ * ‖(y : E)‖)) • T y - T x ∈ C := by
      have hc : 0 < M₀ * ‖(x : E)‖ / (m₀ * ‖(y : E)‖) := by positivity
      have heq : (M₀ * ‖(x : E)‖ / (m₀ * ‖(y : E)‖)) • T y - T x =
          ((M₀ * ‖(x : E)‖) • T u₀ - T x) +
            (M₀ * ‖(x : E)‖ / (m₀ * ‖(y : E)‖)) • (T y - (m₀ * ‖(y : E)‖) • T u₀) := by
        rw [smul_sub, smul_smul, div_mul_cancel₀ _ (by positivity)]
        abel
      rw [heq]
      exact C.add_mem hxhi (C.smul_mem hylo hc.le)
    have h1pos : 0 < m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖) := by positivity
    have hle12 : m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖) ≤ M₀ * ‖(x : E)‖ / (m₀ * ‖(y : E)‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : m₀ * m₀ ≤ M₀ * M₀ := mul_le_mul hM₀ hM₀ hm₀.le hM₀pos.le
      nlinarith [mul_pos hnx hny]
    have hfin := finiteProjectiveDistance_le_of_sandwich hC (interior_subset hTx)
      (interior_subset hTy) hTx₀ hTy₀ h1pos hle12 hlo_xy hhi_xy
    have hratio : (M₀ * ‖(x : E)‖ / (m₀ * ‖(y : E)‖)) /
        (m₀ * ‖(x : E)‖ / (M₀ * ‖(y : E)‖)) = (M₀ / m₀) ^ 2 := by
      field_simp [hm₀.ne', hM₀pos.ne', hnx.ne', hny.ne']
    rw [hratio, Real.log_pow, Nat.cast_ofNat] at hfin
    rw [projectiveEDist_eq_ofReal hTx₀ hTy₀
      (lowerRatio_pos_of_mem_interior hC hTx (interior_subset hTy) hTy₀)
      (lowerRatio_pos_of_mem_interior hC hTy (interior_subset hTx) hTx₀)]
    exact ENNReal.ofReal_le_ofReal hfin
  exact hdiam_le.trans_lt ENNReal.ofReal_lt_top

end FiniteDiameter

section Counterexamples

open Classical in
/-- Counterexample 1 to the pointwise strict-contraction reading of Wolf
Theorem 8.19 (`docs/paper-gaps/wolf_thm819_uniqueness_boundary_and_contraction_gap.tex`):
on any finite-dimensional closed salient cone with two non-proportional
interior points, `D'(x, y) = 1 + D(x, y)` (for non-proportional `x, y`, and `0`
otherwise) is an interior projective metric that strictly decreases under every
strictly positive linear map `T : C \ {0} → C°`, yet admits no function
`f : ℝ → ℝ` continuous at `0` with `D'(x, y) = ofReal (f (D(x, y).toReal))`. -/
theorem pointwise_strictContraction_not_continuous_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) (hy₀ : y₀ ∈ interior (C : Set E))
    (hnp : ¬ ∃ t : ℝ, 0 < t ∧ x₀ = t • y₀) :
    ∃ D' : C.InteriorProjectiveMetric,
      (∀ T : E →ₗ[ℝ] E, (∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) →
        ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist x y ≠ 0 → D'.edist (T x) (T y) < D'.edist x y) ∧
      ¬ ∃ f : ℝ → ℝ, ContinuousAt f 0 ∧
        ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
          D'.edist x y = ENNReal.ofReal (f (C.projectiveEDist x y).toReal) := by
  have hne : ∀ z ∈ interior (C : Set E), z ≠ 0 := by
    intro z hz hz0
    subst hz0
    have h1 := eq_zero_of_zero_mem_interior hC hz x₀
    have h2 := eq_zero_of_zero_mem_interior hC hz y₀
    exact hnp ⟨1, zero_lt_one, by simp [h1, h2]⟩
  let D' : C.InteriorProjectiveMetric :=
    { edist := fun x y => if C.projectiveEDist x y = 0 then 0 else 1 + C.projectiveEDist x y
      symm := fun x y _ _ => by simp [projectiveEDist_comm]
      triangle := fun x y z hx hy hz => by
        by_cases hxz : C.projectiveEDist x z = 0
        · simp [hxz]
        · by_cases hxy : C.projectiveEDist x y = 0
          · have hyz : C.projectiveEDist y z ≠ 0 := by
              intro h0
              have ht := projectiveEDist_triangle hC (interior_subset hx) (interior_subset hy)
                (interior_subset hz)
              rw [hxy, h0, add_zero, nonpos_iff_eq_zero] at ht
              exact hxz ht
            simp only [hxz, hxy, hyz, ite_false, ite_true, zero_add]
            have ht := projectiveEDist_triangle hC (interior_subset hx) (interior_subset hy)
              (interior_subset hz)
            rw [hxy, zero_add] at ht
            gcongr
          · by_cases hyz : C.projectiveEDist y z = 0
            · simp only [hxz, hxy, hyz, ite_false, ite_true, add_zero]
              have ht := projectiveEDist_triangle hC (interior_subset hx) (interior_subset hy)
                (interior_subset hz)
              rw [hyz, add_zero] at ht
              gcongr
            · simp only [hxz, hxy, hyz, ite_false]
              have ht := projectiveEDist_triangle hC (interior_subset hx) (interior_subset hy)
                (interior_subset hz)
              calc
                1 + C.projectiveEDist x z
                    ≤ 1 + (C.projectiveEDist x y + C.projectiveEDist y z) := by
                  gcongr
                _ ≤ (1 + C.projectiveEDist x y) + (1 + C.projectiveEDist y z) := by
                  rw [add_assoc]
                  gcongr
                  exact le_add_self
      eq_zero_iff := fun x y hx hy => by
        constructor
        · intro h
          have hD0 : C.projectiveEDist x y = 0 := by
            by_contra hne0
            simp only [hne0, ite_false] at h
            exact (lt_of_lt_of_le zero_lt_one (le_self_add (a := (1 : ℝ≥0∞)))).ne' h
          exact (projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hx)
            (interior_subset hy) (hne x hx) (hne y hy)).1 hD0
        · intro h
          have hD0 : C.projectiveEDist x y = 0 :=
            (projectiveEDist_eq_zero_iff_exists_pos_smul hC (interior_subset hx)
              (interior_subset hy) (hne x hx) (hne y hy)).2 h
          simp [hD0] }
  refine ⟨D', ?_, ?_⟩
  · intro T hT x hx y hy hne0
    have hDxy : C.projectiveEDist x y ≠ 0 := by
      intro h0
      simp [D', h0] at hne0
    have hDxy_fin : C.projectiveEDist x y ≠ ⊤ :=
      (projectiveEDist_ne_top_iff (hne x hx) (hne y hy)).2
        ⟨lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) (hne y hy),
         lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) (hne x hx)⟩
    have hTcone : ∀ z ∈ C, T z ∈ C := fun z hz => by
      by_cases hz₀ : z = 0
      · rw [hz₀, map_zero]
        simpa only [zero_smul] using C.smul_mem hz (le_refl (0 : ℝ))
      · exact interior_subset (hT z hz hz₀)
    have hdiam : C.projectiveDiameter C T < ⊤ :=
      projectiveDiameter_lt_top_of_strictlyPositive hC hx₀ (hne x₀ hx₀) hT
    have hfac_lt : projectiveContractionFactor (C.projectiveDiameter C T) < 1 := by
      rw [projectiveContractionFactor, ite_eq_right hdiam.ne, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.tanh_lt_one _)
    have hcontr_D : C.projectiveEDist (T x) (T y) < C.projectiveEDist x y := by
      calc
        C.projectiveEDist (T x) (T y)
            ≤ projectiveContractionFactor (C.projectiveDiameter C T) * C.projectiveEDist x y :=
          projectiveEDist_map_le_diameter_factor hC hC hTcone hx hy
        _ = C.projectiveEDist x y * projectiveContractionFactor (C.projectiveDiameter C T) :=
          mul_comm _ _
        _ < C.projectiveEDist x y * 1 :=
          ENNReal.mul_lt_mul_right hDxy hDxy_fin hfac_lt
        _ = C.projectiveEDist x y := mul_one _
    change (if C.projectiveEDist (T x) (T y) = 0 then 0
      else 1 + C.projectiveEDist (T x) (T y)) <
      if C.projectiveEDist x y = 0 then 0 else 1 + C.projectiveEDist x y
    rw [ite_eq_right hDxy]
    split_ifs with hT0
    · exact lt_of_lt_of_le zero_lt_one le_self_add
    · exact ENNReal.add_lt_add_left ENNReal.one_ne_top hcontr_D
  · rintro ⟨f, hfcont, hfeq⟩
    have hf0 : f 0 ≤ 0 := by
      have h := hfeq y₀ hy₀ y₀ hy₀
      simp only [D', projectiveEDist_self hC (interior_subset hy₀), ite_true,
        ENNReal.toReal_zero] at h
      exact ENNReal.ofReal_eq_zero.1 h.symm
    have hf_ge_one : ∀ t : ℝ, 0 < t → 1 ≤ f t := by
      intro t ht
      obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_mem_interior_finiteProjectiveDistance_eq hC hx₀ hy₀ hnp ht.le
      have h := hfeq u hu v hv
      have hne0 : C.projectiveEDist u v ≠ 0 := by
        rw [huv]
        exact (ENNReal.ofReal_pos.2 ht).ne'
      dsimp only [D'] at h
      rw [ite_eq_right hne0, huv, ENNReal.toReal_ofReal ht.le] at h
      have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f t) := by
        rw [← h]
        exact le_self_add
      rw [← ENNReal.ofReal_one] at h1le
      by_contra hlt
      push Not at hlt
      exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hlt).not_ge h1le
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hfcont.continuousWithinAt
    have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ f t :=
      eventually_nhdsWithin_of_forall fun t ht => hf_ge_one t ht
    have h1le0 : (1 : ℝ) ≤ f 0 := ge_of_tendsto hlim hge
    linarith

/-- The nonnegative orthant in `ℝ³` as a closed proper cone. -/
def nonnegOrthant3 : ProperCone ℝ (Fin 3 → ℝ) where
  carrier := {x | ∀ i, 0 ≤ x i}
  zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  smul_mem' c _ hx i := mul_nonneg c.property (hx i)
  isClosed' := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i : Fin 3 => isClosed_le continuous_const (continuous_apply i)

private theorem mem_nonnegOrthant3_iff (x : Fin 3 → ℝ) :
    x ∈ nonnegOrthant3 ↔ ∀ i, 0 ≤ x i := Iff.rfl

private theorem nonnegOrthant3_salient :
    ((nonnegOrthant3 : ProperCone ℝ (Fin 3 → ℝ)) : ConvexCone ℝ (Fin 3 → ℝ)).Salient := by
  intro x hx hx0 hnx
  apply hx0
  ext i
  exact le_antisymm (neg_nonneg.mp ((mem_nonnegOrthant3_iff (-x)).1 hnx i))
    ((mem_nonnegOrthant3_iff x).1 hx i)

private theorem mem_interior_nonnegOrthant3_iff (x : Fin 3 → ℝ) :
    x ∈ interior (nonnegOrthant3 : Set (Fin 3 → ℝ)) ↔ ∀ i, 0 < x i := by
  have heq : (nonnegOrthant3 : Set (Fin 3 → ℝ)) = Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ)) := by
    ext y
    simp [nonnegOrthant3, Pi.le_def]
  rw [heq, interior_pi_set Set.finite_univ]
  simp

set_option linter.longDeclaration false in
open Classical in
/-- Counterexample 2 to the boundary reading of Wolf Theorem 8.19
(`docs/paper-gaps/wolf_thm819_uniqueness_boundary_and_contraction_gap.tex`):
on the nonnegative orthant `C = ℝ₊³`, doubling Hilbert's projective metric on
`∂C \ {0}` while keeping `D' = D` on `C°` yields a projective metric on
`C \ {0}` for which every strictly positive linear map `T : C \ {0} → C°` is a
uniform strict contraction on all of `C \ {0}`, yet `D'` is not a function of
`D` on `(C \ {0}) × (C \ {0})`. -/
theorem boundary_uniformContraction_not_function_of_projectiveEDist :
    let C := nonnegOrthant3
    ∃ D' : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ≥0∞,
      (∀ x ∈ C, x ≠ 0 → ∀ y ∈ C, y ≠ 0 → D' x y = D' y x) ∧
      (∀ x ∈ C, x ≠ 0 → ∀ y ∈ C, y ≠ 0 → ∀ z ∈ C, z ≠ 0 → D' x z ≤ D' x y + D' y z) ∧
      (∀ x ∈ C, x ≠ 0 → ∀ y ∈ C, y ≠ 0 → (D' x y = 0 ↔ ∃ t : ℝ, 0 < t ∧ x = t • y)) ∧
      (∀ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
        (∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set (Fin 3 → ℝ))) →
        ∃ k : ℝ≥0∞, k < 1 ∧
          ∀ x ∈ C, x ≠ 0 → ∀ y ∈ C, y ≠ 0 → D' (T x) (T y) ≤ k * D' x y) ∧
      ¬ ∃ f : ℝ≥0∞ → ℝ≥0∞, ∀ x ∈ C, x ≠ 0 → ∀ y ∈ C, y ≠ 0 →
        D' x y = f (C.projectiveEDist x y) := by
  let C := nonnegOrthant3
  let D' : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ≥0∞ := fun x y =>
    if x ∈ interior (C : Set (Fin 3 → ℝ)) ∧ y ∈ interior (C : Set (Fin 3 → ℝ)) then
      C.projectiveEDist x y
    else if x ∉ interior (C : Set (Fin 3 → ℝ)) ∧ y ∉ interior (C : Set (Fin 3 → ℝ)) then
      2 * C.projectiveEDist x y
    else ⊤
  refine ⟨D', ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ _ y _ _
    simp only [D', projectiveEDist_comm]
    by_cases hx : x ∈ interior (C : Set (Fin 3 → ℝ)) <;>
      by_cases hy : y ∈ interior (C : Set (Fin 3 → ℝ)) <;> simp [hx, hy]
  · intro x hx _ y hy _ z hz _
    have htri := projectiveEDist_triangle nonnegOrthant3_salient hx hy hz
    by_cases hxi : x ∈ interior (C : Set (Fin 3 → ℝ)) <;>
      by_cases hyi : y ∈ interior (C : Set (Fin 3 → ℝ)) <;>
      by_cases hzi : z ∈ interior (C : Set (Fin 3 → ℝ)) <;>
      simp only [D', hxi, hyi, hzi, and_self, and_true, and_false,
        not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    · exact htri
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · calc
        2 * C.projectiveEDist x z ≤ 2 * (C.projectiveEDist x y + C.projectiveEDist y z) := by
          gcongr
        _ = 2 * C.projectiveEDist x y + 2 * C.projectiveEDist y z := mul_add 2 _ _
  · intro x hx hx₀ y hy hy₀
    have hprop := projectiveEDist_eq_zero_iff_exists_pos_smul nonnegOrthant3_salient hx hy hx₀ hy₀
    constructor
    · intro h
      by_cases hxi : x ∈ interior (C : Set (Fin 3 → ℝ)) <;>
        by_cases hyi : y ∈ interior (C : Set (Fin 3 → ℝ))
      · simp only [D', hxi, hyi, and_self, ite_true] at h
        exact hprop.1 h
      · simp only [D', hxi, hyi, and_false, not_true_eq_false, false_and, ite_false] at h
        exact absurd h ENNReal.top_ne_zero
      · simp only [D', hxi, hyi, false_and, not_true_eq_false, and_false, ite_false] at h
        exact absurd h ENNReal.top_ne_zero
      · simp only [D', hxi, hyi, and_self, not_false_eq_true, ite_false, ite_true] at h
        exact hprop.1 ((mul_eq_zero.1 h).resolve_left (by norm_num))
    · rintro ⟨t, ht, hxy⟩
      have hD0 : C.projectiveEDist x y = 0 := hprop.2 ⟨t, ht, hxy⟩
      have hiff : x ∈ interior (C : Set (Fin 3 → ℝ)) ↔ y ∈ interior (C : Set (Fin 3 → ℝ)) := by
        simp only [C, mem_interior_nonnegOrthant3_iff, hxy, Pi.smul_apply, smul_eq_mul]
        exact forall_congr' fun i => mul_pos_iff_of_pos_left ht
      by_cases hyi : y ∈ interior (C : Set (Fin 3 → ℝ))
      · simp [D', hiff.2 hyi, hyi, hD0]
      · simp [D', mt hiff.1 hyi, hyi, hD0]
  · intro T hT
    let u₀ : Fin 3 → ℝ := ![1, 1, 1]
    have hu₀ : u₀ ∈ interior (C : Set (Fin 3 → ℝ)) := by
      rw [mem_interior_nonnegOrthant3_iff]
      intro i; fin_cases i <;> norm_num [u₀]
    have hu₀ne : u₀ ≠ 0 := fun h0 => by have := congrFun h0 0; norm_num [u₀] at this
    have hdiam : C.projectiveDiameter C T < ⊤ :=
      projectiveDiameter_lt_top_of_strictlyPositive nonnegOrthant3_salient hu₀ hu₀ne hT
    let k := projectiveContractionFactor (C.projectiveDiameter C T)
    have hk1 : k < 1 := by
      dsimp only [k]
      rw [projectiveContractionFactor, ite_eq_right hdiam.ne, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.tanh_lt_one _)
    refine ⟨k, hk1, fun x hx hx₀ y hy hy₀ => ?_⟩
    have hTx : T x ∈ interior (C : Set (Fin 3 → ℝ)) := hT x hx hx₀
    have hTy : T y ∈ interior (C : Set (Fin 3 → ℝ)) := hT y hy hy₀
    have hD'T : D' (T x) (T y) = C.projectiveEDist (T x) (T y) := by
      dsimp only [D']
      exact ite_eq_left ⟨hTx, hTy⟩
    rw [hD'T]
    have hTcone : ∀ z ∈ C, T z ∈ C := fun z hz => by
      by_cases hz₀ : z = 0
      · rw [hz₀, map_zero]
        exact (mem_nonnegOrthant3_iff 0).2 fun _ => le_rfl
      · exact interior_subset (hT z hz hz₀)
    have hDleD' : C.projectiveEDist x y ≤ D' x y := by
      by_cases hxi : x ∈ interior (C : Set (Fin 3 → ℝ)) <;>
        by_cases hyi : y ∈ interior (C : Set (Fin 3 → ℝ))
      · simp [D', hxi, hyi]
      · simp [D', hxi, hyi]
      · simp [D', hxi, hyi]
      · simp only [D', hxi, hyi, and_self, not_false_eq_true, ite_false, ite_true]
        calc
          C.projectiveEDist x y = 1 * C.projectiveEDist x y := (one_mul _).symm
          _ ≤ 2 * C.projectiveEDist x y := by gcongr; norm_num
    by_cases hfin : C.projectiveEDist x y = ⊤
    · have hD'top : D' x y = ⊤ := top_unique (hfin ▸ hDleD')
      rw [hD'top]
      by_cases hk0 : k = 0
      · have hdiam0 : C.projectiveDiameter C T = 0 := by
          dsimp only [k] at hk0
          rw [projectiveContractionFactor, ite_eq_right hdiam.ne] at hk0
          have htanh : Real.tanh ((C.projectiveDiameter C T).toReal / 4) ≤ 0 :=
            ENNReal.ofReal_eq_zero.1 hk0
          have hnn : 0 ≤ (C.projectiveDiameter C T).toReal / 4 := by positivity
          have h0 : (C.projectiveDiameter C T).toReal / 4 = 0 := by
            by_contra hne
            have hpos : 0 < (C.projectiveDiameter C T).toReal / 4 :=
              lt_of_le_of_ne hnn (Ne.symm hne)
            have hsinh : 0 < Real.sinh ((C.projectiveDiameter C T).toReal / 4) := by
              rw [Real.sinh_eq]
              have hexp := Real.exp_lt_exp.2 (by linarith :
                -((C.projectiveDiameter C T).toReal / 4) < (C.projectiveDiameter C T).toReal / 4)
              linarith
            have htpos : 0 < Real.tanh ((C.projectiveDiameter C T).toReal / 4) := by
              rw [Real.tanh_eq_sinh_div_cosh]
              exact div_pos hsinh (Real.cosh_pos _)
            linarith
          have hto0 : (C.projectiveDiameter C T).toReal = 0 := by linarith
          exact (ENNReal.toReal_eq_zero_iff _).1 hto0 |>.resolve_right hdiam.ne
        have hTx₀ : T x ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior
          nonnegOrthant3_salient (h0 ▸ hTx) u₀)
        have hTy₀ : T y ≠ 0 := fun h0 => hu₀ne (eq_zero_of_zero_mem_interior
          nonnegOrthant3_salient (h0 ▸ hTy) u₀)
        have hle := projectiveEDist_map_le_diameter_of_cone nonnegOrthant3_salient
          (T := T.toContinuousLinearMap) hTcone hu₀ hx hy hTx₀ hTy₀
        change C.projectiveEDist (T x) (T y) ≤ C.projectiveDiameter C T at hle
        rw [hdiam0, nonpos_iff_eq_zero] at hle
        simp [hle]
      · rw [ENNReal.mul_top hk0]
        exact le_top
    · calc
        C.projectiveEDist (T x) (T y) ≤ k * C.projectiveEDist x y :=
          projectiveEDist_map_le_diameter_factor_of_cone_finite nonnegOrthant3_salient
            nonnegOrthant3_salient (T := T.toContinuousLinearMap) hTcone hu₀ hx hx₀ hy hy₀ hfin
        _ ≤ k * D' x y := by gcongr
  · rintro ⟨f, hf⟩
    let a₁ : Fin 3 → ℝ := ![1, 1, 1]
    let b₁ : Fin 3 → ℝ := ![1, 2, 1]
    let a₂ : Fin 3 → ℝ := ![1, 1, 0]
    let b₂ : Fin 3 → ℝ := ![1, 2, 0]
    have ha₁C : a₁ ∈ C := (mem_nonnegOrthant3_iff a₁).2 fun i => by fin_cases i <;> norm_num [a₁]
    have hb₁C : b₁ ∈ C := (mem_nonnegOrthant3_iff b₁).2 fun i => by fin_cases i <;> norm_num [b₁]
    have ha₂C : a₂ ∈ C := (mem_nonnegOrthant3_iff a₂).2 fun i => by fin_cases i <;> norm_num [a₂]
    have hb₂C : b₂ ∈ C := (mem_nonnegOrthant3_iff b₂).2 fun i => by fin_cases i <;> norm_num [b₂]
    have ha₁₀ : a₁ ≠ 0 := fun h => by have := congrFun h 0; norm_num [a₁] at this
    have hb₁₀ : b₁ ≠ 0 := fun h => by have := congrFun h 0; norm_num [b₁] at this
    have ha₂₀ : a₂ ≠ 0 := fun h => by have := congrFun h 0; norm_num [a₂] at this
    have hb₂₀ : b₂ ≠ 0 := fun h => by have := congrFun h 0; norm_num [b₂] at this
    have ha₁i : a₁ ∈ interior (C : Set (Fin 3 → ℝ)) := by
      rw [mem_interior_nonnegOrthant3_iff]; intro i; fin_cases i <;> norm_num [a₁]
    have hb₁i : b₁ ∈ interior (C : Set (Fin 3 → ℝ)) := by
      rw [mem_interior_nonnegOrthant3_iff]; intro i; fin_cases i <;> norm_num [b₁]
    have ha₂ni : a₂ ∉ interior (C : Set (Fin 3 → ℝ)) := by
      rw [mem_interior_nonnegOrthant3_iff]; intro h; have := h 2; norm_num [a₂] at this
    have hb₂ni : b₂ ∉ interior (C : Set (Fin 3 → ℝ)) := by
      rw [mem_interior_nonnegOrthant3_iff]; intro h; have := h 2; norm_num [b₂] at this
    have hlr_a₁b₁ : C.lowerRatio a₁ b₁ = 1 / 2 := by
      apply le_antisymm
      · refine csSup_le ⟨0, le_rfl, by simpa using ha₁C⟩ ?_
        rintro t ⟨_, ht⟩
        have h := (mem_nonnegOrthant3_iff _).1 ht 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, a₁, b₁] at h
        linarith
      · refine le_csSup (lowerRatio_bddAbove_of_salient nonnegOrthant3_salient hb₁C hb₁₀)
          ⟨by norm_num, (mem_nonnegOrthant3_iff _).2 fun i => ?_⟩
        fin_cases i <;> norm_num [a₁, b₁]
    have hlr_b₁a₁ : C.lowerRatio b₁ a₁ = 1 := by
      apply le_antisymm
      · refine csSup_le ⟨0, le_rfl, by simpa using hb₁C⟩ ?_
        rintro t ⟨_, ht⟩
        have h := (mem_nonnegOrthant3_iff _).1 ht 0
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, a₁, b₁] at h
        linarith
      · refine le_csSup (lowerRatio_bddAbove_of_salient nonnegOrthant3_salient ha₁C ha₁₀)
          ⟨by norm_num, (mem_nonnegOrthant3_iff _).2 fun i => ?_⟩
        fin_cases i <;> norm_num [a₁, b₁]
    have hlr_a₂b₂ : C.lowerRatio a₂ b₂ = 1 / 2 := by
      apply le_antisymm
      · refine csSup_le ⟨0, le_rfl, by simpa using ha₂C⟩ ?_
        rintro t ⟨_, ht⟩
        have h := (mem_nonnegOrthant3_iff _).1 ht 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, a₂, b₂] at h
        linarith
      · refine le_csSup (lowerRatio_bddAbove_of_salient nonnegOrthant3_salient hb₂C hb₂₀)
          ⟨by norm_num, (mem_nonnegOrthant3_iff _).2 fun i => ?_⟩
        fin_cases i <;> norm_num [a₂, b₂]
    have hlr_b₂a₂ : C.lowerRatio b₂ a₂ = 1 := by
      apply le_antisymm
      · refine csSup_le ⟨0, le_rfl, by simpa using hb₂C⟩ ?_
        rintro t ⟨_, ht⟩
        have h := (mem_nonnegOrthant3_iff _).1 ht 0
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, a₂, b₂] at h
        linarith
      · refine le_csSup (lowerRatio_bddAbove_of_salient nonnegOrthant3_salient ha₂C ha₂₀)
          ⟨by norm_num, (mem_nonnegOrthant3_iff _).2 fun i => ?_⟩
        fin_cases i <;> norm_num [a₂, b₂]
    have hD₁ : C.projectiveEDist a₁ b₁ = ENNReal.ofReal (Real.log 2) := by
      rw [projectiveEDist_eq_ofReal ha₁₀ hb₁₀ (by rw [hlr_a₁b₁]; norm_num)
        (by rw [hlr_b₁a₁]; norm_num), finiteProjectiveDistance, hlr_a₁b₁, hlr_b₁a₁]
      simp [Real.log_inv]
    have hD₂ : C.projectiveEDist a₂ b₂ = ENNReal.ofReal (Real.log 2) := by
      rw [projectiveEDist_eq_ofReal ha₂₀ hb₂₀ (by rw [hlr_a₂b₂]; norm_num)
        (by rw [hlr_b₂a₂]; norm_num), finiteProjectiveDistance, hlr_a₂b₂, hlr_b₂a₂]
      simp [Real.log_inv]
    have h1 := hf a₁ ha₁C ha₁₀ b₁ hb₁C hb₁₀
    have h2 := hf a₂ ha₂C ha₂₀ b₂ hb₂C hb₂₀
    dsimp only [D'] at h1 h2
    rw [ite_eq_left ⟨ha₁i, hb₁i⟩, hD₁] at h1
    rw [ite_eq_right (fun h : a₂ ∈ interior (C : Set (Fin 3 → ℝ)) ∧ _ => ha₂ni h.1),
      ite_eq_left ⟨ha₂ni, hb₂ni⟩, hD₂] at h2
    have heq : ENNReal.ofReal (Real.log 2) = 2 * ENNReal.ofReal (Real.log 2) :=
      h1.trans h2.symm
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hlog2.le] at hreal
    linarith

end Counterexamples

end ProperCone
