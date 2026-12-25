/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.HilbertMetricUniqueness
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.BirkhoffOrderTransport
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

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

/-- Every strictly positive linear map on a finite-dimensional closed salient cone has finite
projective diameter. The image of the unit section is a compact subset of the interior, so a fixed
multiple of each of its points can be subtracted from each other point within the cone. -/
theorem projectiveDiameter_lt_top_of_strictlyPositive
    (hC : (C : ConvexCone ℝ E).Salient) {T : E →ₗ[ℝ] E}
    (hT : ∀ z ∈ C, z ≠ 0 → T z ∈ interior (C : Set E)) :
    C.projectiveDiameter C T < ⊤ := by
  have hne {z : E} (hz : z ∈ C) (hz₀ : z ≠ 0) : T z ≠ 0 := fun h0 ↦
    hz₀ (eq_zero_of_zero_mem_interior hC (h0 ▸ hT z hz hz₀) z)
  let S : Set E := (C : Set E) ∩ Metric.sphere 0 1
  have hK : IsCompact (T '' S) := ((isCompact_sphere (0 : E) 1).inter_left C.isClosed).image
    T.toContinuousLinearMap.continuous
  have hKint : T '' S ⊆ interior (C : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hT x hx.1 (ne_zero_of_mem_unit_sphere ⟨x, hx.2⟩)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKint
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let r := δ / B
  have hr : 0 < r := div_pos hδ hB
  have hunit {x : E} (hx : x ∈ C) (hx₀ : x ≠ 0) : ‖x‖⁻¹ • x ∈ S :=
    ⟨C.smul_mem hx (inv_nonneg.mpr (norm_nonneg x)), by simp [norm_smul, hx₀]⟩
  have hratio {x y : E} (hx : x ∈ C) (hx₀ : x ≠ 0) (hy : y ∈ C) (hy₀ : y ≠ 0) :
      r * (‖x‖ / ‖y‖) ≤ C.lowerRatio (T x) (T y) := by
    refine le_csSup (lowerRatio_bddAbove_of_salient hC (interior_subset (hT y hy hy₀)) (hne hy hy₀))
      ⟨by positivity, ?_⟩
    have hmem : T (‖x‖⁻¹ • x) - r • T (‖y‖⁻¹ • y) ∈ C := by
      refine interior_subset (hsub (Metric.mem_cthickening_of_dist_le _ (T (‖x‖⁻¹ • x)) δ _
        ⟨_, hunit hx hx₀, rfl⟩ ?_))
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left (hbound _ ⟨_, hunit hy hy₀, rfl⟩) hr.le).trans_eq
        (div_mul_cancel₀ δ hB.ne')
    have hscale := C.smul_mem hmem (norm_nonneg x)
    rwa [smul_sub, map_smul, map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx₀), smul_smul,
      smul_smul, show ‖x‖ * r * ‖y‖⁻¹ = r * (‖x‖ / ‖y‖) by ring] at hscale
  refine lt_of_le_of_lt (iSup_le fun x ↦ iSup_le fun y ↦ ?_)
    (ENNReal.ofReal_lt_top (r := -Real.log (r * r)))
  by_cases hE : ∃ z : E, z ≠ 0
  swap
  · have h0 (z : E) : z = 0 := by_contra fun hz ↦ hE ⟨z, hz⟩
    simp [h0 (T x), h0 (T y)]
  obtain ⟨z, hz⟩ := hE
  have hx₀ : (x : E) ≠ 0 := fun h0 ↦ hz (eq_zero_of_zero_mem_interior hC (h0 ▸ x.property) z)
  have hy₀ : (y : E) ≠ 0 := fun h0 ↦ hz (eq_zero_of_zero_mem_interior hC (h0 ▸ y.property) z)
  have hx := interior_subset x.property
  have hy := interior_subset y.property
  have hxy := hratio hx hx₀ hy hy₀
  have hyx := hratio hy hy₀ hx hx₀
  have hnx := norm_pos_iff.mpr hx₀
  have hny := norm_pos_iff.mpr hy₀
  rw [projectiveEDist_eq_ofReal (hne hx hx₀) (hne hy hy₀) (lt_of_lt_of_le (by positivity) hxy)
    (lt_of_lt_of_le (by positivity) hyx)]
  refine ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (mul_pos hr hr) ?_))
  calc r * r = r * (‖(x : E)‖ / ‖(y : E)‖) * (r * (‖(y : E)‖ / ‖(x : E)‖)) := by field_simp
    _ ≤ _ := mul_le_mul hxy hyx (by positivity) (le_trans (by positivity) hxy)

end FiniteDiameter

section Counterexamples

/-- The function equal to `0` at `0` and to `1 + t` elsewhere is monotone and subadditive. -/
private theorem ite_one_add_le {a b c : ℝ≥0∞} (h : a ≤ b + c) :
    (if a = 0 then 0 else 1 + a) ≤
      (if b = 0 then 0 else 1 + b) + if c = 0 then 0 else 1 + c := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · have hac : a ≤ c := by simpa [hb] using h
    have hc : c ≠ 0 := fun hc ↦ ha (nonpos_iff_eq_zero.mp (hc ▸ hac))
    simp only [ha, hb, hc, ite_true, ite_false, zero_add]
    gcongr
  · rw [ite_eq_right ha, ite_eq_right hb, add_assoc]
    refine add_le_add le_rfl (h.trans (add_le_add le_rfl ?_))
    split_ifs with hc
    · exact hc.le
    · exact le_add_self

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
      triangle := fun x y z hx hy hz => ite_one_add_le <| projectiveEDist_triangle hC
        (interior_subset hx) (interior_subset hy) (interior_subset hz)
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
      projectiveDiameter_lt_top_of_strictlyPositive hC hT
    have hfac_lt : projectiveContractionFactor (C.projectiveDiameter C T) < 1 :=
      projectiveContractionFactor_lt_one hdiam.ne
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

/-- The points `(1, 1, c)` and `(1, 2, c)` of the nonnegative orthant with `0 ≤ c` have
Hilbert projective distance `log 2`, whether they lie on a boundary face or in the interior. -/
private theorem projectiveEDist_nonnegOrthant3_eq_log_two {c : ℝ} (hc : 0 ≤ c) :
    nonnegOrthant3.projectiveEDist ![1, 1, c] ![1, 2, c] = ENNReal.ofReal (Real.log 2) := by
  let a : Fin 3 → ℝ := ![1, 1, c]
  let b : Fin 3 → ℝ := ![1, 2, c]
  have haC : a ∈ nonnegOrthant3 :=
    (mem_nonnegOrthant3_iff a).2 fun i => by fin_cases i <;> simp [a, hc]
  have hbC : b ∈ nonnegOrthant3 :=
    (mem_nonnegOrthant3_iff b).2 fun i => by fin_cases i <;> simp [b, hc]
  have ha₀ : a ≠ 0 := fun h => by have := congrFun h 0; norm_num [a] at this
  have hb₀ : b ≠ 0 := fun h => by have := congrFun h 0; norm_num [b] at this
  have hab : nonnegOrthant3.lowerRatio a b = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le ⟨0, le_rfl, by simpa using haC⟩ ?_
      rintro t ⟨_, ht⟩
      have h := (mem_nonnegOrthant3_iff _).1 ht 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, a, b] at h
      linarith
    · refine le_csSup (lowerRatio_bddAbove_of_salient nonnegOrthant3_salient hbC hb₀)
        ⟨by norm_num, (mem_nonnegOrthant3_iff _).2 fun i => ?_⟩
      fin_cases i <;> norm_num [a, b]
      linarith
  have hba : nonnegOrthant3.lowerRatio b a = 1 := by
    apply le_antisymm
    · refine csSup_le ⟨0, le_rfl, by simpa using hbC⟩ ?_
      rintro t ⟨_, ht⟩
      have h := (mem_nonnegOrthant3_iff _).1 ht 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, a, b] at h
      linarith
    · refine le_csSup (lowerRatio_bddAbove_of_salient nonnegOrthant3_salient haC ha₀)
        ⟨by norm_num, (mem_nonnegOrthant3_iff _).2 fun i => ?_⟩
      fin_cases i <;> norm_num [a, b]
  change nonnegOrthant3.projectiveEDist a b = _
  rw [projectiveEDist_eq_ofReal ha₀ hb₀ (by rw [hab]; norm_num) (by rw [hba]; norm_num),
    finiteProjectiveDistance, hab, hba]
  simp [Real.log_inv]

/-- A nonzero point of a closed salient cone at finite Hilbert distance from an interior point is an
interior point. -/
private theorem mem_interior_of_projectiveEDist_ne_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient) {x y : E} (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (h : C.projectiveEDist x y ≠ ⊤)
    (hx : x ∈ interior (C : Set E)) : y ∈ interior (C : Set E) := by
  have hpos := ((projectiveEDist_ne_top_iff hx₀ hy₀).1 h).2
  simpa using C.add_pos_smul_mem_interior
    (lowerRatio_mem_of_salient hC hy (interior_subset hx) hx₀).2 hx hpos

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
  intro C
  -- Points at finite distance are both interior or both on the boundary.
  let w : (Fin 3 → ℝ) → ℝ≥0∞ := fun x ↦ if x ∈ interior (C : Set (Fin 3 → ℝ)) then 1 else 2
  have hw_one (x : Fin 3 → ℝ) : 1 ≤ w x := by
    dsimp only [w]
    split_ifs <;> norm_num
  have hw₀ (x : Fin 3 → ℝ) : w x ≠ 0 := (zero_lt_one.trans_le (hw_one x)).ne'
  have hw {x y : Fin 3 → ℝ} (hx : x ∈ C) (hx₀ : x ≠ 0) (hy : y ∈ C) (hy₀ : y ≠ 0)
      (h : C.projectiveEDist x y ≠ ⊤) : w x = w y := by
    have hiff : x ∈ interior (C : Set (Fin 3 → ℝ)) ↔ y ∈ interior (C : Set (Fin 3 → ℝ)) :=
      ⟨mem_interior_of_projectiveEDist_ne_top nonnegOrthant3_salient hy hx₀ hy₀ h,
        mem_interior_of_projectiveEDist_ne_top nonnegOrthant3_salient hx hy₀ hx₀
          (projectiveEDist_comm C x y ▸ h)⟩
    simp only [w, hiff]
  refine ⟨fun x y ↦ w x * C.projectiveEDist x y, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hx₀ y hy hy₀
    dsimp only
    rw [projectiveEDist_comm C y x]
    by_cases h : C.projectiveEDist x y = ⊤
    · rw [h, ENNReal.mul_top (hw₀ x), ENNReal.mul_top (hw₀ y)]
    · rw [hw hx hx₀ hy hy₀ h]
  · intro x hx hx₀ y hy hy₀ z hz _
    dsimp only
    by_cases h : C.projectiveEDist x y = ⊤
    · rw [h, ENNReal.mul_top (hw₀ x), top_add]
      exact le_top
    · rw [← hw hx hx₀ hy hy₀ h, ← mul_add]
      gcongr
      exact projectiveEDist_triangle nonnegOrthant3_salient hx hy hz
  · intro x hx hx₀ y hy hy₀
    rw [mul_eq_zero, or_iff_right (hw₀ x)]
    exact projectiveEDist_eq_zero_iff_exists_pos_smul nonnegOrthant3_salient hx hy hx₀ hy₀
  · intro T hT
    have hTcone : ∀ z ∈ C, T z ∈ C := fun z hz ↦ by
      by_cases hz₀ : z = 0
      · rw [hz₀, map_zero]
        exact C.zero_mem
      · exact interior_subset (hT z hz hz₀)
    have hu₀ : (fun _ ↦ 1 : Fin 3 → ℝ) ∈ interior (C : Set (Fin 3 → ℝ)) :=
      (mem_interior_nonnegOrthant3_iff _).2 fun _ ↦ zero_lt_one
    have hdiam := projectiveDiameter_lt_top_of_strictlyPositive nonnegOrthant3_salient hT
    -- The lower bound `2⁻¹` makes the estimate trivial at infinite distance.
    refine ⟨max (projectiveContractionFactor (C.projectiveDiameter C T)) 2⁻¹,
      max_lt (projectiveContractionFactor_lt_one hdiam.ne) ENNReal.one_half_lt_one,
      fun x hx hx₀ y hy hy₀ ↦ ?_⟩
    have hwT : w (T x) = 1 := ite_eq_left (hT x hx hx₀)
    dsimp only
    rw [hwT, one_mul]
    by_cases h : C.projectiveEDist x y = ⊤
    · rw [h, ENNReal.mul_top (hw₀ x), ENNReal.mul_top (lt_max_of_lt_right (by simp)).ne']
      exact le_top
    · calc C.projectiveEDist (T x) (T y)
          ≤ projectiveContractionFactor (C.projectiveDiameter C T) * C.projectiveEDist x y :=
            projectiveEDist_map_le_diameter_factor_of_cone_finite nonnegOrthant3_salient
              nonnegOrthant3_salient (T := T.toContinuousLinearMap) hTcone hu₀ hx hx₀ hy hy₀ h
        _ ≤ _ := mul_le_mul' (le_max_left _ _) (le_mul_of_one_le_left' (hw_one x))
  · rintro ⟨f, hf⟩
    have hval {c : ℝ} (hc : 0 ≤ c) : w ![1, 1, c] * ENNReal.ofReal (Real.log 2) =
        f (ENNReal.ofReal (Real.log 2)) := by
      rw [← projectiveEDist_nonnegOrthant3_eq_log_two hc]
      refine hf _ ((mem_nonnegOrthant3_iff _).2 fun i ↦ ?_) (fun h ↦ ?_) _
        ((mem_nonnegOrthant3_iff _).2 fun i ↦ ?_) (fun h ↦ ?_)
      · fin_cases i <;> simp [hc]
      · simpa using congrFun h 0
      · fin_cases i <;> simp [hc]
      · simpa using congrFun h 0
    have h1 : w ![1, 1, 1] = 1 := ite_eq_left <| (mem_interior_nonnegOrthant3_iff _).2 fun i ↦ by
      fin_cases i <;> simp
    have h2 : w ![1, 1, 0] = 2 := ite_eq_right fun h ↦ by
      simpa using (mem_interior_nonnegOrthant3_iff _).1 h 2
    have heq := (hval zero_le_one).trans (hval le_rfl).symm
    rw [h1, h2, ENNReal.mul_left_inj (by simpa using Real.log_pos one_lt_two)
      ENNReal.ofReal_ne_top] at heq
    norm_num at heq

end Counterexamples

end ProperCone
