/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Order.ConePairInterpolation
import QICLean.Analysis.Real.BirkhoffProjectiveSegment

/-!
# Continuous scalar representation of a contractive projective metric

Strictly positive interpolation orders different Hilbert lengths for
any metric admitting a uniform strict contraction for each strictly
positive endomorphism. An injective such endomorphism gives uniform
smallness at Hilbert length zero; exact segment cuts then show that
equal Hilbert lengths have equal metric lengths. Unless the ray space
is trivial, every nonnegative Hilbert length is attained. Exact segment
cuts give a subadditive scalar representation, and uniform smallness
at zero gives continuity.
-/

open scoped NNReal Topology
open Filter Function

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

/-- Nonzero points in the interior of a real cone. -/
abbrev InteriorRayPoint (C : ProperCone ℝ E) :=
  {x : E // x ∈ interior (C : Set E) ∧ x ≠ 0}

/-- The ordinary, finite Hilbert projective distance on nonzero interior points. -/
noncomputable def InteriorRayPoint.hilbert (x y : C.InteriorRayPoint) : ℝ :=
  C.finiteProjectiveDistance (x : E) (y : E)

/-- Once the cone has a nonzero interior point, no interior point of a
salient cone can be zero. -/
theorem interior_ne_zero_of_rayPoint
    (hC : (C : ConvexCone ℝ E).Salient) (u : C.InteriorRayPoint)
    {z : E} (hz : z ∈ interior (C : Set E)) : z ≠ 0 := by
  rintro rfl
  have hpos := lowerRatio_pos_of_mem_interior hC hz (interior_subset u.2.1) u.2.2
  have hmem := (lowerRatio_mem_of_salient hC (interior_subset hz)
    (interior_subset u.2.1) u.2.2).2
  rw [zero_sub, ← smul_neg] at hmem
  have hneg := C.smul_mem hmem (inv_nonneg.mpr hpos.le)
  rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hneg
  exact hC _ (interior_subset u.2.1) u.2.2 hneg

/-- Hilbert distance is nonnegative on the nonzero interior. -/
theorem InteriorRayPoint.hilbert_nonneg
    (hC : (C : ConvexCone ℝ E).Salient) (x y : C.InteriorRayPoint) :
    0 ≤ x.hilbert y :=
  finiteProjectiveDistance_nonneg_of_salient hC (interior_subset x.2.1)
    (interior_subset y.2.1) x.2.2 y.2.2
    (lowerRatio_pos_of_mem_interior hC x.2.1 (interior_subset y.2.1) y.2.2)
    (lowerRatio_pos_of_mem_interior hC y.2.1 (interior_subset x.2.1) x.2.2)

/-- The finite Hilbert distance is zero exactly on a common positive ray. -/
theorem InteriorRayPoint.hilbert_eq_zero_iff
    (hC : (C : ConvexCone ℝ E).Salient) (x y : C.InteriorRayPoint) :
    x.hilbert y = 0 ↔ ∃ s : ℝ, 0 < s ∧ (x : E) = s • (y : E) := by
  have hxy := lowerRatio_pos_of_mem_interior hC x.2.1 (interior_subset y.2.1) y.2.2
  have hyx := lowerRatio_pos_of_mem_interior hC y.2.1 (interior_subset x.2.1) x.2.2
  have hof := projectiveEDist_eq_ofReal x.2.2 y.2.2 hxy hyx
  have hzero := projectiveEDist_eq_zero_iff_exists_pos_smul hC
    (interior_subset x.2.1) (interior_subset y.2.1) x.2.2 y.2.2
  rw [hof, ENNReal.ofReal_eq_zero] at hzero
  exact ⟨fun h => hzero.1 h.le, fun h => le_antisymm (hzero.2 h) (x.hilbert_nonneg hC y)⟩

/-- A finite projective metric, presented on representatives, vanishes
exactly on pairs on the same positive ray. -/
structure InteriorRayMetric (C : ProperCone ℝ E) where
  dist : C.InteriorRayPoint → C.InteriorRayPoint → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  eq_zero_iff : ∀ x y, dist x y = 0 ↔ ∃ s : ℝ, 0 < s ∧ (x : E) = s • (y : E)

/-- A strictly positive endomorphism takes each nonzero cone vector to
a nonzero interior vector. -/
def IsStrictlyPositiveRayMap (C : ProperCone ℝ E) (T : E →L[ℝ] E) : Prop :=
  ∀ x ∈ C, x ≠ 0 → T x ∈ interior (C : Set E) ∧ T x ≠ 0

/-- Restrict a strictly positive map to nonzero interior vectors. -/
def interiorRayMap (T : E →L[ℝ] E) (hT : C.IsStrictlyPositiveRayMap T)
    (x : C.InteriorRayPoint) : C.InteriorRayPoint :=
  ⟨T x, hT x (interior_subset x.2.1) x.2.2⟩

/-- Each strictly positive map has its own uniform contraction factor
strictly smaller than one for the competing projective metric. -/
def InteriorRayMetric.HasStrictContractions (d : C.InteriorRayMetric) : Prop :=
  ∀ (T : E →L[ℝ] E) (hT : C.IsStrictlyPositiveRayMap T), ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ x y, d.dist (interiorRayMap T hT x) (interiorRayMap T hT y) ≤ q * d.dist x y

private theorem InteriorRayMetric.dist_eq_of_zero_left (d : C.InteriorRayMetric)
    {x y : C.InteriorRayPoint} (h : d.dist x y = 0) (z : C.InteriorRayPoint) :
    d.dist x z = d.dist y z := by
  apply le_antisymm
  · simpa only [h, zero_add] using d.triangle x y z
  · have h' : d.dist y x = 0 := (d.symm _ _).trans h
    simpa only [h', zero_add] using d.triangle y x z

/-- Strict ordering of Hilbert lengths forces strict ordering of the
corresponding lengths in every competing contractive metric. -/
theorem InteriorRayMetric.dist_lt_of_hilbert_lt [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric)
    (hd : d.HasStrictContractions)
    {x y u v : C.InteriorRayPoint} (hlt : u.hilbert v < x.hilbert y) :
    d.dist u v < d.dist x y := by
  have hxy := lowerRatio_pos_of_mem_interior hC x.2.1 (interior_subset y.2.1) y.2.2
  have hyx := lowerRatio_pos_of_mem_interior hC y.2.1 (interior_subset x.2.1) x.2.2
  have huv := lowerRatio_pos_of_mem_interior hC u.2.1 (interior_subset v.2.1) v.2.2
  have hvu := lowerRatio_pos_of_mem_interior hC v.2.1 (interior_subset u.2.1) u.2.2
  have hprod : C.lowerRatio (x : E) y * C.lowerRatio (y : E) x <
      C.lowerRatio (u : E) v * C.lowerRatio (v : E) u := by
    have hlog := neg_lt_neg hlt
    change -(-Real.log (C.lowerRatio (x : E) y * C.lowerRatio (y : E) x)) <
      -(-Real.log (C.lowerRatio (u : E) v * C.lowerRatio (v : E) u)) at hlog
    rw [neg_neg, neg_neg] at hlog
    exact (Real.log_lt_log_iff (mul_pos hxy hyx) (mul_pos huv hvu)).1 hlog
  obtain ⟨s, hs, T, hTx, hTy, hT⟩ := exists_strictlyPositive_map_pair_of_lowerRatio_mul_lt
    hC hC (interior_subset x.2.1) x.2.2 (interior_subset y.2.1) y.2.2
    u.2.1 u.2.2 v.2.1 v.2.2 hyx hprod
  have hT' : C.IsStrictlyPositiveRayMap T := fun z hz hz₀ =>
    ⟨hT z hz hz₀, interior_ne_zero_of_rayPoint hC x (hT z hz hz₀)⟩
  obtain ⟨q, _, hq, hc⟩ := hd T hT'
  have hTy' : interiorRayMap T hT' y = v := Subtype.ext hTy
  have hTx' : d.dist (interiorRayMap T hT' x) u = 0 :=
    (d.eq_zero_iff _ _).2 ⟨s, hs, hTx⟩
  have hc' := hc x y
  rw [hTy', d.dist_eq_of_zero_left hTx' v] at hc'
  have hpos : 0 < d.dist x y := by
    refine (d.nonneg x y).lt_of_ne' ?_
    intro hz
    have hh := (x.hilbert_eq_zero_iff hC y).2 ((d.eq_zero_iff _ _).1 hz)
    exact (not_lt_of_ge (u.hilbert_nonneg hC v)) (hh ▸ hlt)
  exact hc'.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hq hpos)

/-- A cone with a nonzero interior point admits an injective strictly
positive linear endomorphism: add a positive rank-one term to the identity. -/
theorem exists_injective_strictlyPositiveRayMap [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (u : C.InteriorRayPoint) :
    ∃ T : E →L[ℝ] E, Function.Injective T ∧ C.IsStrictlyPositiveRayMap T := by
  obtain ⟨h, hh⟩ := exists_strictlyPositive_functional hC
  let T := ContinuousLinearMap.id ℝ E + h.smulRight (u : E)
  have hT (z : E) : T z = z + h z • (u : E) := rfl
  have hmap (z : E) : h (T z) = (1 + h u) * h z := by
    rw [hT, map_add, map_smul, smul_eq_mul]
    ring
  have hu := hh u (interior_subset u.2.1) u.2.2
  have hinj : Function.Injective T := by
    intro a b hab
    have hhab := congrArg h hab
    rw [hmap, hmap] at hhab
    have heq : h a = h b := (mul_left_cancel₀ (by positivity : 1 + h u ≠ 0)) hhab
    rw [hT, hT, heq] at hab
    exact add_right_cancel hab
  refine ⟨T, hinj, fun z hz hz₀ => ⟨?_, ?_⟩⟩
  · rw [hT]
    exact C.add_pos_smul_mem_interior hz u.2.1 (hh z hz hz₀)
  · intro he
    exact hz₀ (hinj (he.trans T.map_zero.symm))

/-- The competing metric is uniformly small at small Hilbert lengths,
without any prior continuity assumption on the competing distance. -/
theorem InteriorRayMetric.uniformly_small_of_hilbert_small [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric)
    (hd : d.HasStrictContractions) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : C.InteriorRayPoint, x.hilbert y < δ → d.dist x y < ε := by
  by_cases h : ∃ a b : C.InteriorRayPoint, 0 < a.hilbert b
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨T, hTi, hT⟩ := exists_injective_strictlyPositiveRayMap hC a
    obtain ⟨q, hq₀, hq₁, hq⟩ := hd T hT
    let f := interiorRayMap T hT
    have hnonprop (n : ℕ) : 0 < (f^[n] a).hilbert (f^[n] b) := by
      refine ((f^[n] a).hilbert_nonneg hC (f^[n] b)).lt_of_ne' ?_
      intro hz
      obtain ⟨r, hr, he⟩ := ((f^[n] a).hilbert_eq_zero_iff hC (f^[n] b)).1 hz
      have H (k : ℕ) : ∀ x y : C.InteriorRayPoint,
          ((f^[k] x : C.InteriorRayPoint) : E) = r • ((f^[k] y : C.InteriorRayPoint) : E) →
          (x : E) = r • (y : E) := by
        intro x y hk
        induction k with
        | zero => exact hk
        | succ n ih =>
          apply ih
          rw [iterate_succ_apply', iterate_succ_apply'] at hk
          apply hTi
          simpa only [f, interiorRayMap, map_smul] using hk
      exact hab.ne' ((a.hilbert_eq_zero_iff hC b).2 ⟨r, hr, H n a b he⟩)
    have hiter (n : ℕ) : d.dist (f^[n] a) (f^[n] b) ≤ q ^ n * d.dist a b := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', pow_succ']
        exact (hq _ _).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ih hq₀)
    have hlim : Tendsto (fun n : ℕ => q ^ n * d.dist a b) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (d.dist a b)
    obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
    refine ⟨(f^[n] a).hilbert (f^[n] b), hnonprop n, fun x y hxy => ?_⟩
    exact (d.dist_lt_of_hilbert_lt hC hd hxy).trans ((hiter n).trans_lt hn)
  · refine ⟨1, zero_lt_one, fun x y _ => ?_⟩
    have hz : x.hilbert y = 0 := le_antisymm
      (le_of_not_gt (fun hx => h ⟨x, y, hx⟩)) (x.hilbert_nonneg hC y)
    rw [(d.eq_zero_iff _ _).2 ((x.hilbert_eq_zero_iff hC y).1 hz)]
    exact hε

/-- Weak ordering of Hilbert lengths implies weak ordering for every
competing projective metric contracting the strictly positive maps. -/
theorem InteriorRayMetric.dist_le_of_hilbert_le [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric)
    (hd : d.HasStrictContractions) {x y u v : C.InteriorRayPoint}
    (hle : x.hilbert y ≤ u.hilbert v) : d.dist x y ≤ d.dist u v := by
  rcases hle.lt_or_eq with hl | he
  · exact (d.dist_lt_of_hilbert_lt hC hd hl).le
  · by_contra hnot
    have hε : 0 < d.dist x y - d.dist u v := sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨δ, hδ, hsmall⟩ := d.uniformly_small_of_hilbert_small hC hd hε
    have hpos : 0 < x.hilbert y := by
      refine (x.hilbert_nonneg hC y).lt_of_ne' ?_
      intro hz
      have hzero := (d.eq_zero_iff _ _).2 ((x.hilbert_eq_zero_iff hC y).1 hz)
      apply hnot
      rw [hzero]
      exact d.nonneg u v
    let s := min (x.hilbert y / 2) (δ / 2)
    have hs : 0 < s := lt_min (by linarith) (by linarith)
    have hs₁ : s < x.hilbert y := (min_le_left _ _).trans_lt (by linarith)
    have hs₂ : s < δ := (min_le_right _ _).trans_lt (by linarith)
    have hr : 0 < x.hilbert y - s := sub_pos.mpr hs₁
    have hr' : x.hilbert y - s < x.hilbert y := sub_lt_self _ hs
    obtain ⟨t, _, hz, hzy, hxz⟩ := exists_mem_interior_projectiveSegment_at_distance hC
      x.2.1 y.2.1 x.2.2 y.2.2 hr hr'
    let z : C.InteriorRayPoint := ⟨(x : E) + t • (y : E), hz,
      interior_ne_zero_of_rayPoint hC x hz⟩
    have h₁ : z.hilbert y < u.hilbert v := by
      change z.hilbert y = x.hilbert y - s at hzy
      rw [hzy, ← he]
      exact hr'
    have h₂ : x.hilbert z < δ := by
      change x.hilbert z = x.hilbert y - (x.hilbert y - s) at hxz
      linarith only [hxz, hs₂]
    have ha := hsmall x z h₂
    have hb := d.dist_lt_of_hilbert_lt hC hd h₁
    linarith only [ha, hb, d.triangle x z y]

/-- Every competing contractive projective metric is constant on the
fibers of the finite Hilbert distance. -/
theorem InteriorRayMetric.dist_eq_of_hilbert_eq [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric)
    (hd : d.HasStrictContractions) {x y u v : C.InteriorRayPoint}
    (h : x.hilbert y = u.hilbert v) : d.dist x y = d.dist u v :=
  le_antisymm (d.dist_le_of_hilbert_le hC hd h.le) (d.dist_le_of_hilbert_le hC hd h.ge)

/-- If two interior rays have positive Hilbert distance, every
nonnegative real number occurs as a Hilbert length. -/
theorem InteriorRayPoint.exists_hilbert_eq_of_positive
    (hC : (C : ConvexCone ℝ E).Salient) (x y : C.InteriorRayPoint)
    (hxy : 0 < x.hilbert y) (d : ℝ) (hd : 0 ≤ d) :
    ∃ a b : C.InteriorRayPoint, a.hilbert b = d := by
  rcases hd.lt_or_eq with hd | hd
  swap
  · exact ⟨x, x, hd ▸ (x.hilbert_eq_zero_iff hC x).2 ⟨1, zero_lt_one, by simp⟩⟩
  let m := C.lowerRatio (x : E) y
  let n := C.lowerRatio (y : E) x
  let M := n⁻¹
  have hx := interior_subset x.2.1
  have hy := interior_subset y.2.1
  have hm : 0 < m := lowerRatio_pos_of_mem_interior hC x.2.1 hy y.2.2
  have hn : 0 < n := lowerRatio_pos_of_mem_interior hC y.2.1 hx x.2.2
  have hmn : m * n < 1 := by
    by_contra! h
    have hlog := Real.log_nonneg h
    change 0 < -Real.log (m * n) at hxy
    linarith only [hxy, hlog]
  have hmM : m < M := by
    change m < n⁻¹
    rw [← one_div, lt_div_iff₀ hn]
    exact hmn
  have hleast := inv_lowerRatio_isLeast_upperScale_of_salient hC hx hy x.2.2 hn
  let w : E := (x : E) - m • (y : E)
  have hw : w ∈ C := (lowerRatio_mem_of_salient hC hx hy y.2.2).2
  have hwm : C.lowerRatio w y = 0 := by
    apply le_antisymm _ (lowerRatio_mem_of_salient hC hw hy y.2.2).1
    change sSup {r : ℝ | 0 ≤ r ∧ w - r • (y : E) ∈ C} ≤ 0
    apply csSup_le
    · exact ⟨0, le_rfl, by simpa only [zero_smul, sub_zero] using hw⟩
    rintro r ⟨hr, hwr⟩
    have h := le_csSup (lowerRatio_bddAbove_of_salient hC hy y.2.2)
      (a := m + r) ⟨add_nonneg hm.le hr, by
        rw [add_smul, ← sub_sub]
        exact hwr⟩
    change m + r ≤ m at h
    linarith only [h]
  let t := (M - m) / (Real.exp d - 1)
  have hden : 0 < Real.exp d - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)
  have ht : 0 < t := div_pos (sub_pos.mpr hmM) hden
  have hzi := C.add_pos_smul_mem_interior hw y.2.1 ht
  let z : C.InteriorRayPoint := ⟨w + t • (y : E), hzi, interior_ne_zero_of_rayPoint hC y hzi⟩
  have hzy : C.lowerRatio (z : E) y = t := by
    have h := lowerRatio_smul_add_smul_right_of_salient hC hw hy y.2.2 zero_lt_one ht.le
    simpa only [one_smul, hwm, mul_zero, zero_add] using h
  let U := t + (M - m)
  have hU : 0 < U := add_pos ht (sub_pos.mpr hmM)
  have hupper : IsLeast {r : ℝ | 0 < r ∧ r • (y : E) - (z : E) ∈ C} U := by
    refine ⟨⟨hU, ?_⟩, ?_⟩
    · have heq : U • (y : E) - (z : E) = M • (y : E) - (x : E) := by
        change (t + (M - m)) • (y : E) - ((x : E) - m • (y : E) + t • (y : E)) = _
        rw [add_smul, sub_smul]
        abel
      rw [heq]
      exact hleast.1.2
    · rintro r ⟨_, hr⟩
      have hr' : (r + m - t) • (y : E) - (x : E) ∈ C := by
        have heq : (r + m - t) • (y : E) - (x : E) = r • (y : E) - (z : E) := by
          change _ = r • (y : E) - ((x : E) - m • (y : E) + t • (y : E))
          rw [sub_smul, add_smul]
          abel
        exact heq ▸ hr
      obtain ⟨f, hf, hfy⟩ := exists_positive_functional_of_salient hC hy y.2.2
      have h₁ := hf _ hw
      have h₂ := hf _ hr'
      change 0 ≤ f ((x : E) - m • (y : E)) at h₁
      rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at h₁ h₂
      have hs : 0 < r + m - t :=
        pos_of_mul_pos_left ((mul_pos hm hfy).trans_le (h₁.trans h₂)) hfy.le
      have hle := hleast.2 ⟨hs, hr'⟩
      change M ≤ r + m - t at hle
      change t + (M - m) ≤ r
      linarith only [hle]
  have hyz := lowerRatio_pos_of_mem_interior hC y.2.1 (interior_subset z.2.1) z.2.2
  have hUeq : (C.lowerRatio (y : E) z)⁻¹ = U :=
    (inv_lowerRatio_isLeast_upperScale_of_salient hC (interior_subset z.2.1) hy z.2.2
      hyz).unique hupper
  have hUform : U / t = Real.exp d := by
    apply (div_eq_iff ht.ne').2
    have hmul : t * (Real.exp d - 1) = M - m := div_mul_cancel₀ _ hden.ne'
    dsimp only [U]
    linarith only [show t * Real.exp d - t = M - m by simpa only [mul_sub, mul_one] using hmul,
      mul_comm (Real.exp d) t]
  refine ⟨z, y, ?_⟩
  change -Real.log (C.lowerRatio (z : E) y * C.lowerRatio (y : E) z) = d
  rw [hzy, ← Real.log_inv, mul_inv_rev, hUeq, ← div_eq_mul_inv, hUform, Real.log_exp]

/-- A competing finite projective metric contracting every strictly
positive map is a continuous, strictly increasing, subadditive
function of Hilbert distance. -/
theorem InteriorRayMetric.exists_continuous_strictMono_representation [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric) (hd : d.HasStrictContractions) :
    ∃ f : ℝ≥0 → ℝ≥0, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧
      (∀ r s, f (r + s) ≤ f r + f s) ∧
      ∀ x y, (f ⟨x.hilbert y, x.hilbert_nonneg hC y⟩ : ℝ) = d.dist x y := by
  classical
  by_cases h : ∃ a b : C.InteriorRayPoint, 0 < a.hilbert b
  swap
  · refine ⟨id, continuous_id, strictMono_id, rfl, fun _ _ => le_rfl, fun x y => ?_⟩
    have hz : x.hilbert y = 0 := le_antisymm
      (le_of_not_gt (fun hx => h ⟨x, y, hx⟩)) (x.hilbert_nonneg hC y)
    exact hz.trans ((d.eq_zero_iff _ _).2 ((x.hilbert_eq_zero_iff hC y).1 hz)).symm
  obtain ⟨a, b, hab⟩ := h
  choose L R hL using fun r : ℝ≥0 =>
    a.exists_hilbert_eq_of_positive hC b hab (r : ℝ) r.coe_nonneg
  let f (r : ℝ≥0) : ℝ≥0 := ⟨d.dist (L r) (R r), d.nonneg _ _⟩
  have hrepr (x y : C.InteriorRayPoint) (r : ℝ≥0) (hr : x.hilbert y = (r : ℝ)) :
      (f r : ℝ) = d.dist x y :=
    d.dist_eq_of_hilbert_eq hC hd ((hL r).trans hr.symm)
  have hf₀ : f 0 = 0 := by
    apply NNReal.eq
    exact (d.eq_zero_iff _ _).2 (((L 0).hilbert_eq_zero_iff hC (R 0)).1 (hL 0))
  have hfmono : StrictMono f := by
    intro r s hrs
    change d.dist (L r) (R r) < d.dist (L s) (R s)
    apply d.dist_lt_of_hilbert_lt hC hd
    rwa [hL, hL]
  have hsub (r s : ℝ≥0) : f (r + s) ≤ f r + f s := by
    by_cases hr : r = 0
    · simp [hr, hf₀]
    by_cases hs : s = 0
    · simp [hs, hf₀]
    let x := L (r + s)
    let y := R (r + s)
    have hxy : x.hilbert y = (r : ℝ) + (s : ℝ) := hL (r + s)
    have hrpos : 0 < (r : ℝ) := (zero_lt_iff.mpr hr : 0 < r)
    have hspos : 0 < (s : ℝ) := (zero_lt_iff.mpr hs : 0 < s)
    have hlt : (s : ℝ) < x.hilbert y := by linarith only [hrpos, hxy]
    obtain ⟨t, _, hzi, hzy, hxz⟩ := exists_mem_interior_projectiveSegment_at_distance hC
      x.2.1 y.2.1 x.2.2 y.2.2 hspos hlt
    let z : C.InteriorRayPoint := ⟨(x : E) + t • (y : E), hzi,
      interior_ne_zero_of_rayPoint hC x hzi⟩
    have hz : x.hilbert z = (r : ℝ) := by
      change x.hilbert z = x.hilbert y - (s : ℝ) at hxz
      linarith only [hxz, hxy]
    change d.dist x y ≤ (f r : ℝ) + (f s : ℝ)
    rw [hrepr x z r hz, hrepr z y s hzy]
    exact d.triangle x z y
  have hc : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro r ε hε
    obtain ⟨δ, hδ, hsmall⟩ := d.uniformly_small_of_hilbert_small hC hd hε
    have hsmall' (t : ℝ≥0) (ht : (t : ℝ) < δ) : (f t : ℝ) < ε :=
      hsmall (L t) (R t) ((hL t).trans_lt ht)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hnear (u v : ℝ≥0) (huv : u ≤ v) (hclose : Dist.dist v u < δ) :
        Dist.dist (f v) (f u) < ε := by
      have huv' : (u : ℝ) ≤ (v : ℝ) := huv
      have hts : (↑(v - u) : ℝ) < δ := by
        rw [NNReal.coe_sub huv]
        simpa only [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv')] using hclose
      have hle := hsub u (v - u)
      rw [add_tsub_cancel_of_le huv] at hle
      have hmono := hfmono.monotone huv
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (f u : ℝ) ≤ (f v : ℝ) from hmono))]
      have hf := hsmall' (v - u) hts
      change (f v : ℝ) ≤ (f u : ℝ) + (f (v - u) : ℝ) at hle
      linarith only [hle, hf]
    rcases le_total r s with h | h
    · exact hnear r s h hs
    · rw [dist_comm]
      exact hnear s r h (by rwa [dist_comm])
  exact ⟨f, hc, hfmono, hf₀, hsub, fun x y =>
    hrepr x y ⟨x.hilbert y, x.hilbert_nonneg hC y⟩ rfl⟩

end ProperCone
