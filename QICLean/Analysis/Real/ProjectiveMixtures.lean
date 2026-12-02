/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import Mathlib.Analysis.Convex.Combination

/-!
# Hilbert diameter of positive mixtures

The projective diameter of nonzero cone points is unchanged when
convex combinations are added. This is the nonzero-generator case of
Eveson–Nussbaum (1995), Proposition 2.9(b), with noncomparable pairs
assigned infinite distance. Finite positive mixtures give the same diameter.
-/

open scoped BigOperators ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

/-- Finite projective balls about a nonzero cone point admit an order sandwich
whose upper scale is the lower scale multiplied by the exponential radius. -/
theorem exists_projective_sandwich_of_distance_le
    (hs : (C : ConvexCone ℝ E).Salient) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hxy : C.projectiveEDist x y ≤ R) :
    ∃ a : ℝ, 0 < a ∧ x - a • y ∈ C ∧ (Real.exp R.toReal * a) • y - x ∈ C := by
  obtain ⟨ha, hb⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1 (ne_top_of_le_ne_top hR hxy)
  let a := C.lowerRatio x y
  let b := C.lowerRatio y x
  change 0 < a at ha
  change 0 < b at hb
  have ha' : x - a • y ∈ C := (lowerRatio_mem_of_salient hs hx hy hy₀).2
  have hb' : y - b • x ∈ C := (lowerRatio_mem_of_salient hs hy hx hx₀).2
  have hd : -Real.log (a * b) ≤ R.toReal := by
    rw [projectiveEDist_eq_ofReal hx₀ hy₀ ha hb, ← ENNReal.ofReal_toReal hR] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hxy
  have he : (a * b)⁻¹ ≤ Real.exp R.toReal := by
    have H := Real.exp_le_exp.mpr hd
    rwa [Real.exp_neg, Real.exp_log (mul_pos ha hb)] at H
  have hab : b⁻¹ ≤ Real.exp R.toReal * a := by
    rw [mul_inv] at he
    calc
      b⁻¹ = (a⁻¹ * b⁻¹) * a := by rw [mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ Real.exp R.toReal * a := mul_le_mul_of_nonneg_right he ha.le
  have hU : b⁻¹ • y - x ∈ C := by
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] using
      C.smul_mem hb' (inv_nonneg.mpr hb.le)
  refine ⟨a, ha, ha', ?_⟩
  have H : b⁻¹ • y - x + (Real.exp R.toReal * a - b⁻¹) • y ∈ C :=
    C.add_mem hU (C.smul_mem hy (sub_nonneg.mpr hab))
  rw [show b⁻¹ • y - x + (Real.exp R.toReal * a - b⁻¹) • y =
      (Real.exp R.toReal * a) • y - x by rw [sub_smul]; abel] at H
  exact H

/-- An exponential order sandwich certifies membership in a finite projective
ball, even when both nonzero vectors are on the boundary of the cone. -/
theorem projectiveEDist_le_of_exp_sandwich
    (hs : (C : ConvexCone ℝ E).Salient) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {R : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hlo : x - a • y ∈ C) (hhi : (Real.exp R.toReal * a) • y - x ∈ C) :
    C.projectiveEDist x y ≤ R := by
  by_cases hR : R = ⊤
  · rw [hR]
    exact le_top
  let u := Real.exp R.toReal * a
  have hau : a ≤ u := le_mul_of_one_le_left ha.le (Real.one_le_exp ENNReal.toReal_nonneg)
  have hu := ha.trans_le hau
  change u • y - x ∈ C at hhi
  have ha' : 0 < C.lowerRatio x y :=
    ha.trans_le (le_csSup (lowerRatio_bddAbove_of_salient hs hy hy₀) ⟨ha.le, hlo⟩)
  have hrev : y - u⁻¹ • x ∈ C := by
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hu.ne', one_smul] using
      C.smul_mem hhi (inv_nonneg.mpr hu.le)
  have hb' : 0 < C.lowerRatio y x :=
    (inv_pos.mpr hu).trans_le
      (le_csSup (lowerRatio_bddAbove_of_salient hs hx hx₀) ⟨(inv_pos.mpr hu).le, hrev⟩)
  have hd := finiteProjectiveDistance_le_of_sandwich hs hx hy hx₀ hy₀ ha hau hlo hhi
  have hlog : Real.log (u / a) = R.toReal := by
    dsimp [u]
    rw [mul_div_cancel_right₀ _ ha.ne', Real.log_exp]
  rw [projectiveEDist_eq_ofReal hx₀ hy₀ ha' hb', ← ENNReal.ofReal_toReal hR]
  exact ENNReal.ofReal_le_ofReal (hd.trans hlog.le)

/-- A nonnegative mixture of nonzero cone points is a nonzero cone point
when at least one coefficient is positive and the cone is salient. -/
theorem sum_smul_mem_and_ne_zero {ι : Type*} [Fintype ι]
    (hs : (C : ConvexCone ℝ E).Salient) (x : ι → E) (w : ι → ℝ)
    (hx : ∀ i, x i ∈ C) (hx₀ : ∀ i, x i ≠ 0) (hw : ∀ i, 0 ≤ w i)
    (hw₀ : ∃ i, 0 < w i) :
    (∑ i, w i • x i) ∈ C ∧ (∑ i, w i • x i) ≠ 0 := by
  classical
  refine ⟨C.sum_mem (fun i _ => C.smul_mem (hx i) (hw i)), ?_⟩
  obtain ⟨j, hj⟩ := hw₀
  intro hz
  have hr : (∑ i ∈ Finset.univ.erase j, w i • x i) ∈ C :=
    C.sum_mem fun i _ => C.smul_mem (hx i) (hw i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hz
  have hn : (∑ i ∈ Finset.univ.erase j, w i • x i) = -(w j • x j) :=
    eq_neg_of_add_eq_zero_left hz
  rw [hn] at hr
  exact hs _ (C.smul_mem (hx j) hj.le) (smul_ne_zero hj.ne' (hx₀ j)) hr

/-- Finite nonnegative mixtures of nonzero points in one projective ball
stay in the ball, provided at least one coefficient is positive. -/
theorem projectiveEDist_sum_smul_le {ι : Type*} [Fintype ι]
    (hs : (C : ConvexCone ℝ E).Salient) (x : ι → E) (w : ι → ℝ)
    (hx : ∀ i, x i ∈ C) (hx₀ : ∀ i, x i ≠ 0) (hw : ∀ i, 0 ≤ w i)
    (hw₀ : ∃ i, 0 < w i) {y : E} (hy : y ∈ C) (hy₀ : y ≠ 0) {R : ℝ≥0∞}
    (h : ∀ i, C.projectiveEDist (x i) y ≤ R) :
    C.projectiveEDist (∑ i, w i • x i) y ≤ R := by
  classical
  by_cases hR : R = ⊤
  · rw [hR]
    exact le_top
  choose a ha hlo hhi using fun i =>
    exists_projective_sandwich_of_distance_le hs (hx i) hy (hx₀ i) hy₀ hR (h i)
  let A := ∑ i, w i * a i
  have hA : 0 < A := by
    obtain ⟨j, hj⟩ := hw₀
    exact (mul_pos hj (ha j)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (ha i).le) (Finset.mem_univ j))
  let X := ∑ i, w i • x i
  obtain ⟨hX, hX₀⟩ := sum_smul_mem_and_ne_zero hs x w hx hx₀ hw hw₀
  have hL : X - A • y ∈ C := by
    have hsum : (∑ i, w i • (x i - a i • y)) ∈ C :=
      C.sum_mem fun i _ => C.smul_mem (hlo i) (hw i)
    simpa only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, X, A] using hsum
  have hU : (Real.exp R.toReal * A) • y - X ∈ C := by
    have hsum : (∑ i, w i • ((Real.exp R.toReal * a i) • y - x i)) ∈ C :=
      C.sum_mem fun i _ => C.smul_mem (hhi i) (hw i)
    simpa only [smul_sub, Finset.sum_sub_distrib, smul_smul,
      mul_left_comm (w _) (Real.exp R.toReal), ← Finset.sum_smul, ← Finset.mul_sum, X, A] using hsum
  exact projectiveEDist_le_of_exp_sandwich hs hX hy hX₀ hy₀ hA hL hU

/-- Two nonzero positive mixtures cannot be farther apart than a bound on
all distances between their respective generators. -/
theorem projectiveEDist_sum_smul_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hs : (C : ConvexCone ℝ E).Salient)
    (x : ι → E) (w : ι → ℝ) (hx : ∀ i, x i ∈ C) (hx₀ : ∀ i, x i ≠ 0)
    (hw : ∀ i, 0 ≤ w i) (hw₀ : ∃ i, 0 < w i)
    (y : κ → E) (v : κ → ℝ) (hy : ∀ j, y j ∈ C) (hy₀ : ∀ j, y j ≠ 0)
    (hv : ∀ j, 0 ≤ v j) (hv₀ : ∃ j, 0 < v j)
    {R : ℝ≥0∞} (h : ∀ i j, C.projectiveEDist (x i) (y j) ≤ R) :
    C.projectiveEDist (∑ i, w i • x i) (∑ j, v j • y j) ≤ R := by
  obtain ⟨hY, hY₀⟩ := sum_smul_mem_and_ne_zero hs y v hy hy₀ hv hv₀
  refine projectiveEDist_sum_smul_le hs x w hx hx₀ hw hw₀ hY hY₀ fun i => ?_
  rw [projectiveEDist_comm]
  exact projectiveEDist_sum_smul_le hs y v hy hy₀ hv hv₀ (hx i) (hx₀ i)
    (fun j => by rw [projectiveEDist_comm]; exact h i j)

/-- The supremal Hilbert distance between nonzero positive mixtures is
the supremal distance between generators, including the infinite case. -/
theorem iSup_projectiveEDist_positive_mixtures {ι : Type*} [Fintype ι]
    (hs : (C : ConvexCone ℝ E).Salient) (x : ι → E)
    (hx : ∀ i, x i ∈ C) (hx₀ : ∀ i, x i ≠ 0) :
    (⨆ w : {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ ∃ i, 0 < w i},
      ⨆ v : {v : ι → ℝ // (∀ i, 0 ≤ v i) ∧ ∃ i, 0 < v i},
        C.projectiveEDist (∑ i, w.val i • x i) (∑ j, v.val j • x j)) =
      ⨆ i, ⨆ j, C.projectiveEDist (x i) (x j) := by
  classical
  apply le_antisymm
  · refine iSup_le fun w => iSup_le fun v => ?_
    exact projectiveEDist_sum_smul_sum_smul_le hs x w.val hx hx₀ w.prop.1 w.prop.2
      x v.val hx hx₀ v.prop.1 v.prop.2
      (fun i j => le_iSup_of_le i (le_iSup_of_le j le_rfl))
  · let e (i : ι) : {w : ι → ℝ // (∀ j, 0 ≤ w j) ∧ ∃ j, 0 < w j} :=
      ⟨fun j => if j = i then 1 else 0,
        fun j => by change 0 ≤ (if j = i then 1 else 0 : ℝ); split <;> norm_num,
        ⟨i, by simp⟩⟩
    have he (i : ι) : (∑ j, (e i).val j • x j) = x i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
      · simp
    refine iSup_le fun i => iSup_le fun j => ?_
    calc
      C.projectiveEDist (x i) (x j) =
          C.projectiveEDist (∑ k, (e i).val k • x k) (∑ k, (e j).val k • x k) := by
        rw [he, he]
      _ ≤ _ := by
        refine le_iSup_of_le (e i) ?_
        exact le_iSup (fun v : {v : ι → ℝ // (∀ k, 0 ≤ v k) ∧ ∃ k, 0 < v k} =>
          C.projectiveEDist (∑ k, (e i).val k • x k) (∑ k, v.val k • x k)) (e j)

private theorem exists_pos_of_sum_eq_one {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∑ i, w i = 1) : ∃ i, 0 < w i := by
  by_contra! h
  have hn : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
  linarith

/-- Taking the convex hull of a set of nonzero cone points does not change
its extended Hilbert projective diameter. No common support is required:
if two generators are incomparable, both diameters are infinite. -/
theorem iSup_projectiveEDist_convexHull (hs : (C : ConvexCone ℝ E).Salient)
    (S : Set E) (hS : S ⊆ C) (hS₀ : (0 : E) ∉ S) :
    (⨆ x : convexHull ℝ S, ⨆ y : convexHull ℝ S, C.projectiveEDist x.val y.val) =
      ⨆ x : S, ⨆ y : S, C.projectiveEDist x.val y.val := by
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx⟩ => iSup_le fun ⟨y, hy⟩ => ?_
    obtain ⟨ι, _, w, a, hw, hw₁, ha, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    obtain ⟨κ, _, v, b, hv, hv₁, hb, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    refine projectiveEDist_sum_smul_sum_smul_le hs a w (fun i => hS (ha i))
      (fun i he => hS₀ (he ▸ ha i)) hw (exists_pos_of_sum_eq_one w hw₁) b v
      (fun j => hS (hb j)) (fun j he => hS₀ (he ▸ hb j)) hv (exists_pos_of_sum_eq_one v hv₁) ?_
    intro i j
    exact le_iSup_of_le (⟨a i, ha i⟩ : S) (le_iSup_of_le (⟨b j, hb j⟩ : S) le_rfl)
  · refine iSup_le fun x => iSup_le fun y => ?_
    exact le_iSup_of_le (⟨x.val, subset_convexHull ℝ S x.prop⟩ : convexHull ℝ S)
      (le_iSup_of_le (⟨y.val, subset_convexHull ℝ S y.prop⟩ : convexHull ℝ S) le_rfl)

end ProperCone
