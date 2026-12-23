/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Real.ProjectiveMixtures

/-!
# Closure and Hilbert projective diameter

With both vectors nonzero, a finite distance bound passes to limits.
Compactify the sandwich scale using \(t=a/(1+a)\): at \(t=0\) the
first vector would be zero, and at \(t=1\) the second would be zero.
This yields the closure law of Eveson–Nussbaum, Proposition 2.9(d),
in the normed-space setting. The source takes comparable pairs in a
Hausdorff topological vector space; this result instead takes every
nonzero pair in a normed closed salient cone, assigning infinite distance
to incomparable pairs. It includes a counterexample for the all-pair
diameter if closure adds the origin.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

private def closedSandwichPairs (C : ProperCone ℝ E) (r : ℝ) : Set (E × E) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1,
    (1 - t) • p.1 - t • p.2 ∈ C ∧ (r * t) • p.2 - (1 - t) • p.1 ∈ C}

private theorem isClosed_closedSandwichPairs (C : ProperCone ℝ E) (r : ℝ) :
    IsClosed (closedSandwichPairs C r) := by
  let I := Icc (0 : ℝ) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let lo (q : (E × E) × I) := (1 - q.2.val) • q.1.1 - q.2.val • q.1.2
  let hi (q : (E × E) × I) := (r * q.2.val) • q.1.2 - (1 - q.2.val) • q.1.1
  have hlo : Continuous lo := by dsimp [lo]; fun_prop
  have hhi : Continuous hi := by dsimp [hi]; fun_prop
  have hc : IsClosed (lo ⁻¹' (C : Set E) ∩ hi ⁻¹' (C : Set E)) :=
    (C.isClosed.preimage hlo).inter (C.isClosed.preimage hhi)
  have he : Prod.fst '' (lo ⁻¹' (C : Set E) ∩ hi ⁻¹' (C : Set E)) =
      closedSandwichPairs C r := by
    ext p
    constructor
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨t.val, t.prop, ht⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨(p, ⟨t, ht⟩), h, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hc

private theorem mem_closedSandwichPairs_iff
    (hs : (C : ConvexCone ℝ E).Salient) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {R : ℝ≥0∞} (hR : R ≠ ⊤) :
    (x, y) ∈ closedSandwichPairs C (Real.exp R.toReal) ↔ C.projectiveEDist x y ≤ R := by
  constructor
  · rintro ⟨t, ht, hlo, hhi⟩
    have ht₀ : t ≠ 0 := by
      intro hz
      subst t
      simp only [mul_zero, zero_smul, sub_zero, one_smul, zero_sub] at hhi
      exact hs _ hx hx₀ hhi
    have ht₁ : t ≠ 1 := by
      intro hz
      subst t
      simp only [sub_self, zero_smul, one_smul, zero_sub] at hlo
      exact hs _ hy hy₀ hlo
    have htpos : 0 < t := lt_of_le_of_ne ht.1 ht₀.symm
    have htlt : t < 1 := lt_of_le_of_ne ht.2 ht₁
    have hd : 0 < 1 - t := sub_pos.mpr htlt
    let a := t / (1 - t)
    have hcoef : (1 - t)⁻¹ * t = a := by dsimp [a]; rw [div_eq_mul_inv, mul_comm]
    have hcoef' : (1 - t)⁻¹ * (Real.exp R.toReal * t) = Real.exp R.toReal * a := by
      rw [mul_left_comm, hcoef]
    have hL : x - a • y ∈ C := by
      simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, hcoef] using
        C.smul_mem hlo (inv_nonneg.mpr hd.le)
    have hU : (Real.exp R.toReal * a) • y - x ∈ C := by
      simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, hcoef'] using
        C.smul_mem hhi (inv_nonneg.mpr hd.le)
    exact projectiveEDist_le_of_exp_sandwich hs hx hy hx₀ hy₀ (div_pos htpos hd) hL hU
  · intro h
    obtain ⟨a, ha, hlo, hhi⟩ := exists_projective_sandwich_of_distance_le hs hx hy hx₀ hy₀ hR h
    let t := a / (1 + a)
    have hd : 0 < 1 + a := by linarith
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha.le hd.le, (div_le_one hd).2 (by linarith)⟩
    have he : 1 - t = (1 + a)⁻¹ := by
      dsimp [t]
      field_simp
      ring
    have ht' : (1 + a)⁻¹ * a = t := by dsimp [t]; rw [div_eq_mul_inv, mul_comm]
    have hte : (1 + a)⁻¹ * (Real.exp R.toReal * a) = Real.exp R.toReal * t := by
      rw [mul_left_comm, ht']
    refine ⟨t, ht, ?_, ?_⟩
    · rw [he]
      simpa only [smul_sub, smul_smul, ht'] using C.smul_mem hlo (inv_nonneg.mpr hd.le)
    · rw [he]
      simpa only [smul_sub, smul_smul, hte] using C.smul_mem hhi (inv_nonneg.mpr hd.le)

/-- Extended Hilbert distance is jointly lower semicontinuous on the
subspace of pairs of nonzero cone points, including at incomparable pairs. -/
theorem lowerSemicontinuous_projectiveEDist_nonzero
    (hs : (C : ConvexCone ℝ E).Salient) :
    LowerSemicontinuous
      (fun p : {x : E // x ∈ C ∧ x ≠ 0} × {y : E // y ∈ C ∧ y ≠ 0} =>
        C.projectiveEDist p.1.val p.2.val) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro R
  by_cases hR : R = ⊤
  · subst R
    simp
  let F (p : {x : E // x ∈ C ∧ x ≠ 0} × {y : E // y ∈ C ∧ y ≠ 0}) :
      E × E := (p.1.val, p.2.val)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have he : F ⁻¹' closedSandwichPairs C (Real.exp R.toReal) =
      {p | C.projectiveEDist p.1.val p.2.val ≤ R} := by
    ext p
    exact mem_closedSandwichPairs_iff hs p.1.prop.1 p.2.prop.1 p.1.prop.2 p.2.prop.2 hR
  change IsClosed
    {p : {x : E // x ∈ C ∧ x ≠ 0} × {y : E // y ∈ C ∧ y ≠ 0} |
      C.projectiveEDist p.1.val p.2.val ≤ R}
  rw [← he]
  exact (isClosed_closedSandwichPairs C _).preimage hF

/-- A common projective bound on two families of nonzero cone points
still holds between any nonzero points in their respective closures. -/
theorem projectiveEDist_le_of_mem_closure
    (hs : (C : ConvexCone ℝ E).Salient) {S T : Set E}
    (hS : S ⊆ C) (hT : T ⊆ C) (hS₀ : (0 : E) ∉ S) (hT₀ : (0 : E) ∉ T)
    {R : ℝ≥0∞} (h : ∀ x ∈ S, ∀ y ∈ T, C.projectiveEDist x y ≤ R)
    {x y : E} (hx : x ∈ closure S) (hy : y ∈ closure T) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    C.projectiveEDist x y ≤ R := by
  by_cases hR : R = ⊤
  · rw [hR]
    exact le_top
  have hsub : S ×ˢ T ⊆ closedSandwichPairs C (Real.exp R.toReal) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact (mem_closedSandwichPairs_iff hs (hS ha) (hT hb)
      (fun hz => hS₀ (hz ▸ ha)) (fun hz => hT₀ (hz ▸ hb)) hR).2 (h a ha b hb)
  have hc : (x, y) ∈ closure (S ×ˢ T) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  exact (mem_closedSandwichPairs_iff hs (closure_minimal hS C.isClosed hx)
    (closure_minimal hT C.isClosed hy) hx₀ hy₀ hR).1
    (closure_minimal hsub (isClosed_closedSandwichPairs C _) hc)

omit [NormedSpace ℝ E] in
private theorem mem_closure_diff_zero {S : Set E} {x : E}
    (hx : x ∈ closure S) (hx₀ : x ≠ 0) : x ∈ closure (S \ {0}) := by
  have hS : S ⊆ (S \ {0}) ∪ {0} := by
    intro z hz
    by_cases hz₀ : z = 0
    · exact Or.inr hz₀
    · exact Or.inl ⟨hz, hz₀⟩
  have h := closure_mono hS hx
  rw [closure_union, closure_singleton] at h
  exact h.resolve_right hx₀

/-- Closing a set of cone points leaves unchanged its diameter over
nonzero pairs. Zero is removed on both sides: if it appears only in
the closure, distances from it to nonzero points would be infinite. -/
theorem iSup_projectiveEDist_closure_diff_zero
    (hs : (C : ConvexCone ℝ E).Salient) (S : Set E) (hS : S ⊆ C) :
    (⨆ x : ↥(closure S \ {0}), ⨆ y : ↥(closure S \ {0}), C.projectiveEDist x.val y.val) =
      ⨆ x : ↥(S \ {0}), ⨆ y : ↥(S \ {0}), C.projectiveEDist x.val y.val := by
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx, hx₀⟩ => iSup_le fun ⟨y, hy, hy₀⟩ => ?_
    have hS₀ : (0 : E) ∉ S \ {0} := fun h => h.2 rfl
    have hSd : S \ {0} ⊆ C := fun _ h => hS h.1
    refine projectiveEDist_le_of_mem_closure hs hSd hSd
      hS₀ hS₀ (fun a ha b hb => ?_) (mem_closure_diff_zero hx hx₀)
      (mem_closure_diff_zero hy hy₀) hx₀ hy₀
    exact le_iSup_of_le (⟨a, ha⟩ : ↥(S \ {0})) (le_iSup_of_le (⟨b, hb⟩ : ↥(S \ {0})) le_rfl)
  · refine iSup_le fun x => iSup_le fun y => ?_
    exact le_iSup_of_le (⟨x.val, subset_closure x.prop.1, x.prop.2⟩ : ↥(closure S \ {0}))
      (le_iSup_of_le (⟨y.val, subset_closure y.prop.1, y.prop.2⟩ : ↥(closure S \ {0})) le_rfl)

/-- The nonzero part of the closed convex hull has the extended projective
diameter over the nonzero part of the original set of cone points. -/
theorem iSup_projectiveEDist_closedConvexHull_diff_zero
    (hs : (C : ConvexCone ℝ E).Salient) (S : Set E) (hS : S ⊆ C) :
    (⨆ x : ↥(closure (convexHull ℝ S) \ {0}), ⨆ y : ↥(closure (convexHull ℝ S) \ {0}),
      C.projectiveEDist x.val y.val) =
      ⨆ x : ↥(S \ {0}), ⨆ y : ↥(S \ {0}), C.projectiveEDist x.val y.val := by
  let H := convexHull ℝ S
  have hH : H ⊆ C := convexHull_min hS C.convex
  change (⨆ x : ↥(closure H \ {0}), ⨆ y : ↥(closure H \ {0}), _) = _
  rw [iSup_projectiveEDist_closure_diff_zero hs H hH]
  exact iSup_projectiveEDist_convexHull_diff_zero hs S hS

/-- Taking closure need not preserve the all-pair diameter: adding zero
to a nonzero positive ray changes the diameter from zero to infinity. -/
theorem exists_projective_diameter_closure_eq_top
    (hs : (C : ConvexCone ℝ E).Salient) {x : E} (hx : x ∈ C) (hx₀ : x ≠ 0) :
    ∃ S : Set E, S ⊆ C ∧ (0 : E) ∉ S ∧
      (⨆ u : S, ⨆ v : S, C.projectiveEDist u.val v.val) = 0 ∧
      (⨆ u : closure S, ⨆ v : closure S, C.projectiveEDist u.val v.val) = ⊤ := by
  let f (t : ℝ) := t • x
  let S := f '' Ioi (0 : ℝ)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact C.smul_mem hx ht.le
  · rintro ⟨t, ht, h⟩
    exact smul_ne_zero ht.ne' hx₀ h
  · apply bot_unique
    refine iSup_le fun ⟨u, hu⟩ => iSup_le fun ⟨v, hv⟩ => ?_
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    change C.projectiveEDist (a • x) (b • x) ≤ 0
    rw [projectiveEDist_pos_smul_pos_smul hs hx hx hx₀ hx₀ ha hb, projectiveEDist_self hs hx]
  · have hf : Continuous f := continuous_id.smul continuous_const
    have h₀ : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact le_rfl (a := (0 : ℝ))
    have hz : (0 : E) ∈ closure S :=
      image_closure_subset_closure_image hf ⟨0, h₀, zero_smul ℝ x⟩
    have hX : x ∈ closure S := subset_closure ⟨1, (show (0 : ℝ) < 1 from zero_lt_one), one_smul ℝ x⟩
    apply top_unique
    rw [← C.projectiveEDist_zero_left hx₀]
    exact le_iSup_of_le (⟨0, hz⟩ : closure S) (le_iSup_of_le (⟨x, hX⟩ : closure S) le_rfl)

end ProperCone
