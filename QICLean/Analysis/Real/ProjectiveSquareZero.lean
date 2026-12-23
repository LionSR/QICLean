/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Order.ProjectiveDiameterCounterexample
public import QICLean.Analysis.Real.ProjectiveDiameterConventions
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry

/-!
# Interior diameter zero for a nonzero square-zero map

The quadrant map `(x,y) ↦ (y,0)` collapses all interior images to
one ray, but kills one nonzero boundary ray. This separates the
interior-pair and all-nonzero-input conventions for projective diameter.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace ProjectiveDiameterCounterexample

private theorem quadrant_salient : (quadrant : ConvexCone ℝ (ℝ × ℝ)).Salient := by
  intro x hx hx₀ hnx
  apply hx₀
  have hp := (mem_quadrant x).1 hx
  have hn := (mem_quadrant (-x)).1 hnx
  exact Prod.ext (le_antisymm (neg_nonneg.mp hn.1) hp.1)
    (le_antisymm (neg_nonneg.mp hn.2) hp.2)

/-- The positive map that sends the second coordinate to the first axis. -/
def squareZeroMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.2, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The nonzero square-zero quadrant map is positive and has interior
projective diameter zero. -/
theorem squareZeroMap_interior_diameter :
    (∀ x ∈ quadrant, squareZeroMap x ∈ quadrant) ∧ squareZeroMap ≠ 0 ∧
      squareZeroMap.comp squareZeroMap = 0 ∧
      quadrant.projectiveDiameter quadrant squareZeroMap = 0 := by
  have hpos (x : ℝ × ℝ) (hx : x ∈ quadrant) : squareZeroMap x ∈ quadrant :=
    ⟨((mem_quadrant x).1 hx).2, le_rfl⟩
  have hne : squareZeroMap ≠ 0 := by
    intro h
    have hh := congrArg Prod.fst (DFunLike.congr_fun h ((0, 1) : ℝ × ℝ))
    norm_num [squareZeroMap] at hh
  refine ⟨hpos, hne, LinearMap.ext (fun x ↦ rfl), le_antisymm ?_ bot_le⟩
  refine iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
  have hx₀ : squareZeroMap x ≠ 0 :=
    ProperCone.map_ne_zero_of_mem_interior quadrant_salient hne hpos hx
  have hy₀ : squareZeroMap y ≠ 0 :=
    ProperCone.map_ne_zero_of_mem_interior quadrant_salient hne hpos hy
  have coord_pos (z : ℝ × ℝ) (hz : z ∈ quadrant) (hn : squareZeroMap z ≠ 0) :
      0 < z.2 := by
    by_contra! h
    exact hn (Prod.ext (le_antisymm h ((mem_quadrant z).1 hz).2) rfl)
  have hxp := coord_pos x (interior_subset hx) hx₀
  have hyp := coord_pos y (interior_subset hy) hy₀
  exact ((ProperCone.projectiveEDist_eq_zero_iff_exists_pos_smul
    quadrant_salient (hpos x (interior_subset hx)) (hpos y (interior_subset hy)) hx₀ hy₀).2
    ⟨x.2 / y.2, div_pos hxp hyp, by
      ext
      · change x.2 = x.2 / y.2 * y.2
        rw [div_mul_cancel₀ _ hyp.ne']
      · change (0 : ℝ) = (x.2 / y.2) * 0
        rw [mul_zero]⟩).le

/-- Taking the supremum over all nonzero inputs instead gives infinite
diameter for the same map, because one nonzero input has zero image. -/
theorem squareZeroMap_all_nonzero_diameter :
    quadrant.projectiveDiameterNonzeroInputs quadrant squareZeroMap = ⊤ := by
  have hd : quadrant.projectiveEDist (squareZeroMap (1, 0)) (squareZeroMap (0, 1)) = ⊤ := by
    change quadrant.projectiveEDist 0 (1, 0) = ⊤
    exact ProperCone.projectiveEDist_zero_left _ (by simp)
  apply top_unique
  rw [← hd]
  exact ProperCone.projectiveEDist_map_le_diameter_nonzero_inputs
    (show (1, 0) ∈ quadrant from ⟨by norm_num, le_rfl⟩) (by simp)
    (show (0, 1) ∈ quadrant from ⟨le_rfl, by norm_num⟩) (by simp)

end ProjectiveDiameterCounterexample
