/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Hull
public import QICLean.Init.EmptyIndex
import QICLean.Analysis.Convexity.ConvexHullCompact
import QICLean.Analysis.Norm.FrobeniusHilbert

/-!
# Simultaneous unitary symmetrization

A compact multiplicatively closed set of symmetries has an exact finite
average on any finite list of operators. Minimize the sum of squared
Hilbert--Schmidt norms in the convex hull of the **joint** orbit.
Uniqueness forces the minimizer to be fixed by every symmetry. The
symmetries need not commute and no measure on the group is required.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

private noncomputable def cost (Y : ι → Matrix n n ℂ) : ℝ :=
  ∑ i, frobeniusNormSq (Y i)

omit [DecidableEq n] in
private theorem midpoint_cost (Y Z : ι → Matrix n n ℂ) :
    4 * cost ((1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Z) + cost (Y - Z) =
      2 * (cost Y + cost Z) := by
  rw [← smul_add]
  unfold cost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := parallelogram_law_with_norm ℂ (frobeniusEquivEuclidean n n (Y i))
    (frobeniusEquivEuclidean n n (Z i))
  rw [← map_add, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, frobeniusNormSq, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

omit [DecidableEq n] in
private theorem unique_minimum {C : Set (ι → Matrix n n ℂ)} (hc : Convex ℝ C)
    {Y Z : ι → Matrix n n ℂ} (hy : Y ∈ C) (hz : Z ∈ C) (h : IsMinOn cost C Y)
    (he : cost Z = cost Y) : Y = Z := by
  have hm : cost Y ≤ cost ((1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Z) :=
    h (hc hy hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  have h0 : cost (Y - Z) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ frobeniusNormSq_nonneg _)
    linarith [midpoint_cost Y Z]
  unfold cost at h0
  have he' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ frobeniusNormSq_nonneg _).mp h0
  funext i
  simpa [frobeniusNormSq, sub_eq_zero] using he' i (Finset.mem_univ i)

private noncomputable def orbitMap (U : unitaryGroup n ℂ) :
    (ι → Matrix n n ℂ) →ₗ[ℝ] (ι → Matrix n n ℂ) where
  toFun X i := U.val * X i * U.valᴴ
  map_add' X Y := by funext i; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by funext i; simp

omit [Fintype ι] in
private theorem orbitMap_mul (U V : unitaryGroup n ℂ) (X : ι → Matrix n n ℂ) :
    orbitMap U (orbitMap V X) = orbitMap (U * V) X := by
  funext i
  change U.val * (V.val * X i * V.valᴴ) * U.valᴴ =
    (U.val * V.val) * X i * (U.val * V.val)ᴴ
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem cost_orbitMap (U : unitaryGroup n ℂ) (X : ι → Matrix n n ℂ) :
    cost (orbitMap U X) = cost X := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (frobeniusNormSq_mul_unitary _ U.valᴴ (Unitary.star_mem U.property)).trans
    (frobeniusNormSq_unitary_mul _ _ U.property)

omit [Fintype ι] in
/-- A common convex combination of conjugations makes a whole family
invariant. Each coordinate of the output commutes with every symmetry. -/
theorem exists_fixed_unitary_orbit [Finite ι] {G : Set (unitaryGroup n ℂ)}
    (hG : IsCompact G) (hne : G.Nonempty) (hm : ∀ U ∈ G, ∀ V ∈ G, U * V ∈ G)
    (X : ι → Matrix n n ℂ) :
    ∃ Y ∈ convexHull ℝ ((fun U : unitaryGroup n ℂ ↦ fun i ↦ U.val * X i * U.valᴴ) '' G),
      ∀ U ∈ G, ∀ i, Commute (Y i) U.val := by
  let : Fintype ι := Fintype.ofFinite _
  let f := fun U : unitaryGroup n ℂ ↦ orbitMap U X
  let C := convexHull ℝ (f '' G)
  have hf : Continuous f := by
    exact continuous_pi fun i ↦
      (continuous_subtypeVal.mul_const (X i)).mul continuous_subtypeVal.star
  have hc : IsCompact C := (hG.image hf).convexHull
  have hn : C.Nonempty := (hne.image f).mono (subset_convexHull ℝ _)
  have hv : Convex ℝ C := convex_convexHull _ _
  have ht : Continuous (cost (n := n) (ι := ι)) := by
    unfold cost frobeniusNormSq
    fun_prop
  obtain ⟨Y, hy, hmin⟩ := hc.exists_isMinOn hn ht.continuousOn
  refine ⟨Y, hy, fun U hu i ↦ ?_⟩
  have hs : f '' G ⊆ orbitMap U ⁻¹' C := by
    rintro _ ⟨V, hv', rfl⟩
    change orbitMap U (orbitMap V X) ∈ C
    rw [orbitMap_mul]
    exact subset_convexHull ℝ _ ⟨U * V, hm U hu V hv', rfl⟩
  have hz : orbitMap U Y ∈ C := convexHull_min hs (hv.linear_preimage (orbitMap U)) hy
  have he := congrFun (unique_minimum hv hy hz hmin (cost_orbitMap U Y)) i
  change Y i = U.val * Y i * U.valᴴ at he
  change Y i * U.val = U.val * Y i
  exact (congrArg (· * U.val) he).trans
    (by rw [Matrix.mul_assoc _ U.valᴴ, show U.valᴴ * U.val = 1 from U.property.1,
      Matrix.mul_one])

end Matrix
