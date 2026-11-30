/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeMode

/-!
# A lower bound for the adjoint rooted-tree incidence map

The adjoint is the difference of an isometric inclusion and a scaled sum
over child fibers. Each fiber has at most the branching number of elements.

Source: Section 2 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

open scoped BigOperators Matrix

namespace ManyBody.HardCore.RootedTree

variable {b L : ℕ}

/-- Distinct edges have distinct child endpoints. -/
theorem child_injective : Function.Injective (child : Edge b L → Site b L) := by
  rintro ⟨d, w⟩ ⟨d', w'⟩ h
  obtain ⟨hd, hw⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl : d = d' := Fin.succ_injective _ hd
  exact congrArg (Sigma.mk d) (eq_of_heq hw)

private def lastLetter (e : Edge b L) : Fin b :=
  e.2 (Fin.last e.1.val)

/-- A parent and the last letter determine the edge. -/
private theorem eq_of_parent_eq_of_lastLetter_eq
    {e e' : Edge b L} (hp : parent e = parent e')
    (hl : lastLetter e = lastLetter e') : e = e' := by
  obtain ⟨d, w⟩ := e
  obtain ⟨d', w'⟩ := e'
  obtain ⟨hd, hw⟩ := Sigma.mk.inj_iff.mp hp
  obtain rfl : d = d' := Fin.castSucc_injective _ hd
  change w (Fin.last d.val) = w' (Fin.last d.val) at hl
  change HEq (Fin.init w) (Fin.init w') at hw
  have hw' : w = w' := by
    calc w = Fin.snoc (Fin.init w) (w (Fin.last d.val)) := (Fin.snoc_init_self w).symm
      _ = Fin.snoc (Fin.init w') (w' (Fin.last d.val)) := by rw [eq_of_heq hw, hl]
      _ = w' := Fin.snoc_init_self w'
  exact congrArg (Sigma.mk d) hw'

/-- Each set of children has at most one edge per letter. -/
theorem card_parent_fiber_le (v : Site b L) :
    (Finset.univ.filter (fun e : Edge b L ↦ parent e = v)).card ≤ b := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin b)).card :=
      Finset.card_le_card_of_injOn lastLetter (fun _ _ ↦ Finset.mem_univ _)
        (fun _ hx _ hy hxy ↦ eq_of_parent_eq_of_lastLetter_eq
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
    _ = b := by simp

private noncomputable def fibers (f : Edge b L → Site b L) (v : Site b L) :
    Finset (Edge b L) := by
  classical
  exact Finset.univ.filter (fun e ↦ f e = v)

private noncomputable def fiberSum (f : Edge b L → Site b L)
    (y : Edge b L → ℂ) (v : Site b L) : ℂ :=
  ∑ e ∈ fibers f v, y e

private theorem fiberSum_child_norm (y : Edge b L → ℂ) :
    ‖WithLp.toLp 2 (fiberSum child y)‖ = ‖WithLp.toLp 2 y‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_fiberwise Finset.univ child]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change ‖∑ e ∈ fibers child v, y e‖ ^ 2 = ∑ e ∈ fibers child v, ‖y e‖ ^ 2
  have hc : (fibers child v).card ≤ 1 :=
    Finset.card_le_one_iff.mpr fun hx hy ↦
      child_injective ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  by_cases hn : (fibers child v).Nonempty
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hn))
    simp [he]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

private theorem fiberSum_parent_norm_le (y : Edge b L → ℂ) :
    ‖WithLp.toLp 2 (fiberSum parent y)‖ ≤ Real.sqrt b * ‖WithLp.toLp 2 y‖ := by
  classical
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg b), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_fiberwise Finset.univ parent, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  change ‖∑ e ∈ fibers parent v, y e‖ ^ 2 ≤ (b : ℝ) * ∑ e ∈ fibers parent v, ‖y e‖ ^ 2
  calc
    _ ≤ (∑ e ∈ fibers parent v, ‖y e‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ ((fibers parent v).card : ℝ) * ∑ e ∈ fibers parent v, ‖y e‖ ^ 2 := by
      simpa using
        (Finset.sum_mul_sq_le_sq_mul_sq (fibers parent v) (fun _ ↦ (1 : ℝ)) fun e ↦ ‖y e‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_parent_fiber_le v)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem incidenceMatrix_adjoint_apply (a : ℝ) (y : Edge b L → ℂ) (v : Site b L) :
    (incidenceMatrix (a : ℂ))ᴴ.mulVec y v =
      fiberSum child y v - (a : ℂ) * fiberSum parent y v := by
  classical
  have hstar : star (a : ℂ) = (a : ℂ) := by simp
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, incidenceMatrix,
    star_sub, apply_ite star, star_one, star_zero, hstar, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, fiberSum, fibers, Finset.sum_filter,
    Finset.mul_sum, mul_ite, mul_zero, eq_comm]

/-- The adjoint loses at most `|a| sqrt b` from the isometric child inclusion. -/
theorem incidenceMatrix_adjoint_norm_ge (a : ℝ) (y : Edge b L → ℂ) :
    (1 - |a| * Real.sqrt b) * ‖WithLp.toLp 2 y‖ ≤
      ‖WithLp.toLp 2 ((incidenceMatrix (a : ℂ))ᴴ.mulVec y)‖ := by
  let J := WithLp.toLp 2 (fiberSum child y)
  let P := WithLp.toLp 2 (fiberSum parent y)
  have hJ : ‖J‖ = ‖WithLp.toLp 2 y‖ := fiberSum_child_norm y
  have hP : ‖P‖ ≤ Real.sqrt b * ‖WithLp.toLp 2 y‖ := fiberSum_parent_norm_le y
  have hd : WithLp.toLp 2 ((incidenceMatrix (a : ℂ))ᴴ.mulVec y) = J - (a : ℂ) • P := by
    ext v
    exact incidenceMatrix_adjoint_apply a y v
  rw [hd, sub_mul, one_mul, ← hJ]
  calc
    _ ≤ ‖J‖ - ‖(a : ℂ) • P‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hJ]
      nlinarith [mul_le_mul_of_nonneg_left hP (abs_nonneg a)]
    _ ≤ ‖J - (a : ℂ) • P‖ := norm_sub_norm_le _ _

/-- For the Hastings tree the adjoint is bounded below by `7/8`. -/
theorem hastings_incidenceMatrix_adjoint_norm_ge (y : Edge 256 L → ℂ) :
    (7 / 8 : ℝ) * ‖WithLp.toLp 2 y‖ ≤
      ‖WithLp.toLp 2 ((incidenceMatrix (1 / 128 : ℂ))ᴴ.mulVec y)‖ := by
  have hs : Real.sqrt 256 = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  convert incidenceMatrix_adjoint_norm_ge (1 / 128) y using 2 <;> push_cast <;>
    norm_num [hs]

/-- The edge-space Gram quadratic form is bounded below by `49/64`. -/
theorem hastings_incidenceMatrix_adjoint_gram_ge (y : Edge 256 L → ℂ) :
    let D : Matrix (Edge 256 L) (Site 256 L) ℂ := incidenceMatrix (1 / 128)
    (49 / 64 : ℝ) * ‖WithLp.toLp 2 y‖ ^ 2 ≤
      (star y ⬝ᵥ ((D * Dᴴ).mulVec y)).re := by
  dsimp only
  let D : Matrix (Edge 256 L) (Site 256 L) ℂ := incidenceMatrix (1 / 128)
  change (49 / 64 : ℝ) * ‖WithLp.toLp 2 y‖ ^ 2 ≤ (star y ⬝ᵥ ((D * Dᴴ).mulVec y)).re
  rw [← Matrix.mulVec_mulVec, Matrix.star_dotProduct_mulVec D]
  have hsq : (star (Dᴴ.mulVec y) ⬝ᵥ Dᴴ.mulVec y).re =
      ‖WithLp.toLp 2 (Dᴴ.mulVec y)‖ ^ 2 := Matrix.re_star_dotProduct_self_eq_norm_sq _
  rw [hsq]
  calc
    _ = ((7 / 8 : ℝ) * ‖WithLp.toLp 2 y‖) ^ 2 := by ring
    _ ≤ ‖WithLp.toLp 2 (Dᴴ.mulVec y)‖ ^ 2 := by
      gcongr
      exact hastings_incidenceMatrix_adjoint_norm_ge y

end ManyBody.HardCore.RootedTree
