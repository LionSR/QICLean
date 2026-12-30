/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic forms of commuting positive contractions

For two commuting effects `L`, `R`, the sum `T` is bounded by `1 + L * R`.
Thus the part of the form of `T` above one is paid for by simultaneous
occupation of the two effects. The last estimate transfers this cost
from a difference of vectors to a single reference vector.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Monotonicity of the real quadratic form for the Loewner order. -/
theorem re_inner_apply_le_of_le {A B : E →ₗ[ℂ] E} (h : A ≤ B) (x : E) :
    (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re := by
  have h' := (le_def.mp h).re_inner_nonneg_left x
  change 0 ≤ (⟪B x - A x, x⟫_ℂ).re at h'
  rwa [inner_sub_left, Complex.sub_re, sub_nonneg] at h'

variable [FiniteDimensional ℂ E] {L R : E →ₗ[ℂ] E}

/-- The product of commuting positive endomorphisms of a finite-dimensional complex
inner product space is positive. -/
theorem mul_nonneg_of_commute (hL : 0 ≤ L) (hR : 0 ≤ R) (h : Commute L R) : 0 ≤ L * R := by
  let := FiniteDimensional.completeSpace ℂ E
  have hc : Commute L.toContinuousLinearMap R.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    exact fun x ↦ DFunLike.congr_fun h.eq x
  have hp (A : E →ₗ[ℂ] E) (hA : 0 ≤ A) : 0 ≤ A.toContinuousLinearMap :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (A.isPositive_toContinuousLinearMap_iff.mpr
      (nonneg_iff_isPositive.mp hA))
  exact nonneg_iff_isPositive.mpr (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (hc.mul_nonneg (hp L hL) (hp R hR))).toLinearMap

/-- Multiplying by a commuting effect can only decrease a positive operator. -/
theorem mul_le_left_of_commute (hL : 0 ≤ L) (hr : R ≤ 1) (h : Commute L R) : L * R ≤ L := by
  have h2 := mul_nonneg_of_commute hL (sub_nonneg.mpr hr) ((Commute.one_right L).sub_right h)
  rwa [mul_sub, mul_one, sub_nonneg] at h2

/-- A positive contraction is bounded below by its square. -/
theorem norm_sq_apply_le_re_inner_of_le_one (hL : 0 ≤ L) (h1 : L ≤ 1) (x : E) :
    ‖L x‖ ^ 2 ≤ (⟪L x, x⟫_ℂ).re := by
  have h := mul_nonneg_of_commute (sub_nonneg.mpr h1) hL
    ((Commute.one_left L).sub_left (Commute.refl L))
  rw [sub_mul, one_mul, sub_nonneg] at h
  have hs := (nonneg_iff_isPositive.mp hL).isSymmetric
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← hs]
  exact re_inner_apply_le_of_le h x

theorem norm_apply_le_of_le_one (hL : 0 ≤ L) (h1 : L ≤ 1) (x : E) : ‖L x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine (norm_sq_apply_le_re_inner_of_le_one hL h1 x).trans ?_
  simpa only [one_apply_eq_self, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    using re_inner_apply_le_of_le h1 x

/-- An effect acts approximately as a projection on a vector whenever the
expectation of its square is close to the expectation of the effect itself. -/
theorem norm_sq_defect_le (hL : 0 ≤ L) (h1 : L ≤ 1) (x : E) :
    ‖L (L x) - L x‖ ^ 2 ≤ (⟪L x, x⟫_ℂ).re - ‖L x‖ ^ 2 := by
  have hc := (Commute.one_left L).sub_left (Commute.refl L)
  have hp := mul_nonneg_of_commute (sub_nonneg.mpr h1) hL hc
  have hl := (mul_le_left_of_commute (sub_nonneg.mpr h1) h1 hc).trans (sub_le_self 1 hL)
  have h := norm_sq_apply_le_re_inner_of_le_one hp hl x
  rw [sub_mul, one_mul, LinearMap.sub_apply, mul_apply_eq_comp, norm_sub_rev, inner_sub_left,
    Complex.sub_re, (nonneg_iff_isPositive.mp hL).isSymmetric (L x) x] at h
  rw [show (⟪L x, L x⟫_ℂ).re = ‖L x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h
  exact h

private theorem boundary_order (hL : 0 ≤ L) (hR : 0 ≤ R) (hl : L ≤ 1) (hr : R ≤ 1)
    (h : Commute L R) :
    L + R ≤ 1 + L * R ∧ L * R ≤ 1 ∧ (L + R) * (L * R) * (L + R) ≤
      L * R + L * R + (L * R + L * R) := by
  have hZ := mul_nonneg_of_commute hL hR h
  have h1 := mul_nonneg_of_commute (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    ((Commute.one_left _).sub_left ((Commute.one_right L).sub_right h))
  refine ⟨?_, (mul_le_left_of_commute hL hr h).trans hl, ?_⟩
  · rw [← sub_nonneg]
    convert h1 using 1
    noncomm_ring
  have hc : Commute (L * R) (L + R) :=
    ((Commute.refl L).mul_left h.symm).add_right (h.mul_left (Commute.refl R))
  have h3 : 0 ≤ (1 + 1 : E →ₗ[ℂ] E) - (L + R) := sub_nonneg.mpr (add_le_add hl hr)
  have h4 := mul_nonneg_of_commute hZ h3
    (((Commute.one_right _).add_right (Commute.one_right _)).sub_right hc)
  have h5 := mul_nonneg_of_commute h4 (add_nonneg hL hR)
    (hc.mul_left (((Commute.one_left _).add_left (Commute.one_left _)).sub_left
      (Commute.refl _)))
  rw [mul_sub, mul_add, mul_one, sub_nonneg] at h4
  rw [mul_sub, mul_add _ 1 1, mul_one, sub_mul, add_mul, sub_nonneg] at h5
  rw [← hc.eq]
  exact h5.trans (add_le_add h4 h4)

omit [FiniteDimensional ℂ E] in
/-- Young's inequality in the seminorm induced by a positive operator. -/
theorem quadratic_young {Z : E →ₗ[ℂ] E} (hZ : 0 ≤ Z) (u v : E) {a : ℝ} (ha : 0 < a) :
    (⟪Z (u + v), u + v⟫_ℂ).re ≤
      (1 + a) * (⟪Z u, u⟫_ℂ).re + (1 + 1 / a) * (⟪Z v, v⟫_ℂ).re := by
  have h := (nonneg_iff_isPositive.mp hZ).re_inner_nonneg_left ((a : ℂ) • u - v)
  change 0 ≤ (⟪Z ((a : ℂ) • u - v), (a : ℂ) • u - v⟫_ℂ).re at h
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.add_re, Complex.sub_re,
    Complex.conj_ofReal, Complex.re_ofReal_mul] at h ⊢
  field_simp
  linarith

omit [FiniteDimensional ℂ E] in
private theorem boundary_young {T Z : E →ₗ[ℂ] E} (hZ : 0 ≤ Z) (hz : Z ≤ 1)
    (hT : T.IsSymmetric) (hb : T * Z * T ≤ Z + Z + (Z + Z))
    (r x : E) {a : ℝ} (ha : 0 < a) :
    (⟪Z r, r⟫_ℂ).re ≤
      (1 + a) * ‖r - T x‖ ^ 2 + (1 + 1 / a) * (4 * (⟪Z x, x⟫_ℂ).re) := by
  have h := quadratic_young hZ (r - T x) (T x) ha
  rw [sub_add_cancel] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · have h1 := re_inner_apply_le_of_le hz (r - T x)
    rw [one_apply_eq_self, show (⟪r - T x, r - T x⟫_ℂ).re = ‖r - T x‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _] at h1
    exact h1
  · have h2 := re_inner_apply_le_of_le hb x
    change (⟪T (Z (T x)), x⟫_ℂ).re ≤ (⟪Z x + Z x + (Z x + Z x), x⟫_ℂ).re at h2
    rw [hT] at h2
    simp only [inner_add_left, Complex.add_re] at h2
    linarith

/-- **Two commuting positive contractions at a boundary.** Put `T = L + R`,
`r = v - u` and `z = Re ⟨LRx,x⟩`. For any `a > 0` the negative cross term
`-4 Re ⟨Tu,v⟩` is at most `‖r‖² + (1+a) ‖r-Tx‖² + 4 (1+1/a) z`. -/
theorem neg_four_re_inner_add_le (hL : 0 ≤ L) (hR : 0 ≤ R) (hl : L ≤ 1) (hr : R ≤ 1)
    (h : Commute L R) (u v x : E) {a : ℝ} (ha : 0 < a) :
    -4 * (⟪(L + R) u, v⟫_ℂ).re ≤ ‖v - u‖ ^ 2 + (1 + a) * ‖v - u - (L + R) x‖ ^ 2 +
      (1 + 1 / a) * (4 * (⟪(L * R) x, x⟫_ℂ).re) := by
  obtain ⟨h1, h2, h3⟩ := boundary_order hL hR hl hr h
  have hp := nonneg_iff_isPositive.mp (add_nonneg hL hR)
  have ht := hp.isSymmetric
  have h4 := boundary_young (mul_nonneg_of_commute hL hR h) h2 ht h3 (v - u) x ha
  have h5 := re_inner_apply_le_of_le h1 (v - u)
  change (⟪(L + R) (v - u), v - u⟫_ℂ).re ≤
    (⟪v - u + (L * R) (v - u), v - u⟫_ℂ).re at h5
  rw [inner_add_left, Complex.add_re, show (⟪v - u, v - u⟫_ℂ).re = ‖v - u‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _] at h5
  have h6 : 0 ≤ (⟪(L + R) (v + u), v + u⟫_ℂ).re := hp.re_inner_nonneg_left _
  have h7 : (⟪(L + R) v, u⟫_ℂ).re = (⟪(L + R) u, v⟫_ℂ).re := by
    rw [ht]
    exact inner_re_symm (𝕜 := ℂ) _ _
  simp only [map_sub, map_add, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, Complex.add_re, Complex.sub_re] at h4 h5 h6
  linarith

end LinearMap
