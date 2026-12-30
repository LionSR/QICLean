/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.NormalRadius
public import QICLean.Analysis.Norm.ComplexGruss
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Complex oscillations of commuting observables

A real scalar response suffices even for a complex mode. Apply the
vector Grüss inequality in a norming vector of the normal mode.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {ι n : Type*} [Fintype n] [DecidableEq n]

local notation "T" => toEuclideanCLM (𝕜 := ℂ)

/-- The expectation of a Hermitian matrix is real. -/
theorem IsHermitian.ofReal_re_inner {A : Matrix n n ℂ} (h : A.IsHermitian)
    (x : EuclideanSpace ℂ n) : ((⟪x, T A x⟫_ℂ).re : ℂ) = ⟪x, T A x⟫_ℂ :=
  Complex.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (h.inner_toEuclideanCLM_left x x))

/-- A scalar center of a Hermitian matrix can always be made real
without increasing the radius. -/
theorem IsHermitian.norm_sub_re_le {A : Matrix n n ℂ} (h : A.IsHermitian) (z : ℂ) :
    ‖A - (z.re : ℂ) • 1‖ ≤ ‖A - z • 1‖ := by
  have hr := h.sub_smul_one (Complex.conj_ofReal z.re)
  refine norm_le_of_normal_of_inner (by rw [hr.eq]) (norm_nonneg _) fun x hx ↦ ?_
  have hu (w : ℂ) :
      ⟪x, T (A - w • 1) x⟫_ℂ = ⟪x, T A x⟫_ℂ - w := by
    rw [map_sub, map_smul, map_one, _root_.sub_apply,
      _root_.smul_apply, inner_sub_right, inner_smul_right,
      one_apply_eq_self, inner_self_eq_norm_sq_to_K, hx]
    simp
  have ht := norm_inner_toEuclideanCLM_le (A - z • 1) x x
  rw [hu z, hx, mul_one, mul_one] at ht
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans ht)
  rw [Complex.sub_re, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    h.ofReal_re_inner, hu]

/-- **Sharp half-diameter bound for a complex mode.** The coefficient
profile has zero mean with respect to the observable radii. -/
theorem norm_sum_smul_le_half_diameter {s : Finset ι} {A : ι → Matrix n n ℂ}
    {r : ι → ℝ} {f : ι → ℂ} {D : ℝ}
    (hA : ∀ i ∈ s, (A i).IsHermitian)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (A i) (A j))
    (hr : ∀ i ∈ s, ‖A i‖ ≤ r i) (hz : ∑ i ∈ s, r i • f i = 0)
    (hD : 0 ≤ D) (hd : ∀ i ∈ s, ∀ j ∈ s, ‖f i - f j‖ ≤ D) :
    ‖∑ i ∈ s, f i • A i‖ ≤ (∑ i ∈ s, r i) * (D / 2) := by
  have hn : Commute (∑ i ∈ s, f i • A i) (∑ i ∈ s, f i • A i)ᴴ := by
    rw [conjTranspose_sum]
    refine Commute.sum_left _ _ _ fun i hi ↦ Commute.sum_right _ _ _ fun j hj ↦ ?_
    rw [conjTranspose_smul, (hA j hj).eq]
    exact ((hc i hi j hj).smul_left _).smul_right _
  refine norm_le_of_normal_of_inner hn (mul_nonneg
    (sum_nonneg fun i hi ↦ (norm_nonneg _).trans (hr i hi)) (by positivity)) fun x hx ↦ ?_
  let a (i : ι) := (⟪x, T (A i) x⟫_ℂ).re
  have ha (i) (hi : i ∈ s) : |a i| ≤ r i :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_toEuclideanCLM_le (A i) x x).trans
      (by rw [hx, mul_one, mul_one]; exact hr i hi))
  refine le_trans (le_of_eq ?_) (Finset.norm_sum_smul_le_half_diameter ha hz hD hd)
  rw [map_sum, _root_.sum_apply, inner_sum]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [map_smul, _root_.smul_apply, inner_smul_right, Complex.real_smul,
    show (a i : ℂ) = _ from (hA i hi).ofReal_re_inner x, mul_comm]

end Matrix
