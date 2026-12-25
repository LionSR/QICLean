/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
public import QICLean.Init.EmptyIndex

/-!
# The relative exponential of a perturbation

For elements `x` and `p` of a Banach algebra, the relative exponential `U = e^x e^{-(x + p)}`
solves the linear equation `U_s' = -(e^{sx} p e^{-sx}) U_s`. If the conjugated perturbation
`e^{sx} p e^{-sx}` has norm at most `K` for `0 ≤ s ≤ 1`, then `U` and its inverse have norm at
most `e^K`, however large `x` is. If two such equations have coefficients at distance at most `δ`,
the solutions differ by at most `δ e^{2K}`.

## Main results

* `NormedSpace.norm_exp_mul_exp_neg_add_le`, `NormedSpace.norm_exp_add_mul_exp_neg_le`: the
  relative exponential and its inverse are bounded.
* `NormedSpace.norm_exp_mul_exp_neg_add_sub_le`: comparison of two relative exponentials.

## References

* H. Araki, *Gibbs states of a one dimensional quantum lattice*, Commun. Math. Phys. 14 (1969).
-/

@[expose] public section

open Set

namespace NormedSpace

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem hasDerivAt_exp_mul_exp_neg_add (x p : R) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • x) * exp (-(s • (x + p))))
      (-((exp (s • x) * p * exp (-(s • x))) * (exp (s • x) * exp (-(s • (x + p)))))) s := by
  let : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) x s
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(x + p)) s
  simp only [smul_neg] at h2
  refine (h1.mul h2).congr_deriv ?_
  have h3 : exp (-(s • x)) * exp (s • x) = 1 := by
    rw [← exp_add_of_commute (Commute.refl (s • x)).neg_left, neg_add_cancel, exp_zero]
  have h4 : exp (s • x) * p * exp (-(s • x)) * (exp (s • x) * exp (-(s • (x + p)))) =
      exp (s • x) * p * exp (-(s • (x + p))) := by
    rw [mul_assoc (_ * p), ← mul_assoc (exp (-(s • x))), h3, one_mul]
  rw [h4]
  noncomm_ring

/-- **The relative exponential is bounded.** If `‖e^{sx} p e^{-sx}‖ ≤ K` for `0 ≤ s ≤ 1`, then
`‖e^x e^{-(x + p)}‖ ≤ ‖1‖ e^K`. -/
theorem norm_exp_mul_exp_neg_add_le {x p : R} {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • x) * p * exp (-(s • x))‖ ≤ K) :
    ‖exp x * exp (-(x + p))‖ ≤ ‖(1 : R)‖ * Real.exp K := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖(1 : R)‖) (K := K) (ε := 0)
    (a := 0) (b := 1)
    (fun s _ ↦ (hasDerivAt_exp_mul_exp_neg_add x p s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_exp_mul_exp_neg_add x p s).hasDerivWithinAt)
    (by simp) (fun s hs ↦ by
      rw [norm_neg, add_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩)
        (norm_nonneg _))) 1 ⟨zero_le_one, le_rfl⟩
  simpa [gronwallBound_ε0] using h

/-- The inverse of the relative exponential is bounded: if `‖e^{sx} p e^{-sx}‖ ≤ K` for
`0 ≤ s ≤ 1`, then `‖e^{x + p} e^{-x}‖ ≤ ‖1‖ e^K`. -/
theorem norm_exp_add_mul_exp_neg_le {x p : R} {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • x) * p * exp (-(s • x))‖ ≤ K) :
    ‖exp (x + p) * exp (-x)‖ ≤ ‖(1 : R)‖ * Real.exp K := by
  let : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ exp (s • (x + p)) * exp (-(s • x)))
      ((exp (s • (x + p)) * exp (-(s • x))) * (exp (s • x) * p * exp (-(s • x)))) s := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (x + p) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-x) s
    simp only [smul_neg] at h2
    refine (h1.mul h2).congr_deriv ?_
    have h3 : exp (-(s • x)) * exp (s • x) = 1 := by
      rw [← exp_add_of_commute (Commute.refl (s • x)).neg_left, neg_add_cancel, exp_zero]
    have h4 : exp (s • (x + p)) * exp (-(s • x)) * (exp (s • x) * p * exp (-(s • x))) =
        exp (s • (x + p)) * p * exp (-(s • x)) := by
      rw [mul_assoc (exp (s • (x + p))), ← mul_assoc (exp (-(s • x))),
        ← mul_assoc (exp (-(s • x))), h3, one_mul, mul_assoc]
    rw [h4]
    noncomm_ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖(1 : R)‖) (K := K) (ε := 0)
    (a := 0) (b := 1) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).hasDerivWithinAt)
    (by simp) (fun s hs ↦ by
      rw [add_zero, mul_comm K]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hK s ⟨hs.1, hs.2.le⟩)
        (norm_nonneg _))) 1 ⟨zero_le_one, le_rfl⟩
  simpa [gronwallBound_ε0] using h

/-- **Comparison of two relative exponentials.** If the conjugated perturbations
`e^{sx} p e^{-sx}` and `e^{sy} p e^{-sy}` have norm at most `K` and differ by at most `δ` for
`0 ≤ s ≤ 1`, then `e^x e^{-(x + p)}` and `e^y e^{-(y + p)}` differ by at most `δ ‖1‖ e^{2K}`. -/
theorem norm_exp_mul_exp_neg_add_sub_le {x y p : R} {K δ : ℝ}
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • x) * p * exp (-(s • x))‖ ≤ K)
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • y) * p * exp (-(s • y))‖ ≤ K)
    (hxy : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖exp (s • x) * p * exp (-(s • x)) - exp (s • y) * p * exp (-(s • y))‖ ≤ δ) :
    ‖exp x * exp (-(x + p)) - exp y * exp (-(y + p))‖ ≤ δ * ‖(1 : R)‖ * Real.exp (2 * K) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hx 0 ⟨le_rfl, zero_le_one⟩)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hxy 0 ⟨le_rfl, zero_le_one⟩)
  have hUy (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖exp (s • y) * exp (-(s • (y + p)))‖ ≤ ‖(1 : R)‖ * Real.exp K := by
    have h := norm_exp_mul_exp_neg_add_le (x := s • y) (p := s • p) (K := K) fun t ht ↦ by
      rw [smul_smul, mul_smul_comm, smul_mul_assoc, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        (hy _ ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩)
    rwa [← smul_add] at h
  have hd (s : ℝ) := (hasDerivAt_exp_mul_exp_neg_add x p s).sub
    (hasDerivAt_exp_mul_exp_neg_add y p s)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K)
    (ε := δ * (‖(1 : R)‖ * Real.exp K))
    (a := 0) (b := 1) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).hasDerivWithinAt)
    (by simp) (fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      set a := exp (s • x) * p * exp (-(s • x))
      set b := exp (s • y) * p * exp (-(s • y))
      set u := exp (s • x) * exp (-(s • (x + p)))
      set v := exp (s • y) * exp (-(s • (y + p)))
      have he : -(a * u) - -(b * v) = -(a * (u - v) + (a - b) * v) := by noncomm_ring
      rw [he, norm_neg]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hx s hs') (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul (hxy s hs') (hUy s hs') (norm_nonneg _) hδ))
    1 ⟨zero_le_one, le_rfl⟩
  have hb : gronwallBound 0 K (δ * (‖(1 : R)‖ * Real.exp K)) 1 ≤
      δ * (‖(1 : R)‖ * Real.exp K) * Real.exp K := by
    rcases hK.eq_or_lt with rfl | hK0
    · simp [gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 hK0.ne']
      dsimp only
      rw [zero_mul, zero_add, mul_one, div_mul_eq_mul_div,
        mul_div_assoc]
      gcongr
      rw [div_le_iff₀ hK0]
      have h1 := Real.add_one_le_exp (-K)
      have h2 : Real.exp (-K) * Real.exp K = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos K]
  simp only [one_smul, sub_zero, Pi.sub_apply] at h
  refine h.trans (hb.trans_eq ?_)
  rw [two_mul, Real.exp_add]
  ring

end NormedSpace
