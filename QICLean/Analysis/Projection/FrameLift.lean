/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Adding a private coordinate to each vector of a finite frame

Let the squared lengths be two. Appending orthogonal coordinates and rescaling
changes the normalized Gram matrix from `G` to `(1-t) G + t I`. The positive
spectrum of the sum of the line projections is consequently shifted by this
affine map. A linear dependence of the initial family can supply the new
energy `t`. We prove the transfer by comparing synthesis coefficients.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset

namespace ProjectionGeometry.FrameLift

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {t ξ : ℝ} {e : ι → E}

/-- The enlarged Hilbert space with one extra coordinate per vector. -/
abbrev Space (ι E : Type*) := WithLp 2 (E × EuclideanSpace ℂ ι)

/-- A rescaled vector together with its own orthogonal coordinate. -/
def vector (e : ι → E) (t : ℝ) (i : ι) : Space ι E :=
  WithLp.toLp 2 (((√(1 - t) : ℝ) : ℂ) • e i, EuclideanSpace.single i (↑(√(2 * t)) : ℂ))

/-- Orthogonal projection onto a line. -/
def line (v : E) : E →ₗ[ℂ] E := (ℂ ∙ v).starProjection.toLinearMap

theorem line_projection (v : E) : (line v).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

theorem line_apply {v : E} (hv : ‖v‖ ^ 2 = 2) (y : E) :
    line v y = (⟪v, y⟫_ℂ / 2) • v := by
  change (ℂ ∙ v).starProjection y = _
  rw [Submodule.starProjection_singleton, hv]
  norm_num

theorem gram (e : ι → E) (ht : 0 ≤ t) (ht' : t ≤ 1) (i j : ι) :
    ⟪vector e t i, vector e t j⟫_ℂ =
      (↑(1 - t : ℝ) : ℂ) * ⟪e i, e j⟫_ℂ + if i = j then 2 * (t : ℂ) else 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [vector, WithLp.ofLp_toLp, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply, Complex.conj_ofReal]
  rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht')]
  split_ifs
  · rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [mul_zero]

theorem vector_norm_sq (hn : ∀ i, ‖e i‖ ^ 2 = 2) (ht : 0 ≤ t) (ht' : t ≤ 1) (i : ι) :
    ‖vector e t i‖ ^ 2 = 2 := by
  have h : (⟪e i, e i⟫_ℂ).re = 2 := (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans (hn i)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, gram _ ht ht', ite_eq_left rfl,
    Complex.add_re, Complex.re_ofReal_mul, h, two_mul, Complex.add_re, Complex.ofReal_re]
  ring

private theorem analyze (e : ι → E) (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ι → ℂ) (i : ι) :
    ⟪vector e t i, ∑ j, z j • vector e t j⟫_ℂ =
      (↑(1 - t : ℝ) : ℂ) * ⟪e i, ∑ j, z j • e j⟫_ℂ + 2 * (t : ℂ) * z i := by
  simp only [inner_sum, inner_smul_right, gram _ ht ht', mul_add, mul_ite, mul_zero,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true, mul_sum]
  rw [mul_comm _ (z i)]
  congr 1
  exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- All nonzero energies other than the new energy `t` come from the original
sum of projections by the same affine transformation as the Gram matrix. -/
theorem eigenvalue_transfer (hn : ∀ i, ‖e i‖ ^ 2 = 2) (ht : 0 ≤ t) (ht' : t < 1)
    (hξ : Module.End.HasEigenvalue (∑ i, line (vector e t i)) (ξ : ℂ)) (h0 : ξ ≠ 0) :
    ξ = t ∨ Module.End.HasEigenvalue (∑ i, line (e i)) (↑((ξ - t) / (1 - t) : ℝ) : ℂ) := by
  rcases eq_or_ne ξ t with h | h
  · exact .inl h
  obtain ⟨y, hy⟩ := hξ.exists_hasEigenvector
  let z (i : ι) := ⟪vector e t i, y⟫_ℂ / 2
  let x := ∑ j, z j • e j
  have hs : ∑ j, z j • vector e t j = (ξ : ℂ) • y := by
    rw [← hy.apply_eq_smul, LinearMap.sum_apply]
    exact sum_congr rfl fun i _ ↦ (line_apply (vector_norm_sq hn ht ht'.le i) y).symm
  have hz (i : ι) : (↑(ξ - t : ℝ) : ℂ) * z i =
      (↑(1 - t : ℝ) : ℂ) * (⟪e i, x⟫_ℂ / 2) := by
    have h₁ := analyze e ht ht'.le z i
    rw [hs, inner_smul_right] at h₁
    change _ = _ * ⟪e i, x⟫_ℂ + _ at h₁
    rw [Complex.ofReal_sub ξ t]
    unfold z at h₁ ⊢
    linear_combination h₁ / 2
  have hx : x ≠ 0 := by
    intro hx
    have hzero (i : ι) : z i = 0 := by
      have hi := hz i
      rw [hx, inner_zero_right, zero_div, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    simp only [hzero, zero_smul, sum_const_zero] at hs
    exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr h0) hy.2) hs.symm
  refine .inr (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx⟩)
  rw [LinearMap.sum_apply, show x = ∑ i, z i • e i from rfl, Finset.smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [line_apply (hn i), smul_smul, Complex.ofReal_div, div_mul_eq_mul_div]
  congr 1
  exact ((div_eq_iff (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht').ne')).mpr
    ((hz i).trans (mul_comm _ _))).symm

/-- A zero sum of the original vectors produces an exact eigenvector at `t`. -/
theorem sum_mode [Nonempty ι] (hn : ∀ i, ‖e i‖ ^ 2 = 2) (hs : ∑ i, e i = 0)
    (ht : 0 < t) (ht' : t ≤ 1) :
    Module.End.HasEigenvalue (∑ i, line (vector e t i)) (t : ℂ) := by
  let y := ∑ i, vector e t i
  have h (i : ι) : ⟪vector e t i, y⟫_ℂ = 2 * (t : ℂ) := by
    simpa only [one_smul, y, hs, inner_zero_right, mul_zero, zero_add, mul_one] using
      analyze e ht.le ht' (fun _ ↦ 1) i
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := y)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [LinearMap.sum_apply, show y = ∑ i, vector e t i from rfl, Finset.smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [line_apply (vector_norm_sq hn ht.le ht' i), h i, mul_div_cancel_left₀ _ (by norm_num)]
  intro h0
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := h i
  rw [h0, inner_zero_right] at hi
  exact (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')) hi.symm

/-- Orthogonal vectors give commuting line projections. -/
theorem line_commute {u v : E} (huv : ⟪u, v⟫_ℂ = 0) (x : E) :
    line u (line v x) = line v (line u x) := by
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  change (ℂ ∙ u).starProjection ((ℂ ∙ v).starProjection x) =
    (ℂ ∙ v).starProjection ((ℂ ∙ u).starProjection x)
  simp only [Submodule.starProjection_singleton, inner_smul_right, huv, hvu, mul_zero,
    zero_div, zero_smul]

/-- Any nonzero first component can be extended to an exact common zero vector. -/
theorem common_ground [Nontrivial E] (e : ι → E) (ht : 0 < t) :
    ∃ y : Space ι E, y ≠ 0 ∧ ∀ i, line (vector e t i) y = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let c := (↑(√(1 - t)) : ℂ)
  let b := (↑(√(2 * t)) : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ -(c * ⟪e i, x⟫_ℂ) / b
  let y : Space ι E := WithLp.toLp 2 (x, z)
  refine ⟨y, fun h ↦ hx (congrArg WithLp.fst h), fun i ↦ ?_⟩
  have ho : ⟪vector e t i, y⟫_ℂ = 0 := by
    rw [WithLp.prod_inner_apply]
    simp only [vector, y, WithLp.ofLp_toLp, inner_smul_left, EuclideanSpace.inner_single_left,
      Complex.conj_ofReal]
    change c * ⟪e i, x⟫_ℂ + b * (-(c * ⟪e i, x⟫_ℂ) / b) = 0
    rw [mul_div_cancel₀ _ hb, add_neg_cancel]
  change (ℂ ∙ vector e t i).starProjection y = _
  rw [Submodule.starProjection_singleton, ho, zero_div, zero_smul]

end ProjectionGeometry.FrameLift
