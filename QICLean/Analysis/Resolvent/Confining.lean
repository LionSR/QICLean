/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.HilbertMultiplier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolvent of a confining potential with bounded hopping

In a real Hilbert basis consider a nonnegative potential with finite
sublevel sets, perturbed by a bounded symmetric operator. For a shift
larger than the norm of the perturbation we construct the compact
resolvent and prove its coordinate characterization in both directions.
No domain is chosen in advance. The range consists exactly of the
vectors for which multiplication by the potential is square summable.

The application is the height Hamiltonian in
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
-/

@[expose] public section

open scoped InnerProductSpace

namespace HilbertBasis

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parseval's identity written using real coordinates. -/
theorem hasSum_repr_mul_repr (b : HilbertBasis α ℝ E) (x y : E) :
    HasSum (fun i ↦ b.repr x i * b.repr y i) ⟪x, y⟫_ℝ := by
  simpa only [b.repr_apply_apply, real_inner_comm _ x] using b.hasSum_inner_mul_inner x y

/-- Symmetry of a possibly unbounded real diagonal on its domain. -/
theorem inner_eq_of_repr_mul (b : HilbertBasis α ℝ E) {d : α → ℝ} {x y u v : E}
    (hu : ∀ i, b.repr u i = d i * b.repr x i)
    (hv : ∀ i, b.repr v i = d i * b.repr y i) :
    ⟪u, y⟫_ℝ = ⟪x, v⟫_ℝ := by
  refine (b.hasSum_repr_mul_repr u y).unique ?_
  exact (b.hasSum_repr_mul_repr x v).congr_fun fun i ↦ by rw [hu, hv]; ring

/-- A pointwise lower bound for a diagonal passes to the quadratic form. -/
theorem le_inner_of_repr_mul (b : HilbertBasis α ℝ E) {d : α → ℝ} {x u : E} {s : ℝ}
    (hd : ∀ i, s ≤ d i) (hu : ∀ i, b.repr u i = d i * b.repr x i) :
    s * ‖x‖ ^ 2 ≤ ⟪x, u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le (fun i ↦ ?_) ((b.hasSum_repr_mul_repr x x).mul_left s)
    (b.hasSum_repr_mul_repr x u)
  rw [hu, mul_left_comm (b.repr x i)]
  exact mul_le_mul_of_nonneg_right (hd i) (mul_self_nonneg _)

variable [CompleteSpace E] {V : α → ℝ} {B : E →L[ℝ] E} {s : ℝ}

private theorem inverse_diagonal (b : HilbertBasis α ℝ E) (hV : ∀ i, 0 ≤ V i)
    (hfin : ∀ a : ℝ, {i | V i ≤ a}.Finite) (hs : 0 < s) :
    ∃ D : E →L[ℝ] E, IsCompactOperator D ∧ ‖D‖ ≤ s⁻¹ ∧
      ∀ x i, b.repr (D x) i = (V i + s)⁻¹ * b.repr x i := by
  have hp (i : α) : 0 < V i + s := add_pos_of_nonneg_of_pos (hV i) hs
  have hn (i : α) : ‖(V i + s)⁻¹‖ = (V i + s)⁻¹ :=
    Real.norm_of_nonneg (inv_pos.mpr (hp i)).le
  have hd (i : α) : ‖(V i + s)⁻¹‖ ≤ s⁻¹ := by
    rw [hn, inv_le_inv₀ (hp i) hs]
    exact le_add_of_nonneg_left (hV _)
  obtain ⟨D, hD, h⟩ := b.exists_multiplier (d := fun i ↦ (V i + s)⁻¹) (inv_pos.mpr hs).le hd
  refine ⟨D, b.isCompactOperator_of_multiplier h ?_, hD, h⟩
  intro ε hε
  refine (hfin (ε⁻¹ - s)).subset fun i hi ↦ ?_
  change ε ≤ ‖(V i + s)⁻¹‖ at hi
  rw [hn, le_inv_comm₀ hε (hp i)] at hi
  exact le_sub_iff_add_le.mpr hi

private theorem invert_perturbation (D B : E →L[ℝ] E)
    (hD : IsCompactOperator D) (h : ‖D‖ * ‖B‖ < 1) :
    ∃ R : E →L[ℝ] E, IsCompactOperator R ∧ ∀ x y, R x = y ↔ D (x + B y) = y := by
  let U := Units.oneSub (D * B) ((norm_mul_le _ _).trans_lt h)
  let A : E →L[ℝ] E := ↑U⁻¹
  have h₁ (x : E) : (1 - D * B : E →L[ℝ] E) (A x) = x :=
    DFunLike.congr_fun (Units.mul_inv U) x
  have h₂ (x : E) : A ((1 - D * B : E →L[ℝ] E) x) = x :=
    DFunLike.congr_fun (Units.inv_mul U) x
  refine ⟨A.comp D, hD.clm_comp A, fun x y ↦ ?_⟩
  have he : D (x + B y) = y ↔ D x = (1 - D * B : E →L[ℝ] E) y := by
    rw [map_add]
    exact eq_sub_iff_add_eq.symm
  rw [he, ContinuousLinearMap.comp_apply]
  constructor
  · rintro rfl
    exact (h₁ _).symm
  · intro hxy
    rw [hxy, h₂]

/-- Compact resolvent of a real confining diagonal minus bounded
symmetric hopping. The last equivalence identifies its full range by
the coordinate equation, in either direction. -/
theorem exists_confining_resolvent (b : HilbertBasis α ℝ E)
    (hV : ∀ i, 0 ≤ V i) (hfin : ∀ a : ℝ, {i | V i ≤ a}.Finite)
    (hB : B.toLinearMap.IsSymmetric) (hs : ‖B‖ < s) :
    ∃ R : E →L[ℝ] E, IsCompactOperator R ∧ R.toLinearMap.IsSymmetric ∧
      Function.Injective R ∧ (∀ x, (s - ‖B‖) * ‖R x‖ ^ 2 ≤ ⟪R x, x⟫_ℝ) ∧
      ∀ x y, R x = y ↔ ∀ i, b.repr x i + b.repr (B y) i = (V i + s) * b.repr y i := by
  have hs₀ := lt_of_le_of_lt (norm_nonneg _) hs
  obtain ⟨D, hc, hD, hd⟩ := b.inverse_diagonal hV hfin hs₀
  have hsmall : ‖D‖ * ‖B‖ < 1 := by
    refine (mul_le_mul_of_nonneg_right hD (norm_nonneg B)).trans_lt ?_
    rwa [inv_mul_lt_iff₀ hs₀, mul_one]
  obtain ⟨R, hr, hR⟩ := invert_perturbation D B hc hsmall
  have he (x y : E) : R x = y ↔ ∀ i,
      b.repr x i + b.repr (B y) i = (V i + s) * b.repr y i := by
    rw [hR]
    have h₁ (i : α) : b.repr (D (x + B y)) i = b.repr y i ↔
        b.repr x i + b.repr (B y) i = (V i + s) * b.repr y i := by
      rw [hd, map_add]
      have hp := (add_pos_of_nonneg_of_pos (hV i) hs₀).ne'
      rw [← mul_right_inj' hp, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
      rfl
    exact ⟨fun h i ↦ (h₁ i).mp (by rw [h]), fun h ↦
      b.repr.injective (lp.ext (funext fun i ↦ (h₁ i).mpr (h i)))⟩
  have ha (x : E) (i : α) : b.repr (x + B (R x)) i = (V i + s) * b.repr (R x) i := by
    rw [map_add]
    exact (he _ _).mp rfl i
  refine ⟨R, hr, ?_, ?_, ?_, he⟩
  · intro x y
    have H := b.inner_eq_of_repr_mul (d := fun i ↦ V i + s) (ha x) (ha y)
    rw [inner_add_left, inner_add_right, hB.apply_clm, add_left_inj] at H
    exact H.symm
  · intro x y hxy
    refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
    have hx := (he x (R y)).mp hxy i
    exact add_right_cancel (hx.trans ((he y (R y)).mp rfl i).symm)
  · intro x
    have H := b.le_inner_of_repr_mul (d := fun i ↦ V i + s)
      (fun i ↦ le_add_of_nonneg_left (hV i)) (ha x)
    rw [inner_add_right] at H
    have H' : ⟪R x, B (R x)⟫_ℝ ≤ ‖B‖ * ‖R x‖ ^ 2 := by
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      exact (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)
    linarith

end HilbertBasis
