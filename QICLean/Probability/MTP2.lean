/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.MonotoneCoupling
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total positivity of order two on finite lattices

The lattice condition survives marginalization and restriction to either value of
a binary lattice homomorphism. Ordered observations induce a stochastic order even
when some masses vanish. A strictly increasing integer rank then controls the
overlap of the conditional square-root vectors.

See S. Fallat et al., *Total positivity in Markov structures*, §3 (arXiv:1510.01290).
-/

@[expose] public section

open Finset Real

namespace ProbabilityTheory

variable {α β : Type*} [DistribLattice α] [DistribLattice β]

/-- Multivariate total positivity of order two for a nonnegative weight. -/
def IsMTP2 (p : α → ℝ) : Prop :=
  0 ≤ p ∧ ∀ x y, p x * p y ≤ p (x ⊓ y) * p (x ⊔ y)

variable {p : α → ℝ} {P : α × β → ℝ}

/-- The lattice inequality for the marginal follows by summing the two
unobserved coordinates in the four-functions theorem. -/
theorem IsMTP2.marginal [Fintype β] (h : IsMTP2 P) :
    IsMTP2 (fun x ↦ ∑ y, P (x, y)) := by
  refine ⟨fun x ↦ sum_nonneg fun _ _ ↦ h.1 _, fun x y ↦ ?_⟩
  exact four_functions_theorem_univ (fun z ↦ P (x, z)) (fun z ↦ P (y, z))
    (fun z ↦ P (x ⊓ y, z)) (fun z ↦ P (x ⊔ y, z))
    (fun _ ↦ h.1 _) (fun _ ↦ h.1 _) (fun _ ↦ h.1 _) (fun _ ↦ h.1 _)
    (fun u v ↦ h.2 (x, u) (y, v))

/-- The conditional kernel at a fixed first coordinate. Its row is zero
for a null observation. -/
noncomputable def conditionalRow [Fintype β] (P : α × β → ℝ) (x : α) (y : β) : ℝ :=
  P (x, y) / ∑ z, P (x, z)

omit [DistribLattice α] [DistribLattice β] in
theorem conditionalRow_sum [Fintype β] {x : α} (hx : 0 < ∑ y, P (x, y)) :
    ∑ y, conditionalRow P x y = 1 := by
  simp only [conditionalRow, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hx.ne']

theorem IsMTP2.conditionalRow_nonneg [Fintype β] (h : IsMTP2 P) (x : α) :
    0 ≤ conditionalRow P x :=
  fun _ ↦ div_nonneg (h.1 _) (sum_nonneg fun _ _ ↦ h.1 _)

/-- Holley's inequality on the two fibers. -/
theorem IsMTP2.conditionalRow_holley [Fintype β] (h : IsMTP2 P) {x y : α} (hxy : x ≤ y)
    (u v : β) :
    conditionalRow P x u * conditionalRow P y v ≤
      conditionalRow P x (u ⊓ v) * conditionalRow P y (u ⊔ v) := by
  have H := h.2 (x, u) (y, v)
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.mpr hxy, sup_eq_right.mpr hxy] at H
  rw [conditionalRow, conditionalRow, conditionalRow, conditionalRow,
    div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right H (mul_nonneg (h.marginal.1 x) (h.marginal.1 y))

/-- Holley's order controls classical overlap. Adding any indicator to a
rank which increases by at least one still gives an increasing function. -/
theorem one_sub_overlap_le_of_holley [Fintype α] {q : α → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (h : ∀ x y, p x * q y ≤ p (x ⊓ y) * q (x ⊔ y))
    (r : α → ℝ) (hr : ∀ x y, x < y → r x + 1 ≤ r y) :
    1 - ∑ x, √(p x) * √(q x) ≤ (∑ x, q x * r x) - ∑ x, p x * r x := by
  let d (x : α) : ℝ := if q x < p x then 1 else 0
  have H := sum_mul_le_sum_mul_of_holley hp hq hp₁ hq₁ h
    (fun x ↦ r x + d x) (fun x ↦ r x + d x) (by
      intro x y _ _ hxy
      rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (add_le_add le_rfl (show d x ≤ 1 by unfold d; split <;> norm_num)).trans
          ((hr _ _ hlt).trans (le_add_of_nonneg_right (by unfold d; split <;> norm_num))))
  have H' : ∑ x, (p x - √(p x) * √(q x)) ≤ ∑ x, (p x * d x - q x * d x) := by
    refine sum_le_sum fun x _ ↦ ?_
    unfold d
    split
    · next hx =>
      simp only [mul_one, sub_le_sub_iff_left]
      exact (mul_self_sqrt (hq x)).symm.le.trans
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hx.le) (sqrt_nonneg _))
    · next hx =>
      simp only [mul_zero, sub_zero, sub_nonpos]
      exact (mul_self_sqrt (hp x)).symm.le.trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_of_not_gt hx)) (sqrt_nonneg _))
  simp only [mul_add, sum_add_distrib] at H
  rw [sum_sub_distrib, sum_sub_distrib, hp₁] at H'
  linarith

end ProbabilityTheory
