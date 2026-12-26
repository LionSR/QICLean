/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Monotone couplings on finite distributive lattices

The four-functions inequality bounds the dual objective for transport along the order.
Separating the pair of laws from the convex hull of ordered pairs of point masses then
gives a contradiction. Both marginals may vanish on part of the lattice.

* R. Holley, *Remarks on the FKG inequalities*, Comm. Math. Phys. 36 (1974), 227–231.
* V. Strassen, *The existence of probability measures with given marginals*,
  Ann. Math. Statist. 36 (1965), 423–439.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] [DistribLattice α] {p q : α → ℝ}

/-- The two test functions need only be ordered across ordered pairs in the supports. -/
theorem sum_mul_le_sum_mul_of_holley (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (h : ∀ x y, p x * q y ≤ p (x ⊓ y) * q (x ⊔ y))
    (f g : α → ℝ) (hfg : ∀ x y, 0 < p x → 0 < q y → x ≤ y → f x ≤ g y) :
    ∑ x, p x * f x ≤ ∑ y, q y * g y := by
  obtain ⟨c, hc⟩ := ((Set.finite_range f).union (Set.finite_range g)).bddBelow
  have hf (x : α) : 0 ≤ f x - c := sub_nonneg.mpr (hc (.inl ⟨x, rfl⟩))
  have hg (x : α) : 0 ≤ g x - c := sub_nonneg.mpr (hc (.inr ⟨x, rfl⟩))
  have H := four_functions_theorem_univ (fun x ↦ p x * (f x - c)) q p
    (fun y ↦ q y * (g y - c)) (fun x ↦ mul_nonneg (hp x) (hf x)) hq hp
    (fun y ↦ mul_nonneg (hq y) (hg y)) (by
      intro x y
      rw [mul_right_comm, ← mul_assoc]
      rcases (mul_nonneg (hp x) (hq y)).eq_or_lt with he | ht
      · rw [← he, zero_mul]
        exact mul_nonneg (mul_nonneg (hp _) (hq _)) (hg _)
      · have hx := pos_of_mul_pos_left ht (hq y)
        have hy := pos_of_mul_pos_right (ht.trans_le (h x y)) (hp _)
        exact mul_le_mul (h x y) (sub_le_sub_right (hfg x _ hx hy le_sup_left) _)
          (hf x) (mul_nonneg (hp _) (hq _)))
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, hp₁, hq₁, one_mul, mul_one,
    sub_le_sub_iff_right] using H

/-- A coupling of probability masses satisfying Holley's cross inequality. Each
pair belongs to the two positive supports, even at indices of weight zero. -/
theorem exists_monotone_coupling_of_holley (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (h : ∀ x y, p x * q y ≤ p (x ⊓ y) * q (x ⊔ y)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (x y : ι → α),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, 0 < p (x i) ∧ 0 < q (y i) ∧ x i ≤ y i) ∧
      (∀ f : α → ℝ, ∑ i, w i * f (x i) = ∑ a, p a * f a) ∧
      (∀ f : α → ℝ, ∑ i, w i * f (y i) = ∑ a, q a * f a) := by
  classical
  let δ (a : α) : α → ℝ := fun b ↦ if a = b then 1 else 0
  let I := {a : α × α // 0 < p a.1 ∧ 0 < q a.2 ∧ a.1 ≤ a.2}
  let v (a : I) := (δ a.val.1, δ a.val.2)
  have hc : (p, q) ∈ convexHull ℝ (Set.range v) := by
    by_contra hn
    obtain ⟨L, c, hl, hc⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((Set.finite_range v).isCompact_convexHull ℝ).isClosed hn
    have H := sum_mul_le_sum_mul_of_holley hp hq hp₁ hq₁ h
      (fun a ↦ L (δ a, 0)) (fun b ↦ c - L (0, δ b)) (by
        intro a b ha hb hab
        have hL := hl _ (subset_convexHull ℝ _ (Set.mem_range_self (f := v)
          ⟨(a, b), ha, hb, hab⟩))
        apply le_sub_iff_add_le.mpr
        rw [← map_add]
        simpa [v] using hL.le)
    have h₁ : ∑ a, p a • (δ a, (0 : α → ℝ)) = (p, 0) := by
      ext b <;> simp [Prod.fst_sum, Prod.snd_sum, δ]
    have h₂ : ∑ b, q b • ((0 : α → ℝ), δ b) = (0, q) := by
      ext b <;> simp [Prod.fst_sum, Prod.snd_sum, δ]
    have hL := congrArg L h₁
    have hR := congrArg L h₂
    simp only [map_sum, map_smul, smul_eq_mul] at hL hR
    rw [hL] at H
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq₁, one_mul, hR] at H
    apply hc.not_ge
    simpa [← map_add] using le_sub_iff_add_le.mp H
  obtain ⟨ι, _, w, z, hw, hw₁, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hc
  choose a ha using hz
  simp_rw [← ha] at he
  refine ⟨ι, inferInstance, w, fun i ↦ (a i).val.1, fun i ↦ (a i).val.2,
    hw, hw₁, fun i ↦ (a i).property, ?_, ?_⟩
  · intro f
    have h₁ := congrArg Prod.fst he
    change _ = p at h₁
    conv_rhs => rw [← h₁, Prod.fst_sum]
    simp only [v, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    simp [δ]
  · intro f
    have h₂ := congrArg Prod.snd he
    change _ = q at h₂
    conv_rhs => rw [← h₂, Prod.snd_sum]
    simp only [v, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    simp [δ]

end ProbabilityTheory
