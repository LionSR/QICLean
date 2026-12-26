/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.BinaryGaussSum
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Gauss sums over the orthogonal of an isotropic subgroup

Let `Q : W → ZMod 2` have an additive polar `B`, and let `H` be a subgroup on which `Q` vanishes.
Averaging over translations by `H` restricts the Gauss sum `Σ_x (-1)^{Q(x)}` to the vectors
orthogonal to `H`. If `Q` also vanishes there, the Gauss sum is the number of these vectors.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace BinaryGaussSum

variable {W : Type*} [AddCommGroup W] [Fintype W] (Q : W → ZMod 2)

/-- The vectors whose polar with every element of `H` vanishes. -/
noncomputable def perp (H : AddSubgroup W) : Finset W :=
  open scoped Classical in univ.filter fun x ↦ ∀ b ∈ H, polar Q x b = 0

theorem mem_perp {H : AddSubgroup W} {x : W} : x ∈ perp Q H ↔ ∀ b ∈ H, polar Q x b = 0 := by
  classical
  simp [perp]

/-- **The Gauss sum over an isotropic subgroup.** If `Q` vanishes on the subgroup `H` and on the
vectors orthogonal to `H`, then `Σ_x (-1)^{Q(x)}` is the number of vectors orthogonal to `H`. -/
theorem sum_sgn_eq_card_perp (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z)
    (H : AddSubgroup W) (hH : ∀ b ∈ H, Q b = 0) (hperp : ∀ x ∈ perp Q H, Q x = 0) :
    ∑ x, sgn (Q x) = (perp Q H).card := by
  classical
  have hpol (x b : W) (hb : b ∈ H) : sgn (Q (x + b)) = sgn (Q x) * sgn (polar Q x b) := by
    have : Q (x + b) = Q x + Q b + polar Q x b := by simp only [polar]; ring
    rw [this, hH b hb, add_zero, sgn_add]
  -- the character `b ↦ polar Q x b` of `H`
  let χ (x : W) : H →+ ZMod 2 :=
    { toFun := fun b ↦ polar Q x b
      map_zero' := by
        have h := hQ x 0 0
        simp only [add_zero] at h
        have h2 (t : ZMod 2) : t = t + t → t = 0 := by revert t; decide
        exact h2 _ h
      map_add' := fun b c ↦ hQ x b c }
  have hχ (x : W) : ∑ b : H, sgn (polar Q x b) =
      if x ∈ perp Q H then (Fintype.card H : ℤ) else 0 := by
    have := sum_sgn_addMonoidHom (χ x)
    simp only [χ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    have e : (∀ b : H, polar Q x b = 0) ↔ x ∈ perp Q H := by
      rw [mem_perp]; exact ⟨fun h b hb ↦ h ⟨b, hb⟩, fun h b ↦ h b b.property⟩
    by_cases h : x ∈ perp Q H
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (e.mpr h) h',
      ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (e.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  have hcard : (0 : ℤ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have key : (Fintype.card H : ℤ) * ∑ x, sgn (Q x) =
      (Fintype.card H : ℤ) * (perp Q H).card := by
    calc (Fintype.card H : ℤ) * ∑ x, sgn (Q x)
        = ∑ b : H, ∑ x, sgn (Q (x + b)) := by
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact (Equiv.sum_comp (Equiv.addRight (b : W)) fun x ↦ sgn (Q x)).symm
      _ = ∑ x, sgn (Q x) * ∑ b : H, sgn (polar Q x b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ hpol x b b.property
      _ = ∑ x ∈ perp Q H, (Fintype.card H : ℤ) := by
          simp only [hχ, mul_ite, mul_zero]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext x; simp [perp]) fun x hx ↦ ?_
          rw [hperp x (by simpa [perp] using hx), sgn_zero, one_mul]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_left_cancel₀ hcard.ne' key

omit [Fintype W] in
/-- If `Q` vanishes on each vector of a family and the polar vanishes on every pair, then `Q`
vanishes on the sum. -/
theorem eq_zero_sum {ι : Type*} (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z)
    (s : Finset ι) (y : ι → W) (h0 : ∀ i ∈ s, Q (y i) = 0)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, polar Q (y i) (y j) = 0) : Q (∑ i ∈ s, y i) = 0 := by
  classical
  have hpol0 (x : W) : polar Q x 0 = 0 := by
    have h := hQ x 0 0
    simp only [add_zero] at h
    have h2 (t : ZMod 2) : t = t + t → t = 0 := by revert t; decide
    exact h2 _ h
  induction s using Finset.induction_on with
  | empty => simpa using Q_zero (Q := Q) hQ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : Q (∑ i ∈ s, y i) = 0 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj ↦ h1 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have hp : polar Q (y a) (∑ i ∈ s, y i) = 0 := by
      have : ∀ t : Finset ι, t ⊆ s → polar Q (y a) (∑ i ∈ t, y i) = 0 := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using hpol0 (y a)
        | insert b t hb ih' =>
          intro ht
          rw [Finset.sum_insert hb, hQ, ih' ((Finset.subset_insert b t).trans ht),
            h1 a (Finset.mem_insert_self a s) b
              (Finset.mem_insert_of_mem (ht (Finset.mem_insert_self b t))), add_zero]
      exact this s (Finset.Subset.refl s)
    have : Q (y a + ∑ i ∈ s, y i) =
        polar Q (y a) (∑ i ∈ s, y i) + Q (y a) + Q (∑ i ∈ s, y i) := by
      simp only [polar]; ring
    rw [this, hp, h0 a (Finset.mem_insert_self a s), hs]; simp

end BinaryGaussSum
