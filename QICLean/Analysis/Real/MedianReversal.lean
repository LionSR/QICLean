/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import QICLean.Init.EmptyIndex

/-!
# A single involution for all monotone transforms of a real profile

Pair extrema, then repeat on the remaining sites. This gives an involution
interchanging the two sides of a median. Ties, odd cardinality and empty
supports require no convention for ordering the sites.
-/

@[expose] public section

open Equiv

namespace Finset

variable {V : Type*} {D S : Finset V} {f g : V → ℝ} {m a b : ℝ} {π : Perm V}

/-- A reversal on `S` about `m` fixes every exterior site, and `m`
lies between each value and the value of its partner. -/
structure IsMedianReversal (S : Finset V) (f : V → ℝ) (m : ℝ) (π : Perm V) : Prop where
  /-- The pairing is an involution. -/
  inv_eq : π⁻¹ = π
  /-- No exterior site moves. -/
  fix : ∀ x ∉ S, π x = x
  /-- A fixed point inside the support must have value `m`. -/
  between : ∀ x ∈ S, f x ≤ m ∧ m ≤ f (π x) ∨ f (π x) ≤ m ∧ m ≤ f x

theorem IsMedianReversal.mem_iff (h : IsMedianReversal S f m π) (x : V) :
    x ∈ S ↔ π x ∈ S := by
  constructor
  · intro hx
    by_contra he
    apply he
    rw [π.injective (h.fix _ he)]
    exact hx
  · intro hx
    by_contra he
    exact he ((h.fix _ he) ▸ hx)

/-- Reuse the pairing after an arbitrary monotone transformation,
including a cut at any threshold. -/
theorem IsMedianReversal.map (h : IsMedianReversal S f m π) {u : ℝ → ℝ}
    (hu : Monotone u) : IsMedianReversal S (u ∘ f) (u m) π := by
  refine ⟨h.inv_eq, h.fix, fun x hx ↦ ?_⟩
  rcases h.between x hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact .inl ⟨hu ha, hu hb⟩
  · exact .inr ⟨hu ha, hu hb⟩

/-- Recursive pairing of the lowest and highest remaining values.
The center stays inside any bounding interval. -/
theorem exists_medianReversal_in (S : Finset V) (f : V → ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ S, a ≤ f x ∧ f x ≤ b) :
    ∃ m ∈ Set.Icc a b, ∃ π, IsMedianReversal S f m π := by
  classical
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨a, ⟨le_rfl, hab⟩, 1, inv_one, fun _ _ ↦ rfl, by simp [he]⟩
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image f hne
    obtain ⟨y, hy, hmax⟩ := S.exists_max_image f hne
    by_cases he : x = y
    · subst y
      exact ⟨f x, h x hx, 1, inv_one, fun _ _ ↦ rfl,
        fun z hz ↦ .inl ⟨hmax z hz, hmin z hz⟩⟩
    let U := (S.erase x).erase y
    have hu : U ⊂ S := (erase_subset _ _).trans_ssubset (erase_ssubset hx)
    obtain ⟨m, hm, τ, ht⟩ := ih U hu (hmin y hy)
      (fun z hz ↦ ⟨hmin z (hu.1 hz), hmax z (hu.1 hz)⟩)
    have htx := ht.fix x (by simp [U])
    have hty := ht.fix y (by simp [U])
    refine ⟨m, ⟨(h x hx).1.trans hm.1, hm.2.trans (h y hy).2⟩, τ * swap x y,
      ?_, ?_, ?_⟩
    · rw [mul_inv_rev, ht.inv_eq, swap_inv, mul_swap_eq_swap_mul τ, htx, hty]
    · intro z hz
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hz).symm
        (ne_of_mem_of_not_mem hy hz).symm, ht.fix z (fun hu' ↦ hz (hu.1 hu'))]
    intro z hz
    by_cases hzx : z = x
    · subst z
      rw [Perm.mul_apply, swap_apply_left, hty]
      exact .inl hm
    by_cases hzy : z = y
    · subst z
      rw [Perm.mul_apply, swap_apply_right, htx]
      exact .inr hm
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hzy]
    exact ht.between z (mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩)

theorem exists_medianReversal (S : Finset V) (f : V → ℝ) :
    ∃ m π, IsMedianReversal S f m π := by
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨0, 1, inv_one, fun _ _ ↦ rfl, by simp [he]⟩
  obtain ⟨_, -, hmin⟩ := S.exists_min_image f hne
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image f hne
  obtain ⟨m, -, h⟩ := exists_medianReversal_in S f (hmin y hy)
    (fun z hz ↦ ⟨hmin z hz, hmax z hz⟩)
  exact ⟨m, h⟩

end Finset
