/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.FullSymmetry

/-!
# Symmetric groups from a prime cycle and short orbit tests

A prime cycle longer than half the degree forces primitivity in a
transitive action. To prove transitivity it suffices to move every
point through more distinct images than the complement of the cycle.
In degree sixteen we use a thirteen-cycle and four distinct images.
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Equiv.Perm

variable {α G : Type*} [Fintype α] [DecidableEq α]

/-- Every block containing a moved point of a prime cycle is either
a singleton or contains the entire support of that cycle. -/
theorem IsCycle.support_subset_of_block {H : Subgroup (Perm α)} {σ : Perm α}
    (hc : σ.IsCycle) (hp : Nat.Prime (orderOf σ)) (hs : σ ∈ H)
    {B : Set α} (hb : IsBlock H B) (hn : B.Nontrivial)
    {a : α} (ha : a ∈ B) (hma : σ a ≠ a) : (↑σ.supportFinset : Set α) ⊆ B := by
  obtain ⟨b, hB, hba⟩ := hn.exists_ne a
  have h : ∃ k : ℕ, (σ ^ k).IsCycle ∧ (σ ^ k).supportFinset = σ.supportFinset ∧
      ((⟨σ, hs⟩ : H) ^ k) • B = B := by
    by_cases hfix : σ b = b
    · refine ⟨1, by simpa using hc, by rw [pow_one], ?_⟩
      rw [pow_one]
      exact hb.smul_eq_of_mem hB (show σ b ∈ B by rwa [hfix])
    obtain ⟨k, hk⟩ := hc.exists_pow_eq hma hfix
    have hnd : ¬ orderOf σ ∣ k := by
      intro hd
      rw [orderOf_dvd_iff_pow_eq_one.mp hd, one_apply] at hk
      exact hba hk.symm
    exact ⟨k, hc.pow_iff.mpr (hp.coprime_iff_not_dvd.mpr hnd).symm,
      hc.supportFinset_pow_eq_iff.mpr hnd, hb.smul_eq_of_mem ha (by
        change (σ ^ k) a ∈ B
        rwa [hk])⟩
  obtain ⟨k, hk, he, hm⟩ := h
  have hv (x : α) (hx : x ∈ σ.supportFinset) : (σ ^ k) x ≠ x :=
    mem_supportFinset_iff.mp (he.symm ▸ hx)
  intro c hcm
  obtain ⟨j, hj⟩ := hk.exists_pow_eq (hv a (mem_supportFinset_iff.mpr hma)) (hv c hcm)
  rw [← hj]
  clear hj
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ', mul_apply]
    exact hm ▸ (Set.smul_mem_smul_set (a := (⟨σ, hs⟩ : H) ^ k) ih)

omit [DecidableEq α] in
/-- A cycle of prime order larger than half the degree forces primitivity
once transitivity is known. -/
theorem isPreprimitive_of_long_prime_cycle (H : Subgroup (Perm α)) [IsPretransitive H α]
    {σ : Perm α} (hs : σ ∈ H) (hc : σ.IsCycle) (hp : Nat.Prime (orderOf σ))
    (hl : Fintype.card α < 2 * orderOf σ) : IsPreprimitive H α := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < σ.supportFinset.card from hc.orderOf ▸ hp.pos)
  apply IsPreprimitive.of_isTrivialBlock_base a
  intro B hb hB
  rcases B.subsingleton_or_nontrivial with h | h
  · exact .inl h
  have hcard := Set.ncard_mono
    (hc.support_subset_of_block hp hs hB h hb (mem_supportFinset_iff.mp ha))
  rw [Set.ncard_coe_finset] at hcard
  rw [hc.orderOf] at hl
  exact .inr (hB.eq_univ_of_card_lt (by rw [Nat.card_eq_fintype_card]; omega))

omit [Fintype α] [DecidableEq α] in
/-- A segment of a cyclic orbit is injective if none of the positive
powers shorter than the segment fixes its first point. -/
theorem injective_orbit_segment {δ : Perm α} {x : α} {m : ℕ}
    (hn : ∀ n : ℕ, 0 < n → n < m → (δ ^ n) x ≠ x) :
    Function.Injective fun j : Fin m => (δ ^ (j : ℕ)) x := by
  have ne (i j : Fin m) (hij : i < j) : (δ ^ (i : ℕ)) x ≠ (δ ^ (j : ℕ)) x := by
    intro e
    apply hn (j - i) (by omega) (by omega)
    apply (δ ^ (i : ℕ)).injective
    rw [← mul_apply, ← pow_add, Nat.add_sub_of_le hij.le, e]
  exact fun i j e => le_antisymm (not_lt.mp (fun h => ne j i h e.symm))
    (not_lt.mp (fun h => ne i j h e))

/-- Short pieces of a second permutation's orbits suffice to connect
all points to a fixed cycle. -/
theorem isPretransitive_of_cycle_and_images (H : Subgroup (Perm α)) {σ δ : Perm α}
    (hs : σ ∈ H) (hc : σ.IsCycle) (hd : δ ∈ H) {n : ℕ}
    (hn : Fintype.card α < σ.supportFinset.card + n)
    (hi : ∀ x, Function.Injective fun j : Fin n => (δ ^ (j : ℕ)) x) :
    IsPretransitive H α := by
  have move (x : α) : ∃ i : Fin n, σ ((δ ^ (i : ℕ)) x) ≠ (δ ^ (i : ℕ)) x := by
    by_contra! h
    let f (j : Fin n) : ↥(σ.supportFinsetᶜ : Finset α) :=
      ⟨(δ ^ (j : ℕ)) x, Finset.mem_compl.mpr fun e => mem_supportFinset_iff.mp e (h j)⟩
    have he := Fintype.card_le_of_injective f (fun i j hij => hi x (congrArg Subtype.val hij))
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl] at he
    have := Finset.card_le_univ σ.supportFinset
    omega
  constructor
  intro a b
  obtain ⟨i, hi⟩ := move a
  obtain ⟨j, hj⟩ := move b
  obtain ⟨k, hk⟩ := hc.exists_pow_eq hi hj
  refine ⟨((⟨δ, hd⟩ : H) ^ (j : ℕ))⁻¹ * (⟨σ, hs⟩ : H) ^ k *
    (⟨δ, hd⟩ : H) ^ (i : ℕ), ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact hk

/-- A surjectivity criterion for permutation representations using a
prime cycle, a transposition and a lower bound on orbit sizes. -/
theorem surjective_of_prime_cycle_and_images [Group G] (φ : G →* Perm α)
    {σ δ τ : Perm α} (hs : σ ∈ φ.range) (hc : σ.IsCycle) (hp : Nat.Prime (orderOf σ))
    (hl : Fintype.card α < 2 * orderOf σ) (hd : δ ∈ φ.range) {n : ℕ}
    (hn : Fintype.card α < σ.supportFinset.card + n)
    (hi : ∀ x, Function.Injective fun j : Fin n => (δ ^ (j : ℕ)) x)
    (ht : τ ∈ φ.range) (hw : τ.IsSwap) : Function.Surjective φ := by
  let _ := isPretransitive_of_cycle_and_images φ.range hs hc hd hn hi
  exact MonoidHom.range_eq_top.mp (subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (isPreprimitive_of_long_prime_cycle φ.range hs hc hp hl) τ hw ht)

end Equiv.Perm
