/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Gauss sums of binary quadratic functions

Let `Q : W → ZMod 2` be a function on a finite abelian group whose polar
`B(x, y) = Q(x + y) - Q(x) - Q(y)` is additive. The Gauss sum `G = Σ_x (-1)^{Q(x)}` satisfies
`G² = |W| Σ_{z ∈ R} (-1)^{Q(z)}`, where `R` is the radical of `B`. If moreover `Q` is invariant
under a map `Ω` of order three without nonzero fixed points, then `G ≡ 1 (mod 3)`, hence `G ≠ 0` and
`G = (-2)^j` with `4^j = |W| |R|`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace BinaryGaussSum

/-- The sign `(-1)^t` of `t : ZMod 2` as an integer. -/
def sgn (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

theorem sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases h s with rfl | rfl <;> rcases h t with rfl | rfl <;> decide

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

@[simp] theorem sgn_one : sgn 1 = -1 := rfl

variable {W : Type*} [AddCommGroup W] [Fintype W]

/-- The sum of the signs of an additive map vanishes unless the map vanishes. -/
theorem sum_sgn_addMonoidHom (φ : W →+ ZMod 2) :
    ∑ x, sgn (φ x) = if ∀ x, φ x = 0 then (Fintype.card W : ℤ) else 0 := by
  split_ifs with h
  · simp [h, Finset.card_univ]
  · push Not at h
    obtain ⟨x₀, hx₀⟩ := h
    have hx₁ : φ x₀ = 1 := by
      have h2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
      exact (h2 _).resolve_left hx₀
    have e := Equiv.sum_comp (Equiv.addRight x₀) fun x ↦ sgn (φ x)
    simp only [Equiv.coe_addRight, map_add, sgn_add, hx₁, sgn_one, mul_neg, mul_one,
      Finset.sum_neg_distrib] at e
    linarith

variable (Q : W → ZMod 2)

/-- The polar `B(x, y) = Q(x + y) - Q(x) - Q(y)`. -/
def polar (x y : W) : ZMod 2 := Q (x + y) - Q x - Q y

omit [Fintype W] in
theorem polar_comm (x y : W) : polar Q x y = polar Q y x := by
  simp only [polar, add_comm x y]; ring

/-- The radical of the polar. -/
def radical : Finset W := univ.filter fun z ↦ ∀ x, polar Q x z = 0

variable {Q}

/-- The polar as an additive map in the first argument. -/
def polarHom (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z) (z : W) :
    W →+ ZMod 2 where
  toFun x := polar Q x z
  map_zero' := by
    have h := hQ z 0 0
    rw [add_zero] at h
    have : polar Q z 0 = 0 := by
      have h2 (x : ZMod 2) : x = x + x → x = 0 := by revert x; decide
      exact h2 _ h
    change polar Q 0 z = 0
    rw [polar_comm]; exact this
  map_add' x y := by
    change polar Q (x + y) z = polar Q x z + polar Q y z
    rw [polar_comm, hQ, polar_comm Q z x, polar_comm Q z y]

omit [Fintype W] in
theorem Q_zero (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z) : Q 0 = 0 := by
  have h := (polarHom hQ 0).map_zero
  change polar Q 0 0 = 0 at h
  simp only [polar, add_zero] at h
  have h2 (x : ZMod 2) : x - x - x = 0 → x = 0 := by revert x; decide
  exact h2 _ h

/-- **The square of a Gauss sum.** -/
theorem sq_sum_sgn (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z) :
    (∑ x, sgn (Q x)) ^ 2 = Fintype.card W * ∑ z ∈ radical Q, sgn (Q z) := by
  classical
  have hpol (x z : W) : Q (x + z) = Q x + Q z + polar Q x z := by simp only [polar]; ring
  rw [sq, Finset.sum_mul_sum]
  have h1 (x : W) : ∑ y, sgn (Q x) * sgn (Q y) = ∑ z, sgn (Q z) * sgn (polar Q x z) := by
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Equiv.coe_addLeft, hpol, sgn_add]
    have hs (t : ZMod 2) : sgn t * sgn t = 1 := by
      rw [← sgn_add]; simp [CharTwo.add_self_eq_zero]
    calc sgn (Q x) * (sgn (Q x) * sgn (Q z) * sgn (polar Q x z))
        = (sgn (Q x) * sgn (Q x)) * (sgn (Q z) * sgn (polar Q x z)) := by ring
      _ = _ := by rw [hs, one_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h2 (z : W) : ∑ x, sgn (polar Q x z) =
      if z ∈ radical Q then (Fintype.card W : ℤ) else 0 := by
    have := sum_sgn_addMonoidHom (polarHom hQ z)
    simp only [polarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    simp only [radical, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h3 : ∀ x, polar Q x z = 0 <;> simp [h3]
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _

/-- The radical as an additive subgroup. -/
def radicalSubgroup (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z) :
    AddSubgroup W where
  carrier := {z | ∀ x, polar Q x z = 0}
  add_mem' {a b} ha hb x := by rw [hQ, ha x, hb x, add_zero]
  zero_mem' x := by
    have h := (polarHom hQ x).map_zero
    change polar Q 0 x = 0 at h
    rw [polar_comm]; exact h
  neg_mem' {a} ha x := by
    have h := hQ x a (-a)
    rw [add_neg_cancel, ha x, zero_add] at h
    have h0 : polar Q x 0 = 0 := by
      have := (polarHom hQ x).map_zero
      change polar Q 0 x = 0 at this
      rw [polar_comm]; exact this
    rw [← h, h0]

theorem mem_radical_iff (z : W) : z ∈ radical Q ↔ ∀ x, polar Q x z = 0 := by
  simp [radical]

/-- On the radical, the sum of the signs is the number of its elements if `Q` vanishes there,
and zero otherwise. -/
theorem sum_radical_sgn [DecidableEq W]
    (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z) :
    ∑ z ∈ radical Q, sgn (Q z) =
      if ∀ z ∈ radical Q, Q z = 0 then ((radical Q).card : ℤ) else 0 := by
  have hadd (a b : W) (hb : b ∈ radical Q) : Q (a + b) = Q a + Q b := by
    have := (mem_radical_iff b).mp hb a
    simp only [polar] at this
    linear_combination this
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [h z hz]; rfl
  · push Not at h
    obtain ⟨z₀, hz₀, hq⟩ := h
    have hq1 : Q z₀ = 1 := by
      have h2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
      exact (h2 _).resolve_left hq
    have hmem (z : W) : z ∈ radical Q ↔ z + z₀ ∈ radical Q := by
      have hs := radicalSubgroup hQ
      constructor
      · intro hz
        exact (mem_radical_iff _).mpr ((radicalSubgroup hQ).add_mem
          ((mem_radical_iff z).mp hz) ((mem_radical_iff z₀).mp hz₀))
      · intro hz
        have := (radicalSubgroup hQ).sub_mem (x := z + z₀) (y := z₀)
          ((mem_radical_iff _).mp hz) ((mem_radical_iff z₀).mp hz₀)
        rw [add_sub_cancel_right] at this
        exact (mem_radical_iff z).mpr this
    have e : ∑ z ∈ radical Q, sgn (Q z) = ∑ z ∈ radical Q, sgn (Q (z + z₀)) := by
      refine Finset.sum_nbij' (· - z₀) (· + z₀)
        (fun z hz ↦ (hmem _).mpr (by rwa [sub_add_cancel])) (fun z hz ↦ (hmem z).mp hz)
        (fun z _ ↦ by simp) (fun z _ ↦ by simp) (fun z _ ↦ by simp)
    simp only [hadd _ _ hz₀, sgn_add, hq1, sgn_one, mul_neg, mul_one,
      Finset.sum_neg_distrib] at e
    linarith

/-- **Orbits of a map of order three.** If `Q` is invariant under a map `Ω` with `Ω³ = 1` whose
only fixed point is `0`, then the Gauss sum is `1` modulo `3`. -/
theorem sum_sgn_modEq_one (hQ0 : Q 0 = 0) (Ω : W →+ W) (hΩ : ∀ x, Ω (Ω (Ω x)) = x)
    (hfix : ∀ x, Ω x = x → x = 0) (hΩQ : ∀ x, Q (Ω x) = Q x) :
    ∑ x, sgn (Q x) ≡ 1 [ZMOD 3] := by
  classical
  have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard (c : ZMod 2) : Fintype.card {x // Q x = c} ≡
      (if c = 0 then 1 else 0) [MOD 3] := by
    let f : {x // Q x = c} → {x // Q x = c} := fun x ↦ ⟨Ω x.val, by rw [hΩQ]; exact x.property⟩
    have hf : f^[3 ^ 1] = id := by
      funext x
      apply Subtype.ext
      simp [f, Function.iterate_succ, hΩ]
    have h := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
    refine h.trans ?_
    have hfp : Fintype.card (Function.fixedPoints f) = if c = 0 then 1 else 0 := by
      split_ifs with hc
      · subst hc
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨0, hQ0⟩, ?_⟩, ?_⟩
        · apply Subtype.ext
          change Ω 0 = 0
          exact map_zero Ω
        · rintro ⟨⟨x, hx⟩, hxf⟩
          have : Ω x = x := congrArg Subtype.val hxf
          have := hfix x this
          subst this
          rfl
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨⟨x, hx⟩, hxf⟩ ↦ hc ?_⟩
        have : Ω x = x := congrArg Subtype.val hxf
        rw [← hx, hfix x this, hQ0]
    rw [hfp]
  have hsplit : ∑ x, sgn (Q x) =
      (Fintype.card {x // Q x = 0} : ℤ) - Fintype.card {x // Q x = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases h2 (Q x) with h | h <;> simp [h, sgn]
  rw [hsplit]
  have h0 := Int.natCast_modEq_iff.mpr (hcard 0)
  have h1 := Int.natCast_modEq_iff.mpr (hcard 1)
  simp only [ite_true, one_ne_zero, ite_false, Nat.cast_one, Nat.cast_zero] at h0 h1
  simpa using h0.sub h1

theorem card_radical_dvd (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z) :
    (radical Q).card ∣ Fintype.card W := by
  have h := AddSubgroup.card_addSubgroup_dvd_card (radicalSubgroup hQ)
  have e : Nat.card (radicalSubgroup hQ) = (radical Q).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by
      rw [mem_radical_iff]; rfl)
  rwa [e, Nat.card_eq_fintype_card] at h

/-- **The value of a Gauss sum with a symmetry of order three.** If the number of elements of
`W` is a power of `2`, then `Σ_x (-1)^{Q(x)} = (-2)^j` with `4^j = |W| |R|`. -/
theorem sum_sgn_eq_neg_two_pow (hQ : ∀ x y z, polar Q x (y + z) = polar Q x y + polar Q x z)
    (Ω : W →+ W) (hΩ : ∀ x, Ω (Ω (Ω x)) = x) (hfix : ∀ x, Ω x = x → x = 0)
    (hΩQ : ∀ x, Q (Ω x) = Q x) (hW : ∃ a, Fintype.card W = 2 ^ a) :
    ∃ j : ℕ, ∑ x, sgn (Q x) = (-2) ^ j ∧ 4 ^ j = Fintype.card W * (radical Q).card := by
  classical
  have hmod := sum_sgn_modEq_one (Q_zero hQ) Ω hΩ hfix hΩQ
  set G := ∑ x, sgn (Q x) with hGdef
  have hG0 : G ≠ 0 := by
    intro h
    rw [h] at hmod
    exact absurd hmod (by decide)
  have hsq := sq_sum_sgn hQ
  rw [sum_radical_sgn hQ, ← hGdef] at hsq
  split_ifs at hsq with hR
  swap
  · rw [mul_zero] at hsq
    exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hsq) hG0
  obtain ⟨a, ha⟩ := hW
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (ha ▸ card_radical_dvd hQ)
  have hsq' : G.natAbs ^ 2 = 2 ^ (a + b) := by
    have : ((G.natAbs ^ 2 : ℕ) : ℤ) = ((2 ^ (a + b) : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, hsq, ha, hb, pow_add]
      push_cast; ring
    exact_mod_cast this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Dvd.intro _ (by rw [← sq]; exact hsq') : G.natAbs ∣ 2 ^ (a + b))
  refine ⟨k, ?_, ?_⟩
  · have h2 : (2 : ℤ) ^ k ≡ (-1) ^ k [ZMOD 3] := Int.ModEq.pow k (by decide)
    have hneg : ¬ ((-1 : ℤ) ≡ 1 [ZMOD 3]) := by decide
    rcases Int.natAbs_eq G with hG | hG <;> rw [hk] at hG <;> push_cast at hG <;>
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [hG]; simp [← two_mul, pow_mul]
    · exfalso
      rw [hG] at hmod
      have := hmod.symm.trans h2
      simp [pow_add, pow_mul] at this
      exact hneg this.symm
    · exfalso
      rw [hG] at hmod
      have := (hmod.symm.trans h2.neg)
      simp [← two_mul, pow_mul] at this
      exact hneg this.symm
    · rw [hG]; simp [pow_add, pow_mul]
  · have : ((4 : ℕ) ^ k : ℤ) = G ^ 2 := by
      rw [← Int.natAbs_sq, hk]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq] at this
    exact_mod_cast this

end BinaryGaussSum
