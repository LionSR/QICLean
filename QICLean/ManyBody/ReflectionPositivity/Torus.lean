/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.Reflection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Reflections of the discrete torus

The torus `(ℤ/ℓ)^d` with an even side `ℓ = 2m`, and its reflections across planes that cut
edges: the reflection of the coordinate `i` across the plane between `a` and `a + 1` maps `xᵢ`
to `2a + 1 - xᵢ`. The plane at `a` and the antipodal one cut the torus into two halves, which the
reflection exchanges.

## Main definitions

* `ManyBody.Torus`: the torus `(ℤ/ℓ)^d`.
* `ManyBody.nearestNeighbour`: the number of ways to write a displacement as `± eⱼ`, which is
  the nearest-neighbour coupling on `ℤ^d` made periodic.
* `ManyBody.torusReflection`: the torus as two halves exchanged by a reflection.

## Main results

* `ManyBody.isReflectionPositive_nearestNeighbour`: nonnegative multiples of the
  nearest-neighbour coupling are reflection positive.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, equation `eq:J-per` and Section `sec RP`.
-/

@[expose] public section

namespace ManyBody

/-- The discrete torus `(ℤ/ℓ)^d`. -/
abbrev Torus (d ℓ : ℕ) := Fin d → ZMod ℓ

variable {d m : ℕ}

/-- The nearest-neighbour coupling of `ℤ^d`, equal to one at the displacements `± eⱼ` and zero
elsewhere, made periodic with period `ℓ` (arXiv:2204.12896, equation `eq:J-per`): the sum over
`j` and over the two signs of the indicator of `z = ± eⱼ`. For `ℓ ≥ 3` it is the indicator of the
nearest neighbours of the origin of the torus; for `ℓ = 2` the two signs give the same site. -/
def nearestNeighbour {ℓ : ℕ} (z : Torus d ℓ) : ℝ :=
  ∑ j, ((if z = Pi.single j 1 then 1 else 0) + (if z = -Pi.single j 1 then 1 else 0))

/-- The reflection of the coordinate `i` across the plane between `a` and `a + 1`. -/
def torusReflect {ℓ : ℕ} (i : Fin d) (a : ZMod ℓ) (x : Torus d ℓ) : Torus d ℓ :=
  Function.update x i (2 * a + 1 - x i)

theorem torusReflect_self {ℓ : ℕ} (i : Fin d) (a : ZMod ℓ) (x : Torus d ℓ) :
    torusReflect i a x i = 2 * a + 1 - x i := by
  simp [torusReflect]

theorem torusReflect_of_ne {ℓ : ℕ} {i j : Fin d} (h : j ≠ i) (a : ZMod ℓ) (x : Torus d ℓ) :
    torusReflect i a x j = x j := by
  simp [torusReflect, h]

@[simp]
theorem torusReflect_torusReflect {ℓ : ℕ} (i : Fin d) (a : ZMod ℓ) (x : Torus d ℓ) :
    torusReflect i a (torusReflect i a x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [torusReflect_self]
  · rw [torusReflect_of_ne h, torusReflect_of_ne h]

/-- The half of the torus on one side of the plane between `a` and `a + 1` and the antipodal
one: the sites with `xᵢ ∈ {a, a - 1, …, a - m + 1}`. -/
abbrev HalfTorus (m : ℕ) (i : Fin d) (a : ZMod (2 * m)) : Type :=
  {x : Torus d (2 * m) // (a - x i).val < m}

private theorem val_sub_torusReflect [NeZero m] (i : Fin d) (a : ZMod (2 * m))
    (x : Torus d (2 * m)) : (a - torusReflect i a x i).val < m ↔ ¬ (a - x i).val < m := by
  have h : a - torusReflect i a x i = -((a - x i) + 1) := by rw [torusReflect_self]; ring
  have hm := NeZero.pos m
  have hlt := ZMod.val_lt (a - x i)
  rw [h]
  generalize a - x i = t at *
  have h2 : (-(t + 1)).val = 2 * m - 1 - t.val := by
    have : -(t + 1) = ((2 * m - 1 - t.val : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
        ZMod.natCast_zmod_val]
      push_cast; ring
    rw [this, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The torus as two halves exchanged by the reflection of the coordinate `i` across the plane
between `a` and `a + 1`: the first half in place, the second one through the reflection. -/
def torusReflection (m : ℕ) [NeZero m] (i : Fin d) (a : ZMod (2 * m)) :
    HalfTorus m i a ⊕ HalfTorus m i a ≃ Torus d (2 * m) where
  toFun := Sum.elim (fun w ↦ w.val) (fun w ↦ torusReflect i a w.val)
  invFun x := if h : (a - x i).val < m then .inl ⟨x, h⟩ else
    .inr ⟨torusReflect i a x, by exact (val_sub_torusReflect i a x).mpr h⟩
  left_inv w := by
    rcases w with w | w
    · simp [w.property]
    · have h : ¬ (a - torusReflect i a w.val i).val < m := fun h ↦
        (val_sub_torusReflect i a w.val).mp h w.property
      simp [h]
  right_inv x := by
    by_cases h : (a - x i).val < m <;> simp [h]

theorem torusReflection_inl [NeZero m] (i : Fin d) (a : ZMod (2 * m)) (w : HalfTorus m i a) :
    torusReflection m i a (.inl w) = w.val := rfl

theorem torusReflection_inr [NeZero m] (i : Fin d) (a : ZMod (2 * m)) (w : HalfTorus m i a) :
    torusReflection m i a (.inr w) = torusReflect i a w.val := rfl

/-- Two sites of the first half such that one is adjacent to the reflection of the other are
equal. -/
theorem halfTorus_eq_of_adjacent [NeZero m] {i : Fin d} {a : ZMod (2 * m)}
    {w w' : HalfTorus m i a} {j : Fin d}
    (h : w.val - torusReflect i a w'.val = Pi.single j 1 ∨
      w.val - torusReflect i a w'.val = -Pi.single j 1) : w = w' := by
  set s := (a - w.val i).val with hs
  set t := (a - w'.val i).val with ht
  have hsm : s < m := w.property
  have htm : t < m := w'.property
  have hs' : (s : ZMod (2 * m)) = a - w.val i := ZMod.natCast_zmod_val _
  have ht' : (t : ZMod (2 * m)) = a - w'.val i := ZMod.natCast_zmod_val _
  have hi : ((s + t + 1 : ℕ) : ZMod (2 * m)) = -(w.val - torusReflect i a w'.val) i := by
    rw [Pi.sub_apply, torusReflect_self]; push_cast; rw [hs', ht']; ring
  -- the two sites are at the same distance from the plane
  have hst : j = i ∧ s = t := by
    by_cases hj : j = i
    · subst hj
      refine ⟨rfl, ?_⟩
      rcases h with h | h
      · rw [h, Pi.single_eq_same] at hi
        have h0 : ((s + t + 2 : ℕ) : ZMod (2 * m)) = 0 := by
          push_cast at hi ⊢; linear_combination hi
        obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have : c = 1 := by
          have h1 : 2 * m * c ≤ 2 * m * 1 := by omega
          have h2 := Nat.le_of_mul_le_mul_left h1 (by omega)
          have h3 : c ≠ 0 := by rintro rfl; omega
          omega
        subst this
        omega
      · rw [h, Pi.neg_apply, Pi.single_eq_same, neg_neg] at hi
        have h0 : ((s + t : ℕ) : ZMod (2 * m)) = 0 := by
          push_cast at hi ⊢; linear_combination hi
        have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (by omega)
        omega
    · exfalso
      have h0 : ((s + t + 1 : ℕ) : ZMod (2 * m)) = 0 := by
        rw [hi]
        rcases h with h | h <;> rw [h] <;> simp [Pi.single_eq_of_ne (Ne.symm hj)]
      have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (by omega)
      omega
  obtain ⟨rfl, hst⟩ := hst
  refine Subtype.ext (funext fun k ↦ ?_)
  by_cases hk : k = j
  · subst hk
    have : a - w.val k = a - w'.val k := by rw [← hs', ← ht', hst]
    simpa using this
  · have hk' : (w.val - torusReflect j a w'.val) k = 0 := by
      rcases h with h | h <;> rw [h] <;> simp [Pi.single_eq_of_ne hk]
    rwa [Pi.sub_apply, torusReflect_of_ne hk, sub_eq_zero] at hk'

theorem nearestNeighbour_neg {ℓ : ℕ} (z : Torus d ℓ) :
    nearestNeighbour (-z) = nearestNeighbour z := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm]
  simp only [neg_eq_iff_eq_neg, neg_neg]

theorem nearestNeighbour_nonneg {ℓ : ℕ} (z : Torus d ℓ) : 0 ≤ nearestNeighbour z :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num

theorem nearestNeighbour_ne_zero_iff {ℓ : ℕ} {z : Torus d ℓ} :
    nearestNeighbour z ≠ 0 ↔ ∃ j, z = Pi.single j 1 ∨ z = -Pi.single j 1 := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨j, ?_⟩
    by_contra hc
    rw [not_or] at hc
    simp [hc.1, hc.2] at hj
  · rintro ⟨j, hj⟩
    refine (Finset.sum_pos' (fun i _ ↦ by split_ifs <;> norm_num) ⟨j, Finset.mem_univ j, ?_⟩).ne'
    rcases hj with hj | hj <;> rw [ite_eq_left (c := z = _) hj] <;> split_ifs <;> norm_num

/-- Two neighbours of the torus are exchanged by a reflection across the plane between them. -/
theorem exists_torusReflection_of_adjacent [NeZero m] {x y : Torus d (2 * m)}
    (h : nearestNeighbour (x - y) ≠ 0) : ∃ i a w, x = torusReflection m i a (.inl w) ∧
      y = torusReflection m i a (.inr w) := by
  have hm := NeZero.pos m
  obtain ⟨j, hj⟩ := nearestNeighbour_ne_zero_iff.mp h
  have h2 : (2 : ZMod (2 * m)) * m = 0 := by exact_mod_cast ZMod.natCast_self (2 * m)
  have hne : ∀ k, k ≠ j → y k = x k := fun k hk ↦ by
    have : (x - y) k = 0 := by rcases hj with hj | hj <;> rw [hj] <;> simp [Pi.single_eq_of_ne hk]
    exact (sub_eq_zero.mp this).symm
  rcases hj with hj | hj
  · have hy : x j - y j = 1 := by rw [← Pi.sub_apply, hj, Pi.single_eq_same]
    refine ⟨j, x j + ((m - 1 : ℕ) : ZMod (2 * m)), ⟨x, ?_⟩, rfl, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [torusReflection_inr]
      funext k
      by_cases hk : k = j
      · subst hk
        have hc : ((m - 1 : ℕ) : ZMod (2 * m)) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
        rw [torusReflect_self]
        change y k = 2 * (x k + ((m - 1 : ℕ) : ZMod (2 * m))) + 1 - x k
        linear_combination -hy - h2 - 2 * hc
      · rw [torusReflect_of_ne hk, hne k hk]
  · have hy : x j - y j = -1 := by rw [← Pi.sub_apply, hj, Pi.neg_apply, Pi.single_eq_same]
    refine ⟨j, x j, ⟨x, ?_⟩, rfl, ?_⟩
    · rw [sub_self, ZMod.val_zero]; exact hm
    · rw [torusReflection_inr]
      funext k
      by_cases hk : k = j
      · subst hk
        rw [torusReflect_self]
        linear_combination -hy
      · rw [torusReflect_of_ne hk, hne k hk]

/-- A function on the torus that takes equal values at neighbours is constant. -/
theorem eq_of_eq_nearestNeighbour {ℓ : ℕ} [NeZero ℓ] {α : Type*} {f : Torus d ℓ → α}
    (hf : ∀ x y, nearestNeighbour (x - y) ≠ 0 → f x = f y) (x y : Torus d ℓ) : f x = f y := by
  -- the periods of `f` form a subgroup
  let P : AddSubgroup (Torus d ℓ) :=
    { carrier := {t | ∀ x, f (x + t) = f x}
      zero_mem' := fun x ↦ by rw [add_zero]
      add_mem' := fun {s t} hs ht x ↦ by rw [← add_assoc, ht, hs]
      neg_mem' := fun {t} ht x ↦ by rw [← ht (x + -t), neg_add_cancel_right] }
  have h1 : ∀ j, (Pi.single j 1 : Torus d ℓ) ∈ P := fun j x ↦
    hf _ _ (nearestNeighbour_ne_zero_iff.mpr ⟨j, .inl (add_sub_cancel_left _ _)⟩)
  have h2 : ∀ z, z ∈ P := fun z ↦ by
    rw [← Finset.univ_sum_single z]
    refine sum_mem fun j _ ↦ ?_
    have : (Pi.single j (z j) : Torus d ℓ) = (z j).val • Pi.single j 1 := by
      rw [← Pi.single_smul, nsmul_one, ZMod.natCast_zmod_val]
    rw [this]
    exact nsmul_mem (h1 j) _
  have := h2 (x - y) y
  rwa [add_sub_cancel] at this

/-- The nearest-neighbour coupling is invariant under the reflections. -/
theorem nearestNeighbour_torusReflect {ℓ : ℕ} (i : Fin d) (a : ZMod ℓ) (x y : Torus d ℓ) :
    nearestNeighbour (torusReflect i a x - torusReflect i a y) = nearestNeighbour (x - y) := by
  set z := x - y with hz
  have hr : torusReflect i a x - torusReflect i a y = Function.update z i (-z i) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [torusReflect_self, hz]
    · simp [torusReflect_of_ne hk, hk, hz]
  have hiff : ∀ c : Torus d ℓ, Function.update z i (-z i) = c ↔
      z = Function.update c i (-c i) := fun c ↦ by
    constructor
    · rintro rfl; simp
    · intro h; rw [h]; simp
  rw [hr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [if_congr (hiff _) rfl rfl, if_congr (hiff (-_)) rfl rfl]
  by_cases hj : j = i
  · subst hj
    have h1 : Function.update (Pi.single j 1 : Torus d ℓ) j (-(Pi.single j 1 : Torus d ℓ) j) =
        -Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have h2 : Function.update (-Pi.single j 1 : Torus d ℓ) j (-(-Pi.single j 1 : Torus d ℓ) j) =
        Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [h1, h2, add_comm]
  · have h0 : (Pi.single j 1 : Torus d ℓ) i = 0 := Pi.single_eq_of_ne (Ne.symm hj) 1
    have h1 : Function.update (Pi.single j 1 : Torus d ℓ) i (-(Pi.single j 1 : Torus d ℓ) i) =
        Pi.single j 1 := by rw [h0, neg_zero, ← h0, Function.update_eq_self]
    have h2 : Function.update (-Pi.single j 1 : Torus d ℓ) i (-(-Pi.single j 1 : Torus d ℓ) i) =
        -Pi.single j 1 := by
      have h0' : (-Pi.single j 1 : Torus d ℓ) i = 0 := by rw [Pi.neg_apply, h0, neg_zero]
      rw [h0', neg_zero, ← h0', Function.update_eq_self]
    rw [h1, h2]

/-- Nonnegative multiples of the nearest-neighbour coupling are reflection positive
(arXiv:2204.12896, proof of Lemma `lem RP fpart` for nearest-neighbour couplings). -/
theorem isReflectionPositive_nearestNeighbour [NeZero m] {J : ℝ} (hJ : 0 ≤ J) (i : Fin d)
    (a : ZMod (2 * m)) : IsReflectionPositive (torusReflection m i a)
      fun x y ↦ J * nearestNeighbour (x - y) := by
  classical
  refine ⟨fun x y ↦ ?_, fun w w' ↦ ?_, ?_⟩
  · rw [← nearestNeighbour_neg, neg_sub]
  · rw [torusReflection_inl, torusReflection_inl, torusReflection_inr, torusReflection_inr,
      nearestNeighbour_torusReflect]
  · have h : (Matrix.of fun w w' : HalfTorus m i a ↦ J * nearestNeighbour
        (torusReflection m i a (.inl w) - torusReflection m i a (.inr w'))) =
        Matrix.diagonal fun w ↦ J * nearestNeighbour (w.val - torusReflect i a w.val) := by
      ext w w'
      rw [Matrix.of_apply, Matrix.diagonal_apply, torusReflection_inl, torusReflection_inr]
      split_ifs with hw
      · rw [hw]
      · rw [nearestNeighbour, Finset.sum_eq_zero, mul_zero]
        intro j _
        rw [ite_eq_right fun h ↦ hw (halfTorus_eq_of_adjacent (.inl h)),
          ite_eq_right fun h ↦ hw (halfTorus_eq_of_adjacent (.inr h)), add_zero]
    rw [h]
    exact .diagonal fun w ↦ mul_nonneg hJ (nearestNeighbour_nonneg _)

end ManyBody
