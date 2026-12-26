/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.RingLayers
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Hamiltonian.Motzkin.ChiralChain
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# A translation-invariant chiral ring

The ring has `N = 6 p + 1` sites. A site carries two Motzkin letters and three conserved bits: a
sign `s`, a type `d` and a disorder bit `q`. On a bond whose two signs agree, the term is the sign
times a positive number that depends on the two disorder bits, times the sum of two Motzkin terms,
one for each layer of letters. The first layer has its wall where the type changes from `0` to
`1`, the second where it changes from `1` to `0`. A diagonal field on the sites and a diagonal
energy of the type changes, both multiplied by the sign, are chosen such that their sum vanishes
when all signs agree, `2 p` sites have type `0`, and the type changes exactly twice.

The same term acts on every bond. The Hamiltonian is odd under the flip of all signs, which acts
in the same way on every site. For all but finitely many strengths of the field, the diagonal part
moves every other sector of the labels away from zero energy. This uses that `N` is odd: the
number of positive signs cannot equal the number of negative ones.

## Main results

* `Motzkin.tags_of_ringEnergy_eq_zero` — the labels with vanishing diagonal energy.
* `Motzkin.exists_ringChain_zeroMode` — every zero mode is a superposition of products of two
  Motzkin states, read from two walls at distance `2 p`, with states of the labels.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

namespace Motzkin

open Letter
open Fin.CommRing

/-- The labels of a site: the sign, the type and the disorder bit. -/
@[ext]
structure RingLabel where
  /-- The sign. -/
  s : Bool
  /-- The type. -/
  d : Bool
  /-- The disorder bit. -/
  q : Bool
  deriving DecidableEq, Fintype

/-- The basis of a site: two letters and the labels. -/
abbrev RingSite := (Letter × Letter) × RingLabel

/-- The Motzkin term of a layer: the wall or the moves. -/
def layerMatrix (wall : Bool) : Matrix (Fin 2 → Letter) (Fin 2 → Letter) ℂ :=
  if wall then wallMatrix else moveMatrix

theorem posSemidef_layerMatrix (wall : Bool) : (layerMatrix wall).PosSemidef := by
  unfold layerMatrix
  split_ifs
  · exact posSemidef_wallMatrix
  · exact posSemidef_moveMatrix

/-- The Motzkin terms of the two layers at given types of the two sites. -/
def twoLayers (d d' : Bool) : Matrix (Fin 2 → Letter × Letter) (Fin 2 → Letter × Letter) ℂ :=
  fibred (Equiv.refl _) (fun _ ↦ layerMatrix (!d && d')) +
    fibred (Equiv.prodComm _ _) fun _ ↦ layerMatrix (d && !d')

theorem posSemidef_twoLayers (d d' : Bool) : (twoLayers d d').PosSemidef :=
  (posSemidef_fibred_const _ (posSemidef_layerMatrix _)).add
    (posSemidef_fibred_const _ (posSemidef_layerMatrix _))

/-- The positive strength of a bond at given disorder bits. -/
def strength (q q' : Bool) : ℝ := 1 + (if q then 1 else 0) + if q' then 1 else 0

theorem strength_pos (q q' : Bool) : 0 < strength q q' := by
  unfold strength; split_ifs <;> norm_num

/-- The common sign of two labels, or zero. -/
def bondSign (a b : RingLabel) : ℤ := if a.s = b.s then sg a.s else 0

/-- The signed number of type changes on a bond. -/
def bondChange (a b : RingLabel) : ℤ := if a.d = b.d then 0 else bondSign a b

variable (p : ℕ)

/-- The number of sites of the ring. -/
abbrev ringLength : ℕ := 6 * p + 1

/-- The field at a site, as a function of the parameter `t`. -/
noncomputable def ringField (t : ℝ) (a : RingLabel) : ℝ :=
  sg a.s * (if a.d then t ^ 2 else t) / ringLength p

/-- The energy of a type change, chosen to compensate the field. -/
noncomputable def changeEnergy (t : ℝ) : ℝ :=
  -((2 * p) * t + (4 * p + 1) * t ^ 2) / (2 * ringLength p)

/-- The diagonal energy of a bond. -/
noncomputable def ringDiagonal (t : ℝ) (a b : RingLabel) : ℝ :=
  (ringField p t a + ringField p t b) / 2 + changeEnergy p t * bondChange a b

/-- The operator on two sites whose translates are the terms of the ring. -/
noncomputable def ringMatrix (t : ℝ) : Matrix (Fin 2 → RingSite) (Fin 2 → RingSite) ℂ :=
  fibred (Equiv.refl _) fun e ↦
    ((bondSign (e 0) (e 1) * strength (e 0).q (e 1).q : ℝ) : ℂ) • twoLayers (e 0).d (e 1).d +
      (ringDiagonal p t (e 0) (e 1) : ℂ) • 1

/-- **The translation-invariant chiral ring** on `6 p + 1` sites. -/
noncomputable def ringChain (t : ℝ) :
    Interaction (fun _ : Fin (ringLength p) ↦ RingSite)
      (fun i ↦ (Finset.range 2).image fun j : ℕ ↦ i + (j : Fin (ringLength p))) :=
  Interaction.translationInvariant (ringLength p) (ringMatrix p t)

/-! ### Labels of vanishing energy -/

variable {p}

/-- The signed number of sites of a type. -/
def signedCount (d : Bool) (e : Fin (ringLength p) → RingLabel) : ℤ :=
  ∑ v, if (e v).d = d then sg (e v).s else 0

/-- The signed number of type changes around the ring. -/
def signedChanges (e : Fin (ringLength p) → RingLabel) : ℤ :=
  ∑ j, bondChange (e j) (e (j + 1))

/-- The diagonal energy of a configuration of labels, as a polynomial in `t`. -/
noncomputable def ringEnergy (e : Fin (ringLength p) → RingLabel) : Polynomial ℂ :=
  Polynomial.C (((2 * signedCount false e - 2 * p * signedChanges e : ℤ) : ℂ) /
      (2 * ringLength p)) * Polynomial.X +
    Polynomial.C (((2 * signedCount true e - (4 * p + 1) * signedChanges e : ℤ) : ℂ) /
      (2 * ringLength p)) * Polynomial.X ^ 2

theorem eval_ringEnergy (e : Fin (ringLength p) → RingLabel) (t : ℝ) :
    (ringEnergy e).eval (t : ℂ) = (∑ j, ringDiagonal p t (e j) (e (j + 1)) : ℝ) := by
  have hshift : ∑ j, ringField p t (e (j + 1)) = ∑ j, ringField p t (e j) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hfield : ∑ j, ringField p t (e j) =
      (signedCount false e * t + signedCount true e * t ^ 2) / ringLength p := by
    simp only [signedCount, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ringField]
    cases (e j).d <;> simp
  have hsum : ∑ j, ringDiagonal p t (e j) (e (j + 1)) =
      (signedCount false e * t + signedCount true e * t ^ 2) / ringLength p +
        changeEnergy p t * signedChanges e := by
    simp only [ringDiagonal, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hshift,
      hfield, signedChanges, Int.cast_sum]
    ring
  have hL : ((ringLength p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 6 * p + 1 ≠ 0)
  rw [hsum]
  simp only [ringEnergy, changeEnergy, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  push_cast at hL ⊢
  field_simp
  ring

/-- **The labels with vanishing diagonal energy.** All signs agree, and there is a site `x` such
that the `2 p` sites from `x` on have type `0` and all other sites type `1`. -/
theorem tags_of_ringEnergy_eq_zero (hp : 1 ≤ p) {e : Fin (ringLength p) → RingLabel}
    (h1 : 2 * signedCount false e = 2 * p * signedChanges e)
    (h2 : 2 * signedCount true e = (4 * p + 1) * signedChanges e) :
    (∀ u v, (e u).s = (e v).s) ∧
      ∃ x, ∀ v, (e v).d = decide (2 * p ≤ (v - x).val) := by
  have hL : ringLength p = 6 * p + 1 := rfl
  -- the sum of the signs is an odd multiple of the length, or zero
  have htot : signedCount false e + signedCount true e = ∑ v, sg (e v).s := by
    rw [signedCount, signedCount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases (e v).d <;> simp
  have hsg (b : Bool) : sg b = 2 * (if b then 1 else 0) - 1 := by cases b <;> simp [sg]
  set P := (Finset.univ.filter fun v ↦ (e v).s = true).card with hP
  have hsum : ∑ v, sg (e v).s = 2 * (P : ℤ) - ringLength p := by
    simp only [hsg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hP, Finset.card_filter]
    simp
  have hPL : P ≤ ringLength p := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (ringLength p))) _
  obtain ⟨c, hc⟩ : ∃ c, signedChanges e = 2 * c := by
    have h3 : 2 * (∑ v, sg (e v).s) = (6 * p + 1) * signedChanges e := by rw [← htot]; linarith
    exact ⟨∑ v, sg (e v).s - 3 * p * signedChanges e, by linarith⟩
  have h4 : 2 * (P : ℤ) - ringLength p = (6 * p + 1) * c := by
    rw [← hsum, ← htot]; rw [hc] at h1 h2; linarith
  have hLz : ((ringLength p : ℕ) : ℤ) = 6 * p + 1 := by push_cast; ring
  have hcases : c = 1 ∧ P = ringLength p ∨ c = -1 ∧ P = 0 := by
    have hc1 : c ≤ 1 := by
      by_contra hcon
      have : (6 * (p : ℤ) + 1) * 2 ≤ (6 * p + 1) * c :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    have hc2 : -1 ≤ c := by
      by_contra hcon
      have : (6 * (p : ℤ) + 1) * c ≤ (6 * p + 1) * (-2) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl | rfl
    · right; exact ⟨rfl, by omega⟩
    · omega
    · left; exact ⟨rfl, by omega⟩
  have huniform : ∃ s₀ : Bool, (∀ v, (e v).s = s₀) ∧ c = sg s₀ := by
    rcases hcases with ⟨rfl, hPc⟩ | ⟨rfl, hPc⟩
    · refine ⟨true, fun v ↦ ?_, rfl⟩
      have := Finset.filter_card_eq (s := (Finset.univ : Finset (Fin (ringLength p))))
        (p := fun v ↦ (e v).s = true) (by rw [← hP, hPc]; simp)
      exact this v (Finset.mem_univ v)
    · refine ⟨false, fun v ↦ ?_, rfl⟩
      have h5 := Finset.card_eq_zero.mp hPc
      have h6 := Finset.filter_eq_empty_iff.mp h5 (Finset.mem_univ v)
      simpa using h6
  obtain ⟨s₀, hs, hcs⟩ := huniform
  refine ⟨fun u v ↦ (hs u).trans (hs v).symm, ?_⟩
  have hs0 : sg s₀ ≠ 0 := by cases s₀ <;> simp [sg]
  -- unsigned counts
  have hzero : (Finset.univ.filter fun v ↦ (e v).d = false).card = 2 * p := by
    have h5 : signedCount false e =
        ((Finset.univ.filter fun v ↦ (e v).d = false).card : ℤ) * sg s₀ := by
      simp [signedCount, hs, Finset.sum_ite, Finset.sum_const]
    have h6 : ((Finset.univ.filter fun v ↦ (e v).d = false).card : ℤ) * sg s₀ =
        (2 * p : ℤ) * sg s₀ := by rw [← h5]; rw [hc, hcs] at h1; linarith
    exact_mod_cast mul_right_cancel₀ hs0 h6
  have hchange : (Finset.univ.filter fun j ↦ (e j).d ≠ (e (j + 1)).d).card = 2 := by
    have h5 : signedChanges e =
        ((Finset.univ.filter fun j ↦ (e j).d ≠ (e (j + 1)).d).card : ℤ) * sg s₀ := by
      simp [signedChanges, bondChange, bondSign, hs, Finset.sum_ite, Finset.sum_const]
    have h6 : ((Finset.univ.filter fun j ↦ (e j).d ≠ (e (j + 1)).d).card : ℤ) * sg s₀ =
        2 * sg s₀ := by rw [← h5, hc, hcs]
    exact_mod_cast mul_right_cancel₀ hs0 h6
  -- a site where the type changes from `1` to `0`
  obtain ⟨x, hx1, hx0⟩ : ∃ x, (e (x - 1)).d = true ∧ (e x).d = false := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ : ∃ u, (e u).d = false := by
      have : (Finset.univ.filter fun v ↦ (e v).d = false).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := this
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    have hback (i : ℕ) : (e (u - i)).d = false := by
      induction i with
      | zero => simpa using hu
      | succ i ih =>
        by_contra h
        refine hcon (u - i) ?_ ih
        rw [sub_sub]
        exact_mod_cast Bool.eq_true_of_not_eq_false h
    have hall : ∀ v, (e v).d = false := fun v ↦ by
      have := hback (u - v).val
      rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this
    have h5 : (Finset.univ.filter fun v ↦ (e v).d = false).card = ringLength p := by
      simp [hall]
    omega
  -- the first site after `x` where the type is `1`
  have hex : ∃ i : ℕ, (e (x + (i : Fin (ringLength p)))).d = true := by
    refine ⟨(x - 1 - x).val, ?_⟩
    rwa [Fin.cast_val_eq_self, add_sub_cancel]
  set m := Nat.find hex with hm
  have hmtrue : (e (x + (m : Fin (ringLength p)))).d = true := Nat.find_spec hex
  have hmfalse (i : ℕ) (hi : i < m) : (e (x + (i : Fin (ringLength p)))).d = false := by
    simpa using Nat.find_min hex hi
  have hmL : m < ringLength p := by
    have : m ≤ (x - 1 - x).val := Nat.find_min' hex (by
      rwa [Fin.cast_val_eq_self, add_sub_cancel])
    exact this.trans_lt (x - 1 - x).isLt
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmtrue
    simp [hx0] at hmtrue
  have hcast (i : ℕ) : (((i + 1 : ℕ)) : Fin (ringLength p)) = (i : Fin (ringLength p)) + 1 := by
    push_cast; rfl
  have hval (i : ℕ) (hi : i < ringLength p) : ((i : Fin (ringLength p))).val = i := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hi]
  -- the two changes are at the end of the zeros and before `x`
  have hset : (Finset.univ.filter fun j ↦ (e j).d ≠ (e (j + 1)).d) =
      {x - 1, x + ((m - 1 : ℕ) : Fin (ringLength p))} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl
      · rw [sub_add_cancel, hx1, hx0]; simp
      · rw [add_assoc, ← hcast, Nat.sub_add_cancel (by omega), hmtrue, hmfalse _ (by omega)]
        simp
    · rw [hchange, Finset.card_pair]
      intro h
      have h5 := congrArg (fun v : Fin (ringLength p) ↦ (e v).d) h
      simp only [hx1, hmfalse (m - 1) (by omega)] at h5
      exact absurd h5 (by simp)
  have hafter (i : ℕ) (hi : m ≤ i) (hiL : i < ringLength p) :
      (e (x + (i : Fin (ringLength p)))).d = true := by
    induction i, hi using Nat.le_induction with
    | base => exact hmtrue
    | succ i hi ih =>
      by_contra h
      have hmem : x + (i : Fin (ringLength p)) ∈
          Finset.univ.filter fun j ↦ (e j).d ≠ (e (j + 1)).d := by
        rw [Finset.mem_filter, add_assoc, ← hcast]
        exact ⟨Finset.mem_univ _, by rw [ih (by omega)]; exact fun h' ↦ h h'.symm⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h5 | h5
      · have h6 : ((i + 1 : ℕ) : Fin (ringLength p)) = 0 := by
          rw [hcast]
          have := congrArg (fun v ↦ v - x + 1) h5
          simpa using this
        have h7 := congrArg Fin.val h6
        rw [hval _ hiL] at h7
        simp at h7
      · have h6 := congrArg Fin.val (add_left_cancel h5)
        rw [hval _ (by omega), hval _ (by omega)] at h6
        omega
  have hform (v : Fin (ringLength p)) : (e v).d = decide (m ≤ (v - x).val) := by
    have hv : v = x + (((v - x).val : ℕ) : Fin (ringLength p)) := by
      rw [Fin.cast_val_eq_self, add_sub_cancel]
    rcases lt_or_ge (v - x).val m with h | h
    · rw [decide_eq_false (by omega)]
      have := hmfalse _ h
      rwa [← hv] at this
    · rw [decide_eq_true h]
      have := hafter _ h (v - x).isLt
      rwa [← hv] at this
  have hmp : m = 2 * p := by
    rw [← hzero]
    have h5 : (Finset.univ.filter fun v ↦ (e v).d = false) =
        (Finset.range m).image fun i : ℕ ↦ x + (i : Fin (ringLength p)) := by
      ext v
      rw [Finset.mem_filter, Finset.mem_image, hform]
      constructor
      · intro h
        have h6 : ¬ m ≤ (v - x).val := by simpa using h.2
        exact ⟨(v - x).val, Finset.mem_range.mpr (by omega), by
          rw [Fin.cast_val_eq_self, add_sub_cancel]⟩
      · rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [add_sub_cancel_left, hval _ (by omega)]
        simpa using hi
    rw [h5, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have h6 := congrArg Fin.val (add_left_cancel hij)
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rwa [hval _ (by omega), hval _ (by omega)] at h6
  exact ⟨x, fun v ↦ by rw [hform, hmp]⟩

end Motzkin
