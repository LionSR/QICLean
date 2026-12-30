/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.ActiveAxes
import QICLean.ManyBody.Sites.Lattice.CubeSupports

/-!
# Optimal growth in dimension at fixed arity and range

If each axis offers a step, every site lies at the corner of a binary
cube. In particular at fixed `k ≥ 2` and `r` the number of incident
supports is of order `choose(d, axisCount k r)` uniformly over the
side lengths and the position of the site.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {d : ℕ}

private theorem sum_diff {C B : Finset (Fin d)} (hc : C ⊆ B) (f : Fin d → ℕ)
    (hf : ∀ i, f i = if i ∈ B \ C then 1 else 0) :
    ∑ i, f i = B.card - C.card := by
  simp_rw [hf, sum_boole]
  rw [show (univ.filter fun i ↦ i ∈ B \ C) = B \ C by ext; simp,
    card_sdiff_of_subset hc]
  rfl

/-- An open box with at least two sites per axis attains the dimension
exponent everywhere, including at corners. -/
theorem integerBoxGraph.choose_le_card_supportFamily {a b : Fin d → ℤ}
    (hab : ∀ i, a i < b i) (x : integerBox a b) (r k : ℕ) :
    d.choose (Nat.axisCount (k + 2) r) ≤
      (supportFamily (integerBoxGraph a b) x r (k + 2)).card := by
  let y := fun i ↦ if x.val i = b i then x.val i - 1 else x.val i + 1
  have hy (i : Fin d) : y i ≠ x.val i := by unfold y; split <;> omega
  let e := fun A : Finset (Fin d) ↦ (⟨fun i ↦ if i ∈ A then y i else x.val i,
    mem_integerBox.mpr fun i ↦ by
      have := mem_integerBox.mp x.property i
      have := hab i
      dsimp [y]
      split_ifs <;> omega⟩ : integerBox a b)
  have he : Function.Injective e := by
    intro A B he
    ext i
    have h := congrFun (congrArg Subtype.val he) i
    have := hy i
    dsimp [e] at h
    split_ifs at h <;> grind
  have hs (C B : Finset (Fin d)) (hc : C ⊆ B) :
      (integerBoxGraph a b).edist (e C) (e B) ≤ ((B.card - C.card : ℕ) : ℕ∞) := by
    rw [edist, Nat.cast_le, l1Dist]
    refine (sum_diff hc _ fun i ↦ ?_).le
    by_cases hi : i ∈ C
    · simp [e, hi, hc hi]
    by_cases hb : i ∈ B
    · simp [e, hi, hb, y]
      split <;> omega
    simp [e, hi, hb]
  have h0 : e ∅ = x := Subtype.ext (by funext i; simp [e])
  simpa only [Fintype.card_fin, h0] using choose_le_card_supportFamily_of_cube he hs r k

/-- Each periodic coordinate of length at least two also offers a step. -/
theorem rectangularTorusGraph.choose_le_card_supportFamily {L : Fin d → ℕ} [∀ i, NeZero (L i)]
    (hL : ∀ i, 2 ≤ L i) (x : ∀ i, ZMod (L i)) (r k : ℕ) :
    d.choose (Nat.axisCount (k + 2) r) ≤
      (supportFamily (rectangularTorusGraph L) x r (k + 2)).card := by
  let e := fun (A : Finset (Fin d)) i ↦ if i ∈ A then x i + 1 else x i
  have h1 (i : Fin d) : (1 : ZMod (L i)).valMinAbs = 1 := by
    simpa using ZMod.valMinAbs_natCast_of_le_half (n := L i) (a := 1) (by have := hL i; omega)
  have he : Function.Injective e := by
    intro A B he
    ext i
    have h := congrFun he i
    have hne : x i + 1 ≠ x i := by
      intro hh
      have ht := h1 i
      have h10 : (1 : ZMod (L i)) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
      rw [h10, ZMod.valMinAbs_zero] at ht
      omega
    dsimp [e] at h
    split_ifs at h <;> grind
  have hs (C B : Finset (Fin d)) (hc : C ⊆ B) :
      (rectangularTorusGraph L).edist (e C) (e B) ≤ ((B.card - C.card : ℕ) : ℕ∞) := by
    rw [edist, Nat.cast_le]
    refine (sum_diff hc _ fun i ↦ ?_).le
    by_cases hi : i ∈ C
    · simp [e, hi, hc hi]
    by_cases hb : i ∈ B <;> simp [e, hi, hb, h1 i]
  have h0 : e ∅ = x := by funext i; simp [e]
  simpa only [Fintype.card_fin, h0] using choose_le_card_supportFamily_of_cube he hs r k

end ManyBody
