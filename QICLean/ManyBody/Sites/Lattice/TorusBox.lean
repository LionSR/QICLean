/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall

/-!
# Boxes on a two-dimensional torus

Let the sites `S` of a system have positions `π : S → ZMod m × ZMod n` on a torus, for instance the
vertices of a square lattice, or its edges with their base points. The box of radius `r` about `x`
consists of the sites whose position differs from `x` by at most `r` in each coordinate. If every
position is taken, the boxes of radius at least one are the balls of the graph in which two sites
are adjacent when their positions differ by at most one in each coordinate.

## Main definitions

* `ManyBody.IsNear` — the residues at distance at most `r` from zero.
* `ManyBody.torusBox` — the box of radius `r` about a position.
* `ManyBody.torusBoxGraph` — the graph whose balls are the boxes.

## Main results

* `ManyBody.graphBall_torusBoxGraph_subset`, `ManyBody.torusBox_subset_graphBall`
* `ManyBody.card_torusBox_le` — a box of radius `r` has at most `(2r + 1)²` sites if the sites have
  distinct positions.
-/

@[expose] public section

namespace ManyBody

section Near

variable {L : ℕ}

/-- The distance `|a|` of a residue `a` from zero on the circle `ZMod L` is at most `r`. -/
def IsNear (r : ℕ) (a : ZMod L) : Prop := a.valMinAbs.natAbs ≤ r

instance (r : ℕ) (a : ZMod L) : Decidable (IsNear r a) := inferInstanceAs (Decidable (_ ≤ _))

theorem IsNear.mono {r s : ℕ} {a : ZMod L} (h : IsNear r a) (hrs : r ≤ s) : IsNear s a :=
  le_trans h hrs

theorem IsNear.add {r s : ℕ} {a b : ZMod L} (ha : IsNear r a) (hb : IsNear s b) :
    IsNear (r + s) (a + b) :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans
    ((Int.natAbs_add_le _ _).trans (add_le_add ha hb))

theorem isNear_neg {r : ℕ} {a : ZMod L} : IsNear r (-a) ↔ IsNear r a := by
  rw [IsNear, IsNear, ZMod.natAbs_valMinAbs_neg]

@[simp] theorem isNear_zero (r : ℕ) : IsNear r (0 : ZMod L) := by simp [IsNear]

theorem isNear_intCast {r : ℕ} {m : ℤ} (h : m.natAbs ≤ r) : IsNear r (m : ZMod L) := by
  obtain rfl | hL := Nat.eq_zero_or_pos L
  · exact h
  have : NeZero L := ⟨hL.ne'⟩
  exact (ZMod.natAbs_min_of_le_div_two L _ m (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)).trans h

theorem isNear_one : IsNear 1 (1 : ZMod L) := by
  simpa using isNear_intCast (L := L) (m := 1) le_rfl

theorem isNear_neg_one : IsNear 1 (-1 : ZMod L) := isNear_neg.mpr isNear_one

/-- A residue near zero is the class of a small integer. -/
theorem IsNear.exists_intCast {r : ℕ} {a : ZMod L} (h : IsNear r a) :
    ∃ m : ℤ, -r ≤ m ∧ m ≤ r ∧ (m : ZMod L) = a :=
  ⟨a.valMinAbs, by unfold IsNear at h; omega, by unfold IsNear at h; omega, a.coe_valMinAbs⟩

/-- An integer `m` with `r < |m| < L - r` is not the class of a residue near zero. -/
theorem not_isNear_intCast {r : ℕ} {m : ℤ} (h1 : (r : ℤ) < |m|) (h2 : |m| + r < L) :
    ¬ IsNear r (m : ZMod L) := by
  intro h
  obtain ⟨k, hk1, hk2, hk⟩ := h.exists_intCast
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k m L).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_eq_zero] at ht
    rw [ht] at h1
    exact absurd (abs_le.mpr ⟨hk1, hk2⟩) (not_le.mpr h1)
  have h3 : (L : ℤ) ≤ |m - k| := by
    rw [ht, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs ht0)
  have h4 : |m - k| ≤ |m| + |k| := abs_sub m k
  have h5 : |k| ≤ r := abs_le.mpr ⟨hk1, hk2⟩
  omega

end Near

variable {S : Type*} {m n : ℕ}

section Box

variable [Fintype S] (π : S → ZMod m × ZMod n)

/-- **The box** of radius `r` about `x`: the sites whose position differs from `x` by at most `r` in
each coordinate. -/
def torusBox (x : ZMod m × ZMod n) (r : ℕ) : Finset S :=
  {e | IsNear r ((π e).1 - x.1) ∧ IsNear r ((π e).2 - x.2)}

variable {π}

@[simp] theorem mem_torusBox {x : ZMod m × ZMod n} {r : ℕ} {e : S} :
    e ∈ torusBox π x r ↔ IsNear r ((π e).1 - x.1) ∧ IsNear r ((π e).2 - x.2) := by simp [torusBox]

variable (π) in
theorem torusBox_mono (x : ZMod m × ZMod n) {r s : ℕ} (h : r ≤ s) :
    torusBox π x r ⊆ torusBox π x s := fun e he ↦ by
  rw [mem_torusBox] at he ⊢
  exact ⟨he.1.mono h, he.2.mono h⟩

/-- A box about the position of a site of a box lies in the box with the sum of the radii. -/
theorem torusBox_subset_torusBox {x : ZMod m × ZMod n} {r s : ℕ} {e : S}
    (h : e ∈ torusBox π x r) : torusBox π (π e) s ⊆ torusBox π x (r + s) := fun f hf ↦ by
  rw [mem_torusBox] at hf h ⊢
  refine ⟨?_, ?_⟩
  · simpa using h.1.add hf.1
  · simpa using h.2.add hf.2

/-- The number of residues near zero is at most `2r + 1`. -/
theorem card_isNear_le [NeZero m] (r : ℕ) (c : ZMod m) :
    (Finset.univ.filter fun a : ZMod m ↦ IsNear r (a - c)).card ≤ 2 * r + 1 := by
  calc _ ≤ ((Finset.Icc (-r : ℤ) r).image fun k : ℤ ↦ (k : ZMod m) + c).card := by
        refine Finset.card_le_card fun a ha ↦ ?_
        obtain ⟨k, h1, h2, h3⟩ := ((Finset.mem_filter.mp ha).2).exists_intCast
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨h1, h2⟩, by rw [h3, sub_add_cancel]⟩
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Int.card_Icc]; omega

/-- If the sites have distinct positions, a box of radius `r` has at most `(2r + 1)²` sites. -/
theorem card_torusBox_le [NeZero m] [NeZero n] (hπ : Function.Injective π) (x : ZMod m × ZMod n)
    (r : ℕ) : (torusBox π x r).card ≤ (2 * r + 1) ^ 2 := by
  calc _ ≤ ((Finset.univ.filter fun a : ZMod m ↦ IsNear r (a - x.1)) ×ˢ
        (Finset.univ.filter fun a : ZMod n ↦ IsNear r (a - x.2))).card :=
        Finset.card_le_card_of_injOn π (fun e he ↦ by simpa using mem_torusBox.mp he) hπ.injOn
    _ ≤ _ := by
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (card_isNear_le r x.1) (card_isNear_le r x.2)

end Box

/-- The graph in which two distinct sites are adjacent when their positions differ by at most one in
each coordinate. -/
def torusBoxGraph (π : S → ZMod m × ZMod n) : SimpleGraph S where
  Adj e f := e ≠ f ∧ IsNear 1 ((π f).1 - (π e).1) ∧ IsNear 1 ((π f).2 - (π e).2)
  symm := ⟨fun e f ⟨h, h1, h2⟩ ↦ ⟨h.symm, by rwa [← isNear_neg, neg_sub], by
    rwa [← isNear_neg, neg_sub]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {π : S → ZMod m × ZMod n}

/-- The balls of the graph lie in the boxes. -/
theorem graphBall_torusBoxGraph_subset [Fintype S] (e : S) (r : ℕ) :
    graphBall (torusBoxGraph π) e r ⊆ torusBox π (π e) r := fun f hf ↦ by
  rw [mem_graphBall] at hf
  have h1 := SimpleGraph.natAbs_valMinAbs_sub_le_edist (Γ := torusBoxGraph π) one_pos
    (fun e ↦ (π e).1) (fun _ _ h ↦ h.2.1) e f
  have h2 := SimpleGraph.natAbs_valMinAbs_sub_le_edist (Γ := torusBoxGraph π) one_pos
    (fun e ↦ (π e).2) (fun _ _ h ↦ h.2.2) e f
  rw [Nat.cast_one, one_mul] at h1 h2
  rw [mem_torusBox]
  exact ⟨by exact_mod_cast h1.trans hf, by exact_mod_cast h2.trans hf⟩

private theorem edist_le_one {e f : S} (h1 : IsNear 1 ((π f).1 - (π e).1))
    (h2 : IsNear 1 ((π f).2 - (π e).2)) : (torusBoxGraph π).edist e f ≤ 1 := by
  obtain rfl | h := eq_or_ne e f
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
      (show (torusBoxGraph π).Adj e f from ⟨h, h1, h2⟩)).le

private theorem edist_le (hπ : Function.Surjective π) (e : S) (k : ℕ) : ∀ (f : S) (p q : ℤ),
    p.natAbs ≤ k + 1 → q.natAbs ≤ k + 1 → π f = ((π e).1 + p, (π e).2 + q) →
      (torusBoxGraph π).edist e f ≤ (k + 1 : ℕ) := by
  induction k with
  | zero =>
    intro f p q hp hq hf
    refine (edist_le_one ?_ ?_).trans (by simp)
    · simpa [hf] using isNear_intCast hp
    · simpa [hf] using isNear_intCast hq
  | succ k ih =>
    intro f p q hp hq hf
    have key (a : ℤ) (ha : a.natAbs ≤ k + 1 + 1) :
        ∃ a' : ℤ, a'.natAbs ≤ k + 1 ∧ (a - a').natAbs ≤ 1 := by
      obtain h | h | h := lt_trichotomy a 0
      · exact ⟨a + 1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨a - 1, by omega, by omega⟩
    obtain ⟨p', hp1, hp2⟩ := key p hp
    obtain ⟨q', hq1, hq2⟩ := key q hq
    obtain ⟨g, hg⟩ := hπ ((π e).1 + p', (π e).2 + q')
    refine ((torusBoxGraph π).edist_triangle (v := g)).trans ?_
    rw [Nat.cast_succ (k + 1)]
    refine add_le_add (ih g p' q' hp1 hq1 hg) (edist_le_one ?_ ?_)
    · simpa [hf, hg] using isNear_intCast (L := m) hp2
    · simpa [hf, hg] using isNear_intCast (L := n) hq2

/-- If every position is taken, the boxes of positive radius lie in the balls of the graph. -/
theorem torusBox_subset_graphBall [Fintype S] (hπ : Function.Surjective π) (e : S) {r : ℕ}
    (hr : 1 ≤ r) : torusBox π (π e) r ⊆ graphBall (torusBoxGraph π) e r := fun f hf ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [mem_torusBox] at hf
  obtain ⟨p, hp1, hp2, hp⟩ := hf.1.exists_intCast
  obtain ⟨q, hq1, hq2, hq⟩ := hf.2.exists_intCast
  rw [mem_graphBall]
  exact edist_le hπ e k f p q (by omega) (by omega) (by simp [hp, hq])

end ManyBody
