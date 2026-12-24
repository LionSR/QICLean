/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall

/-!
# The edges of a square lattice on a torus

The qubits of the toric code sit on the edges of the `L × L` square lattice with periodic boundary
conditions. The edge `(x, 0)` joins the vertex `x` to `x + (1, 0)`, and the edge `(x, 1)` joins `x`
to `x + (0, 1)`. The box of radius `r` about `x` consists of the edges `(y, d)` with base point `y`
that differs from `x` by at most `r` in each coordinate. The boxes of radius at least one are the
balls of the graph in which two edges are adjacent when their base points differ by at most one in
each coordinate.

## Main definitions

* `ManyBody.ToricCode.Qubit` — the edges of the lattice.
* `ManyBody.ToricCode.box` — the box of radius `r` about a vertex.
* `ManyBody.ToricCode.edgeGraph` — the graph whose balls are the boxes.

## Main results

* `ManyBody.ToricCode.graphBall_edgeGraph_subset`, `ManyBody.ToricCode.box_subset_graphBall`
* `ManyBody.ToricCode.card_box_le` — a box of radius `r` has at most `2 (2r + 1)²` edges.
-/

@[expose] public section

namespace ManyBody.ToricCode

/-- The edges of the `L × L` square lattice on a torus: `(x, 0)` joins `x` to `x + (1, 0)`, and
`(x, 1)` joins `x` to `x + (0, 1)`. -/
abbrev Qubit (L : ℕ) : Type := (ZMod L × ZMod L) × Fin 2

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

variable [NeZero L]

/-- **The box** of radius `r` about the vertex `x`: the edges `(y, d)` whose base point `y` differs
from `x` by at most `r` in each coordinate. -/
def box (x : ZMod L × ZMod L) (r : ℕ) : Finset (Qubit L) :=
  {e | IsNear r (e.1.1 - x.1) ∧ IsNear r (e.1.2 - x.2)}

@[simp] theorem mem_box {x : ZMod L × ZMod L} {r : ℕ} {e : Qubit L} :
    e ∈ box x r ↔ IsNear r (e.1.1 - x.1) ∧ IsNear r (e.1.2 - x.2) := by simp [box]

theorem box_mono (x : ZMod L × ZMod L) {r s : ℕ} (h : r ≤ s) : box x r ⊆ box x s := fun e he ↦ by
  rw [mem_box] at he ⊢
  exact ⟨he.1.mono h, he.2.mono h⟩

/-- A box about a point of a box lies in the box with the sum of the radii. -/
theorem box_subset_box {x y : ZMod L × ZMod L} {r s : ℕ} {d : Fin 2} (h : (y, d) ∈ box x r) :
    box y s ⊆ box x (r + s) := fun e he ↦ by
  rw [mem_box] at he h ⊢
  refine ⟨?_, ?_⟩
  · simpa using h.1.add he.1
  · simpa using h.2.add he.2

omit [NeZero L] in
variable (L) in
/-- The graph on the edges of the lattice in which two edges are adjacent when their base points
differ by at most one in each coordinate. -/
def edgeGraph : SimpleGraph (Qubit L) where
  Adj e f := e ≠ f ∧ IsNear 1 (f.1.1 - e.1.1) ∧ IsNear 1 (f.1.2 - e.1.2)
  symm := ⟨fun e f ⟨h, h1, h2⟩ ↦ ⟨h.symm, by rwa [← isNear_neg, neg_sub], by
    rwa [← isNear_neg, neg_sub]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The balls of the graph lie in the boxes. -/
theorem graphBall_edgeGraph_subset (e : Qubit L) (r : ℕ) :
    graphBall (edgeGraph L) e r ⊆ box e.1 r := fun f hf ↦ by
  rw [mem_graphBall] at hf
  have h1 := SimpleGraph.natAbs_valMinAbs_sub_le_edist (Γ := edgeGraph L) one_pos
    (fun e : Qubit L ↦ e.1.1) (fun _ _ h ↦ h.2.1) e f
  have h2 := SimpleGraph.natAbs_valMinAbs_sub_le_edist (Γ := edgeGraph L) one_pos
    (fun e : Qubit L ↦ e.1.2) (fun _ _ h ↦ h.2.2) e f
  rw [Nat.cast_one, one_mul] at h1 h2
  rw [mem_box]
  exact ⟨by exact_mod_cast h1.trans hf, by exact_mod_cast h2.trans hf⟩

omit [NeZero L] in
private theorem edist_le_one {e f : Qubit L} (h1 : IsNear 1 (f.1.1 - e.1.1))
    (h2 : IsNear 1 (f.1.2 - e.1.2)) : (edgeGraph L).edist e f ≤ 1 := by
  obtain rfl | h := eq_or_ne e f
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (show (edgeGraph L).Adj e f from ⟨h, h1, h2⟩)).le

omit [NeZero L] in
private theorem edist_le (x : ZMod L × ZMod L) (d d' : Fin 2) (n : ℕ) : ∀ p q : ℤ,
    p.natAbs ≤ n + 1 → q.natAbs ≤ n + 1 →
      (edgeGraph L).edist (x, d) ((x.1 + p, x.2 + q), d') ≤ (n + 1 : ℕ) := by
  induction n generalizing d' with
  | zero =>
    intro p q hp hq
    refine (edist_le_one ?_ ?_).trans (by simp)
    · simpa using isNear_intCast hp
    · simpa using isNear_intCast hq
  | succ n ih =>
    intro p q hp hq
    have key (m : ℤ) (hm : m.natAbs ≤ n + 1 + 1) :
        ∃ m' : ℤ, m'.natAbs ≤ n + 1 ∧ (m - m').natAbs ≤ 1 := by
      obtain h | h | h := lt_trichotomy m 0
      · exact ⟨m + 1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨m - 1, by omega, by omega⟩
    obtain ⟨p', hp1, hp2⟩ := key p hp
    obtain ⟨q', hq1, hq2⟩ := key q hq
    refine ((edgeGraph L).edist_triangle (v := ((x.1 + p', x.2 + q'), d'))).trans ?_
    rw [Nat.cast_succ (n + 1)]
    refine add_le_add (ih d' p' q' hp1 hq1) (edist_le_one ?_ ?_)
    · simpa using isNear_intCast (L := L) hp2
    · simpa using isNear_intCast (L := L) hq2

/-- The boxes of positive radius lie in the balls of the graph. -/
theorem box_subset_graphBall (e : Qubit L) {r : ℕ} (hr : 1 ≤ r) :
    box e.1 r ⊆ graphBall (edgeGraph L) e r := fun f hf ↦ by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [mem_box] at hf
  obtain ⟨p, hp1, hp2, hp⟩ := hf.1.exists_intCast
  obtain ⟨q, hq1, hq2, hq⟩ := hf.2.exists_intCast
  rw [mem_graphBall]
  have h := edist_le e.1 e.2 f.2 n p q (by omega) (by omega)
  rwa [hp, hq, add_sub_cancel, add_sub_cancel] at h

/-- The number of residues near zero is at most `2r + 1`. -/
private theorem card_isNear_le (r : ℕ) (c : ZMod L) :
    (Finset.univ.filter fun a : ZMod L ↦ IsNear r (a - c)).card ≤ 2 * r + 1 := by
  calc _ ≤ ((Finset.Icc (-r : ℤ) r).image fun m : ℤ ↦ (m : ZMod L) + c).card := by
        refine Finset.card_le_card fun a ha ↦ ?_
        obtain ⟨m, h1, h2, h3⟩ := ((Finset.mem_filter.mp ha).2).exists_intCast
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨h1, h2⟩, by rw [h3, sub_add_cancel]⟩
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Int.card_Icc]; omega

/-- A box of radius `r` has at most `2 (2r + 1)²` edges. -/
theorem card_box_le (x : ZMod L × ZMod L) (r : ℕ) : (box x r).card ≤ 2 * (2 * r + 1) ^ 2 := by
  have h : box x r = ((Finset.univ.filter fun a : ZMod L ↦ IsNear r (a - x.1)) ×ˢ
      (Finset.univ.filter fun a : ZMod L ↦ IsNear r (a - x.2))) ×ˢ Finset.univ := by
    ext e; simp
  rw [h, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin, sq, mul_comm]
  gcongr
  · exact card_isNear_le r x.1
  · exact card_isNear_le r x.2

end ManyBody.ToricCode
