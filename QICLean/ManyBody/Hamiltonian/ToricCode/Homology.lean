/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ToricCode.Lattice
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Closed chains in a box of the torus

A set of edges of the square lattice is a chain `a : Qubit L → ZMod 2`. The star of a vertex
consists of the four edges at the vertex, and the boundary of a plaquette of its four edges. A chain
is closed if it meets every star in an even number of edges. A closed chain in a box that is small
compared to the torus is a sum of boundaries of plaquettes in the box: the plaquette `p` is used as
often as the chain has horizontal edges below `p`. This is the triviality of the first homology of a
box. The reflection of the lattice that exchanges it with the dual lattice exchanges stars and
plaquettes, so a chain that meets the boundary of every plaquette in an even number of edges is a
sum of stars.

## Main definitions

* `ManyBody.ToricCode.star`, `ManyBody.ToricCode.plaquette` — the four edges of a star and of a
  plaquette, as chains.

## Main results

* `ManyBody.ToricCode.star_dotProduct_plaquette` — stars and plaquettes meet evenly.
* `ManyBody.ToricCode.exists_eq_sum_plaquette` — closed chains in a box are boundaries.
* `ManyBody.ToricCode.exists_eq_sum_star` — the dual statement.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:stabilizer`, where this is left as
  an exercise.
-/

@[expose] public section

open Matrix

namespace ManyBody.ToricCode

variable {L : ℕ}

/-- The four edges at the vertex `s`. -/
def star (s : ZMod L × ZMod L) : Qubit L → ZMod 2 :=
  Pi.single (s, 0) 1 + Pi.single ((s.1 - 1, s.2), 0) 1 + Pi.single (s, 1) 1 +
    Pi.single ((s.1, s.2 - 1), 1) 1

/-- The four edges of the plaquette with corners `p`, `p + (1, 0)`, `p + (0, 1)`, `p + (1, 1)`. -/
def plaquette (p : ZMod L × ZMod L) : Qubit L → ZMod 2 :=
  Pi.single (p, 0) 1 + Pi.single ((p.1, p.2 + 1), 0) 1 + Pi.single (p, 1) 1 +
    Pi.single ((p.1 + 1, p.2), 1) 1

/-- The base points of the edges of a star. -/
theorem base_of_star_ne_zero {s : ZMod L × ZMod L} {e : Qubit L} (h : star s e ≠ 0) :
    (e.1.1 = s.1 ∨ e.1.1 = s.1 - 1) ∧ (e.1.2 = s.2 ∨ e.1.2 = s.2 - 1) := by
  contrapose! h
  simp only [star, Pi.add_apply]
  rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne, Pi.single_eq_of_ne, Pi.single_eq_of_ne] <;>
    [simp; skip; skip; skip; skip] <;> rintro rfl <;> simp at h

/-- The base points of the edges of a plaquette. -/
theorem base_of_plaquette_ne_zero {p : ZMod L × ZMod L} {e : Qubit L} (h : plaquette p e ≠ 0) :
    (e.1.1 = p.1 ∨ e.1.1 = p.1 + 1) ∧ (e.1.2 = p.2 ∨ e.1.2 = p.2 + 1) := by
  contrapose! h
  simp only [plaquette, Pi.add_apply]
  rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne, Pi.single_eq_of_ne, Pi.single_eq_of_ne] <;>
    [simp; skip; skip; skip; skip] <;> rintro rfl <;> simp at h

private theorem isNear_neg_one : IsNear 1 (-1 : ZMod L) := isNear_neg.mpr isNear_one

/-- The base points of the edges of a star differ from its vertex by at most one. -/
theorem isNear_of_star_ne_zero {s : ZMod L × ZMod L} {e : Qubit L} (h : star s e ≠ 0) :
    IsNear 1 (e.1.1 - s.1) ∧ IsNear 1 (e.1.2 - s.2) := by
  obtain ⟨h1 | h1, h2 | h2⟩ := base_of_star_ne_zero h <;> simp [h1, h2, isNear_neg_one]

/-- The base points of the edges of a plaquette differ from its corner by at most one. -/
theorem isNear_of_plaquette_ne_zero {p : ZMod L × ZMod L} {e : Qubit L} (h : plaquette p e ≠ 0) :
    IsNear 1 (e.1.1 - p.1) ∧ IsNear 1 (e.1.2 - p.2) := by
  obtain ⟨h1 | h1, h2 | h2⟩ := base_of_plaquette_ne_zero h <;> simp [h1, h2, isNear_one]

/-- The base points of two edges of a star differ by at most one. -/
theorem isNear_sub_of_star_ne_zero {s : ZMod L × ZMod L} {e f : Qubit L} (he : star s e ≠ 0)
    (hf : star s f ≠ 0) : IsNear 1 (f.1.1 - e.1.1) ∧ IsNear 1 (f.1.2 - e.1.2) := by
  obtain ⟨h1 | h1, h2 | h2⟩ := base_of_star_ne_zero he <;>
  obtain ⟨h3 | h3, h4 | h4⟩ := base_of_star_ne_zero hf <;>
  simp [h1, h2, h3, h4, isNear_one, isNear_neg_one]

/-- The base points of two edges of a plaquette differ by at most one. -/
theorem isNear_sub_of_plaquette_ne_zero {p : ZMod L × ZMod L} {e f : Qubit L}
    (he : plaquette p e ≠ 0) (hf : plaquette p f ≠ 0) :
    IsNear 1 (f.1.1 - e.1.1) ∧ IsNear 1 (f.1.2 - e.1.2) := by
  obtain ⟨h1 | h1, h2 | h2⟩ := base_of_plaquette_ne_zero he <;>
  obtain ⟨h3 | h3, h4 | h4⟩ := base_of_plaquette_ne_zero hf <;>
  simp [h1, h2, h3, h4, isNear_one, isNear_neg_one]

variable [NeZero L]

theorem dotProduct_star (a : Qubit L → ZMod 2) (s : ZMod L × ZMod L) :
    a ⬝ᵥ star s = a (s, 0) + a ((s.1 - 1, s.2), 0) + a (s, 1) + a ((s.1, s.2 - 1), 1) := by
  simp [star, dotProduct_add]

theorem dotProduct_plaquette (a : Qubit L → ZMod 2) (p : ZMod L × ZMod L) :
    a ⬝ᵥ plaquette p = a (p, 0) + a ((p.1, p.2 + 1), 0) + a (p, 1) + a ((p.1 + 1, p.2), 1) := by
  simp [plaquette, dotProduct_add]

/-- The sum of the boundaries of the plaquettes `p` with multiplicities `c p`. -/
theorem sum_smul_plaquette_apply (c : ZMod L × ZMod L → ZMod 2) (y : ZMod L × ZMod L) :
    (∑ p, c p • plaquette p) (y, 0) = c y + c (y.1, y.2 - 1) ∧
      (∑ p, c p • plaquette p) (y, 1) = c y + c (y.1 - 1, y.2) := by
  have h1 (p : ZMod L × ZMod L) : y = (p.1, p.2 + 1) ↔ (y.1, y.2 - 1) = p := by
    simp only [Prod.ext_iff, sub_eq_iff_eq_add]
  have h2 (p : ZMod L × ZMod L) : y = (p.1 + 1, p.2) ↔ (y.1 - 1, y.2) = p := by
    simp only [Prod.ext_iff, sub_eq_iff_eq_add]
  constructor <;>
  simp [plaquette, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib, h1, h2]

/-- The sum of the stars of the vertices `s` with multiplicities `c s`. -/
theorem sum_smul_star_apply (c : ZMod L × ZMod L → ZMod 2) (y : ZMod L × ZMod L) :
    (∑ s, c s • star s) (y, 0) = c y + c (y.1 + 1, y.2) ∧
      (∑ s, c s • star s) (y, 1) = c y + c (y.1, y.2 + 1) := by
  have h1 (p : ZMod L × ZMod L) : y = (p.1 - 1, p.2) ↔ (y.1 + 1, y.2) = p := by
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
  have h2 (p : ZMod L × ZMod L) : y = (p.1, p.2 - 1) ↔ (y.1, y.2 + 1) = p := by
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
  constructor <;>
  simp [star, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib, h1, h2]

/-- **Stars and plaquettes meet in an even number of edges.** -/
theorem star_dotProduct_plaquette (s p : ZMod L × ZMod L) : star s ⬝ᵥ plaquette p = 0 := by
  have h1 := (sum_smul_plaquette_apply (Pi.single p 1) s).1
  have h2 := (sum_smul_plaquette_apply (Pi.single p 1) (s.1 - 1, s.2)).1
  have h3 := (sum_smul_plaquette_apply (Pi.single p 1) s).2
  have h4 := (sum_smul_plaquette_apply (Pi.single p 1) (s.1, s.2 - 1)).2
  have h : ∑ q, (Pi.single p 1 : _ → ZMod 2) q • plaquette q = plaquette p := by
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun q _ hq ↦ by
      rw [Pi.single_eq_of_ne hq, zero_smul], Pi.single_eq_same, one_smul]
  rw [h] at h1 h2 h3 h4
  rw [dotProduct_comm, dotProduct_star, h1, h2, h3, h4]
  generalize (Pi.single p 1 : _ → ZMod 2) s = a
  generalize (Pi.single p 1 : _ → ZMod 2) (s.1, s.2 - 1) = b
  generalize (Pi.single p 1 : _ → ZMod 2) (s.1 - 1, s.2) = c
  generalize (Pi.single p 1 : _ → ZMod 2) (s.1 - 1, s.2 - 1) = d
  revert a b c d; decide

/-! ### Filling closed chains -/

/-- The number of horizontal edges of the chain on the `n` positions at and below `y`. -/
private def column (a : Qubit L → ZMod 2) (n : ℕ) (y : ZMod L × ZMod L) : ZMod 2 :=
  ∑ k ∈ Finset.range n, a ((y.1, y.2 - k), 0)

omit [NeZero L] in
private theorem sum_range_sub (g : ZMod L → ZMod 2) (n : ℕ) (t : ZMod L) :
    ∑ k ∈ Finset.range n, g (t - k) + ∑ k ∈ Finset.range n, g (t - 1 - k) = g t + g (t - n) := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_add_add_comm, ih,
      show t - 1 - n = t - (n + 1 : ℕ) by push_cast; ring, add_assoc, ← add_assoc (g (t - n)),
      CharTwo.add_self_eq_zero, zero_add]

omit [NeZero L] in
private theorem column_add_column_below (a : Qubit L → ZMod 2) (n : ℕ) (y : ZMod L × ZMod L) :
    column a n y + column a n (y.1, y.2 - 1) = a (y, 0) + a ((y.1, y.2 - n), 0) :=
  sum_range_sub (fun t ↦ a ((y.1, t), 0)) n y.2

private theorem column_add_column_left {a : Qubit L → ZMod 2} (ha : ∀ s, a ⬝ᵥ star s = 0) (n : ℕ)
    (y : ZMod L × ZMod L) :
    column a n y + column a n (y.1 - 1, y.2) = a (y, 1) + a ((y.1, y.2 - n), 1) := by
  rw [← sum_range_sub (fun t ↦ a ((y.1, t), 1)) n y.2, column, column, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := ha (y.1, y.2 - k)
  rw [dotProduct_star, add_assoc, sub_right_comm] at h
  exact CharTwo.add_eq_zero.mp h

/-- **Closed chains in a box are boundaries.** Let `a` be a chain in the box of radius `r` about
`x`, where `4 r + 2 ≤ L`, that meets every star inside the box of radius `r + 1` in an even number
of edges. Then `a` is a sum of boundaries of plaquettes with corners in the box of radius `r`. -/
theorem exists_eq_sum_plaquette {x : ZMod L × ZMod L} {r : ℕ} (hL : 4 * r + 2 ≤ L)
    {a : Qubit L → ZMod 2} (ha : ∀ e ∉ box x r, a e = 0)
    (hs : ∀ s, (∀ e, star s e ≠ 0 → e ∈ box x (r + 1)) → a ⬝ᵥ star s = 0) :
    ∃ c : ZMod L × ZMod L → ZMod 2,
      (∀ p, c p ≠ 0 → IsNear r (p.1 - x.1) ∧ IsNear r (p.2 - x.2)) ∧
        a = ∑ p, c p • plaquette p := by
  -- the chain meets all stars evenly
  have hs' (s : ZMod L × ZMod L) : a ⬝ᵥ star s = 0 := by
    by_cases h : ∃ e, a e ≠ 0 ∧ star s e ≠ 0
    · obtain ⟨e, he, hse⟩ := h
      refine hs s fun f hf ↦ ?_
      have h1 := mem_box.mp (not_not.mp fun h ↦ he (ha e h))
      have h2 := isNear_sub_of_star_ne_zero hse hf
      exact mem_box.mpr ⟨by simpa using h1.1.add h2.1, by simpa using h1.2.add h2.2⟩
    · push Not at h
      exact Finset.sum_eq_zero fun e _ ↦ by
        by_cases he : a e = 0
        · rw [he, zero_mul]
        · rw [h e he, mul_zero]
  have ha1 (y : ZMod L × ZMod L) (d : Fin 2) (h : ¬ IsNear r (y.1 - x.1)) : a (y, d) = 0 :=
    ha _ fun h' ↦ h (mem_box.mp h').1
  have ha2 (y : ZMod L × ZMod L) (d : Fin 2) (h : ¬ IsNear r (y.2 - x.2)) : a (y, d) = 0 :=
    ha _ fun h' ↦ h (mem_box.mp h').2
  -- positions `m` with `r < |m| ≤ 3 r + 1` lie outside the box
  have hout {m : ℤ} {t : ZMod L} (ht : t = m) (h1 : (r : ℤ) < |m|) (h2 : |m| ≤ 3 * r + 1) :
      ¬ IsNear r t := ht ▸ not_isNear_intCast h1 (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * r + 1 := ⟨_, rfl⟩
  have hcol (y : ZMod L × ZMod L) (h : ¬ IsNear r (y.1 - x.1)) : column a n y = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ha1 _ _ h
  -- a site in the box, moved down by `n`, lies outside
  have hshift (t : ZMod L) (h : IsNear r (t - x.2)) : ¬ IsNear r (t - (n : ZMod L) - x.2) := by
    obtain ⟨m, h1, h2, h3⟩ := h.exists_intCast
    refine hout (m := m - n) (by push_cast; rw [h3]; ring) ?_ ?_
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  -- below the box the column is empty
  have hbelow (y : ZMod L × ZMod L) (h : IsNear r (y.2 - x.2)) (h' : ¬ IsNear r (y.2 - 1 - x.2)) :
      column a n (y.1, y.2 - 1) = 0 := by
    obtain ⟨m, h1, h2, h3⟩ := h.exists_intCast
    have hm : m = -r := by
      by_contra hne
      refine h' ?_
      have h4 := isNear_intCast (L := L) (r := r) (m := m - 1) (by omega)
      push_cast at h4
      rwa [h3, sub_right_comm] at h4
    refine Finset.sum_eq_zero fun k hk ↦ ha2 _ _ ?_
    have hk' := Finset.mem_range.mp hk
    refine hout (m := m - 1 - k) (by push_cast; rw [h3]; ring) ?_ ?_
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  -- at the top row of the box the column is a full column, which has evenly many edges
  have htop (y : ZMod L × ZMod L) (h : ¬ IsNear r (y.2 - x.2)) (h' : IsNear r (y.2 - 1 - x.2)) :
      column a n (y.1, y.2 - 1) = 0 := by
    have hstep (t : ZMod L) : column a n (t, y.2 - 1) = column a n (t - 1, y.2 - 1) := by
      have h1 := column_add_column_left hs' n (t, y.2 - 1)
      rw [ha2 (t, y.2 - 1 - n) 1 (hshift _ h'), add_zero] at h1
      have h2 := hs' (t, y.2)
      rw [dotProduct_star, ha2 (t, y.2) 0 h, ha2 (t - 1, y.2) 0 h, ha2 (t, y.2) 1 h, zero_add,
        zero_add, zero_add] at h2
      rw [h2] at h1
      exact CharTwo.add_eq_zero.mp h1
    have hstep' (k : ℕ) (t : ZMod L) : column a n (t, y.2 - 1) = column a n (t - k, y.2 - 1) := by
      induction k with
      | zero => simp
      | succ k ih => rw [ih, hstep]; push_cast; rw [sub_sub]
    have h1 := hstep' (y.1 - (x.1 + (r + 1 : ℕ))).val y.1
    rw [ZMod.natCast_zmod_val, sub_sub_cancel] at h1
    rw [h1]
    refine hcol _ (hout (m := r + 1) (by push_cast; ring) ?_ ?_)
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  refine ⟨fun p ↦ if IsNear r (p.2 - x.2) then column a n p else 0, fun p hp ↦ ?_, ?_⟩
  · beta_reduce at hp
    have h1 : IsNear r (p.2 - x.2) := by
      by_contra h; exact hp (ite_eq_right h)
    rw [ite_eq_left h1] at hp
    exact ⟨by_contra fun h ↦ hp (hcol p h), h1⟩
  · funext ⟨y, d⟩
    obtain rfl | rfl : d = 0 ∨ d = 1 := by revert d; decide
    · rw [(sum_smul_plaquette_apply _ y).1]
      have h1 := column_add_column_below a n y
      by_cases hy : IsNear r (y.2 - x.2)
      · rw [ha2 (y.1, y.2 - n) 0 (hshift _ hy), add_zero] at h1
        by_cases hy' : IsNear r (y.2 - 1 - x.2)
        · rw [ite_eq_left hy, ite_eq_left hy', h1]
        · rw [ite_eq_left hy, ite_eq_right hy', ← h1, hbelow y hy hy']
      · rw [ha2 y 0 hy]
        by_cases hy' : IsNear r (y.2 - 1 - x.2)
        · rw [ite_eq_right hy, ite_eq_left hy', htop y hy hy', add_zero]
        · rw [ite_eq_right hy, ite_eq_right hy', add_zero]
    · rw [(sum_smul_plaquette_apply _ y).2]
      by_cases hy : IsNear r (y.2 - x.2)
      · rw [ite_eq_left hy, ite_eq_left hy, column_add_column_left hs',
          ha2 (y.1, y.2 - n) 1 (hshift _ hy), add_zero]
      · rw [ite_eq_right hy, ite_eq_right hy, ha2 y 1 hy, add_zero]

/-- The reflection that exchanges the lattice with its dual lattice. -/
private def dual : Qubit L ≃ Qubit L where
  toFun e := ((-e.1.1, -e.1.2), 1 - e.2)
  invFun e := ((-e.1.1, -e.1.2), 1 - e.2)
  left_inv e := by simp
  right_inv e := by simp

omit [NeZero L] in
private theorem single_dual (f e : Qubit L) :
    (Pi.single f 1 : Qubit L → ZMod 2) (dual e) = (Pi.single (dual f) 1 : Qubit L → ZMod 2) e := by
  have h : dual e = f ↔ e = dual f :=
    ⟨fun h ↦ by rw [← h]; exact (dual.left_inv e).symm, fun h ↦ by rw [h]; exact dual.left_inv f⟩
  simp only [Pi.single_apply, h]

omit [NeZero L] in
private theorem star_dual (s : ZMod L × ZMod L) (e : Qubit L) :
    star s (dual e) = plaquette (-s.1, -s.2) e := by
  simp only [star, plaquette, Pi.add_apply, single_dual]
  simp only [dual, Equiv.coe_fn_mk, neg_sub', sub_neg_eq_add, sub_zero, sub_self]
  ring

omit [NeZero L] in
private theorem plaquette_dual (p : ZMod L × ZMod L) (e : Qubit L) :
    plaquette p (dual e) = star (-p.1, -p.2) e := by
  simp only [star, plaquette, Pi.add_apply, single_dual]
  simp only [dual, Equiv.coe_fn_mk, neg_add', sub_zero, sub_self]
  ring

/-- **Closed chains of the dual lattice in a box are sums of stars.** Let `a` be a chain in the box
of radius `r` about `x`, where `4 r + 2 ≤ L`, that meets the boundary of every plaquette inside the
box of radius `r + 1` in an even number of edges. Then `a` is a sum of stars of vertices in the box
of radius `r`. -/
theorem exists_eq_sum_star {x : ZMod L × ZMod L} {r : ℕ} (hL : 4 * r + 2 ≤ L)
    {a : Qubit L → ZMod 2} (ha : ∀ e ∉ box x r, a e = 0)
    (hp : ∀ p, (∀ e, plaquette p e ≠ 0 → e ∈ box x (r + 1)) → a ⬝ᵥ plaquette p = 0) :
    ∃ c : ZMod L × ZMod L → ZMod 2,
      (∀ s, c s ≠ 0 → IsNear r (s.1 - x.1) ∧ IsNear r (s.2 - x.2)) ∧
        a = ∑ s, c s • star s := by
  have hbox (r : ℕ) (e : Qubit L) : dual e ∈ box (-x.1, -x.2) r ↔ e ∈ box x r := by
    simp only [mem_box, dual, Equiv.coe_fn_mk, neg_sub_neg]
    rw [← isNear_neg, neg_sub, ← isNear_neg (a := x.2 - _), neg_sub]
  have hdd (e : Qubit L) : dual (dual e) = e := dual.left_inv e
  obtain ⟨c, hc, hac⟩ := exists_eq_sum_plaquette (x := (-x.1, -x.2)) hL (a := a ∘ dual)
    (fun e he ↦ ha _ fun h ↦ he (by rwa [← hbox, hdd] at h)) fun s hs ↦ by
      have h1 : (a ∘ dual) ⬝ᵥ star s = a ⬝ᵥ plaquette (-s.1, -s.2) := by
        rw [dotProduct, ← Equiv.sum_comp dual]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [Function.comp_apply, hdd, star_dual]
      rw [h1]
      exact hp _ fun e he ↦ (hbox _ e).mp (hs _ (by rwa [star_dual]))
  refine ⟨fun s ↦ c (-s.1, -s.2), fun s hs ↦ ?_, funext fun e ↦ ?_⟩
  · have h1 := hc _ hs
    simp only [neg_sub_neg] at h1
    rwa [← isNear_neg, neg_sub, ← isNear_neg (a := x.2 - _), neg_sub] at h1
  · have h1 := congrFun hac (dual e)
    rw [Function.comp_apply, hdd] at h1
    rw [h1, Finset.sum_apply, Finset.sum_apply,
      ← Equiv.sum_comp ((Equiv.neg (ZMod L)).prodCongr (Equiv.neg (ZMod L)))]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [plaquette_dual, Prod.map]

end ManyBody.ToricCode
