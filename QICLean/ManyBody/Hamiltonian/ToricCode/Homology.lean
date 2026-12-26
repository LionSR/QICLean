/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ToricCode.Lattice
import QICLean.ManyBody.Sites.Lattice.TorusConnection

/-!
# Closed chains in a box of the torus

A set of edges of the square lattice is a chain `a : Qubit L → ZMod 2`. The star of a vertex
consists of the four edges at the vertex, and the boundary of a plaquette of its four edges. A chain
is closed if it meets every star in an even number of edges. A chain that meets the boundary of
every plaquette in an even number of edges is a flat connection with values in `ZMod 2`. If it lies
in a box that is small compared to the torus, it is therefore a gauge transform of the trivial
connection by `ManyBody.exists_gauge_eq_one_of_isFlatAt`, that is, a sum of stars of vertices in the
box. The reflection of the lattice that exchanges it with the dual lattice exchanges stars and
plaquettes, so a closed chain in the box is a sum of boundaries of plaquettes. This is the
triviality of the first homology of a box.

## Main definitions

* `ManyBody.ToricCode.star`, `ManyBody.ToricCode.plaquette` — the four edges of a star and of a
  plaquette, as chains.

## Main results

* `ManyBody.ToricCode.star_dotProduct_plaquette` — stars and plaquettes meet evenly.
* `ManyBody.ToricCode.exists_eq_sum_star` — flat chains in a box are sums of stars.
* `ManyBody.ToricCode.exists_eq_sum_plaquette` — closed chains in a box are boundaries.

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
of radius `r` about `x`, where `2 r + 3 ≤ L`, that meets the boundary of every plaquette inside the
box of radius `r + 1` in an even number of edges. Then `a` is a sum of stars of vertices in the box
of radius `r`. Such a chain is a flat connection with values in `ZMod 2`, and the sums of stars are
the gauge transforms of the trivial connection. -/
theorem exists_eq_sum_star {x : ZMod L × ZMod L} {r : ℕ} (hL : 2 * r + 3 ≤ L)
    {a : Qubit L → ZMod 2} (ha : ∀ e ∉ box x r, a e = 0)
    (hp : ∀ p, (∀ e, plaquette p e ≠ 0 → e ∈ box x (r + 1)) → a ⬝ᵥ plaquette p = 0) :
    ∃ c : ZMod L × ZMod L → ZMod 2,
      (∀ s, c s ≠ 0 → IsNear r (s.1 - x.1) ∧ IsNear r (s.2 - x.2)) ∧
        a = ∑ s, c s • star s := by
  obtain ⟨g, hg1, hg⟩ := exists_gauge_eq_one_of_isFlatAt (G := Multiplicative (ZMod 2)) (x := x)
    (r := r) hL hL (a := 1) (b := 1) (a' := fun y ↦ .ofAdd (a (y, 0)))
    (b' := fun y ↦ .ofAdd (a (y, 1)))
    (fun y hy ↦ ⟨congrArg _ (ha (y, 0) fun h ↦ hy (mem_torusBox.mp h)),
      congrArg _ (ha (y, 1) fun h ↦ hy (mem_torusBox.mp h))⟩) fun p h1 h2 h3 h4 ↦ ⟨rfl, by
      have h5 := hp p fun e he ↦ mem_torusBox.mpr (by
        obtain ⟨h6 | h6, h7 | h7⟩ := base_of_plaquette_ne_zero he <;>
          exact ⟨by rwa [h6], by rwa [h7]⟩)
      rw [dotProduct_plaquette] at h5
      refine congrArg Multiplicative.ofAdd (?_ : a (_, 1) + a (p, 0) = a (_, 0) + a (p, 1))
      rw [← CharTwo.add_eq_zero, ← h5]
      ring⟩
  refine ⟨fun s ↦ (g s).toAdd, fun s hs ↦ by_contra fun h ↦ hs (congrArg _ (hg1 s h)), ?_⟩
  funext ⟨y, d⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by revert d; decide
  · rw [(sum_smul_star_apply _ y).1, add_comm]
    have h1 := congrArg Multiplicative.toAdd (hg y).1
    simpa [CharTwo.sub_eq_add, ← sub_eq_add_neg] using h1
  · rw [(sum_smul_star_apply _ y).2, add_comm]
    have h1 := congrArg Multiplicative.toAdd (hg y).2
    simpa [CharTwo.sub_eq_add, ← sub_eq_add_neg] using h1

/-- **Closed chains in a box are boundaries.** Let `a` be a chain in the box of radius `r` about
`x`, where `2 r + 3 ≤ L`, that meets every star inside the box of radius `r + 1` in an even number
of edges. Then `a` is a sum of boundaries of plaquettes with corners in the box of radius `r`. -/
theorem exists_eq_sum_plaquette {x : ZMod L × ZMod L} {r : ℕ} (hL : 2 * r + 3 ≤ L)
    {a : Qubit L → ZMod 2} (ha : ∀ e ∉ box x r, a e = 0)
    (hs : ∀ s, (∀ e, star s e ≠ 0 → e ∈ box x (r + 1)) → a ⬝ᵥ star s = 0) :
    ∃ c : ZMod L × ZMod L → ZMod 2,
      (∀ p, c p ≠ 0 → IsNear r (p.1 - x.1) ∧ IsNear r (p.2 - x.2)) ∧
        a = ∑ p, c p • plaquette p := by
  have hbox (r : ℕ) (e : Qubit L) : dual e ∈ box (-x.1, -x.2) r ↔ e ∈ box x r := by
    simp only [mem_torusBox, dual, Equiv.coe_fn_mk, neg_sub_neg]
    rw [← isNear_neg, neg_sub, ← isNear_neg (a := x.2 - _), neg_sub]
  have hdd (e : Qubit L) : dual (dual e) = e := dual.left_inv e
  obtain ⟨c, hc, hac⟩ := exists_eq_sum_star (x := (-x.1, -x.2)) hL (a := a ∘ dual)
    (fun e he ↦ ha _ fun h ↦ he (by rwa [← hbox, hdd] at h)) fun p hp ↦ by
      have h1 : (a ∘ dual) ⬝ᵥ plaquette p = a ⬝ᵥ star (-p.1, -p.2) := by
        rw [dotProduct, ← Equiv.sum_comp dual]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [Function.comp_apply, hdd, plaquette_dual]
      rw [h1]
      exact hs _ fun e he ↦ (hbox _ e).mp (hp _ (by rwa [plaquette_dual]))
  refine ⟨fun s ↦ c (-s.1, -s.2), fun s hs ↦ ?_, funext fun e ↦ ?_⟩
  · have h1 := hc _ hs
    simp only [neg_sub_neg] at h1
    rwa [← isNear_neg, neg_sub, ← isNear_neg (a := x.2 - _), neg_sub] at h1
  · have h1 := congrFun hac (dual e)
    rw [Function.comp_apply, hdd] at h1
    rw [h1, Finset.sum_apply, Finset.sum_apply,
      ← Equiv.sum_comp ((Equiv.neg (ZMod L)).prodCongr (Equiv.neg (ZMod L)))]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [star_dual, Prod.map]

end ManyBody.ToricCode
