/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.TorusBox
import Mathlib.Tactic.Group

/-!
# Flat connections on boxes of a square lattice

Let `G` be a group. A connection on the square lattice with vertices `ZMod m × ZMod n` assigns an
element `a y` of `G` to the edge from `y` to `y + (1, 0)` and an element `b y` to the edge from `y`
to `y + (0, 1)`. It is flat at the plaquette with corner `p` if the two paths from `p` to
`p + (1, 1)` have the same product. A gauge transformation `g`, a function from the vertices to `G`,
sends the element `c` of an edge from `y` to `y'` to `g y' * c * (g y)⁻¹`.

Two connections that are flat on a box differ there by a gauge transformation, since a box is simply
connected. If moreover they agree on all edges with base point outside a box, the gauge
transformation can be chosen trivial outside this box, since the complement of the box is connected.

## Main definitions

* `ManyBody.IsFlatAt` — flatness at a plaquette.

## Main results

* `ManyBody.exists_gauge_of_isFlatAt` — two connections flat on a box are gauge equivalent on it.
* `ManyBody.exists_gauge_eq_one_of_isFlatAt` — two flat connections that agree outside a box differ
  by a gauge transformation supported in the box.
-/

@[expose] public section

namespace ManyBody

variable {G : Type*} [Group G] {m n : ℕ}

/-- **Flatness at a plaquette.** The connection with the elements `a` on the edges in direction
`(1, 0)` and `b` on the edges in direction `(0, 1)` has the same product along the two paths from
`p` to `p + (1, 1)`. -/
def IsFlatAt (a b : ZMod m × ZMod n → G) (p : ZMod m × ZMod n) : Prop :=
  b (p.1 + 1, p.2) * a p = a (p.1, p.2 + 1) * b p

/-- The gauge transformation along a line that starts with `g₀` and transforms the elements `c` of
the edges of the line into `c'`. -/
private def lineGauge (c c' : ℕ → G) (g₀ : G) : ℕ → G
  | 0 => g₀
  | k + 1 => c' k * lineGauge c c' g₀ k * (c k)⁻¹

private theorem lineGauge_eq_one {c c' : ℕ → G} (h : ∀ k, c' k = c k) (k : ℕ) :
    lineGauge c c' 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lineGauge, ih, h, mul_one, mul_inv_cancel]

/-- If the plaquettes with corner `p` of both connections are flat and `g` transforms three edges of
the plaquette, it transforms the fourth. -/
private theorem transport_step {a b a' b' : ZMod m × ZMod n → G} {p : ZMod m × ZMod n}
    (h : IsFlatAt a b p) (h' : IsFlatAt a' b' p) {g₁ g₂ : G} (hg : a' p * g₁ = g₂ * a p) :
    a' (p.1, p.2 + 1) * (b' p * g₁ * (b p)⁻¹) =
      b' (p.1 + 1, p.2) * g₂ * (b (p.1 + 1, p.2))⁻¹ * a (p.1, p.2 + 1) := by
  rw [IsFlatAt] at h h'
  calc _ = a' (p.1, p.2 + 1) * b' p * g₁ * (b p)⁻¹ := by group
    _ = b' (p.1 + 1, p.2) * (a' p * g₁) * (b p)⁻¹ := by rw [← h']; group
    _ = b' (p.1 + 1, p.2) * g₂ * (b (p.1 + 1, p.2))⁻¹ * (b (p.1 + 1, p.2) * a p) * (b p)⁻¹ := by
      rw [hg]; group
    _ = _ := by rw [h]; group

private theorem val_add_one {k : ℕ} [NeZero k] {t : ZMod k} (h : t.val + 1 < k) :
    (t + 1).val = t.val + 1 := by
  have h2 : 1 < k := by omega
  have h1 : (1 : ZMod k).val = 1 := by
    have : Fact (1 < k) := ⟨h2⟩
    exact ZMod.val_one k
  rw [ZMod.val_add_of_lt (by rwa [h1]), h1]

/-- A residue `t` is near zero if and only if `t + r` is one of `0, …, 2 r`. -/
private theorem isNear_iff_val {k r : ℕ} [NeZero k] (hk : 2 * r + 1 ≤ k) {t : ZMod k} :
    IsNear r t ↔ (t + r).val ≤ 2 * r := by
  constructor
  · intro h
    obtain ⟨i, h1, h2, rfl⟩ := h.exists_intCast
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i + r)
    have h3 : (i : ZMod k) + r = (j : ZMod k) := by
      have := congrArg (Int.cast : ℤ → ZMod k) hj
      push_cast at this
      exact this
    rw [h3, ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro h
    have h1 : t = (((t + r).val : ℤ) - r : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    rw [h1]
    exact isNear_intCast (by omega)

variable [NeZero m] [NeZero n]

/-- **Two connections that are flat on a box are gauge equivalent on it.** Let `2 r + 2 ≤ m, n`, and
let the connections `(a, b)` and `(a', b')` be flat at every plaquette with all corners in the box
of radius `r` about `x`. Then a gauge transformation carries the first to the second on every edge
with both ends in the box. -/
theorem exists_gauge_of_isFlatAt {x : ZMod m × ZMod n} {r : ℕ} (hm : 2 * r + 2 ≤ m)
    (hn : 2 * r + 2 ≤ n) {a b a' b' : ZMod m × ZMod n → G}
    (h : ∀ p : ZMod m × ZMod n, IsNear r (p.1 - x.1) → IsNear r (p.1 + 1 - x.1) →
      IsNear r (p.2 - x.2) → IsNear r (p.2 + 1 - x.2) → IsFlatAt a b p ∧ IsFlatAt a' b' p) :
    ∃ g : ZMod m × ZMod n → G,
      (∀ y : ZMod m × ZMod n, IsNear r (y.1 - x.1) → IsNear r (y.1 + 1 - x.1) →
        IsNear r (y.2 - x.2) → a' y = g (y.1 + 1, y.2) * a y * (g y)⁻¹) ∧
      ∀ y : ZMod m × ZMod n, IsNear r (y.1 - x.1) → IsNear r (y.2 - x.2) →
        IsNear r (y.2 + 1 - x.2) → b' y = g (y.1, y.2 + 1) * b y * (g y)⁻¹ := by
  -- transport along the bottom row, then along the columns
  let s : ZMod n := x.2 - r
  let row : ℕ → G := lineGauge (fun k ↦ a (x.1 - r + k, s)) (fun k ↦ a' (x.1 - r + k, s)) 1
  let col (t : ZMod m) : ℕ → G := lineGauge (fun k ↦ b (t, s + k)) (fun k ↦ b' (t, s + k))
    (row (t - x.1 + r).val)
  have hval {k : ℕ} [NeZero k] (hk : 2 * r + 2 ≤ k) {t c : ZMod k} (h1 : IsNear r (t - c))
      (h2 : IsNear r (t + 1 - c)) : (t - c + r).val + 1 ≤ 2 * r ∧
        (t + 1 - c + r).val = (t - c + r).val + 1 := by
    rw [isNear_iff_val (by omega)] at h1 h2
    have h3 : t + 1 - c + (r : ZMod k) = t - c + r + 1 := by ring
    rw [h3] at h2 ⊢
    by_cases h4 : (t - c + r).val + 1 < k
    · rw [val_add_one h4] at h2 ⊢
      exact ⟨h2, rfl⟩
    · have := ZMod.val_lt (t - c + (r : ZMod k))
      omega
  have hpos {k : ℕ} [NeZero k] (t c : ZMod k) : c - r + ((t - c + r).val : ZMod k) = t := by
    rw [ZMod.natCast_zmod_val]; ring
  have hcol (t : ZMod m) (h1 : IsNear r (t - x.1)) (h2 : IsNear r (t + 1 - x.1)) (k : ℕ)
      (hk : k ≤ 2 * r) : a' (t, s + k) * col t k = col (t + 1) k * a (t, s + k) := by
    induction k with
    | zero =>
      have h3 : row (t + 1 - x.1 + r).val =
          a' (t, s) * row (t - x.1 + r).val * (a (t, s))⁻¹ := by
        rw [(hval hm h1 h2).2]
        change a' _ * row _ * (a _)⁻¹ = _
        rw [hpos]
      change a' (t, s + (0 : ℕ)) * row _ = row _ * a (t, s + (0 : ℕ))
      rw [h3, Nat.cast_zero, add_zero]
      group
    | succ k ih =>
      have h3 (i : ℕ) (hi : i ≤ 2 * r) : IsNear r (s + (i : ZMod n) - x.2) := by
        rw [isNear_iff_val (by omega), show s + i - x.2 + (r : ZMod n) = i by ring,
          ZMod.val_natCast_of_lt (by omega)]
        exact hi
      have h4 := h3 (k + 1) hk
      have h5 : s + ((k + 1 : ℕ) : ZMod n) = s + k + 1 := by push_cast; ring
      rw [h5] at h4 ⊢
      obtain ⟨h6, h7⟩ := h (t, s + k) h1 h2 (h3 k (by omega)) h4
      exact transport_step h6 h7 (ih (by omega))
  refine ⟨fun y ↦ col y.1 (y.2 - x.2 + r).val, fun y h1 h2 h3 ↦ ?_, fun y h1 h2 h3 ↦ ?_⟩
  · have h4 := hcol y.1 h1 h2 _ ((isNear_iff_val (by omega)).mp h3)
    rw [hpos] at h4
    exact eq_mul_inv_of_mul_eq h4
  · dsimp only
    rw [(hval hn h2 h3).2]
    change _ = b' _ * col _ _ * (b _)⁻¹ * _ * _
    rw [hpos]
    group

/-- **Two flat connections that agree outside a box differ by a gauge transformation supported in
the box.** Let `2 r + 3 ≤ m, n`. Suppose that the connections `(a, b)` and `(a', b')` agree on the
edges with base point outside the box of radius `r` about `x`, and that both are flat at every
plaquette with all corners in the box of radius `r + 1`. Then a gauge transformation that is trivial
outside the box of radius `r` carries the first connection to the second. -/
theorem exists_gauge_eq_one_of_isFlatAt {x : ZMod m × ZMod n} {r : ℕ} (hm : 2 * r + 3 ≤ m)
    (hn : 2 * r + 3 ≤ n) {a b a' b' : ZMod m × ZMod n → G}
    (hab : ∀ y : ZMod m × ZMod n, ¬ (IsNear r (y.1 - x.1) ∧ IsNear r (y.2 - x.2)) →
      a' y = a y ∧ b' y = b y)
    (h : ∀ p : ZMod m × ZMod n, IsNear (r + 1) (p.1 - x.1) → IsNear (r + 1) (p.1 + 1 - x.1) →
      IsNear (r + 1) (p.2 - x.2) → IsNear (r + 1) (p.2 + 1 - x.2) →
        IsFlatAt a b p ∧ IsFlatAt a' b' p) :
    ∃ g : ZMod m × ZMod n → G,
      (∀ y : ZMod m × ZMod n, ¬ (IsNear r (y.1 - x.1) ∧ IsNear r (y.2 - x.2)) → g y = 1) ∧
      ∀ y, a' y = g (y.1 + 1, y.2) * a y * (g y)⁻¹ ∧ b' y = g (y.1, y.2 + 1) * b y * (g y)⁻¹ := by
  -- transport along the columns from the row below the box
  let s : ZMod n := x.2 - (r + 1 : ℕ)
  let col (t : ZMod m) : ℕ → G := lineGauge (fun k ↦ b (t, s + k)) (fun k ↦ b' (t, s + k)) 1
  have hcol1 (t : ZMod m) (ht : ¬ IsNear r (t - x.1)) (k : ℕ) : col t k = 1 :=
    lineGauge_eq_one (fun k ↦ (hab _ fun h ↦ ht h.1).2) k
  have hrow (k : ℕ) (hk : k ≤ 2 * r + 2) : IsNear (r + 1) (s + (k : ZMod n) - x.2) := by
    rw [isNear_iff_val (by omega), show s + k - x.2 + ((r + 1 : ℕ) : ZMod n) = k by ring,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  have hrow' (k : ℕ) (hk : k ≤ 2 * r + 2) :
      IsNear r (s + (k : ZMod n) - x.2) ↔ 1 ≤ k ∧ k ≤ 2 * r + 1 := by
    have h1 : s + (k : ZMod n) - x.2 = ((k : ℤ) - (r + 1) : ℤ) := by simp only [s]; push_cast; ring
    rw [h1]
    refine ⟨fun h ↦ ?_, fun h ↦ isNear_intCast (by omega)⟩
    by_contra h2
    refine not_isNear_intCast (r := r) (m := (k : ℤ) - (r + 1)) ?_ ?_ h
    · rw [lt_abs]; omega
    · rw [← lt_sub_iff_add_lt, abs_lt]; omega
  have hcol (k : ℕ) (hk : k ≤ 2 * r + 2) (t : ZMod m) :
      a' (t, s + k) * col t k = col (t + 1) k * a (t, s + k) := by
    induction k with
    | zero =>
      have h1 := (hab (t, s + (0 : ℕ)) fun h ↦ by have := (hrow' 0 hk).mp h.2; omega).1
      change _ * 1 = 1 * _
      rw [h1, mul_one, one_mul]
    | succ k ih =>
      by_cases ht : IsNear (r + 1) (t - x.1) ∧ IsNear (r + 1) (t + 1 - x.1)
      · have h4 := hrow (k + 1) hk
        have h5 : s + ((k + 1 : ℕ) : ZMod n) = s + k + 1 := by push_cast; ring
        rw [h5] at h4 ⊢
        obtain ⟨h6, h7⟩ := h (t, s + k) ht.1 ht.2 (hrow k (by omega)) h4
        exact transport_step h6 h7 (ih (by omega))
      · -- the plaquette lies to the left or to the right of the box
        have h1 : ¬ IsNear r (t - x.1) ∧ ¬ IsNear r (t + 1 - x.1) := by
          refine ⟨fun h ↦ ht ⟨h.mono r.le_succ, ?_⟩, fun h ↦ ht ⟨?_, h.mono r.le_succ⟩⟩
          · simpa [sub_add_eq_add_sub] using h.add isNear_one
          · have h2 := h.add (isNear_neg.mpr isNear_one)
            rwa [show t + 1 - x.1 + -1 = t - x.1 by ring] at h2
        rw [hcol1 t h1.1, hcol1 _ h1.2, (hab (t, _) fun h ↦ h1.1 h.1).1, mul_one, one_mul]
  -- the transformation is trivial above the box
  have htop (t : ZMod m) : col t (2 * r + 2) = 1 := by
    have hstep (t : ZMod m) (ht : col t (2 * r + 2) = 1) : col (t + 1) (2 * r + 2) = 1 := by
      have h1 := hcol _ le_rfl t
      rw [ht, (hab (t, s + ((2 * r + 2 : ℕ) : ZMod n)) fun h ↦ by
        have := (hrow' _ le_rfl).mp h.2; omega).1, mul_one] at h1
      exact (mul_eq_right.mp h1.symm)
    have h0 : col (x.1 + (r + 1 : ℕ)) (2 * r + 2) = 1 := by
      refine hcol1 _ ?_ _
      rw [add_sub_cancel_left]
      have h1 := not_isNear_intCast (L := m) (r := r) (m := (r + 1 : ℕ))
        (by rw [Nat.abs_cast]; omega) (by rw [Nat.abs_cast]; omega)
      rwa [Int.cast_natCast] at h1
    have h1 (k : ℕ) : col (x.1 + (r + 1 : ℕ) + k) (2 * r + 2) = 1 := by
      induction k with
      | zero => rwa [Nat.cast_zero, add_zero]
      | succ k ih => rw [Nat.cast_succ k, ← add_assoc]; exact hstep _ ih
    have h2 := h1 (t - (x.1 + (r + 1 : ℕ))).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h2
  let v (t : ZMod n) : ℕ := (t - x.2 + (r + 1 : ℕ)).val
  have hv (t : ZMod n) : s + (v t : ZMod n) = t := by
    simp only [v, s, ZMod.natCast_zmod_val]; ring
  let g (y : ZMod m × ZMod n) : G := if v y.2 ≤ 2 * r + 2 then col y.1 (v y.2) else 1
  have hg1 (y : ZMod m × ZMod n) (hy : ¬ (IsNear r (y.1 - x.1) ∧ IsNear r (y.2 - x.2))) :
      g y = 1 := by
    simp only [g]
    split_ifs with h1
    · by_cases h2 : IsNear r (y.1 - x.1)
      · have h3 : ¬ IsNear r (s + (v y.2 : ZMod n) - x.2) := by
          rw [hv]; exact fun h ↦ hy ⟨h2, h⟩
        rw [hrow' _ h1] at h3
        obtain h4 | h4 : v y.2 = 0 ∨ v y.2 = 2 * r + 2 := by omega
        · rw [h4]; rfl
        · rw [h4]; exact htop _
      · exact hcol1 _ h2 _
    · rfl
  have hnear (t : ZMod n) (h1 : IsNear r (t - x.2)) : 1 ≤ v t ∧ v t ≤ 2 * r + 1 := by
    have h2 := (isNear_iff_val (r := r + 1) (by omega)).mp (h1.mono r.le_succ)
    have h3 := hrow' (v t) h2
    rw [hv] at h3
    exact h3.mp h1
  refine ⟨g, hg1, fun y ↦ ⟨?_, ?_⟩⟩
  · by_cases h1 : v y.2 ≤ 2 * r + 2
    · have h2 := hcol _ h1 y.1
      rw [hv] at h2
      simp only [g, h1, ite_true]
      exact eq_mul_inv_of_mul_eq h2
    · have h2 : ¬ IsNear r (y.2 - x.2) := fun h ↦ h1 ((hnear _ h).2.trans (by omega))
      rw [hg1 y fun h ↦ h2 h.2, hg1 (y.1 + 1, y.2) fun h ↦ h2 h.2, (hab y fun h ↦ h2 h.2).1]
      group
  · by_cases h1 : IsNear r (y.1 - x.1) ∧ IsNear r (y.2 - x.2)
    · have h2 := hnear _ h1.2
      have h3 : v (y.2 + 1) = v y.2 + 1 := by
        rw [← val_add_one (by change v y.2 + 1 < n; omega)]
        exact congrArg ZMod.val (by ring)
      simp only [g, h3, show v y.2 ≤ 2 * r + 2 by omega, show v y.2 + 1 ≤ 2 * r + 2 by omega,
        ite_true]
      change _ = b' _ * col _ _ * (b _)⁻¹ * _ * _
      rw [hv]
      group
    · rw [hg1 y h1, (hab y h1).2]
      suffices h2 : g (y.1, y.2 + 1) = 1 by rw [h2]; group
      by_cases h2 : IsNear r (y.1 - x.1) ∧ IsNear r (y.2 + 1 - x.2)
      · -- the edge enters the box from below
        have h3 := hnear _ h2.2
        have h4 : ¬ IsNear r (y.2 - x.2) := fun h ↦ h1 ⟨h2.1, h⟩
        have h5 : v y.2 = v (y.2 + 1) - 1 := by
          have h6 : ((v (y.2 + 1) - 1 : ℕ) : ZMod n) = y.2 - x.2 + (r + 1 : ℕ) := by
            rw [Nat.cast_sub h3.1]
            simp only [v, ZMod.natCast_zmod_val]
            ring
          rw [show v y.2 = (y.2 - x.2 + (r + 1 : ℕ)).val from rfl, ← h6,
            ZMod.val_natCast_of_lt (by omega)]
        have h6 : v y.2 = 0 := by
          have h7 := hrow' (v y.2) (by omega)
          rw [hv] at h7
          rw [h7] at h4
          omega
        have h7 : v (y.2 + 1) = 0 + 1 := by omega
        simp only [g, h7, show 0 + 1 ≤ 2 * r + 2 by omega, ite_true]
        change b' (y.1, s + (0 : ℕ)) * 1 * (b (y.1, s + (0 : ℕ)))⁻¹ = 1
        rw [← h6, hv, (hab y h1).2, mul_one, mul_inv_cancel]
      · exact hg1 _ h2

end ManyBody
