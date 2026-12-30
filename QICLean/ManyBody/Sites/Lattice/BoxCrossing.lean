/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.IntegerBoxGraph
public import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing

/-!
# Interaction budgets across arbitrary cuts of an open box

Reflect each coordinate at either end, keeping its orientation as
an extra bit. At each fixed choice of orientations the nonstationary
steps traverse the undirected edges exactly once. Cut smoothing now
gives the bound `r J` per boundary edge. A straight cut of a chain
with `r` disjoint range-`r` pairs attains this bound.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {D : ℕ} {a b : Fin D → ℤ}

namespace integerBoxGraph

private def move (l u : ℤ) (p : ℤ × Bool) : ℤ × Bool :=
  if p.2 then
    if p.1 < u then (p.1 + 1, true) else (p.1, false)
  else
    if l < p.1 then (p.1 - 1, false) else (p.1, true)

private theorem move_mem {l u : ℤ} {p : ℤ × Bool} (h : l ≤ p.1 ∧ p.1 ≤ u) :
    l ≤ (move l u p).1 ∧ (move l u p).1 ≤ u := by
  unfold move
  split_ifs <;> simp only <;> omega

private theorem move_inj {l u : ℤ} {p q : ℤ × Bool}
    (hp : l ≤ p.1 ∧ p.1 ≤ u) (hq : l ≤ q.1 ∧ q.1 ≤ u)
    (h : move l u p = move l u q) : p = q := by
  rcases p with ⟨x, _ | _⟩ <;> rcases q with ⟨y, _ | _⟩ <;>
    simp [move] at * <;> split_ifs at h <;> simp_all <;> omega

private abbrev Flags (D : ℕ) := Fin D → Bool

private abbrev Lift (a b : Fin D → ℤ) := ↥(integerBox a b) × Flags D

private def coord (p : Lift a b) (i : Fin D) := (p.1.val i, p.2 i)

private theorem coord_ext {p q : Lift a b} (h : ∀ i, coord p i = coord q i) : p = q :=
  Prod.ext (Subtype.ext (funext fun i ↦ congrArg Prod.fst (h i)))
    (funext fun i ↦ congrArg Prod.snd (h i))

private def advance (i : Fin D) (p : Lift a b) : Lift a b :=
  let m := move (a i) (b i) (coord p i)
  (⟨Function.update p.1.val i m.1, by
    refine mem_integerBox.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact move_mem (p := coord p i) (mem_integerBox.mp p.1.property i)
    rw [Function.update_of_ne hj]
    exact mem_integerBox.mp p.1.property j⟩, Function.update p.2 i m.2)

private theorem coord_advance (p : Lift a b) (i j : Fin D) :
    coord (advance i p) j =
      if j = i then move (a j) (b j) (coord p j) else coord p j := by
  by_cases h : j = i <;> simp [advance, coord, h]

private theorem advance_injective (i : Fin D) :
    Function.Injective (advance (a := a) (b := b) i) := by
  intro p q he
  refine coord_ext fun j ↦ ?_
  have h := congrArg (fun z ↦ coord z j) he
  by_cases hj : j = i
  · simp only [coord_advance, hj, ite_true] at h
    subst j
    exact move_inj (mem_integerBox.mp p.1.property i) (mem_integerBox.mp q.1.property i) h
  simpa only [coord_advance, ite_eq_right hj] using h

private noncomputable def shift (a b : Fin D → ℤ) (i : Fin D) : Equiv.Perm (Lift a b) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (advance_injective i))

private theorem coord_shift (p : Lift a b) (i j : Fin D) :
    coord (shift a b i p) j =
      if j = i then move (a j) (b j) (coord p j) else coord p j := coord_advance _ _ _

private theorem shift_commute (a b : Fin D → ℤ) (i j : Fin D) :
    Commute (shift a b i) (shift a b j) := by
  refine Equiv.Perm.ext fun p ↦ coord_ext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply, coord_shift]
  split_ifs <;> rfl

private theorem shift_off (x : integerBox a b) (e : Flags D) {i j : Fin D} (h : j ≠ i) :
    (shift a b i (x, e)).1.val j = x.val j :=
  congrArg Prod.fst ((coord_shift (x, e) i j).trans (ite_eq_right h))

private theorem shift_step (e : Flags D) (i : Fin D) (x : integerBox a b)
    (h : x ≠ (shift a b i (x, e)).1) :
    (shift a b i (x, e)).1.val i = x.val i + if e i then 1 else -1 := by
  have hn : x.val i ≠ (shift a b i (x, e)).1.val i := by
    intro he
    refine h (Subtype.ext (funext fun j ↦ ?_))
    by_cases hj : j = i
    · exact hj.symm ▸ he
    exact (shift_off x e hj).symm
  have hs := congrArg Prod.fst ((coord_shift (x, e) i i).trans (ite_eq_left rfl))
  simp only [coord, move] at hs
  cases he : e i
  · by_cases ha : a i < x.val i <;> simp [he, ha] at hs ⊢ <;> omega
  by_cases hb : x.val i < b i <;> simp [he, hb] at hs ⊢ <;> omega

private theorem shift_adj (e : Flags D) (i : Fin D) (x : integerBox a b)
    (h : x ≠ (shift a b i (x, e)).1) :
    (integerBoxGraph a b).Adj x (shift a b i (x, e)).1 := by
  change l1Dist _ _ = 1
  rw [l1Dist, sum_eq_single i]
  · rw [shift_step e i x h]
    split <;> omega
  · intro j _ hj
    simp [shift_off x e hj]
  · simp

private theorem shift_unique (e : Flags D) (i : Fin D) (x : integerBox a b)
    (j : Fin D) (y : integerBox a b) (h : x ≠ (shift a b i (x, e)).1)
    (he : s(x, (shift a b i (x, e)).1) = s(y, (shift a b j (y, e)).1)) :
    i = j ∧ x = y := by
  have hi := shift_step e i x h
  rcases Sym2.eq_iff.mp he with ⟨rfl, hh⟩ | ⟨hx, hy⟩
  · refine ⟨?_, rfl⟩
    by_contra hn
    rw [hh, shift_off x e hn] at hi
    split at hi <;> omega
  have hh : (shift a b j (y, e)).1.val i = x.val i := hx ▸ rfl
  rw [hy] at hi
  by_cases hij : i = j
  · subst j
    rw [shift_step e i y (by rw [← hx]; exact fun hz ↦ h (hz.symm.trans hy.symm))] at hh
    cases hf : e i <;> simp [hf] at hi hh <;> omega
  rw [shift_off y e hij] at hh
  split at hi <;> omega

private theorem edge_coord {x y : integerBox a b} (h : (integerBoxGraph a b).Adj x y) :
    ∃ i, (x.val i - y.val i).natAbs = 1 ∧ ∀ j, j ≠ i → x.val j = y.val j := by
  let f (i : Fin D) := (x.val i - y.val i).natAbs
  have he : ∑ i, f i = 1 := h
  obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have hs := (sum_erase_add univ f hi).trans he
  refine ⟨i, show f i = 1 by omega, fun j hj ↦ ?_⟩
  have hz : ∑ k ∈ univ.erase i, f k = 0 := by omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp
    (sum_eq_zero_iff.mp hz j (mem_erase.mpr ⟨hj, mem_univ _⟩)))

private theorem shift_edge (x y : integerBox a b) (h : (integerBoxGraph a b).Adj x y)
    (e : Flags D) : ∃ i, shift a b i (x, e) = (y, e) ∨ shift a b i (y, e) = (x, e) := by
  obtain ⟨i, hi, hoff⟩ := edge_coord h
  have hx := mem_integerBox.mp x.property i
  have hy := mem_integerBox.mp y.property i
  have hm : move (a i) (b i) (x.val i, e i) = (y.val i, e i) ∨
      move (a i) (b i) (y.val i, e i) = (x.val i, e i) := by
    cases e i <;> simp [move] <;> split_ifs <;> simp <;> omega
  refine ⟨i, ?_⟩
  rcases hm with hm | hm
  · left
    refine coord_ext fun j ↦ ?_
    rw [coord_shift]
    split
    · subst j; exact hm
    next hj => simp only [coord, hoff j hj]
  right
  refine coord_ext fun j ↦ ?_
  rw [coord_shift]
  split
  · subst j; exact hm
  next hj => simp only [coord, hoff j hj]

/-- The intrinsic graph boundary is the nearest-neighbour inner boundary. -/
theorem innerBoundary_eq (A : Finset (integerBox a b)) :
    innerBoundary (integerBoxGraph a b) A = boxBoundary A := by
  ext x
  rw [mem_innerBoundary, mem_boxBoundary]
  rfl

/-- Each inner boundary site accounts for at most two cut edges per axis. -/
theorem card_edgeBoundary_le (A : Finset (integerBox a b)) :
    (edgeBoundary (integerBoxGraph a b) A).card ≤ 2 * D * (boxBoundary A).card := by
  classical
  rw [← innerBoundary_eq]
  apply card_edgeBoundary_le_mul_card_innerBoundary
  intro x
  rw [← card_neighborFinset_eq_degree]
  have h := (card_sphere_le_lattice x 1).trans_eq (IntegerLattice.card_sphere_one D)
  refine le_trans (card_le_card fun y hy ↦ ?_) h
  exact mem_filter.mpr ⟨mem_univ _, by
    rw [Nat.cast_one]
    exact edist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hy)⟩

/-- Best of the collar estimate and the smoothing estimate per inner
boundary site. In particular the cost is one at range one in any
positive dimension, and grows at most linearly in range. -/
def crossingFactor (D r : ℕ) : ℕ := min (Nat.delannoy D (r - 1)) (2 * D * r)

@[simp] theorem crossingFactor_zero (D : ℕ) : crossingFactor D 0 = 0 := by
  simp [crossingFactor]

@[simp] theorem crossingFactor_one (D : ℕ) : crossingFactor (D + 1) 1 = 1 := by
  simp [crossingFactor]
  omega

theorem crossingFactor_le_diameterBound (D r : ℕ) :
    crossingFactor D r ≤ 2 * IntegerLattice.diameterBound D r := by
  rcases le_or_gt 2 r with hr | hr
  · have := IntegerLattice.mul_add_one_le_diameterBound D hr
    unfold crossingFactor
    rw [mul_assoc]
    omega
  have he : r - 1 = 0 := by omega
  rw [crossingFactor, he, Nat.delannoy_zero_right]
  have := IntegerLattice.one_le_diameterBound D r
  omega

variable {ι : Type*} [Fintype ι] (A : Finset (integerBox a b))
  (S : ι → Finset (integerBox a b)) (w : ι → ℝ) (J : ℝ) (r : ℕ)
  (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
  (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
  (hlocal : ∀ x : integerBox a b, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), w i ≤ J)

include hw hJ hdiam hlocal

/-- **Sharp range dependence for arbitrary cuts.** Each undirected
boundary edge costs at most `r J`, including for sites near the outer
walls of the box. Each term counts once per site on its smaller side. -/
theorem sum_weight_mul_cutMultiplicity_le_edgeBoundary :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      r * J * (edgeBoundary (integerBoxGraph a b) A).card := by
  refine sum_weight_crossing_le_of_lift A S w hw hlocal (integerBoxGraph a b)
    (shift a b) hJ ?_ (shift_commute a b) shift_edge _
    (sum_variation_cut_le _ _ _ shift_adj shift_unique)
  intro i x hx y hy
  rw [edist, Nat.cast_le]
  exact hdiam i x hx y hy

/-- In particular, counting each crossing term once gives the same bound. -/
theorem sum_weight_crossing_le_edgeBoundary :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i ≤
      r * J * (edgeBoundary (integerBoxGraph a b) A).card :=
  (sum_weight_crossing_le_mul_cutMultiplicity A S w hw).trans
    (sum_weight_mul_cutMultiplicity_le_edgeBoundary A S w J r hw hJ hdiam hlocal)

/-- **Linear dependence on dimension and interaction range** for
the inner-boundary formulation. -/
theorem sum_weight_crossing_le_linear :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i ≤
      2 * (D : ℝ) * r * J * (boxBoundary A).card := by
  refine (sum_weight_crossing_le_edgeBoundary A S w J r hw hJ hdiam hlocal).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_edgeBoundary_le A))
    (by positivity : 0 ≤ (r : ℝ) * J)).trans_eq ?_
  push_cast
  ring

/-- Use the cheaper of the two estimates on a given lattice. -/
theorem sum_weight_crossing_le_crossingFactor :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i ≤
      (crossingFactor D r : ℝ) * J * (boxBoundary A).card := by
  unfold crossingFactor
  rcases le_total (Nat.delannoy D (r - 1)) (2 * D * r) with h | h
  · rw [min_eq_left h]
    exact sum_weight_crossing_le_delannoy A S w J r hw hJ hdiam hlocal
  rw [min_eq_right h]
  push_cast
  exact sum_weight_crossing_le_linear A S w J r hw hJ hdiam hlocal

end integerBoxGraph

namespace integerBoxGraph

/-- A cut of a finite chain with one boundary edge and a perfect matching
of `r` disjoint pairs crossing it, all at distance exactly `r`. -/
theorem exists_perfect_cut_matching (r : ℕ) (hr : 0 < r) :
    ∃ (l u : Fin 1 → ℤ) (A : Finset (integerBox l u)) (p q : Fin r → integerBox l u),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 ∧
      (∀ i, p i ∈ A) ∧ (∀ i, q i ∉ A) ∧
      (∀ i, l1Dist (p i).val (q i).val = r) ∧
      (∀ i, (q i).val 0 = (p i).val 0 + (r : ℤ)) ∧
      univ.biUnion (fun i ↦ ({p i, q i} : Finset (integerBox l u))) = univ ∧
      Pairwise (fun i j ↦ Disjoint ({p i, q i} : Finset _) {p j, q j}) := by
  let l (_ : Fin 1) := (0 : ℤ)
  let u (_ : Fin 1) := 2 * (r : ℤ) - 1
  let A := univ.filter fun x : integerBox l u ↦ x.val 0 < r
  let p (i : Fin r) : integerBox l u :=
    ⟨fun _ ↦ i.val, mem_integerBox.mpr fun _ ↦ by simp only [l, u]; omega⟩
  let q (i : Fin r) : integerBox l u :=
    ⟨fun _ ↦ (i.val : ℤ) + r, mem_integerBox.mpr fun _ ↦ by simp only [l, u]; omega⟩
  let S (i : Fin r) := ({p i, q i} : Finset (integerBox l u))
  have hcoord (x y : integerBox l u) (h : x.val 0 = y.val 0) : x = y :=
    Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
  have he (x y : integerBox l u) (hx : x ∈ A) (hy : y ∉ A)
      (ha : (integerBoxGraph l u).Adj x y) :
      x.val 0 = r - (1 : ℤ) ∧ y.val 0 = r := by
    change l1Dist x.val y.val = 1 at ha
    simp only [l1Dist, Fin.sum_univ_one] at ha
    simp only [A, mem_filter, mem_univ, true_and] at hx hy
    omega
  have hd (i : Fin r) : l1Dist (p i).val (q i).val = r := by
    simp only [p, q, l1Dist, Fin.sum_univ_one]
    omega
  refine ⟨l, u, A, p, q, ?_, fun i ↦ by simp [A, p], fun i ↦ by simp [A, q], hd,
    fun _ ↦ rfl, ?_, ?_⟩
  · refine le_antisymm (card_le_one.mpr ?_) ?_
    · intro e he' f hf
      obtain ⟨hxy, x, hx, y, hy, rfl⟩ := mem_edgeBoundary.mp he'
      obtain ⟨hzw, z, hz, w, hw, rfl⟩ := mem_edgeBoundary.mp hf
      have h₁ := he x y hx hy hxy
      have h₂ := he z w hz hw hzw
      rw [hcoord x z (h₁.1.trans h₂.1.symm), hcoord y w (h₁.2.trans h₂.2.symm)]
    let i : Fin r := ⟨0, hr⟩
    have hdist : (integerBoxGraph l u).edist (p i) (q i) ≤ r := by
      rw [edist, Nat.cast_le]
      exact (hd i).le
    obtain ⟨x, y, -, -, hm, -⟩ := exists_edgeBoundary_near (A := A)
      (by simp [A, p, hr]) (by simp [A, q]) hdist
    exact card_pos.mpr ⟨_, hm⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ mem_biUnion.mpr ?_
    have hx := mem_integerBox.mp x.property 0
    simp only [l, u] at hx
    by_cases h : x.val 0 < r
    · let i : Fin r := ⟨(x.val 0).toNat, by omega⟩
      exact ⟨i, mem_univ _, mem_insert.mpr (.inl
        (hcoord x (p i) (by simp only [p, i]; omega)))⟩
    let i : Fin r := ⟨(x.val 0 - r).toNat, by omega⟩
    exact ⟨i, mem_univ _, mem_insert.mpr (.inr (mem_singleton.mpr
      (hcoord x (q i) (by simp only [q, i]; omega))))⟩
  intro i j hij
  refine disjoint_left.mpr fun x hi hj ↦ hij (Fin.ext ?_)
  have hx (k : Fin r) (hk : x ∈ S k) : x.val 0 = k.val ∨ x.val 0 = k.val + (r : ℤ) := by
    rcases mem_insert.mp hk with rfl | h
    · exact Or.inl rfl
    exact Or.inr (congrArg (fun z ↦ z.val 0) (mem_singleton.mp h))
  have := hx i hi
  have := hx j hj
  omega

/-- A cut of a finite chain with one boundary edge and a matching
of `r` disjoint pairs crossing it, all at distance exactly `r`. -/
theorem exists_cut_matching (r : ℕ) (hr : 0 < r) :
    ∃ (l u : Fin 1 → ℤ) (A : Finset (integerBox l u)) (p q : Fin r → integerBox l u),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 ∧
      (∀ i, p i ∈ A) ∧ (∀ i, q i ∉ A) ∧
      (∀ i, l1Dist (p i).val (q i).val = r) ∧
      Pairwise (fun i j ↦ Disjoint ({p i, q i} : Finset _) {p j, q j}) := by
  obtain ⟨l, u, A, p, q, he, hp, hq, hd, -, -, h⟩ := exists_perfect_cut_matching r hr
  exact ⟨l, u, A, p, q, he, hp, hq, hd, h⟩

/-- **Sharpness for every positive range.** Cut a chain of length `2 r`
in half. The matching between the halves has budget one, exactly one
boundary edge and total crossing weight `r`. -/
theorem exists_sharp_crossing (r : ℕ) (hr : 0 < r) :
    ∃ (l u : Fin 1 → ℤ) (A : Finset (integerBox l u)) (S : Fin r → Finset (integerBox l u)),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 ∧
      (∀ i, (S i).card = 2) ∧
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) ∧
      (∀ x, ∑ _i ∈ univ.filter (fun i ↦ x ∈ S i), (1 : ℝ) ≤ 1) ∧
      ∑ _i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), (1 : ℝ) = r := by
  obtain ⟨l, u, A, p, q, he, hp, hq, hd, hs⟩ := exists_cut_matching r hr
  let S (i : Fin r) := ({p i, q i} : Finset (integerBox l u))
  refine ⟨l, u, A, S, he, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [S, ne_of_mem_of_not_mem (hp i) (hq i)]
  · intro i x hx y hy
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [l1Dist]
    · exact (hd i).le
    · rw [l1Dist_comm]
      exact (hd i).le
    simp [l1Dist]
  · intro x
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
    exact card_le_one.mpr fun i hi j hj ↦ by
      by_contra h
      exact disjoint_left.mp (hs h) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [filter_eq_self.mpr]
  · simp
  exact fun i _ ↦ ⟨⟨p i, by simp [S], hp i⟩, ⟨q i, by simp [S], hq i⟩⟩

end integerBoxGraph

end ManyBody
