/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBoundary
public import QICLean.Analysis.Real.PermutationSmoothing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Finset

/-!
# A linear range bound for crossing interactions

A function approximating a cut and varying little on each term gives
a fractional cover of the crossing terms. Moving averages provide such
a function whenever the edges can be traversed by commuting permutations,
possibly on a finite cover. The price of a crossing is linear in the
range. The same estimate holds when a support pays a separate
charge for every site on its smaller side of the cut.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
  (A : Finset X) (S : ι → Finset X) (w : ι → ℝ) {J : ℝ} {r : ℕ}
  (hw : ∀ i, 0 ≤ w i)
  (hlocal : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), w i ≤ J)

omit [Fintype X] in
/-- The maximum number of disjoint pairs in `Z` separated by the cut `A`. -/
def cutMultiplicity (A Z : Finset X) : ℕ := min (Z ∩ A).card (Z \ A).card

omit [Fintype X] in
theorem cutMultiplicity_pos (Z : Finset X) :
    0 < cutMultiplicity A Z ↔ (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A) := by
  simp [cutMultiplicity, lt_min_iff, card_pos, Finset.Nonempty]

omit [Fintype X] in
/-- Lower bound a support's price by pairing sites on opposite
sides, using the cheapest site on each side. -/
theorem cutMultiplicity_mul_le (Z : Finset X) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) (a : ℝ)
    (hl : ∃ x ∈ Z, x ∈ A) (hr : ∃ y ∈ Z, y ∉ A)
    (hpair : ∀ x ∈ Z, x ∈ A → ∀ y ∈ Z, y ∉ A → a ≤ c x + c y) :
    cutMultiplicity A Z * a ≤ ∑ x ∈ Z, c x := by
  obtain ⟨x, hx, hx'⟩ := (Z ∩ A).exists_min_image c (by simpa [Finset.Nonempty] using hl)
  obtain ⟨y, hy, hy'⟩ := (Z \ A).exists_min_image c (by simpa [Finset.Nonempty] using hr)
  obtain ⟨hxZ, hxA⟩ := mem_inter.mp hx
  obtain ⟨hyZ, hyA⟩ := mem_sdiff.mp hy
  have hside (p : X) (B : Finset X) (h : cutMultiplicity A Z ≤ B.card)
      (hp : ∀ q ∈ B, c p ≤ c q) : cutMultiplicity A Z * c p ≤ ∑ x ∈ B, c x := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (hc p)).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hp
  refine (mul_le_mul_of_nonneg_left (hpair x hxZ hxA y hyZ hyA) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, ← sum_inter_add_sum_sdiff Z A c]
  exact add_le_add (hside x _ (min_le_left _ _) hx') (hside y _ (min_le_right _ _) hy')

omit [Fintype X] in
include hw in
/-- Dropping multiplicities only decreases the crossing weight. -/
theorem sum_weight_crossing_le_mul_cutMultiplicity :
    (∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i) ≤
      ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
        w i * cutMultiplicity A (S i) := by
  refine sum_le_sum fun i hi ↦ le_mul_of_one_le_right (hw i) ?_
  exact_mod_cast (cutMultiplicity_pos A _).mpr (mem_filter.mp hi).2

include hw hlocal in
/-- A fractional cover of the crossing terms by site costs.
The total price is bounded by the local budget times the sum of the costs. -/
theorem sum_weight_crossing_mul_le (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) (a : ℝ)
    (hcover : ∀ i, ∀ x ∈ S i, x ∈ A → ∀ y ∈ S i, y ∉ A → a ≤ c x + c y) :
    (∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i)) * a ≤
      J * ∑ x, c x := by
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
          w i * ∑ x ∈ S i, c x := by
        refine sum_le_sum fun i hi ↦ ?_
        obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩ := (mem_filter.mp hi).2
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (cutMultiplicity_mul_le A (S i) c hc a ⟨x, hx, hxA⟩ ⟨y, hy, hyA⟩ (hcover i)) (hw i)
    _ ≤ ∑ i, w i * ∑ x ∈ S i, c x := sum_le_univ_sum_of_nonneg fun i ↦
        mul_nonneg (hw i) (sum_nonneg fun _ _ ↦ hc _)
    _ = ∑ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), w i * c x := by
        simp_rw [mul_sum]
        exact sum_comm' (by simp)
    _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun x _ ↦ ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hlocal x) (hc x)

include hw hlocal in
/-- A nearest-neighbour crossing has a site on the inner boundary. -/
theorem sum_weight_crossing_le_of_edist_le_one (G : SimpleGraph X)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ 1) :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      J * (innerBoundary G A).card := by
  let c (x : X) : ℝ := if x ∈ innerBoundary G A then 1 else 0
  have he : ∑ x, c x = ((innerBoundary G A).card : ℝ) := by simp [c]
  rw [← he, ← mul_one (∑ i ∈ univ.filter
    (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i * cutMultiplicity A (S i))]
  refine sum_weight_crossing_mul_le A S w hw hlocal c (fun _ ↦ by unfold c; split <;> simp) 1 ?_
  intro i x hx hxA y hy hyA
  have hxy := (edist_le_one_iff_adj_or_eq.mp (hdiam i x hx y hy)).resolve_right
    (fun h ↦ hyA (h ▸ hxA))
  have hin : x ∈ innerBoundary G A := mem_innerBoundary.mpr ⟨hxA, y, hyA, hxy⟩
  simp [c, hin, show y ∉ innerBoundary G A from fun h ↦ hyA (mem_innerBoundary.mp h).1]

include hw hlocal in
/-- **Cut smoothing principle.** A crossing support includes two sites
on which the cut differs by one. The error of a smoothed indicator on
these sites compensates for its small oscillation on the support. -/
theorem sum_weight_crossing_le_of_smoothing (hJ : 0 ≤ J) (F : X → ℝ) (P : ℝ)
    (hF : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, |F x - F y| ≤ (r : ℝ) / (2 * r + 1))
    (hcost : ∑ x, |F x - (if x ∈ A then 1 else 0)| ≤ r * (r + 1 : ℝ) / (2 * r + 1) * P) :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      r * J * P := by
  let c (x : X) := |F x - (if x ∈ A then 1 else 0)|
  have hc (x : X) : 0 ≤ c x := abs_nonneg _
  refine le_of_mul_le_mul_right ?_ (show 0 < ((r : ℝ) + 1) / (2 * r + 1) by positivity)
  refine (sum_weight_crossing_mul_le A S w hw hlocal c hc _ ?_).trans
    ((mul_le_mul_of_nonneg_left hcost hJ).trans_eq (by ring))
  intro i x hx hxA y hy hyA
  simp only [c, hxA, hyA, ite_true, ite_false, sub_zero]
  have he : ((r : ℝ) + 1) / (2 * r + 1) + r / (2 * r + 1) = 1 := by
    rw [← add_div, div_eq_iff (by positivity)]
    ring
  linarith [neg_le_abs (F x - 1), le_abs_self (F y), le_abs_self (F x - F y), hF i x hx y hy]

omit [Fintype X] [DecidableEq X] in
private theorem osc_le_of_edist {G : SimpleGraph X} {F : X → ℝ}
    (hF : ∀ x y, G.Adj x y → |F x - F y| ≤ 1 / (2 * r + 1 : ℝ))
    {x y : X} (hd : G.edist x y ≤ r) :
    |F x - F y| ≤ (r : ℝ) / (2 * r + 1) := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hd)
  have hl : p.length ≤ r := Nat.cast_le.mp (hp.trans_le hd)
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))
  clear hl hp hd
  induction p with
  | nil => simp
  | @cons u v z huv p ih =>
    refine (abs_sub_le _ (F v) _).trans ((add_le_add (hF _ _ huv) ih).trans_eq ?_)
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, ← add_div, add_comm 1]

omit [DecidableEq X] in
/-- Every inner boundary vertex is the unique inside endpoint of
at least one crossing edge. -/
theorem card_innerBoundary_le_card_edgeBoundary (G : SimpleGraph X) :
    (innerBoundary G A).card ≤ (edgeBoundary G A).card := by
  classical
  cases isEmpty_or_nonempty X
  · simp [Subsingleton.elim (innerBoundary G A) ∅]
  choose! y hy hy' using fun x (hx : x ∈ innerBoundary G A) ↦ (mem_innerBoundary.mp hx).2
  refine card_le_card_of_injOn (fun x ↦ s(x, y x)) ?_ ?_
  · intro x hx
    exact mk_mem_edgeBoundary_iff.mpr ⟨hy' x hx, Or.inl ⟨(mem_innerBoundary.mp hx).1, hy x hx⟩⟩
  intro x hx z hz he
  rcases Sym2.eq_iff.mp he with he | he
  · exact he.1
  exact (hy z hz (he.1 ▸ (mem_innerBoundary.mp hx).1)).elim

include hw hlocal in
/-- The smoothing test in graph distance. Edgewise oscillation is
enough, even if the sites do not form a connected graph. -/
theorem sum_weight_crossing_le_of_graph_smoothing (G : SimpleGraph X) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r)
    (F : X → ℝ) (P : ℝ)
    (hF : ∀ x y, G.Adj x y → |F x - F y| ≤ 1 / (2 * r + 1 : ℝ))
    (hcost : ∑ x, |F x - (if x ∈ A then 1 else 0)| ≤ r * (r + 1 : ℝ) / (2 * r + 1) * P) :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      r * J * P :=
  sum_weight_crossing_le_of_smoothing A S w hw hlocal hJ F P
    (fun i x hx y hy ↦ osc_le_of_edist hF (hdiam i x hx y hy)) hcost

variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] (G : SimpleGraph X)
  (σ : κ → Equiv.Perm (X × Ω))

/-- At fixed auxiliary state, the nonstationary projected steps
traverse distinct undirected edges. Their cut variation is therefore
bounded by the number of boundary edges. -/
theorem sum_variation_cut_le
    (hstep : ∀ e i x, x ≠ (σ i (x, e)).1 → G.Adj x (σ i (x, e)).1)
    (huniq : ∀ e i x j y, x ≠ (σ i (x, e)).1 →
      s(x, (σ i (x, e)).1) = s(y, (σ j (y, e)).1) → i = j ∧ x = y) :
    ∑ i, (σ i).variation (fun p ↦ if p.1 ∈ A then 1 else 0) ≤
      (Fintype.card Ω : ℝ) * (edgeBoundary G A).card := by
  classical
  let step (e : Ω) (p : κ × X) := (σ p.1 (p.2, e)).1
  let cut (e : Ω) (p : κ × X) :=
    p.2 ∈ A ∧ step e p ∉ A ∨ step e p ∈ A ∧ p.2 ∉ A
  have hne (e : Ω) (p : κ × X) (hp : cut e p) : p.2 ≠ step e p := by
    rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact fun he ↦ h' (he ▸ h)
    · exact fun he ↦ h' (he.symm ▸ h)
  have hcard (e : Ω) : (univ.filter (cut e)).card ≤ (edgeBoundary G A).card := by
    refine card_le_card_of_injOn (fun p ↦ s(p.2, step e p)) ?_ ?_
    · intro p hp
      have hc := (mem_filter.mp hp).2
      exact mk_mem_edgeBoundary_iff.mpr ⟨hstep _ _ _ (hne e p hc), hc⟩
    intro p hp q _ he
    have hh := huniq e p.1 p.2 q.1 q.2 (hne e p (mem_filter.mp hp).2) he
    exact Prod.ext hh.1 hh.2
  let f (x : X) : ℝ := if x ∈ A then 1 else 0
  have hd (e : Ω) (p : κ × X) :
      |f (step e p) - f p.2| = if cut e p then 1 else 0 := by
    by_cases hx : p.2 ∈ A <;> by_cases hy : step e p ∈ A <;> norm_num [f, cut, hx, hy]
  simp only [Equiv.Perm.variation, Fintype.sum_prod_type_right]
  rw [sum_comm]
  refine le_trans (b := ∑ _e : Ω, ((edgeBoundary G A).card : ℝ)) ?_ (by simp)
  refine sum_le_sum fun e _ ↦ ?_
  rw [← Fintype.sum_prod_type (fun p : κ × X ↦ |f (step e p) - f p.2|)]
  simp_rw [hd, sum_boole]
  exact_mod_cast hcard e

variable [Nonempty Ω]

include hw hlocal in
/-- **Linear edge-boundary law on a finite cover.** For each auxiliary
state every graph edge is realised in one direction. The total variation
of the lifted cut, divided by the number of states, plays the role of
perimeter. This version also applies to repeated generators. -/
theorem sum_weight_crossing_le_of_lift (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r)
    (hc : ∀ i j, Commute (σ i) (σ j))
    (hedge : ∀ x y, G.Adj x y → ∀ e, ∃ i, σ i (x, e) = (y, e) ∨ σ i (y, e) = (x, e))
    (P : ℝ) (hP : ∑ i, (σ i).variation (fun p ↦ if p.1 ∈ A then 1 else 0) ≤
      (Fintype.card Ω : ℝ) * P) :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      r * J * P := by
  let f (p : X × Ω) : ℝ := if p.1 ∈ A then 1 else 0
  have hf (p : X × Ω) : f p ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split <;> simp
  obtain ⟨F, -, hstep, hcost⟩ := Equiv.Perm.exists_orbit_smoothing r f σ hc univ hf
  have hex : ∃ e : Ω, ∑ x, |F (x, e) - f (x, e)| ≤ r * (r + 1 : ℝ) / (2 * r + 1) * P := by
    by_contra! hn
    rw [Fintype.sum_prod_type_right] at hcost
    have hl := sum_lt_sum_of_nonempty univ_nonempty fun e _ ↦ hn e
    rw [sum_const, nsmul_eq_mul, card_univ, mul_left_comm] at hl
    exact not_lt.mpr (hcost.trans (mul_le_mul_of_nonneg_left hP (by positivity))) hl
  obtain ⟨e, he⟩ := hex
  have hF (x y : X) (hxy : G.Adj x y) :
      |F (x, e) - F (y, e)| ≤ 1 / (2 * r + 1 : ℝ) := by
    obtain ⟨i, hi | hi⟩ := hedge x y hxy e
    · simpa only [hi, abs_sub_comm (F (y, e))] using hstep i (mem_univ _) (x, e)
    simpa only [hi] using hstep i (mem_univ _) (y, e)
  exact sum_weight_crossing_le_of_graph_smoothing A S w hw hlocal G hJ hdiam
    (fun x ↦ F (x, e)) P hF he

end ManyBody
