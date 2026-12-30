/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-!
# A linear range estimate on periodic lattices

Smooth a cut one pair of opposite generators at a time. In a direction
of order two, exact averaging over the two points avoids counting the
same undirected edge twice. The resulting constant `r J` per edge is
uniform over finite abelian groups and arbitrary generating sets.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {X : Type*} [AddCommGroup X] [Fintype X] (A : Finset X)

private noncomputable def cutEdges (g : X) := edgeBoundary (circulantGraph ({g} : Set X)) A

omit [Fintype X] in
private theorem adj_jump (x g : X) (h : x ≠ x + g) :
    (circulantGraph ({g} : Set X)).Adj x (x + g) := by
  rw [circulantGraph_adj]
  exact ⟨h, Or.inr (by simp)⟩

variable [DecidableEq X]

private theorem variation_jump_le (g : X) (hg : g ≠ -g) :
    (Equiv.addRight g).variation (fun x ↦ if x ∈ A then 1 else 0) ≤ (cutEdges A g).card := by
  let cut (x : X) := x ∈ A ∧ x + g ∉ A ∨ x + g ∈ A ∧ x ∉ A
  let f (x : X) : ℝ := if x ∈ A then 1 else 0
  have he (x : X) : |f (x + g) - f x| = if cut x then 1 else 0 := by
    by_cases hx : x ∈ A <;> by_cases hy : x + g ∈ A <;> norm_num [f, cut, hx, hy]
  change ∑ x, |f (x + g) - f x| ≤ _
  simp_rw [he, sum_boole]
  rw [Nat.cast_le]
  refine card_le_card_of_injOn (fun x ↦ s(x, x + g)) ?_ ?_
  · intro x hx
    have hc := (mem_filter.mp hx).2
    refine mk_mem_edgeBoundary_iff.mpr ⟨adj_jump x g ?_, hc⟩
    intro h
    simp [cut, ← h] at hc
  intro x _ y _ h
  rcases Sym2.eq_iff.mp h with h | ⟨hx, hy⟩
  · exact h.1
  exact (hg (by rw [← add_left_cancel_iff (a := x), hy, eq_sub_iff_add_eq.mpr hx.symm,
    sub_eq_add_neg])).elim

private theorem half_variation_jump_le (g : X) :
    (Equiv.addRight g).variation (fun x ↦ if x ∈ A then 1 else 0) / 2 ≤
      (cutEdges A g).card := by
  rw [Equiv.Perm.variation_indicator_eq, mul_div_cancel_left₀ _ (by norm_num), Nat.cast_le]
  refine card_le_card_of_injOn (fun x ↦ s(x, x + g)) ?_ ?_
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_filter.mp hx
    change x + g ∉ A at hb
    exact mk_mem_edgeBoundary_iff.mpr ⟨adj_jump x g (fun h ↦ hb (h ▸ ha)), Or.inl ⟨ha, hb⟩⟩
  intro x hx y hy h
  rcases Sym2.eq_iff.mp h with he | he
  · exact he.1
  have hn : y + g ∉ A := (mem_filter.mp hy).2
  exact (hn (he.1 ▸ (mem_filter.mp hx).1)).elim

omit [DecidableEq X] in
private theorem sum_abs_pair_average_le (F f : X → ℝ) (g : X) :
    ∑ x, |(F x + F (x + g)) / 2 - f x| ≤
      (∑ x, |F x - f x|) + (Equiv.addRight g).variation f / 2 := by
  let d (x : X) := |F x - f x|
  have h (x : X) : |(F x + F (x + g)) / 2 - f x| ≤
      (d x + d (x + g) + |f (x + g) - f x|) / 2 := by
    rw [show (F x + F (x + g)) / 2 - f x =
      ((F x - f x) + (F (x + g) - f (x + g)) + (f (x + g) - f x)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) (by norm_num)
  refine (sum_le_sum fun x _ ↦ h x).trans_eq ?_
  rw [← sum_div, sum_add_distrib, sum_add_distrib,
    show ∑ x, d (x + g) = ∑ x, d x from Equiv.sum_comp (Equiv.addRight g) d]
  change ((∑ x, d x) + (∑ x, d x) + (Equiv.addRight g).variation f) / 2 =
    (∑ x, d x) + (Equiv.addRight g).variation f / 2
  ring

private theorem smooth_jump {r : ℕ} (hr : 2 ≤ r) (g : X) (F : X → ℝ)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    let f (x : X) : ℝ := if x ∈ A then 1 else 0
    ∃ H : X → ℝ, (∀ x, H x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |H (x + g) - H x| ≤ 1 / (2 * r + 1 : ℝ)) ∧
      (∀ y, (∀ x, |F (x + y) - F x| ≤ 1 / (2 * r + 1 : ℝ)) →
        ∀ x, |H (x + y) - H x| ≤ 1 / (2 * r + 1 : ℝ)) ∧
      ∑ x, |H x - f x| ≤ (∑ x, |F x - f x|) +
        r * (r + 1 : ℝ) / (2 * r + 1) * (cutEdges A g).card := by
  intro f
  by_cases hg : g = -g
  · have hg' : g + g = 0 := eq_neg_iff_add_eq_zero.mp hg
    refine ⟨fun x ↦ (F x + F (x + g)) / 2, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨h₁, h₂⟩ := hF x
      obtain ⟨h₃, h₄⟩ := hF (x + g)
      constructor <;> linarith
    · intro x
      dsimp only
      rw [add_assoc x g g, hg', add_zero, add_comm, sub_self, abs_zero]
      positivity
    · intro y hy x
      dsimp only
      rw [add_right_comm x y g]
      obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (hy x)
      obtain ⟨h₃, h₄⟩ := abs_sub_le_iff.mp (hy (x + g))
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    refine (sum_abs_pair_average_le F f g).trans (add_le_add le_rfl
      ((half_variation_jump_le A g).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)))
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  let p := Equiv.addRight g
  refine ⟨p.orbitAverage r F, p.orbitAverage_mem_Icc _ _ hF,
    p.abs_orbitAverage_sub_le _ _ hF, ?_, ?_⟩
  · intro y hy
    have hc : Commute (Equiv.addRight y) p :=
      Equiv.Perm.ext fun x ↦ add_right_comm x g y
    exact p.abs_orbitAverage_sub_le_of_commute _ _ hc hy
  refine (sum_le_sum fun x _ ↦ abs_sub_le _ (p.orbitAverage r f x) _).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (p.sum_abs_orbitAverage_sub_le r F f)
    ((p.sum_abs_orbitAverage_sub_self_le r f).trans
      (mul_le_mul_of_nonneg_left (variation_jump_le A g hg) (by positivity)))

private theorem cutEdges_add_le (U : Finset X) {g : X} (hg : g ∈ U) :
    (edgeBoundary (circulantGraph (↑((U.erase g).erase (-g)) : Set X)) A).card +
      (cutEdges A g).card ≤ (edgeBoundary (circulantGraph (↑U : Set X)) A).card := by
  classical
  let V := (U.erase g).erase (-g)
  have hdisj : Disjoint (edgeBoundary (circulantGraph (V : Set X)) A) (cutEdges A g) := by
    rw [Finset.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | mk x y =>
      simp only [cutEdges, mk_mem_edgeBoundary_iff, circulantGraph_adj, mem_coe, V,
        mem_erase, Set.mem_singleton_iff]
      rintro ⟨⟨-, h | h⟩, -⟩ ⟨⟨-, he | he⟩, -⟩
      · exact h.2.1 he
      · exact h.1 (by rw [← he, neg_sub])
      · exact h.1 (by rw [← he, neg_sub])
      · exact h.2.1 he
  rw [← card_union_of_disjoint hdisj]
  apply card_le_card
  intro e
  induction e using Sym2.ind with
  | mk x y =>
    simp only [cutEdges, mem_union, mk_mem_edgeBoundary_iff, circulantGraph_adj,
      mem_coe, V, mem_erase, Set.mem_singleton_iff]
    grind

/-- **Smoothing on an abelian Cayley graph.** The cost counts actual
boundary edges, with no multiplicities for repeated or opposite jumps. -/
theorem exists_circulant_smoothing {r : ℕ} (hr : 2 ≤ r) (U : Finset X) :
    ∃ F : X → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ g ∈ U, ∀ x, |F (x + g) - F x| ≤ 1 / (2 * r + 1 : ℝ)) ∧
      ∑ x, |F x - (if x ∈ A then 1 else 0)| ≤
        r * (r + 1 : ℝ) / (2 * r + 1) * (edgeBoundary (circulantGraph (↑U : Set X)) A).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
  rcases U.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · refine ⟨fun x ↦ if x ∈ A then 1 else 0, fun _ ↦ by dsimp only; split <;> simp, by simp, ?_⟩
    simp only [sub_self, abs_zero, sum_const_zero]
    positivity
  obtain ⟨F, hF, hosc, hcost⟩ := ih ((U.erase g).erase (-g))
    (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hg))
  obtain ⟨H, hH, hgH, hrest, hc⟩ := smooth_jump A hr g F hF
  refine ⟨H, hH, ?_, hc.trans ((add_le_add hcost le_rfl).trans ?_)⟩
  · intro y hy x
    by_cases h : y = g
    · subst y; exact hgH x
    by_cases h' : y = -g
    · subst y
      simpa only [neg_add_cancel_right, abs_sub_comm (H x)] using hgH (x + -g)
    exact hrest y (hosc y (mem_erase.mpr ⟨h', mem_erase.mpr ⟨h, hy⟩⟩)) x
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cutEdges_add_le A U hg) (by positivity)

/-- **Sharp edge cost for arbitrary abelian Cayley graphs.** The jumps
need not generate the group. A zero jump does not incur a charge. -/
theorem sum_weight_mul_cutMultiplicity_le_circulant (U : Set X)
    {ι : Type*} [Fintype ι] (S : ι → Finset X) (w : ι → ℝ) {J : ℝ} {r : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (circulantGraph U).edist x y ≤ r)
    (hlocal : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), w i ≤ J) :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      r * J * (edgeBoundary (circulantGraph U) A).card := by
  classical
  rcases r with _ | (_ | k)
  · rw [sum_eq_zero, Nat.cast_zero, zero_mul, zero_mul]
    intro i hi
    obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩ := (mem_filter.mp hi).2
    have h := hdiam i x hx y hy
    rw [Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at h
    exact (hyA (h ▸ hxA)).elim
  · change ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (circulantGraph U).edist x y ≤ ((1 : ℕ) : ℕ∞) at hdiam
    simp only [Nat.cast_one] at hdiam
    rw [Nat.cast_one, one_mul]
    exact (sum_weight_crossing_le_of_edist_le_one A S w hw hlocal _ hdiam).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_innerBoundary_le_card_edgeBoundary A _)) hJ)
  obtain ⟨F, -, hF, hc⟩ := exists_circulant_smoothing A
    (show 2 ≤ k + 2 by omega) U.toFinset
  rw [Set.coe_toFinset] at hc
  refine sum_weight_crossing_le_of_graph_smoothing A S w hw hlocal (circulantGraph U)
    hJ hdiam F _ ?_ hc
  intro x y hxy
  rw [circulantGraph_adj] at hxy
  rcases hxy.2 with h | h
  · simpa only [add_sub_cancel] using hF _ (Set.mem_toFinset.mpr h) y
  simpa only [add_sub_cancel, abs_sub_comm (F y)] using hF _ (Set.mem_toFinset.mpr h) x

end ManyBody

namespace ManyBody.rectangularTorusGraph

/-- On a torus the estimate counts wrapping and nonwrapping edges
once each, for all choices of positive periods including one and two. -/
theorem sum_weight_mul_cutMultiplicity_le_edgeBoundary {d : ℕ} {L : Fin d → ℕ} [∀ i, NeZero (L i)]
    (A : Finset (∀ i, ZMod (L i))) {ι : Type*} [Fintype ι]
    (S : ι → Finset (∀ i, ZMod (L i))) (w : ι → ℝ) {J : ℝ} {r : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (rectangularTorusGraph L).edist x y ≤ r)
    (hlocal : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), w i ≤ J) :
    ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
      w i * cutMultiplicity A (S i) ≤
      r * J * (edgeBoundary (rectangularTorusGraph L) A).card :=
  sum_weight_mul_cutMultiplicity_le_circulant A (Set.range fun j ↦ Pi.single j 1) S w hw hJ
    hdiam hlocal

end ManyBody.rectangularTorusGraph
