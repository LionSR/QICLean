/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SignalGrid
public import QICLean.ManyBody.Dynamics.Window
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.ManyBody.Dynamics.CutPropagator

/-!
# Horizontal propagation speed in an anisotropic square lattice

For a nearest-neighbor rectangle with d+1 rows and maximum couplings h
horizontally and r vertically, the optimal speed scale for signalling to
one site is min((d+1)h, max(h, √(hr))). The upper bound allows arbitrary
site dimensions and time-dependent interactions. The lower bound uses
uniform capacities for broadcast, coherent transfer and exchange.

Use vertical tests of half-width w with a buffer of the same thickness.
At most 10 w horizontal edges meet the enlarged support. Fast vertical
terms cost order r/w via the moving-test estimate. Balancing these terms
gives the square-root dependence, with no logarithmic loss.

## Main results

* `Bounded.comm_le` works for a whole vertical receiver interval.
* `Bounded.comm_le_speed` optimizes the rate for a single-site receiver.
* `connects_speed` chooses a working strip inside the physical rectangle.
* `optimal_transmission_time` gives the two-sided time comparison.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink.Grid

variable {n d w : ℕ} {i z : Vertex n d}

private def depth (w : ℕ) (i z : Vertex n d) : ℕ :=
  if z.1 = i.1 then (z.2.val - (i.2.val + w)) + (i.2.val - (z.2.val + w))
  else w + 1

private noncomputable def windows (n d : ℕ) (hw : 0 < w) (a : ℝ := 0) :
    Window (Vertex n d) (Vertex n d) where
  width := w
  pos := hw
  penalty := 4 / w
  nonneg := by positivity
  level i := (i.1.val : ℝ) - a
  radius := depth w

variable {hw : 0 < w}

private theorem mem_core :
    z ∈ (windows n d hw).core i ↔
      z.1 = i.1 ∧ z.2.val ≤ i.2.val + w ∧ i.2.val ≤ z.2.val + w := by
  rw [Window.core, left, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change depth w i z < 1 ↔ _
  unfold depth
  split <;> omega

private theorem mem_shell :
    z ∈ (windows n d hw).shell i ↔
      z.1 = i.1 ∧ z.2.val ≤ i.2.val + 2 * w ∧ i.2.val ≤ z.2.val + 2 * w := by
  rw [Window.shell, left, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change depth w i z < w + 1 ↔ _
  unfold depth
  split <;> omega

private def triple (x : Fin (n + 1)) (k : ℕ) : Finset (Fin (n + 1)) :=
  {⟨x.val - k, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩, x,
    ⟨min (x.val + k) n, Nat.lt_succ_of_le (min_le_right _ _)⟩}

private theorem triple_card (x : Fin (n + 1)) (k : ℕ) : (triple x k).card ≤ 3 := by
  unfold triple
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

private theorem mem_triple_one {x y : Fin (n + 1)} :
    y ∈ triple x 1 ↔ y.val ≤ x.val + 1 ∧ x.val ≤ y.val + 1 := by
  simp only [triple, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

private theorem triple_cover {x y : Fin (n + 1)}
    (hy : y.val ≤ x.val + 2 * w + 1) (hx : x.val ≤ y.val + 2 * w + 1) :
    ∃ z ∈ triple x (w + 1), y.val ≤ z.val + w ∧ z.val ≤ y.val + w := by
  by_cases h : x.val ≤ y.val + w
  · by_cases h' : y.val ≤ x.val + w
    · exact ⟨x, by simp [triple], h', h⟩
    exact ⟨⟨min (x.val + (w + 1)) n, by omega⟩, by simp [triple], by dsimp; omega⟩
  exact ⟨⟨x.val - (w + 1), by omega⟩, by simp [triple], by dsimp; omega⟩

private def neighborhood (w : ℕ) (i : Vertex n d) : Finset (Vertex n d) :=
  Finset.univ.filter fun z ↦ z.1.val ≤ i.1.val + 1 ∧ i.1.val ≤ z.1.val + 1 ∧
    z.2.val ≤ i.2.val + 2 * w + 1 ∧ i.2.val ≤ z.2.val + 2 * w + 1

private theorem mem_neighborhood :
    z ∈ neighborhood w i ↔ z.1.val ≤ i.1.val + 1 ∧ i.1.val ≤ z.1.val + 1 ∧
      z.2.val ≤ i.2.val + 2 * w + 1 ∧ i.2.val ≤ z.2.val + 2 * w + 1 := by
  rw [neighborhood, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

private theorem shell_subset : (windows n d hw).shell i ⊆ neighborhood w i := by
  intro z hz
  obtain ⟨ha,hb,hc⟩ := mem_shell.mp hz
  rw [mem_neighborhood, ha]
  omega

private theorem windows_spare (n d : ℕ) (hw : 0 < w) (a : ℝ) : (windows n d hw a).Spare := by
  intro i
  let s := ({i.1} : Finset (Fin (n + 1))) ×ˢ triple i.2 (w + 1)
  refine ⟨3, ⟨s, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hx,hy,hy'⟩ := (mem_shell (hw := hw)).mp hz
    obtain ⟨y,hm,h₁,h₂⟩ := triple_cover (w := w)
      (Nat.le_succ_of_le hy) (Nat.le_succ_of_le hy')
    exact Finset.mem_biUnion.mpr ⟨(i.1, y), Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, hm⟩, (mem_core (hw := hw)).mpr ⟨hx, h₁, h₂⟩⟩
  · have hs : s.card ≤ 3 := by simpa [s, Finset.card_product] using triple_card i.2 (w + 1)
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun j hj ↦ ?_)).trans ?_
    · have h : j.1 = i.1 := Finset.mem_singleton.mp (Finset.mem_product.mp hj).1
      simp [windows, h]
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast hs
  · change (2 : ℝ) * 3 < Real.exp (4 / w * (w / 2 : ℝ))
    rw [show 4 / w * (w / 2 : ℝ) = 1 + 1 by field_simp; ring, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]

private theorem horizontal_cost (x : Fin (n + 1)) :
    ∑ y ∈ triple x 1, Real.exp ((x.val : ℝ) - y.val) ≤ 13 / 3 := by
  let f (y : Fin (n + 1)) := x.val + 1 - y.val
  have h : (triple x 1).image f ⊆ Finset.range 3 := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    obtain ⟨_, h⟩ := mem_triple_one.mp hy
    unfold f
    omega
  have h' : Set.InjOn f ↑(triple x 1) := by
    intro y hy z hz he
    have h₁ := (mem_triple_one.mp hy).1
    have h₂ := (mem_triple_one.mp hz).1
    unfold f at he
    exact Fin.ext (by omega)
  calc
    _ = ∑ j ∈ (triple x 1).image f, Real.exp ((j : ℝ) - 1) := by
      rw [Finset.sum_image h']
      refine Finset.sum_congr rfl fun y hy ↦ congrArg Real.exp ?_
      rw [show f y = x.val + 1 - y.val from rfl, Nat.cast_sub (mem_triple_one.mp hy).1,
        Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ j ∈ Finset.range 3, Real.exp ((j : ℝ) - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ (Real.exp_pos _).le)
    _ ≤ _ := by
      have he : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr Real.exp_one_gt_two.le
      norm_num [Finset.sum_range_succ, Real.exp_neg]
      linarith [Real.exp_one_lt_d9]

private theorem neighborhood_cover (hw : 0 < w) (i : Vertex n d) (a : ℝ) :
    (windows n d hw a).Covered i (neighborhood w i) 13 := by
  let s := triple i.1 1 ×ˢ triple i.2 (w + 1)
  refine ⟨s, ?_, ?_⟩
  · intro z hz
    obtain ⟨hx,hx',hy,hy'⟩ := mem_neighborhood.mp hz
    obtain ⟨y,hm,h₁,h₂⟩ := triple_cover hy hy'
    exact Finset.mem_biUnion.mpr ⟨(z.1,y), Finset.mem_product.mpr
      ⟨mem_triple_one.mpr ⟨hx, hx'⟩, hm⟩, (mem_core (hw := hw)).mpr ⟨rfl, h₁, h₂⟩⟩
  · unfold s
    rw [Finset.sum_product]
    simp only [windows, sub_sub_sub_cancel_right]
    change ∑ x ∈ triple i.1 1, ∑ _y ∈ triple i.2 (w + 1),
      Real.exp ((i.1.val : ℝ) - x.val) ≤ 13
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    refine le_trans (mul_le_mul ?_ (horizontal_cost i.1)
      (Finset.sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le))
      (by norm_num : (0 : ℝ) ≤ 3)) (by norm_num)
    exact_mod_cast (triple_card i.2 (w + 1))

private def horizontalEdge : Edge n d → Bool
  | .inl _ => true
  | .inr _ => false

private def address : Edge n d → ℕ × ℕ
  | .inl (x, y) => (x.val, y.val)
  | .inr (x, j) => (x.val, j.val)

private theorem count_edges {s : Finset (Edge n d)} {b : Bool} {D : Finset (ℕ × ℕ)}
    (hb : ∀ e ∈ s, horizontalEdge e = b)
    (hd : ∀ e ∈ s, address e ∈ D) : s.card ≤ D.card := by
  refine Finset.card_le_card_of_injOn address hd ?_
  intro e he f hf h
  have h' := (hb _ he).trans (hb _ hf).symm
  rcases e with ⟨x,y⟩ | ⟨x,j⟩ <;> rcases f with ⟨z,k⟩ | ⟨z,k⟩
  · simpa [address, Fin.ext_iff] using h
  · cases h'
  · cases h'
  · simpa [address, Fin.ext_iff] using h

variable (G : Grid)

private noncomputable def inside (hw : 0 < w) (i : Vertex n d) :=
  insideTerms (G.graph n d).pair ((windows n d hw).shell i)

private noncomputable def across (hw : 0 < w) (i : Vertex n d) :=
  crossingTerms (G.graph n d).pair ((windows n d hw).shell i)

private theorem mem_inside {e : Edge n d} :
    e ∈ inside G hw i ↔ (G.graph n d).src e ∈ (windows n d hw).shell i ∧
      (G.graph n d).dst e ∈ (windows n d hw).shell i := by
  rw [inside, mem_insideTerms, LayeredGraph.pair, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

private theorem mem_across {e : Edge n d} :
    e ∈ across G hw i ↔
      ((G.graph n d).src e ∈ (windows n d hw).shell i ∧
        (G.graph n d).dst e ∉ (windows n d hw).shell i) ∨
      ((G.graph n d).src e ∉ (windows n d hw).shell i ∧
        (G.graph n d).dst e ∈ (windows n d hw).shell i) := by
  rw [across, mem_crossingTerms]
  simp only [LayeredGraph.pair, Finset.mem_insert, Finset.mem_singleton]
  grind

private noncomputable def side (hw : 0 < w) (i : Vertex n d) :=
  (across G hw i).filter fun e ↦ horizontalEdge e

private noncomputable def rim (hw : 0 < w) (i : Vertex n d) :=
  (across G hw i).filter fun e ↦ ¬horizontalEdge e

private noncomputable def ends (hw : 0 < w) (i : Vertex n d) :=
  (rim G hw i).biUnion (G.graph n d).pair

private theorem vertical_inside {e : Edge n d} (he : e ∈ G.inside hw i) :
    horizontalEdge e = false := by
  rcases e with ⟨x,y⟩ | ⟨x,j⟩
  · rw [G.mem_inside, mem_shell, mem_shell] at he
    have h : x.castSucc = x.succ := he.1.1.trans he.2.1.symm
    exact (Nat.ne_of_lt (Nat.lt_succ_self x.val) (congrArg Fin.val h)).elim
  rfl

private theorem vertical_radius {e : Edge n d} (he : horizontalEdge e = false)
    {a b : Vertex n d} (ha : a ∈ (G.graph n d).pair e) (hb : b ∈ (G.graph n d).pair e) :
    depth w i a ≤ depth w i b + 1 := by
  rcases e with ⟨x,y⟩ | ⟨x,j⟩
  · cases he
  simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [depth, Fin.val_castSucc, Fin.val_succ] <;> split <;> omega

private theorem count_inside (hw : 0 < w) (i y : Vertex n d) :
    ((G.inside hw i).filter fun e ↦ y ∈ (G.graph n d).pair e).card ≤ 2 := by
  let D := ({y.1.val} : Finset ℕ) ×ˢ ({y.2.val - 1, y.2.val} : Finset ℕ)
  have hd : D.card ≤ 2 := by
    unfold D
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact Finset.card_le_two
  refine le_trans (count_edges (b := false) (fun e he ↦
    G.vertical_inside (Finset.mem_filter.mp he).1) ?_) hd
  intro e he
  obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
  have hh := G.vertical_inside he
  rcases e with ⟨x,z⟩ | ⟨x,j⟩
  · cases hh
  simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> simp [address, D]

private theorem count_side (hw : 0 < w) (i : Vertex n d) :
    (G.side hw i).card ≤ 10 * w := by
  let D := ({i.1.val - 1, i.1.val} : Finset ℕ) ×ˢ
    Finset.Icc (i.2.val - 2 * w) (i.2.val + 2 * w)
  have hd : D.card ≤ 10 * w := by
    unfold D
    rw [Finset.card_product, Nat.card_Icc]
    refine (Nat.mul_le_mul_right _ Finset.card_le_two).trans ?_
    omega
  refine le_trans (count_edges (b := true) (fun e he ↦ (Finset.mem_filter.mp he).2) ?_) hd
  intro e he
  obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
  rcases e with ⟨x,y⟩ | ⟨x,j⟩
  · rw [G.mem_across, mem_shell, mem_shell] at he
    simp only [graph, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at he
    simp only [D, address, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  cases hh

private theorem count_rim (hw : 0 < w) (i : Vertex n d) : (G.rim hw i).card ≤ 2 := by
  let D := ({i.1.val} : Finset ℕ) ×ˢ ({i.2.val - (2 * w + 1), i.2.val + 2 * w} : Finset ℕ)
  have hd : D.card ≤ 2 := by
    unfold D
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact Finset.card_le_two
  refine le_trans (count_edges (b := false)
    (fun e he ↦ Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2) ?_) hd
  intro e he
  obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
  rcases e with ⟨x,y⟩ | ⟨x,j⟩
  · exact (hh rfl).elim
  rw [G.mem_across, mem_shell, mem_shell] at he
  simp only [graph, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at he
  simp only [D, address, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem ends_card (hw : 0 < w) (i : Vertex n d) : (G.ends hw i).card ≤ 4 := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 (fun e _ ↦ Finset.card_le_two)).trans ?_
  simpa only [smul_eq_mul] using Nat.mul_le_mul_right 2 (G.count_rim hw i)

private theorem across_subset {e : Edge n d} (he : e ∈ G.across hw i) :
    (G.graph n d).pair e ⊆ neighborhood w i := by
  rw [G.mem_across, mem_shell, mem_shell] at he
  rw [LayeredGraph.pair, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    mem_neighborhood, mem_neighborhood]
  rcases e with ⟨x,y⟩ | ⟨x,j⟩ <;>
    simp only [graph, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at he ⊢ <;> omega

private theorem ends_subset (hw : 0 < w) (i : Vertex n d) :
    G.ends hw i ⊆ neighborhood w i := by
  intro z hz
  obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp hz
  exact G.across_subset (Finset.mem_filter.mp he).1 h

private theorem ends_far (hz : z ∈ G.ends hw i) : w ≤ depth w i z := by
  obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp he
  obtain ⟨_,y,hy,hy'⟩ := mem_crossingTerms.mp hc
  have hy'' : ¬depth w i y < w + 1 := fun h ↦ hy' (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h⟩)
  have h' := G.vertical_radius (w := w) (i := i) (Bool.eq_false_iff.mpr he) hy h
  omega

/-- Uniform upper bounds restricted to the physical rectangle. The bonds
may be disordered and some of them can vanish. -/
structure Bounded (n d : ℕ) (h r : ℝ) : Prop where
  /-- Horizontal couplings. -/
  horizontal : ∀ x : Fin n, ∀ y : Fin (d + 1), G.horizontal (x.val + 1) y.val ≤ h
  /-- Vertical couplings. -/
  vertical : ∀ x : Fin (n + 1), ∀ j : Fin d, G.vertical x.val j.val ≤ r

variable {G} {h r : ℝ}
  {X : Vertex n d → Type*} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem Bounded.vertical_le (hG : G.Bounded n d h r) {e : Edge n d}
    (he : horizontalEdge e = false) : (G.graph n d).weight e ≤ r := by
  rcases e with ⟨x,y⟩ | ⟨x,j⟩
  · cases he
  exact hG.vertical x j

private theorem Bounded.horizontal_le (hG : G.Bounded n d h r) {e : Edge n d}
    (he : horizontalEdge e = true) : (G.graph n d).weight e ≤ h := by
  rcases e with ⟨x,y⟩ | ⟨x,j⟩
  · exact hG.horizontal x y
  cases he

private theorem Bounded.localRate (hG : G.Bounded n d h r) (hr : 0 < r) (hw : 0 < w)
    (i : Vertex n d) (Φ : Interaction X (G.graph n d).pair)
    (hΦ : ∀ e, ‖Φ.term e‖ ≤ (G.graph n d).weight e) :
    Window.LocalRate (depth w i) (16 * r) (Φ.partialHamiltonian (G.inside hw i)) := by
  refine Window.LocalRate.of_sum _ (G.graph n d).pair Φ.term (fun e _ ↦ Φ.mem e)
    (fun e he _ hz _ hz' ↦ G.vertical_radius (G.vertical_inside he) hz hz') ?_
  intro y
  refine (Finset.sum_le_card_nsmul _ _ (4 * (2 : ℝ) * r) (fun e he ↦ ?_)).trans ?_
  · have hh : ((G.graph n d).pair e).card ≤ 2 := Finset.card_le_two
    have hv := G.vertical_inside (Finset.mem_filter.mp he).1
    have hh' := (hΦ e).trans (hG.vertical_le hv)
    gcongr
    exact_mod_cast hh
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.count_inside hw i y))
      (by positivity : 0 ≤ 4 * (2 : ℝ) * r)).trans_eq (by norm_num; ring)

private theorem Bounded.side_bound (hG : G.Bounded n d h r) (hh : 0 ≤ h)
    (hw : 0 < w) (i : Vertex n d) (Φ : Interaction X (G.graph n d).pair)
    (hΦ : ∀ e, ‖Φ.term e‖ ≤ (G.graph n d).weight e) :
    ‖Φ.partialHamiltonian (G.side hw i)‖ ≤ 10 * w * h := by
  refine (norm_sum_le _ Φ.term).trans ((Finset.sum_le_card_nsmul _ _ h
    fun e he ↦ (hΦ e).trans (hG.horizontal_le (Finset.mem_filter.mp he).2)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.count_side hw i) hh

private theorem Bounded.rim_bound (hG : G.Bounded n d h r) (hr : 0 < r)
    (hw : 0 < w) (i : Vertex n d) (Φ : Interaction X (G.graph n d).pair)
    (hΦ : ∀ e, ‖Φ.term e‖ ≤ (G.graph n d).weight e) :
    ‖Φ.partialHamiltonian (G.rim hw i)‖ ≤ 2 * r := by
  refine (norm_sum_le _ Φ.term).trans ((Finset.sum_le_card_nsmul _ _ r
    fun e he ↦ (hΦ e).trans (hG.vertical_le
      (Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2))).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.count_rim hw i) hr.le

private theorem buffer_bound (hw : 0 < w) :
    Real.exp (-(w / 2 : ℝ)) ≤ (w : ℝ)⁻¹ := by
  have h := Real.add_one_le_exp ((w : ℝ) / 4)
  rw [Real.exp_neg]
  refine (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr ?_
  rw [show (w : ℝ) / 2 = w / 4 + w / 4 by ring, Real.exp_add]
  refine le_trans ?_ (mul_self_le_mul_self (by positivity) h)
  nlinarith [sq_nonneg ((w : ℝ) / 4 - 1)]

private theorem Bounded.budget (hG : G.Bounded n d h r)
    (hh : 0 ≤ h) (hr : 0 < r) (hw : 0 < w) (a : ℝ) {H : Op}
    (hH : (G.graph n d).Allowed H) :
    (windows n d hw a).Budget (16 * r) (4 * 13 * (10 * w * h + 16 * (r / w))) H := by
  refine ⟨hH.hermitian, fun i ↦ ?_⟩
  obtain ⟨A,rfl,ha⟩ := hH
  let Φ : Interaction X (G.graph n d).pair := ⟨A, fun e ↦ (ha e).2.1⟩
  have hΦ (e) : ‖Φ.term e‖ ≤ (G.graph n d).weight e := (ha e).2.2
  let D := (windows n d hw).shell i
  let K := Φ.partialHamiltonian (G.inside hw i)
  let M := Φ.partialHamiltonian (outsideTerms (G.graph n d).pair D)
  let Y := Φ.partialHamiltonian (G.side hw i)
  let Z := Φ.partialHamiltonian (G.rim hw i)
  refine ⟨K, LocalInteraction.isHermitian_partialHamiltonian (fun e _ ↦ (ha e).1),
    Φ.partialHamiltonian_mem (fun _ he ↦ mem_insideTerms.mp he),
    hG.localRate hr hw i Φ hΦ, fun s hs B hB F ↦ ?_⟩
  have he : Φ.hamiltonian - K = M + Y + Z := by
    have he' : Y + Z = Φ.partialHamiltonian (G.across hw i) :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [add_assoc, he', sub_eq_iff_eq_add, add_comm _ K, ← add_assoc]
    exact (Φ.partialHamiltonian_inside_add_outside_add_crossing D).symm
  have hM : M ∈ supportedOperators X Dᶜ := Φ.partialHamiltonian_mem fun _ hm ↦
    Finset.subset_compl_iff_disjoint_right.mpr (mem_outsideTerms.mp hm).2
  have hY : Y ∈ supportedOperators X (neighborhood w i) :=
    Φ.partialHamiltonian_mem fun _ hy ↦ G.across_subset (Finset.mem_filter.mp hy).1
  have hZ : Z ∈ supportedOperators X (G.ends hw i) :=
    Φ.partialHamiltonian_mem fun e he ↦ Finset.subset_biUnion_of_mem _ he
  refine hB.external_le hs.2 he hM hY hZ (fun _ hz ↦ G.ends_far hz) (G.ends_subset hw i)
    (shell_subset (hw := hw)) (neighborhood_cover hw i a) (by norm_num) ?_ F
  have hy : ‖Y‖ ≤ 10 * w * h := hG.side_bound hh hw i Φ hΦ
  have hz : ‖Z‖ ≤ 2 * r := hG.rim_bound hr hw i Φ hΦ
  have hs' : ((G.ends hw i).card : ℝ) ≤ 4 := by exact_mod_cast G.ends_card hw i
  change 4 * 13 * (‖Y‖ + (G.ends hw i).card * (2 * Real.exp (-(w / 2 : ℝ))) * ‖Z‖) ≤ _
  have hx := buffer_bound hw
  rw [show 16 * (r / w : ℝ) = 4 * (2 * (w : ℝ)⁻¹) * (2 * r) by ring]
  gcongr

/-- A receiver centered at i in a single column with w rows on either side. -/
def receiver (i : Vertex n d) (w : ℕ) : Finset (Vertex n d) :=
  Finset.univ.filter fun z ↦ z.1 = i.1 ∧
    z.2.val ≤ i.2.val + w ∧ i.2.val ≤ z.2.val + w

/-- Rate from a transverse window of half-width w. -/
noncomputable def windowRate (w : ℕ) (h r : ℝ) : ℝ :=
  520 * w * h + 1024 * (r / w)

variable {U : ℝ → Matrix (Config X) (Config X) ℂ} {T t : ℝ}
  {A B : Matrix (Config X) (Config X) ℂ} {a : ℕ}

/-- **Width-independent light cone in the weak direction.** The sender can
occupy arbitrarily many columns up to a. The receiver can use a vertical
interval around any site i. No dependence on the total height of the
rectangle or the site dimensions enters the bound. -/
theorem Bounded.comm_le (hG : G.Bounded n d h r) (hh : 0 ≤ h) (hr : 0 < r)
    (hw : 0 < w) (hu : PulseControl (G.graph n d).Allowed T U)
    (ht : t ∈ Icc (0 : ℝ) T)
    (ha : A ∈ supportedOperators X (left (G.graph n d).col (a + 1)))
    (hb : B ∈ supportedOperators X (receiver i w)) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (windowRate w h r * t - (i.1.val - (a : ℝ))) := by
  have hA (j : Vertex n d) (hj : 0 < (windows n d hw a).level j) :
      A ∈ supportedOperators X ((windows n d hw a).shell j)ᶜ := by
    refine supportedOperators_mono ?_ ha
    intro z hz
    apply Finset.mem_compl.mpr
    intro hz'
    have he := ((mem_shell (hw := hw)).mp hz').1
    have hlt : z.1.val < a + 1 := (Finset.mem_filter.mp hz).2
    have hlt' : (a : ℝ) < j.1.val := sub_pos.mp hj
    exact (not_le_of_gt hlt') (by exact_mod_cast (he ▸ Nat.le_of_lt_succ hlt : j.1.val ≤ a))
  have hB : B ∈ supportedOperators X ((windows n d hw a).core i) := by
    refine supportedOperators_mono ?_ hb
    exact fun z hz ↦ (mem_core (hw := hw)).mpr (Finset.mem_filter.mp hz).2
  refine (Window.control_comm_le (windows_spare n d hw a) (by positivity : 0 < 16 * r) ht hu
    (fun _ hH ↦ hG.budget hh hr hw a hH) hA hB).trans_eq ?_
  change 2 * ‖A‖ * ‖B‖ * Real.exp
    ((3 * (4 / (w : ℝ)) * (16 * r) + 4 * 13 * (10 * w * h + 16 * (r / w))) * t -
      (i.1.val - (a : ℝ))) = _
  unfold windowRate
  congr 2
  ring

/-- Scale set by the smaller of the cut capacity and the speed attainable
using only a strip a distance of order √(r/h) from the bottom. -/
noncomputable def speed (d : ℕ) (h r : ℝ) : ℝ :=
  min ((d + 1 : ℝ) * h) (max h (Real.sqrt (h * r)))

private theorem rate_choice (hh : 0 < h) (hr : 0 < r) :
    ∃ w : ℕ, 0 < w ∧ windowRate w h r ≤ 1552 * max h (Real.sqrt (h * r)) := by
  let u := max h (Real.sqrt (h * r))
  have hu : 0 < u := hh.trans_le (le_max_left _ _)
  let w := ⌈u / h⌉₊
  have hlo : u ≤ w * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hhi : (w : ℝ) * h ≤ 2 * u := by
    have ht : (w : ℝ) < u / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' := (lt_div_iff₀ hh).mp (show (w : ℝ) - 1 < u / h by linarith)
    linarith [show h ≤ u from le_max_left _ _]
  have hw : 0 < w := Nat.ceil_pos.mpr (by positivity)
  have h2 : h * r ≤ u ^ 2 := by
    rw [← Real.sq_sqrt (mul_pos hh hr).le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  refine ⟨w, hw, ?_⟩
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi)
    (show 0 ≤ 520 * ((w : ℝ) * h) - 512 * u by linarith)
  change 520 * w * h + 1024 * (r / w) ≤ 1552 * u
  apply le_of_mul_le_mul_right _ (show 0 < (w : ℝ) * h by positivity)
  rw [add_mul, mul_assoc 1024, ← mul_assoc (r / w), div_mul_cancel₀ _ (by positivity)]
  linarith only [h₁, h2]

private theorem Bounded.capacity_le (hG : G.Bounded n d h r) {j : ℕ}
    (hj : 0 < j) (hjn : j ≤ n) : (G.graph n d).capacity j ≤ (d + 1 : ℝ) * h := by
  rw [G.capacity hj hjn, total]
  refine (Finset.sum_le_card_nsmul _ _ h (fun y _ ↦ ?_)).trans_eq ?_
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact hG.horizontal ⟨x, hjn⟩ y
  simp [nsmul_eq_mul]

private theorem Bounded.full_width (hG : G.Bounded n d h r) (hh : 0 < h)
    (hu : PulseControl (G.graph n d).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : A ∈ supportedOperators X (left (G.graph n d).col (a + 1)))
    (hb : B ∈ supportedOperators X {i}) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ *
      Real.exp (16 * Real.exp 1 * ((d + 1 : ℝ) * h) * t - (i.1.val - (a : ℝ))) := by
  let J := (d + 1 : ℝ) * h
  have hj : 0 < J := by unfold J; positivity
  have he := LayeredGraph.isEvolution hu (ht.1.trans ht.2)
  have hw (j : ℕ) (h : j ∈ Finset.Ioo a (i.1.val + 1)) :
      0 ≤ J⁻¹ ∧ J⁻¹ ≤ J⁻¹ ∧ (G.graph n d).capacity j * J⁻¹ ≤ 1 := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp h
    exact ⟨by positivity, le_rfl, (mul_le_mul_of_nonneg_right
      (hG.capacity_le (by omega) (by omega)) (inv_pos.mpr hj).le).trans_eq
      (mul_inv_cancel₀ hj.ne')⟩
  have hb' : B ∈ supportedOperators X (left (G.graph n d).col (i.1.val + 1 - 1))ᶜ := by
    refine supportedOperators_mono (Finset.singleton_subset_iff.mpr ?_) hb
    simp [left, graph]
  have h := (bounds_of_costs he (G.graph n d).capacity_nonneg zero_le_one
    (inv_pos.mpr hj) hw).comm_le he hu.start ht ha hb'
  rw [Finset.Ioo_add_one_right_eq_Ioc, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
    one_mul, mul_div_cancel_right₀ _ (inv_pos.mpr hj).ne'] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h' : (i.1.val : ℝ) - a ≤ ↑(i.1.val - a) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : i.1.val ≤ i.1.val - a + a)
  rw [show t / (J⁻¹ / (16 * Real.exp 1)) = 16 * Real.exp 1 * J * t by field_simp]
  exact sub_le_sub_left h' _

/-- **Optimal scaling with the width and the anisotropy.** For arbitrary
time-dependent controls in arbitrary local dimensions, the maximum speed to
a single-site receiver is bounded by a universal multiple of the smaller
of the cut capacity and max(h,√(hr)). -/
theorem Bounded.comm_le_speed (hG : G.Bounded n d h r) (hh : 0 < h) (hr : 0 < r)
    (hu : PulseControl (G.graph n d).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : A ∈ supportedOperators X (left (G.graph n d).col (a + 1)))
    (hb : B ∈ supportedOperators X {i}) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ *
      Real.exp (1552 * speed d h r * t - (i.1.val - (a : ℝ))) := by
  have ht' := ht.1
  rcases le_total ((d + 1 : ℝ) * h) (max h (Real.sqrt (h * r))) with he | he
  · rw [speed, min_eq_left he]
    refine (hG.full_width hh hu ht ha hb).trans ?_
    gcongr
    linarith [Real.exp_one_lt_three]
  rw [speed, min_eq_right he]
  obtain ⟨w, hw, hrate⟩ := rate_choice hh hr
  have hb' : B ∈ supportedOperators X (receiver i w) :=
    supportedOperators_mono (Finset.singleton_subset_iff.mpr (by simp [receiver])) hb
  exact (hG.comm_le hh.le hr hw hu ht ha hb').trans (by gcongr)

/-- Round up the number of rows balancing preparation and crossing time. -/
noncomputable def lastRow (d : ℕ) (h r : ℝ) : ℕ :=
  ⌈speed d h r / (Real.sqrt 2 * h)⌉₊ - 1

private theorem select_rows (d : ℕ) (hh : 0 < h) (hr : 0 < r) :
    let v := speed d h r
    let k := lastRow d h r
    k ≤ d ∧ v ≤ Real.sqrt 2 * (k + 1 : ℝ) * h ∧ Real.sqrt 2 * k * v ≤ r := by
  let v := speed d h r
  have hv : 0 < v := lt_min (by positivity) (hh.trans_le (le_max_left _ _))
  have h₁ : v ≤ (d + 1 : ℝ) * h := min_le_left _ _
  have h₂ : v ≤ max h (Real.sqrt (h * r)) := min_le_right _ _
  have h₀ : h ≤ Real.sqrt 2 * h :=
    le_mul_of_one_le_left hh.le (Real.one_le_sqrt.mpr (by norm_num))
  let m := ⌈v / (Real.sqrt 2 * h)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : m ≤ d + 1 := by
    refine Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr ?_)
    push_cast
    exact h₁.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  let k := m - 1
  have hk : (m : ℝ) = k + 1 := by exact_mod_cast (show m = k + 1 by omega)
  refine ⟨by change k ≤ d; omega, ?_, ?_⟩
  · have h₃ : v ≤ (m : ℝ) * (Real.sqrt 2 * h) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    change v ≤ Real.sqrt 2 * (k + 1 : ℝ) * h
    rw [hk] at h₃
    linarith
  change Real.sqrt 2 * k * v ≤ r
  rcases le_or_gt v h with hsmall | hlarge
  · have h₃ : m ≤ 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_one, div_le_iff₀ (by positivity), one_mul]
      exact hsmall.trans h₀)
    rw [show k = 0 by omega, Nat.cast_zero, mul_zero, zero_mul]
    exact hr.le
  have h₃ : v ≤ Real.sqrt (h * r) :=
    (le_max_iff.mp h₂).resolve_left (not_le.mpr hlarge)
  have h₄ : v ^ 2 ≤ h * r :=
    (pow_le_pow_left₀ hv.le h₃ 2).trans_eq (Real.sq_sqrt (mul_pos hh hr).le)
  have h₅ : (k : ℝ) < v / (Real.sqrt 2 * h) :=
    Nat.lt_ceil.mp (show k < m by omega)
  apply le_of_mul_le_mul_left _ hh
  have h₆ := mul_le_mul_of_nonneg_right
    ((lt_div_iff₀ (by positivity : 0 < Real.sqrt 2 * h)).mp h₅).le hv.le
  linarith only [h₆, h₄]

/-- **Attaining the speed scale.** A single product input and a flip at
the bottom left realize a perfect broadcast by time π n / (√2 v).
Coherent transfer and exchange take at most three and six times as long.
The row formula also applies in a rectangle narrower than the unconstrained
optimum. -/
theorem connects_speed (n d : ℕ) (hh : 0 < h) (hr : 0 < r) :
    let k := lastRow d h r
    let T := stripTime n k h r
    k ≤ d ∧ T * speed d h r ≤ Real.sqrt 2 / 2 * Real.pi * n ∧
      ((uniform hh hr).graph n d).Connects (bottom n d) 0 n T := by
  obtain ⟨hk, h₁, h₂⟩ := select_rows d hh hr
  refine ⟨hk, ?_, connects_uniform n hh hr hk⟩
  let k := lastRow d h r
  have h₃ : 1 / (4 * (k + 1 : ℝ) * h) * speed d h r ≤ Real.sqrt 2 / 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    change speed d h r ≤ Real.sqrt 2 * (k + 1 : ℝ) * h at h₁
    linarith
  have h₄ : (k : ℝ) / (2 * r) * speed d h r ≤ Real.sqrt 2 / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    change Real.sqrt 2 * k * speed d h r ≤ r at h₂
    have he := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg 2)
    rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at he
    linarith
  rw [stripTime, mul_assoc, add_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)).trans_eq (by ring)

/-- Single-use signalling between arbitrary sites, allowing any pure
initial state and a time-dependent control within the edge budgets. -/
theorem Bounded.sends_le (hG : G.Bounded n d h r) (hh : 0 < h) (hr : 0 < r)
    {q : ℝ} (hs : (G.graph n d).Sends z i t q) :
    q ≤ Real.exp (1552 * speed d h r * t - (i.1.val - (z.1.val : ℝ))) := by
  obtain ⟨ht, U, A, B, hu, hx, hy, ha, hb, he⟩ := hs.exists_comm
  have hm : ({z} : Finset (Vertex n d)) ⊆ left (G.graph n d).col (z.1.val + 1) := by
    simp [left, graph]
  have hc := hG.comm_le_speed hh hr hu ⟨ht, le_rfl⟩ (supportedOperators_mono hm hx) hy
  rw [ha, hb, mul_one, mul_one] at hc
  exact le_of_mul_le_mul_left (he.trans hc) (by norm_num)

/-- Every physical broadcast on the grid obeys the same speed scale. -/
theorem Bounded.broadcast_le (hG : G.Bounded n d h r) (hh : 0 < h) (hr : 0 < r)
    {q : ℕ → ℝ} (hb : (G.graph n d).Broadcast (bottom n d) 0 n t q) :
    q n ≤ Real.exp (1552 * speed d h r * t - n) := by
  simpa [bottom] using hG.sends_le hh hr (hb.sends (i := n) (by simp))

/-- **Matching transmission scales.** In a uniform rectangle, v =
min((d+1)h, max(h, √(hr))). The time to broadcast one bit is at most
π n/(√2 v), to transfer a qubit at most 3π n/(√2 v), and to exchange the
two endpoint registers at most 6π n/(√2 v). Even a single bit from the first
to the last column takes at least n/(1552 v) under arbitrary controls
bounded by the same horizontal and vertical strengths. -/
theorem optimal_transmission_time (n d : ℕ) (hh : 0 < h) (hr : 0 < r) :
    let v := speed d h r
    (∃ T, T * v ≤ Real.sqrt 2 / 2 * Real.pi * n ∧
      ((uniform hh hr).graph n d).Connects (bottom n d) 0 n T) ∧
    ∀ (G : Grid) (x y : Vertex n d) (t : ℝ), G.Bounded n d h r →
      x.1.val = 0 → y.1.val = n → (G.graph n d).Sends x y t 1 → n ≤ 1552 * v * t := by
  obtain ⟨_, hT, hb⟩ := connects_speed n d hh hr
  refine ⟨⟨_, hT, hb⟩, fun G x y t hG hx hy hs ↦ ?_⟩
  have hc := hG.sends_le hh hr hs
  rw [hx, hy, Nat.cast_zero, sub_zero] at hc
  exact sub_nonneg.mp (Real.one_le_exp_iff.mp hc)

end ManyBody.WeakLink.Grid
