/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SignalGrid
public import QICLean.ManyBody.Dynamics.WindowGraph
import Mathlib.Analysis.Complex.ExponentialBounds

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

private theorem triple_cover {x y : Fin (n + 1)}
    (hy : y.val ≤ x.val + 2 * w + 1) (hx : x.val ≤ y.val + 2 * w + 1) :
    ∃ z ∈ triple x (w + 1), y.val ≤ z.val + w ∧ z.val ≤ y.val + w := by
  by_cases h : x.val ≤ y.val + w
  · by_cases h' : y.val ≤ x.val + w
    · exact ⟨x, by simp [triple], h', h⟩
    exact ⟨⟨min (x.val + (w + 1)) n, by omega⟩, by simp [triple], by dsimp; omega⟩
  exact ⟨⟨x.val - (w + 1), by omega⟩, by simp [triple], by dsimp; omega⟩

private theorem windows_cover (hw : 0 < w) (a : ℝ) (i : Vertex n d) :
    (windows n d hw a).Covered i ((windows n d hw a).shell i) 3 := by
  let s := ({i.1} : Finset (Fin (n + 1))) ×ˢ triple i.2 (w + 1)
  refine ⟨s, ?_, ?_⟩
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

private theorem same_column (e : Edge n d) :
    (G.graph n d).col ((G.graph n d).src e) = (G.graph n d).col ((G.graph n d).dst e) ↔
      ¬horizontalEdge e := by
  rcases e with ⟨x,y⟩ | ⟨x,j⟩ <;> simp [graph, horizontalEdge]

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

/-- Uniform upper bounds restricted to the physical rectangle. The bonds
may be disordered and some of them can vanish. -/
structure Bounded (n d : ℕ) (h r : ℝ) : Prop where
  /-- Horizontal couplings. -/
  horizontal : ∀ x : Fin n, ∀ y : Fin (d + 1), G.horizontal (x.val + 1) y.val ≤ h
  /-- Vertical couplings. -/
  vertical : ∀ x : Fin (n + 1), ∀ j : Fin d, G.vertical x.val j.val ≤ r

variable {G} {h r : ℝ}
  {X : Vertex n d → Type*} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]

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

private theorem Bounded.columns (hG : G.Bounded n d h r)
    (hh : 0 ≤ h) (hr : 0 < r) (hw : 0 < w) (a : ℕ) :
    (windows n d hw a).ColumnBounds (G.graph n d) a 3 (2 * r) (10 * w * h) (2 * r) := by
  constructor
  · intro i
    exact (mem_core (hw := hw)).mpr ⟨rfl, by omega, by omega⟩
  · intro i; rfl
  · intro i z hz
    exact congrArg Fin.val ((mem_shell (hw := hw)).mp hz).1
  · intro i e he _ hy _ hz
    exact G.vertical_radius (Bool.eq_false_iff.mpr ((G.same_column e).mp he)) hy hz
  · exact windows_cover hw a
  · change (2 : ℝ) * 3 < Real.exp (4 / w * (w / 2 : ℝ))
    rw [show 4 / w * (w / 2 : ℝ) = 1 + 1 by field_simp; ring, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  · intro i y
    change ∑ e ∈ G.inside hw i with y ∈ (G.graph n d).pair e, (G.graph n d).weight e ≤ _
    refine (Finset.sum_le_card_nsmul _ _ r fun _ he ↦
      hG.vertical_le (G.vertical_inside (Finset.mem_filter.mp he).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.count_inside hw i y) hr.le
  · intro i
    simp_rw [ne_eq, G.same_column, not_not]
    change ∑ e ∈ G.side hw i, (G.graph n d).weight e ≤ _
    refine (Finset.sum_le_card_nsmul _ _ h fun _ he ↦
      hG.horizontal_le (Finset.mem_filter.mp he).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.count_side hw i) hh
  · intro i
    simp_rw [G.same_column]
    change ∑ e ∈ G.rim hw i, (G.graph n d).weight e ≤ _
    refine (Finset.sum_le_card_nsmul _ _ r fun _ he ↦
      hG.vertical_le (Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.count_rim hw i) hr.le

private theorem buffer_bound (hw : 0 < w) :
    Real.exp (-(w / 2 : ℝ)) ≤ 3 / (4 * w) := by
  have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : (w : ℝ) / 2 ≤ Real.exp ((w : ℝ) / 2 - 1) := by
    linarith [Real.add_one_le_exp ((w : ℝ) / 2 - 1)]
  have hm := mul_le_mul h he (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, sub_add_cancel] at hm
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- A receiver centered at i in a single column with w rows on either side. -/
def receiver (i : Vertex n d) (w : ℕ) : Finset (Vertex n d) :=
  Finset.univ.filter fun z ↦ z.1 = i.1 ∧
    z.2.val ≤ i.2.val + w ∧ i.2.val ≤ z.2.val + w

/-- Rate from a transverse window of half-width w. -/
noncomputable def windowRate (w : ℕ) (h r : ℝ) : ℝ :=
  240 * w * h + 240 * (r / w)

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
  have hB : B ∈ supportedOperators X ((windows n d hw a).core i) := by
    refine supportedOperators_mono ?_ hb
    exact fun z hz ↦ (mem_core (hw := hw)).mpr (Finset.mem_filter.mp hz).2
  refine ((hG.columns hh hr hw a).comm_le (by positivity) hu ht ha hB).trans ?_
  change 2 * ‖A‖ * ‖B‖ * Real.exp
    ((24 * (4 / (w : ℝ)) * (2 * r) + 4 * (3 + 3) * (10 * w * h) +
      8 * (3 + 1) * Real.exp (-(w / 2 : ℝ)) * (2 * r)) * t - (i.1.val - (a : ℝ))) ≤ _
  have ht' := ht.1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_right ?_ ht') _)) (by positivity)
  have he := buffer_bound hw
  unfold windowRate
  field_simp at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he hr.le]

/-- Scale set by the smaller of the cut capacity and the speed attainable
using only a strip a distance of order √(r/h) from the bottom. -/
noncomputable def speed (d : ℕ) (h r : ℝ) : ℝ :=
  min ((d + 1 : ℝ) * h) (max h (Real.sqrt (h * r)))

private theorem rate_choice (hh : 0 < h) (hr : 0 < r) :
    ∃ w : ℕ, 0 < w ∧ windowRate w h r ≤ 520 * max h (Real.sqrt (h * r)) := by
  let u := max h (Real.sqrt (h * r))
  have hu : 0 < u := hh.trans_le (le_max_left _ _)
  let w := ⌊u / h + 1 / 2⌋₊
  have h₀ : h ≤ u := le_max_left _ _
  have hlo : (w : ℝ) * h ≤ u + h / 2 := by
    have ht : (w : ℝ) ≤ u / h + 1 / 2 := Nat.floor_le (by positivity)
    have ht' := (le_div_iff₀ hh).mp (show (w : ℝ) - 1 / 2 ≤ u / h by linarith)
    linarith
  have hhi : u ≤ (w : ℝ) * h + h / 2 := by
    have ht : u / h + 1 / 2 < (w : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht' := (div_le_iff₀ hh).mp (show u / h ≤ (w : ℝ) + 1 / 2 by linarith)
    linarith
  have hw : 0 < w := Nat.floor_pos.mpr (by
    linarith [show 1 ≤ u / h from (one_le_div hh).mpr h₀])
  have h2 : h * r ≤ u ^ 2 := by
    rw [← Real.sq_sqrt (mul_pos hh hr).le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  refine ⟨w, hw, ?_⟩
  have hw' : h ≤ (w : ℝ) * h := le_mul_of_one_le_left hh.le (by exact_mod_cast hw)
  have h₁ := mul_nonneg (show 0 ≤ 3 * u - 2 * ((w : ℝ) * h) by linarith)
    (show 0 ≤ 3 * ((w : ℝ) * h) - 2 * u by linarith)
  change 240 * w * h + 240 * (r / w) ≤ 520 * u
  apply le_of_mul_le_mul_right _ (show 0 < (w : ℝ) * h by positivity)
  rw [add_mul, mul_assoc 240 (r / w), ← mul_assoc (r / w), div_mul_cancel₀ _ (by positivity)]
  linarith only [h₁, h2]

private theorem Bounded.capacity_le (hG : G.Bounded n d h r) {j : ℕ}
    (hj : 0 < j) (hjn : j ≤ n) : (G.graph n d).capacity j ≤ (d + 1 : ℝ) * h := by
  rw [G.capacity hj hjn, total]
  refine (Finset.sum_le_card_nsmul _ _ h (fun y _ ↦ ?_)).trans_eq ?_
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact hG.horizontal ⟨x, hjn⟩ y
  simp [nsmul_eq_mul]

/-- **Optimal scaling with the width and the anisotropy.** For arbitrary
time-dependent controls in arbitrary local dimensions, the maximum speed to
a single-site receiver is bounded by a universal multiple of the smaller
of the cut capacity and max(h,√(hr)). -/
theorem Bounded.comm_le_speed (hG : G.Bounded n d h r) (hh : 0 < h) (hr : 0 < r)
    (hu : PulseControl (G.graph n d).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : A ∈ supportedOperators X (left (G.graph n d).col (a + 1)))
    (hb : B ∈ supportedOperators X {i}) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ *
      Real.exp (520 * speed d h r * t - (i.1.val - (a : ℝ))) := by
  have ht' := ht.1
  rcases le_total ((d + 1 : ℝ) * h) (max h (Real.sqrt (h * r))) with he | he
  · rw [speed, min_eq_left he]
    have hc (j : ℕ) (hj : j ∈ Finset.Ioc a ((G.graph n d).col i)) :
        (G.graph n d).capacity j ≤ (d + 1 : ℝ) * h := by
      obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hj
      change j ≤ i.1.val at hr
      exact hG.capacity_le (by omega) (by omega)
    refine (Window.full_width (by positivity) hc hu ht ha hb).trans ?_
    change 2 * ‖A‖ * ‖B‖ * Real.exp
      (16 * Real.exp 1 * ((d + 1 : ℝ) * h) * t - (i.1.val - (a : ℝ))) ≤ _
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
    q ≤ Real.exp (520 * speed d h r * t - (i.1.val - (z.1.val : ℝ))) := by
  obtain ⟨ht, U, A, B, hu, hx, hy, ha, hb, he⟩ := hs.exists_comm
  have hm : ({z} : Finset (Vertex n d)) ⊆ left (G.graph n d).col (z.1.val + 1) := by
    simp [left, graph]
  have hc := hG.comm_le_speed hh hr hu ⟨ht, le_rfl⟩ (supportedOperators_mono hm hx) hy
  rw [ha, hb, mul_one, mul_one] at hc
  exact le_of_mul_le_mul_left (he.trans hc) (by norm_num)

/-- Every physical broadcast on the grid obeys the same speed scale. -/
theorem Bounded.broadcast_le (hG : G.Bounded n d h r) (hh : 0 < h) (hr : 0 < r)
    {q : ℕ → ℝ} (hb : (G.graph n d).Broadcast (bottom n d) 0 n t q) :
    q n ≤ Real.exp (520 * speed d h r * t - n) := by
  simpa [bottom] using hG.sends_le hh hr (hb.sends (i := n) (by simp))

/-- **Matching transmission scales.** In a uniform rectangle, v =
min((d+1)h, max(h, √(hr))). The time to broadcast one bit is at most
π n/(√2 v), to transfer a qubit at most 3π n/(√2 v), and to exchange the
two endpoint registers at most 6π n/(√2 v). Even a single bit from the first
to the last column takes at least n/(520 v) under arbitrary controls
bounded by the same horizontal and vertical strengths. -/
theorem optimal_transmission_time (n d : ℕ) (hh : 0 < h) (hr : 0 < r) :
    let v := speed d h r
    (∃ T, T * v ≤ Real.sqrt 2 / 2 * Real.pi * n ∧
      ((uniform hh hr).graph n d).Connects (bottom n d) 0 n T) ∧
    ∀ (G : Grid) (x y : Vertex n d) (t : ℝ), G.Bounded n d h r →
      x.1.val = 0 → y.1.val = n → (G.graph n d).Sends x y t 1 → n ≤ 520 * v * t := by
  obtain ⟨_, hT, hb⟩ := connects_speed n d hh hr
  refine ⟨⟨_, hT, hb⟩, fun G x y t hG hx hy hs ↦ ?_⟩
  have hc := hG.sends_le hh hr hs
  rw [hx, hy, Nat.cast_zero, sub_zero] at hc
  exact sub_nonneg.mp (Real.one_le_exp_iff.mp hc)

end ManyBody.WeakLink.Grid
