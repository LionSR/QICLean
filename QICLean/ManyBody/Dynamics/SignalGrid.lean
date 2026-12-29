/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CooperativeSignal

/-!
# Cooperation in a rectangular lattice

A strip of a nearest-neighbor grid implements a broadcast by using its
horizontal bonds together. The preparation charge only involves that strip,
even if there are many other physical sites. With uniform strengths h and r
and width k+1 the time per column is π/(4(k+1)h) + πk/r.

## Main results

* `broadcast_strip` applies to inhomogeneous weights.
* `broadcast_uniform` realizes the explicit tradeoff between the two directions.
* `signal_speedup` compares with any time-dependent competitor under a smaller
  aggregate budget at each cut, including every single-route strategy.
-/

@[expose] public section

namespace ManyBody.WeakLink

/-- Horizontal and vertical bond strengths, specified on the quadrant.
Horizontal bond (i,y) enters column i at row y. Vertical bond (x,j)
joins rows j and j+1 of column x. -/
structure Grid where
  /-- Horizontal strengths. -/
  horizontal : ℕ → ℕ → ℝ
  /-- Vertical strengths. -/
  vertical : ℕ → ℕ → ℝ
  /-- Horizontal strengths are nonnegative. -/
  h_nonneg : ∀ i y, 0 ≤ horizontal i y
  /-- Vertical strengths are nonnegative. -/
  v_nonneg : ∀ x j, 0 ≤ vertical x j

namespace Grid

variable (G : Grid) {n d i : ℕ}

/-- Vertex coordinates for n horizontal steps and d vertical steps. -/
abbrev Vertex (n d : ℕ) := Fin (n + 1) × Fin (d + 1)

/-- A horizontal or vertical edge indexed by its first endpoint. -/
abbrev Edge (n d : ℕ) := Fin n × Fin (d + 1) ⊕ Fin (n + 1) × Fin d

/-- The finite (n+1) × (d+1) grid with nearest-neighbor interactions. -/
def graph (n d : ℕ) : LayeredGraph (Vertex n d) (Edge n d) where
  col x := x.1.val
  src
    | .inl (x, y) => (x.castSucc, y)
    | .inr (x, j) => (x, j.castSucc)
  dst
    | .inl (x, y) => (x.succ, y)
    | .inr (x, j) => (x, j.succ)
  weight
    | .inl (x, y) => G.horizontal (x.val + 1) y.val
    | .inr (x, j) => G.vertical x.val j.val
  nonneg e := by
    rcases e with ⟨x, y⟩ | ⟨x, j⟩
    · exact G.h_nonneg _ _
    · exact G.v_nonneg _ _
  order e := by
    rcases e with ⟨x, y⟩ | ⟨x, j⟩
    · exact Nat.le_succ _
    · exact le_rfl
  range e := by
    rcases e with ⟨x, y⟩ | ⟨x, j⟩
    · exact le_rfl
    · exact Nat.le_succ _

/-- Distinguished sites on the bottom row. -/
def bottom (n d : ℕ) (i : ℕ) : Vertex n d := (⟨min i n, by omega⟩, 0)

/-- Horizontal sum at cut i. -/
noncomputable def total (d i : ℕ) : ℝ :=
  ∑ y : Fin (d + 1), G.horizontal i y.val

/-- One-way time to reach the top of column x. -/
noncomputable def climb (d x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, Real.pi / 4 * (G.vertical x j)⁻¹

private theorem bottom_col (hi : i ≤ n) : (G.graph n d).col (bottom n d i) = i :=
  min_eq_left hi

private theorem cut_eq (x : Fin n) :
    (G.graph n d).cut (x.val + 1) =
      Finset.univ.image (fun y : Fin (d + 1) ↦ Sum.inl (x, y)) := by
  ext e
  rw [LayeredGraph.mem_cut, Finset.mem_image]
  rcases e with ⟨z, y⟩ | ⟨z, j⟩
  · simp [graph, Fin.ext_iff, eq_comm]
  · simp [graph]
    omega

/-- Aggregate budget on every interior cut. -/
theorem capacity (hi : 0 < i) (hi' : i ≤ n) :
    (G.graph n d).capacity i = G.total d i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let x : Fin n := ⟨j, hi'⟩
  rw [LayeredGraph.capacity, cut_eq G x, Finset.sum_image]
  · rfl
  intro a _ b _ h
  exact (Prod.mk.inj (Sum.inl.inj h)).2


variable {G} {x : Fin (n + 1)} {S : Finset (Vertex n d)} {t : ℝ}

private theorem root_iff (z : Vertex n d) :
    z ∈ (G.graph n d).roots (bottom n d) ↔ z.2.val = 0 := by
  rcases z with ⟨x,y⟩
  rw [LayeredGraph.roots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change (x, y) = bottom n d x.val ↔ y.val = 0
  rw [bottom, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
  simp only [min_eq_left (Nat.le_of_lt_succ x.isLt), Fin.val_zero, true_and]

private theorem grow_to (h : (G.graph n d).Grow (bottom n d) S t)
    (hf : ∀ z ∈ S, z.1 = x → z.2.val = 0)
    (k : ℕ) (hk : k ≤ d) (hp : ∀ j < k, 0 < G.vertical x.val j) :
    ∃ S', (G.graph n d).Grow (bottom n d) S' (t + G.climb k x.val) ∧
      ∀ z : Vertex n d, z ∈ S' ↔ z ∈ S ∨ z.1 = x ∧ z.2.val ≤ k := by
  induction k with
  | zero =>
    refine ⟨S, by simpa [climb], fun z ↦ ⟨Or.inl, ?_⟩⟩
    rintro (hz | ⟨_, hz⟩)
    · exact hz
    exact h.subset ((root_iff _).mpr (Nat.eq_zero_of_le_zero hz))
  | succ k ih =>
    obtain ⟨S', h', he⟩ := ih (by omega) (fun j hj ↦ hp j (by omega))
    let j : Fin d := ⟨k, hk⟩
    let u : Vertex n d := (x, j.castSucc)
    let w : Vertex n d := (x, j.succ)
    have hu : u ∈ S' := (he u).mpr (.inr ⟨rfl, le_rfl⟩)
    have hw : w ∉ S' := by
      intro hw'
      rcases (he _).mp hw' with hh | hh
      · exact Nat.succ_ne_zero _ (hf w hh rfl)
      · exact Nat.not_succ_le_self k hh.2
    refine ⟨insert w S', ?_, fun z ↦ ?_⟩
    · rw [climb, Finset.sum_range_succ, ← add_assoc]
      let e : Edge n d := Sum.inr (x, j)
      have he' : (G.graph n d).pair e = {u, w} := rfl
      exact h'.step hu hw he' rfl (hp k (Nat.lt_succ_self _))
    rw [Finset.mem_insert, he]
    constructor
    · rintro (rfl | h₁ | ⟨h₁,h₂⟩)
      · exact .inr ⟨rfl, le_rfl⟩
      · exact .inl h₁
      exact .inr ⟨h₁, Nat.le_succ_of_le h₂⟩
    rintro (hz | ⟨h₁,h₂⟩)
    · exact .inr (.inl hz)
    rcases h₂.eq_or_lt with h₂ | h₂
    · exact .inl (Prod.ext h₁ (Fin.ext h₂))
    exact .inr (.inr ⟨h₁, Nat.le_of_lt_succ h₂⟩)


variable {k : ℕ}

private noncomputable def strip (G : Grid) (k : ℕ) : Grid where
  horizontal i y := if y ≤ k then G.horizontal i y else 0
  vertical := G.vertical
  h_nonneg i y := by split <;> simp [G.h_nonneg]
  v_nonneg := G.v_nonneg

private theorem total_strip (hk : k ≤ d) :
    (G.strip k).total d i = G.total k i := by
  unfold total strip
  simp only [← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := k + 1)) h)) ?_
    (fun _ _ ↦ rfl)
  intro y _
  refine ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact Nat.le_of_lt_succ y.isLt

private theorem covers (hk : k ≤ d)
    (hv : ∀ x ≤ n, ∀ j < k, 0 < G.vertical x j)
    (hi : i ∈ Finset.Ioc 0 n) :
    ((G.strip k).graph n d).Covers (bottom n d) i (G.climb k (i - 1) + G.climb k i) := by
  obtain ⟨hi, hi'⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let a : Fin n := ⟨j, hi'⟩
  let u := a.castSucc
  let w := a.succ
  have hne : w ≠ u := fun h ↦ Nat.succ_ne_self _ (congrArg Fin.val h)
  let F := (G.strip k).graph n d
  have h₀ : F.Grow (bottom n d) (F.roots (bottom n d)) 0 := .roots
  obtain ⟨S₁, h₁, hS₁⟩ := grow_to (x := u) h₀ (fun z hz _ ↦ (root_iff z).mp hz)
    k hk (hv _ (Nat.le_of_lt_succ u.isLt))
  have hf (z : Vertex n d) (hz : z ∈ S₁) (he : z.1 = w) : z.2.val = 0 := by
    rcases (hS₁ z).mp hz with h | ⟨h, _⟩
    · exact (root_iff _).mp h
    exact (hne (he.symm.trans h)).elim
  obtain ⟨S₂, h₂, hS₂⟩ := grow_to h₁ hf k hk (hv _ hi')
  rw [zero_add] at h₂
  refine ⟨S₂, h₂, fun e he hpos ↦ ?_⟩
  rw [cut_eq (G.strip k) a, Finset.mem_image] at he
  obtain ⟨y, _, rfl⟩ := he
  have hy : y.val ≤ k := by
    by_contra hh
    simp [graph, strip, hh] at hpos
  exact ⟨(hS₂ _).mpr (.inl ((hS₁ _).mpr (.inr ⟨rfl, hy⟩))), (hS₂ _).mpr (.inr ⟨rfl, hy⟩)⟩

/-- Perfect simultaneous readout using the bottom k+1 rows of a weighted rectangle.
Only the sum of their horizontal strengths at each cut needs to be positive. -/
theorem broadcast_strip (hk : k ≤ d) (hv : ∀ x ≤ n, ∀ j < k, 0 < G.vertical x j)
    (hh : ∀ i ∈ Finset.Ioc 0 n, 0 < G.total k i) :
    (G.graph n d).Broadcast (bottom n d) 0 n
      (Real.pi / 4 * (∑ i ∈ Finset.Ioc 0 n, (G.total k i)⁻¹) +
        2 * ∑ i ∈ Finset.Ioc 0 n, (G.climb k (i - 1) + G.climb k i)) (fun _ ↦ 1) := by
  have hc (i : ℕ) (hi : i ∈ Finset.Ioc 0 n) :
      ((G.strip k).graph n d).capacity i = G.total k i :=
    ((G.strip k).capacity (Finset.mem_Ioc.mp hi).1 (Finset.mem_Ioc.mp hi).2).trans
      (total_strip hk)
  have he := LayeredGraph.broadcast_one (Nat.zero_le n)
    (fun _ hi ↦ (G.strip k).bottom_col (Finset.mem_Icc.mp hi).2)
    (fun _ hi ↦ covers hk hv hi) (fun i hi ↦ (hc i hi).symm ▸ hh i hi)
  rw [Finset.sum_congr rfl (fun i hi ↦ congrArg Inv.inv (hc i hi))] at he
  refine he.mono (fun _ ↦ rfl) ?_
  rintro (⟨x,y⟩ | ⟨x,j⟩)
  · simp only [graph, strip]
    split <;> simp [G.h_nonneg]
  exact le_rfl


variable {h r : ℝ}

/-- Uniform couplings h across the columns, r within them. -/
def uniform (hh : 0 < h) (hr : 0 < r) : Grid :=
  ⟨fun _ _ ↦ h, fun _ _ ↦ r, fun _ _ ↦ hh.le, fun _ _ ↦ hr.le⟩

/-- Time used by the strip of k+1 rows. -/
noncomputable def stripTime (n k : ℕ) (h r : ℝ) : ℝ :=
  Real.pi * n * (1 / (4 * (k + 1 : ℝ) * h) + k / r)

/-- Simultaneous perfect bit transmission in a uniform strip, including every
local operation used to coordinate neighboring columns. -/
theorem broadcast_uniform (n : ℕ) (hh : 0 < h) (hr : 0 < r) (hk : k ≤ d) :
    ((uniform hh hr).graph n d).Broadcast (bottom n d) 0 n
      (stripTime n k h r) (fun _ ↦ 1) := by
  have hJ (i : ℕ) : (uniform hh hr).total k i = (k + 1 : ℝ) * h := by
    simp [total, uniform]
  have hC (x : ℕ) : (uniform hh hr).climb k x = k * (Real.pi / 4 * r⁻¹) := by
    simp [climb, uniform]
  have he := broadcast_strip (G := uniform hh hr) (n := n) hk (fun _ _ _ _ ↦ hr)
    (fun i _ ↦ by rw [hJ]; positivity)
  simp only [hJ, hC, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at he
  convert he using 1
  unfold stripTime
  field_simp
  ring

/-- When the vertical coupling is strong enough, the preparation cost at
most doubles the time of the collective horizontal pulses. -/
theorem stripTime_le (n : ℕ) (hh : 0 < h) (hr : 0 < r)
    (hfast : 4 * k * (k + 1 : ℝ) * h ≤ r) :
    stripTime n k h r * ((k + 1 : ℝ) * h) ≤ Real.pi / 2 * n := by
  have h' : (k : ℝ) / r ≤ 1 / (4 * (k + 1 : ℝ) * h) := by
    rw [div_le_div_iff₀ hr (by positivity), one_mul]
    linarith
  rw [stripTime]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right h' _) (by positivity))
    (by positivity)).trans_eq ?_
  field_simp
  ring


open scoped Matrix.Norms.L2Operator

universe u v

/-- **Speedup from genuine cooperation.** Under a competing aggregate budget
c h per cut, allowing arbitrary in-layer controls, the normalized signal
by time t is at most 8πe c t / ((k+1) T), where T suffices for perfect
readout using k+1 rows. In particular c = 1 covers every strategy using
at most one edge across each cut at any instant. -/
theorem signal_speedup {c : ℝ} (hn : 0 < n) (hh : 0 < h) (hr : 0 < r)
    (hfast : 4 * k * (k + 1 : ℝ) * h ≤ r) (hc : 0 < c) (t : ℝ) :
    SignalBound.{u, v} (fun _ ↦ c * h) 0 (n + 1) t
      (8 * Real.pi * Real.exp 1 * c * t / ((k + 1 : ℝ) * stripTime n k h r)) := by
  intro V _ _ X _ _ p U T hu hu₀ s hs hst A B ha hb
  have hT : 0 < stripTime n k h r := by unfold stripTime; positivity
  have hst' := hs.1.trans hst
  have he := hu.comm_mul_sum_inv_le (fun _ ↦ mul_pos hc hh) hu₀ hs ha hb
  rw [Finset.Ioo_add_one_right_eq_Ioc, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)] at he
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  let m := ‖evolve U A s * B - B * evolve U A s‖
  let N := 2 * ‖A‖ * ‖B‖
  have hN : 0 ≤ N := by unfold N; positivity
  calc
    _ = m * n * ((k + 1 : ℝ) * stripTime n k h r) := by unfold m; ring
    _ ≤ N * (16 * Real.exp 1 * t) * (c * h) * ((k + 1 : ℝ) * stripTime n k h r) := by
      refine mul_le_mul_of_nonneg_right (he.trans ?_) (by positivity)
      unfold N
      gcongr
    _ = N * (16 * Real.exp 1 * c * t) * (stripTime n k h r * ((k + 1 : ℝ) * h)) := by ring
    _ ≤ N * (16 * Real.exp 1 * c * t) * (Real.pi / 2 * n) :=
      mul_le_mul_of_nonneg_left (stripTime_le n hh hr hfast) (by positivity)
    _ = _ := by unfold N; ring

end Grid

end ManyBody.WeakLink
