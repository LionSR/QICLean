/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CoherentTransfer
public import QICLean.ManyBody.Dynamics.WindowGraph
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Transmission across copies of a finite transverse graph

Optimize the longitudinal strength in a transverse ball against the
time to prepare and restore that ball. The optimum gives the speed of
communication on a family of parallel lines with arbitrary, possibly
zero, individual strengths. The lower bound on time allows all local
controls satisfying the individual edge budgets simultaneously.

* `Fibre.connects_speed` realizes the optimum by a qubit protocol.
* `Fibre.Regular.comm_le_speed` gives the matching operator norm bound
  under volume, covering, valence and path length assumptions.
* `Fibre.Regular.of_growth` derives them from polynomial growth.
* `Fibre.Regular.optimal_transmission_time` combines the estimates.

On transverse products the volume and covering constants can be
exponential in the number of factors. They enter only logarithmically.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

/-- A finite transverse graph with two notions of distance. The radius
changes by at most one per edge and determines the propagation windows.
The depth determines a path to the center in the preparation protocol.
For instance use maximum and sum of coordinate distances on a box. -/
structure Fibre (Y E : Type*) where
  /-- First endpoint. -/
  src : E → Y
  /-- Second endpoint. -/
  dst : E → Y
  /-- Radius of a site seen from a center. -/
  radius : Y → Y → ℕ
  /-- The center has radius zero. -/
  center : ∀ y, radius y y = 0
  /-- Radius changes by at most one step. -/
  step : ∀ y e, radius y (src e) ≤ radius y (dst e) + 1 ∧
    radius y (dst e) ≤ radius y (src e) + 1
  /-- Number of rounds sufficient to reach a site from a center. -/
  depth : Y → Y → ℕ
  /-- A center is ready at round zero. -/
  zero : ∀ y, depth y y = 0
  /-- Every other site has a neighbor closer to the center in depth. -/
  parent : ∀ y z, z ≠ y → ∃ e, (src e = z ∧ depth y (dst e) < depth y z) ∨
    (dst e = z ∧ depth y (src e) < depth y z)

namespace Fibre

variable {Y E : Type*} [Fintype Y] [DecidableEq Y] [Fintype E]
  (F : Fibre Y E) {n k a i w : ℕ} {h : Y → ℝ} {r : ℝ}

/-- Columns numbered from zero to n. -/
abbrev Vertex (Y : Type*) (n : ℕ) := Fin (n + 1) × Y

/-- One longitudinal edge per site per cut, plus one copy of the
transverse graph in every column. -/
abbrev Edge (Y E : Type*) (n : ℕ) := Fin n × Y ⊕ Fin (n + 1) × E

/-- Repeat the same longitudinal strengths h in all columns. Every
transverse edge has budget r. The individual interactions underneath
these budgets can vary freely with space and time. -/
def graph (n : ℕ) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) :
    LayeredGraph (Vertex Y n) (Edge Y E n) where
  col x := x.1.val
  src
    | .inl (x, y) => (x.castSucc, y)
    | .inr (x, e) => (x, F.src e)
  dst
    | .inl (x, y) => (x.succ, y)
    | .inr (x, e) => (x, F.dst e)
  weight
    | .inl (_, y) => h y
    | .inr _ => r
  nonneg e := by cases e with
    | inl e => exact hh _
    | inr e => exact hr.le
  order e := by cases e <;> simp
  range e := by cases e <;> simp

/-- Designate the same row throughout the cylinder. -/
def line (n : ℕ) (y : Y) (j : ℕ) : Vertex Y n := (⟨min j n, by omega⟩, y)

/-- Total longitudinal capacity reachable in k preparation rounds. -/
noncomputable def mass (h : Y → ℝ) (y : Y) (k : ℕ) : ℝ :=
  ∑ z with F.depth y z ≤ k, h z

/-- Effective rate after paying for k rounds to prepare auxiliaries
and k rounds to restore them. A broadcast takes π/4 divided by this
rate per column. -/
noncomputable def score (h : Y → ℝ) (r : ℝ) (y : Y) (k : ℕ) : ℝ :=
  F.mass h y k * r / (r + 2 * k * F.mass h y k)

variable {F}

omit [Fintype E] [DecidableEq Y] in
private theorem mass_nonneg (hh : ∀ y, 0 ≤ h y) (y : Y) (k : ℕ) : 0 ≤ F.mass h y k :=
  Finset.sum_nonneg fun z _ ↦ hh z

omit [Fintype E] [DecidableEq Y] in
private theorem weight_le_mass (hh : ∀ y, 0 ≤ h y) (y : Y) (k : ℕ) :
    h y ≤ F.mass h y k :=
  Finset.single_le_sum (fun z _ ↦ hh z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [F.zero]⟩)

omit [Fintype Y] [Fintype E] [DecidableEq Y] in
/-- Every site of depth zero is the center. -/
theorem depth_eq_zero_iff {y z : Y} : F.depth y z = 0 ↔ z = y := by
  refine ⟨fun h ↦ ?_, fun he ↦ he.symm ▸ F.zero y⟩
  by_contra hn
  obtain ⟨e, he⟩ := F.parent y z hn
  rcases he with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

variable (F)

/-- Optimize the accessible strength over centers and radii. It is
enough to consider one radius per vertex, since only adding a vertex
can improve the score. -/
noncomputable def speed [Nonempty Y] (h : Y → ℝ) (r : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Y × Y ↦ F.score h r p.1 (F.depth p.1 p.2)

omit [Fintype E] [DecidableEq Y] in
/-- The maximum is realized by an actual ball. -/
theorem speed_eq_score [Nonempty Y] (h : Y → ℝ) (r : ℝ) :
    ∃ y k, F.speed h r = F.score h r y k := by
  obtain ⟨⟨y, z⟩, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Y × Y ↦ F.score h r p.1 (F.depth p.1 p.2))
  exact ⟨y, _, hs⟩

omit [Fintype E] [DecidableEq Y] in
/-- Arbitrary integer radii satisfy the same bound, even beyond the
diameter of the transverse graph. -/
theorem score_le_speed [Nonempty Y] (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (y : Y) (k : ℕ) :
    F.score h r y k ≤ F.speed h r := by
  let S := Finset.univ.filter fun z ↦ F.depth y z ≤ k
  have hs : S.Nonempty := ⟨y, by simp [S, F.zero]⟩
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup S hs (F.depth y)
  have hd := (Finset.mem_filter.mp hz).2
  have hu : S = Finset.univ.filter fun x ↦ F.depth y x ≤ F.depth y z := by
    ext x
    refine ⟨fun hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hd⟩⟩
    rw [← he]
    exact Finset.le_sup hx
  have hm : F.mass h y k = F.mass h y (F.depth y z) := by
    unfold mass
    rw [show (Finset.univ.filter fun x ↦ F.depth y x ≤ k) = _ from hu]
  have h' : F.score h r y (F.depth y z) ≤ F.speed h r :=
    Finset.le_sup' (fun p : Y × Y ↦ F.score h r p.1 (F.depth p.1 p.2))
      (Finset.mem_univ (y, z))
  refine le_trans ?_ h'
  unfold score
  rw [← hm]
  have hn := mass_nonneg (F := F) hh y k
  gcongr

omit [Fintype E] [DecidableEq Y] in
/-- Using a single row shows that no edge is stronger than the optimized rate. -/
theorem weight_le_speed [Nonempty Y] (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (y : Y) :
    h y ≤ F.speed h r := by
  have h' := F.score_le_speed hh hr y 0
  rw [score, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_div_cancel_right₀ _ hr.ne'] at h'
  exact (weight_le_mass hh y 0).trans h'

private theorem cut_eq [DecidableEq E] (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (a : Fin n) :
    (F.graph n hh hr).cut (a.val + 1) =
      Finset.univ.image (fun y ↦ Sum.inl (a,y)) := by
  classical
  ext e
  rw [LayeredGraph.mem_cut, Finset.mem_image]
  rcases e with ⟨z, y⟩ | ⟨z, j⟩
  · simp [graph, Fin.ext_iff, eq_comm]
  · simp [graph]
    omega

/-- Total capacity of an interior cut. -/
theorem capacity (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hi : i ∈ Finset.Ioc 0 n) :
    (F.graph n hh hr).capacity i = ∑ y, h y := by
  classical
  obtain ⟨hi, hi'⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let x : Fin n := ⟨j, hi'⟩
  rw [LayeredGraph.capacity, F.cut_eq hh hr x, Finset.sum_image]
  · rfl
  intro a _ b _ h
  exact (Prod.mk.inj (Sum.inl.inj h)).2

omit [Fintype E] in
/-- Prepare the depth-k ball around the chosen row simultaneously
in every column. The cost is independent of the number of columns. -/
theorem grow (n : ℕ) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (y : Y) (k : ℕ) :
    (F.graph n hh hr).Grow (line n y)
      (Finset.univ.filter fun z ↦ F.depth y z.2 ≤ k) (k * (Real.pi / 4 * r⁻¹)) := by
  let d := fun z : Vertex Y n ↦ F.depth y z.2
  have he : k * (Real.pi / 4 * r⁻¹) =
      ∑ _ ∈ Finset.range k, Real.pi / 4 * r⁻¹ := by simp [nsmul_eq_mul]
  rw [he]
  have hs : (F.graph n hh hr).roots (line n y) ⊆ Finset.univ.filter fun z ↦ d z ≤ k := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hz']; simp [d, line, F.zero]⟩
  rw [← Finset.union_eq_right.mpr hs]
  refine LayeredGraph.grow_of_depth (k := k) d (rate := fun _ ↦ r) (fun _ _ ↦ hr) ?_
  rintro ⟨x,z⟩ _ hn
  have hz : z ≠ y := by
    rintro rfl
    apply hn
    rw [LayeredGraph.roots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    change (x, z) = line n z x.val
    exact Prod.ext (Fin.ext (min_eq_left (Nat.le_of_lt_succ x.isLt)).symm) rfl
  obtain ⟨e, he⟩ := F.parent y z hz
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨(x, F.dst e), h, rfl, Sum.inr (x,e), Finset.pair_comm _ _, le_rfl⟩
  exact ⟨(x, F.src e), h, rfl, Sum.inr (x,e), rfl, le_rfl⟩

private theorem covers (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) {y : Y}
    (hball : ∀ z, 0 < h z → F.depth y z ≤ k) :
    (F.graph n hh hr).Covers (line n y) i (k * (Real.pi / 4 * r⁻¹)) := by
  refine ⟨_, F.grow n hh hr y k, fun e he hj ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases e with ⟨x,z⟩ | ⟨x,e⟩
  · exact ⟨hball z hj, hball z hj⟩
  rw [LayeredGraph.mem_cut] at he
  simp only [graph] at he
  omega

/-- Select a center and a preparation depth. The protocol uses all
longitudinal edges reachable in this many rounds. The transverse work
costs twice the depth times π/(4r), independently of branching. -/
theorem connects_segment {b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (y : Y) (k : ℕ)
    (hm : 0 < F.mass h y k) :
    (F.graph n hh hr).Connects (line n y) a b
      (Real.pi * (↑(b - a) : ℝ) / (4 * F.score h r y k)) := by
  let g := fun z ↦ if F.depth y z ≤ k then h z else 0
  have hg (z : Y) : 0 ≤ g z := by unfold g; split <;> simp [hh]
  have hg' (z : Y) (hz : 0 < g z) : F.depth y z ≤ k := by
    by_contra he
    simp [g, he] at hz
  have hc (i : ℕ) (hi : i ∈ Finset.Ioc a b) :
      (F.graph n hg hr).capacity i = F.mass h y k := by
    have hi' : i ∈ Finset.Ioc 0 n := Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hi).1,
        (Finset.mem_Ioc.mp hi).2.trans hbn⟩
    rw [F.capacity hg hr hi', mass, Finset.sum_filter]
  have hv (i : ℕ) (hi : i ∈ Finset.Icc a b) : (F.graph n hg hr).col (line n y i) = i :=
    min_eq_left ((Finset.mem_Icc.mp hi).2.trans hbn)
  have h' := LayeredGraph.connects_of_covers hab hv
    (fun _ _ ↦ F.covers hg hr hg') (fun i hi ↦ by rw [hc i hi]; exact hm)
  rw [Finset.sum_congr rfl (fun i hi ↦ congrArg Inv.inv (hc i hi))] at h'
  simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h'
  have hmono (e : Edge Y E n) :
      (F.graph n hg hr).weight e ≤ (F.graph n hh hr).weight e := by
    rcases e with ⟨x,z⟩ | ⟨x,e⟩
    · change g z ≤ h z
      unfold g
      split <;> simp [hh]
    exact le_rfl
  convert h'.mono (G' := F.graph n hh hr) (fun _ ↦ rfl) hmono rfl using 1
  unfold score
  field_simp

/-- Use a depth-k ball across the full cylinder. -/
theorem connects_ball (n : ℕ) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (y : Y) (k : ℕ)
    (hm : 0 < F.mass h y k) :
    (F.graph n hh hr).Connects (line n y) 0 n
      (Real.pi * n / (4 * F.score h r y k)) := by
  simpa using F.connects_segment (Nat.zero_le n) (le_refl n) hh hr y k hm

/-- The best rate is attained on a line, including the complete
coherent transfer and endpoint exchange guarantees. -/
theorem connects_speed [Nonempty Y] (n : ℕ) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r)
    (hp : ∃ y, 0 < h y) :
    ∃ y, (F.graph n hh hr).Connects (line n y) 0 n
      (Real.pi * n / (4 * F.speed h r)) := by
  obtain ⟨z, hz⟩ := hp
  have hv := hz.trans_le (F.weight_le_speed hh hr z)
  obtain ⟨y,k,he⟩ := F.speed_eq_score h r
  rw [he] at hv ⊢
  refine ⟨y, F.connects_ball n hh hr y k ?_⟩
  exact (mass_nonneg hh y k).lt_of_ne fun he ↦ by simp [score, ← he] at hv

/-- Transverse window of radius w around y. -/
def ball (y : Y) (w : ℕ) : Finset Y := Finset.univ.filter fun z ↦ F.radius y z ≤ w

/-- The transverse edges touching a given site. -/
def incident (z : Y) : Finset E := Finset.univ.filter fun e ↦ F.src e = z ∨ F.dst e = z

/-- Cover and volume estimates at a single transverse scale. -/
structure Scale (w A C : ℕ) : Prop where
  /-- Maximum number of sites in one enlarged ball. -/
  volume : ∀ y, (F.ball y (2 * w)).card ≤ A
  /-- Maximum number of smaller balls needed to cover it. -/
  cover : ∀ y, ∃ s : Finset Y, s.card ≤ C ∧
    ∀ z ∈ F.ball y (2 * w), ∃ x ∈ s, z ∈ F.ball x w

/-- Scale-independent geometric assumptions. At most p path steps
per unit radius and degree at most D. A common budget b controls
the logarithm of the covering cost and the threshold for absorbing
the volume of a window into its boundary suppression factor. -/
structure Regular (p D : ℕ) (b : ℝ) : Prop where
  /-- Positive stretch factor. -/
  stretch : 0 < p
  /-- Threshold bounded away from zero. -/
  size : 1 ≤ b
  /-- Positive degree bound. -/
  positive : 0 < D
  /-- Paths to the center. -/
  reach : ∀ y z, F.depth y z ≤ p * F.radius y z
  /-- Local valence. -/
  degree : ∀ y, (F.incident y).card ≤ D
  /-- At each sufficiently large scale one may use different estimates. -/
  scales : ∀ w : ℕ, 4 * b ≤ w → ∃ A C, F.Scale w A C ∧
    Real.log (2 * C + 1) ≤ b ∧ (C + 1 : ℝ) * A * w * Real.exp (-(w / 2 : ℝ)) ≤ 1

variable {F} {p q A C D : ℕ} {b : ℝ}

omit [Fintype E] [DecidableEq Y] in
/-- Membership in a radius ball. -/
theorem mem_ball {y z : Y} : z ∈ F.ball y w ↔ F.radius y z ≤ w := by
  rw [ball, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

private def distance (F : Fibre Y E) (w : ℕ) (x z : Vertex Y n) : ℕ :=
  if z.1 = x.1 then F.radius x.2 z.2 - w else w + 1

private noncomputable def windows (F : Fibre Y E) (n : ℕ) (ℓ : Fin (n + 1) → ℝ) (C : ℕ)
    (hw : 0 < w) : Window (Vertex Y n) (Vertex Y n) where
  width := w
  pos := hw
  penalty := 2 * Real.log (2 * C + 1) / w
  nonneg := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by simp))) (by positivity)
  level x := ℓ x.1
  radius := F.distance w

variable {hw : 0 < w} {x z : Vertex Y n} {ℓ : Fin (n + 1) → ℝ}

omit [Fintype E] [DecidableEq Y] in
private theorem mem_core :
    z ∈ (F.windows n ℓ C hw).core x ↔ z.1 = x.1 ∧ z.2 ∈ F.ball x.2 w := by
  rw [Window.core, left, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    windows, mem_ball]
  simp only [distance]
  split <;> simp [*]
  omega

omit [Fintype E] [DecidableEq Y] in
private theorem mem_shell :
    z ∈ (F.windows n ℓ C hw).shell x ↔ z.1 = x.1 ∧ z.2 ∈ F.ball x.2 (2 * w) := by
  rw [Window.shell, left, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    windows, mem_ball]
  simp only [distance]
  split <;> simp [*]
  omega

omit [Fintype E] in
private theorem Scale.shell_cover (g : F.Scale w A C) (x : Vertex Y n) :
    (F.windows n ℓ C hw).Covered x ((F.windows n ℓ C hw).shell x) C := by
  obtain ⟨s, hs, hc⟩ := g.cover x.2
  let t := ({x.1} : Finset (Fin (n + 1))) ×ˢ s
  refine ⟨t, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz, hz'⟩ := mem_shell.mp hz
    obtain ⟨y, hy, he⟩ := hc _ hz'
    exact Finset.mem_biUnion.mpr ⟨(x.1, y), Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, hy⟩, mem_core.mpr ⟨hz, he⟩⟩
  have ht : t.card ≤ C := by simpa [t, Finset.card_product] using hs
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun j hj ↦ ?_)).trans ?_
  · have h : j.1 = x.1 := Finset.mem_singleton.mp (Finset.mem_product.mp hj).1
    simp [windows, h]
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast ht

omit [Fintype Y] in
private theorem vertical_bound (gd : ∀ y, (F.incident y).card ≤ D)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (z : Vertex Y n) (S : Finset (Edge Y E n))
    (hz : ∀ e ∈ S, z ∈ (F.graph n hh hr).pair e)
    (he : ∀ e ∈ S, (F.graph n hh hr).col ((F.graph n hh hr).src e) =
      (F.graph n hh hr).col ((F.graph n hh hr).dst e)) :
    ∑ e ∈ S, (F.graph n hh hr).weight e ≤ D * r := by
  classical
  let f := fun e : E ↦ (Sum.inr (z.1,e) : Edge Y E n)
  have hs : S ⊆ (F.incident z.2).image f := by
    intro e he'
    have h₁ := hz e he'
    have h₂ := he e he'
    rcases e with ⟨x,y⟩ | ⟨x,e⟩
    · simp [graph] at h₂
    simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl
    · exact Finset.mem_image.mpr ⟨e, by simp [incident], rfl⟩
    exact Finset.mem_image.mpr ⟨e, by simp [incident], rfl⟩
  have hc : S.card ≤ D :=
    (Finset.card_le_card hs).trans (Finset.card_image_le.trans (gd z.2))
  refine (Finset.sum_le_card_nsmul _ _ r (fun e he' ↦ ?_)).trans ?_
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hs he')
    exact le_rfl
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hr.le

omit [Fintype Y] [Fintype E] in
private theorem horizontal_bound (F : Fibre Y E)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (z : Vertex Y n) (S : Finset (Edge Y E n))
    (hz : ∀ e ∈ S, z ∈ (F.graph n hh hr).pair e)
    (he : ∀ e ∈ S, (F.graph n hh hr).col ((F.graph n hh hr).src e) ≠
      (F.graph n hh hr).col ((F.graph n hh hr).dst e)) :
    ∑ e ∈ S, (F.graph n hh hr).weight e ≤ 2 * h z.2 := by
  let H := fun e ↦ (F.graph n hh hr).col ((F.graph n hh hr).src e)
  have hm (e) (he' : e ∈ S) :
      H e ∈ ({z.1.val - 1, z.1.val} : Finset ℕ) ∧
      ∃ x : Fin n, e = Sum.inl (x, z.2) ∧ H e = x.val := by
    have h₁ := hz e he'
    have h₂ := he e he'
    rcases e with ⟨x,y⟩ | ⟨x,e⟩
    · simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at h₁
      rcases h₁ with rfl | rfl <;> simp [H, graph]
    exact (h₂ rfl).elim
  have hc : S.card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn H (fun e he ↦ (hm e he).1) ?_).trans
      Finset.card_le_two
    intro e he u hu heq
    obtain ⟨a, ha, ha'⟩ := (hm e he).2
    obtain ⟨b, hb, hb'⟩ := (hm u hu).2
    rw [ha', hb'] at heq
    rw [ha, hb, Fin.ext heq]
  refine (Finset.sum_le_card_nsmul _ _ (h z.2) (fun e he' ↦ ?_)).trans ?_
  · obtain ⟨u, rfl, _⟩ := (hm e he').2
    exact le_rfl
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hh z.2)

omit [Fintype Y] [Fintype E] in
private theorem sum_touch (F : Fibre Y E) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r)
    (S : Finset (Edge Y E n)) (U : Finset (Vertex Y n))
    (he : ∀ e ∈ S, ∃ z ∈ U, z ∈ (F.graph n hh hr).pair e) :
    ∑ e ∈ S, (F.graph n hh hr).weight e ≤
      ∑ z ∈ U, ∑ e ∈ S with z ∈ (F.graph n hh hr).pair e,
        (F.graph n hh hr).weight e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := U)]
  refine Finset.sum_le_sum fun e he' ↦ ?_
  obtain ⟨z, hz, hm⟩ := he e he'
  refine le_trans ?_ (Finset.single_le_sum (f := fun z ↦
    if z ∈ (F.graph n hh hr).pair e then (F.graph n hh hr).weight e else 0)
      (fun _ _ ↦ by split <;> simp [(F.graph n hh hr).nonneg]) hz)
  rw [ite_eq_left hm]

private theorem Scale.columns (g : F.Scale w A C) (gd : ∀ y, (F.incident y).card ≤ D)
    (hw : 0 < w) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) {L : ℝ}
    (hl : Window.EdgeBound (F.graph n hh hr) (fun z ↦ ℓ z.1))
    (hm : ∀ y, ∑ z ∈ F.ball y (2 * w), h z ≤ L) :
    (F.windows n ℓ C hw).ColumnBounds (F.graph n hh hr) C (D * r) (2 * L)
      (A * (D * r)) := by
  let W := F.windows n ℓ C hw
  let G := F.graph n hh hr
  have hs (i : Vertex Y n) :
      W.shell i = ({i.1} : Finset _) ×ˢ F.ball i.2 (2 * w) := by
    ext z
    rw [Finset.mem_product, Finset.mem_singleton]
    exact mem_shell
  have hi (i : Vertex Y n) (e : Edge Y E n)
      (he : e ∈ crossingTerms G.pair (W.shell i)) :
      ∃ z ∈ W.shell i, z ∈ G.pair e := by
    obtain ⟨z, hz, hz'⟩ := (mem_crossingTerms.mp he).1
    exact ⟨z, hz', hz⟩
  constructor
  · intro i
    exact mem_core.mpr ⟨rfl, mem_ball.mpr (by simp [F.center])⟩
  · exact fun x y he ↦ congrArg ℓ (Fin.ext he)
  · exact hl
  · intro i z hz
    exact congrArg Fin.val (mem_shell.mp hz).1
  · rintro i (⟨x,y⟩ | ⟨x,e⟩) he z hz u hu
    · simp [graph] at he
    have hstep := F.step i.2 e
    simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at hz hu
    rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;>
      simp only [windows, distance] <;> split <;> omega
  · exact g.shell_cover
  · change 2 * (C : ℝ) < Real.exp (2 * Real.log (2 * C + 1) / w * (w / 2 : ℝ))
    rw [show 2 * Real.log (2 * C + 1) / w * (w / 2 : ℝ) =
      Real.log (2 * C + 1) by field_simp, Real.exp_log (by positivity)]
    linarith
  · intro i z
    refine vertical_bound gd hh hr z _ (fun _ he ↦ (Finset.mem_filter.mp he).2) ?_
    intro e he
    have he := mem_insideTerms.mp (Finset.mem_filter.mp he).1
    have hx := (mem_shell.mp (he (show G.src e ∈ G.pair e by simp [LayeredGraph.pair]))).1
    have hy := (mem_shell.mp (he (show G.dst e ∈ G.pair e by simp [LayeredGraph.pair]))).1
    exact congrArg Fin.val (hx.trans hy.symm)
  · intro i
    refine (F.sum_touch hh hr _ (W.shell i) (fun e he ↦ hi i e
      (Finset.mem_filter.mp he).1)).trans ?_
    have hsum : ∑ z ∈ W.shell i, 2 * h z.2 ≤ 2 * L := by
      rw [hs, Finset.sum_product, Finset.sum_singleton, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hm _) (by norm_num)
    refine le_trans (Finset.sum_le_sum fun z _ ↦ ?_) hsum
    exact F.horizontal_bound hh hr z _ (fun _ he ↦ (Finset.mem_filter.mp he).2)
      (fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  intro i
  refine (F.sum_touch hh hr _ (W.shell i) (fun e he ↦ hi i e
    (Finset.mem_filter.mp he).1)).trans ?_
  have hc : (W.shell i).card ≤ A := by
    rw [hs, Finset.card_product, Finset.card_singleton, one_mul]
    exact g.volume _
  refine (Finset.sum_le_card_nsmul _ _ (D * r) fun z _ ↦ ?_).trans ?_
  · exact vertical_bound gd hh hr z _ (fun _ he ↦ (Finset.mem_filter.mp he).2)
      (fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Logarithmic threshold for charging the transverse boundary.
At width at least four times this number, exponential suppression
offsets both the covering cost and the number of boundary sites. -/
noncomputable def overhead (q A C : ℕ) : ℝ :=
  Real.log ((2 * C + 1 : ℝ) * A * (4 * (q + 1 : ℝ))^(q+1))

private theorem overhead_bound (q C : ℕ) (ha : 0 < A) :
    1 ≤ overhead q A C ∧ Real.log (2*C+1 : ℝ) ≤ overhead q A C := by
  have hA : 1 ≤ (A : ℝ) := by exact_mod_cast ha
  have hC : 1 ≤ (2*C+1 : ℝ) := by simp
  have hp : 4 ≤ (4 * (q + 1 : ℝ))^(q+1) := by
    have : 4 ≤ 4 * (q + 1 : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) q)]
    exact this.trans (le_self_pow₀ (by linarith) (by omega))
  have hm := le_mul_of_one_le_right (by positivity) hA
    (a := (2*C+1 : ℝ))
  have hb := le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤
    (4 * (q + 1 : ℝ))^(q+1)) (a := (2*C+1 : ℝ) * A)
  have ht := le_mul_of_one_le_left (by positivity) (hC.trans hm)
    (b := (4 * (q + 1 : ℝ))^(q+1))
  exact ⟨(Real.le_log_iff_exp_le (by positivity)).mpr
    ((by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ (4:ℝ)).trans (hp.trans ht)),
    Real.log_le_log (by positivity) (hm.trans hb)⟩

private theorem buffer (ha : 0 < A) (hw : 4 * overhead q A C ≤ w) :
    (C + 1 : ℝ) * A * (w : ℝ)^(q+1) * Real.exp (-(w / 2 : ℝ)) ≤ 1 := by
  have hx : (2 * C + 1 : ℝ) * A * (4 * (q + 1 : ℝ))^(q+1) ≤ Real.exp (w / 4 : ℝ) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (by unfold overhead at hw; linarith)
  have hb := Real.pow_div_factorial_le_exp (w / 4 : ℝ) (by positivity) (q+1)
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hb
  have hf : ((q+1).factorial : ℝ) ≤ (q + 1 : ℝ)^(q+1) := by
    exact_mod_cast Nat.factorial_le_pow (q+1)
  have ht : (w : ℝ)^(q+1) ≤ Real.exp (w / 4 : ℝ) * (4 * (q + 1 : ℝ))^(q+1) := by
    rw [mul_pow]
    exact hb.trans (by gcongr)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  calc
    _ ≤ (2 * C + 1 : ℝ) * A * (Real.exp (w / 4 : ℝ) * (4 * (q + 1 : ℝ))^(q+1)) := by
      gcongr
      linarith [(Nat.cast_nonneg (α := ℝ) C)]
    _ = Real.exp (w / 4 : ℝ) * ((2 * C + 1 : ℝ) * A * (4 * (q + 1 : ℝ))^(q+1)) := by
      rw [mul_left_comm _ (Real.exp _)]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

/-- Polynomial volume and uniform covers suffice. The exponent q is
independent of the stretch p needed by the preparation protocol. -/
theorem Regular.of_growth (hp : 0 < p) (ha : 0 < A) (hd : 0 < D)
    (hr : ∀ y z, F.depth y z ≤ p * F.radius y z)
    (hD : ∀ y, (F.incident y).card ≤ D)
    (hA : ∀ y w, 0 < w → (F.ball y (2 * w)).card ≤ A * w ^ q)
    (hC : ∀ y w, 0 < w → ∃ s : Finset Y, s.card ≤ C ∧
      ∀ z ∈ F.ball y (2 * w), ∃ x ∈ s, z ∈ F.ball x w) :
    F.Regular p D (overhead q A C) := by
  obtain ⟨h₁,h₂⟩ := overhead_bound q C ha
  refine ⟨hp, h₁, hd, hr, hD, fun w hw ↦ ?_⟩
  have hw' : 0 < w := (Nat.cast_pos (α := ℝ)).mp (by linarith)
  refine ⟨A * w ^ q, C, ⟨fun y ↦ hA y w hw', fun y ↦ hC y w hw'⟩, h₂, ?_⟩
  push_cast
  have h := buffer ha hw
  rw [pow_succ] at h
  exact le_trans (le_of_eq (by ring)) h

/-- A transverse ball in a single column. -/
def receiver (F : Fibre Y E) (x : Vertex Y n) (w : ℕ) : Finset (Vertex Y n) :=
  {x.1} ×ˢ F.ball x.2 w

/-- Longitudinal speed bound for an individual window size.
L bounds the total longitudinal strength in any ball of radius 2w. -/
noncomputable def windowRate (A C D w : ℕ) (L r : ℝ) : ℝ :=
  36 * Real.log (2 * C + 1) * D * r / w + 30 * L +
    8 * (C + 1 : ℝ) * Real.exp (-(w / 2 : ℝ)) * (A * (D * r))

variable [Nonempty Y]
  {X : Vertex Y n → Type*} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
  {U : ℝ → Matrix (Config X) (Config X) ℂ} {T t : ℝ}
  {P B : Matrix (Config X) (Config X) ℂ}

/-- Propagation bound charging only the largest total longitudinal
strength in a single ball of radius 2w, at transverse cost O(r/w). -/
theorem Scale.comm_le_level (g : F.Scale w A C) (hd : 0 < D) (gd : ∀ y, (F.incident y).card ≤ D)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hw : 0 < w) {L : ℝ}
    (hm : ∀ y, ∑ z ∈ F.ball y (2 * w), h z ≤ L)
    (hu : PulseControl (F.graph n hh hr).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (hl : Window.EdgeBound (F.graph n hh hr) (fun z ↦ ℓ z.1))
    {S : Finset (Vertex Y n)} (ha : P ∈ supportedOperators X S) (hs : ∀ z ∈ S, ℓ z.1 ≤ 0)
    (hb : B ∈ supportedOperators X (F.receiver x w)) :
    ‖evolve U P t * B - B * evolve U P t‖ ≤ 2 * ‖P‖ * ‖B‖ *
      Real.exp (windowRate A C D w L r * t - ℓ x.1) := by
  have hB : B ∈ supportedOperators X ((F.windows n ℓ C hw).core x) := by
    refine supportedOperators_mono ?_ hb
    intro z hz
    rw [receiver, Finset.mem_product, Finset.mem_singleton] at hz
    exact mem_core.mpr hz
  refine ((g.columns gd hw hh hr hl hm).comm_le (by positivity) hu ht ha hs hB).trans_eq ?_
  simp only [windows, windowRate]
  congr 2
  ring

/-- Propagation bound charging only the largest total longitudinal
strength in a single ball of radius 2w, at transverse cost O(r/w). -/
theorem Scale.comm_le (g : F.Scale w A C) (hd : 0 < D) (gd : ∀ y, (F.incident y).card ≤ D)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hw : 0 < w) {L : ℝ}
    (hm : ∀ y, ∑ z ∈ F.ball y (2 * w), h z ≤ L)
    (hu : PulseControl (F.graph n hh hr).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : P ∈ supportedOperators X (left (F.graph n hh hr).col (a + 1)))
    (hb : B ∈ supportedOperators X (F.receiver x w)) :
    ‖evolve U P t * B - B * evolve U P t‖ ≤ 2 * ‖P‖ * ‖B‖ *
      Real.exp (windowRate A C D w L r * t -
        (x.1.val - (a : ℝ))) := by
  exact g.comm_le_level hd gd hh hr hw hm hu ht (ℓ := fun i ↦ (i.val : ℝ) - a)
    (.column _ a) ha (fun _ hz ↦ sub_nonpos.mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_filter.mp hz).2))) hb

omit [Nonempty Y] in
/-- Total incident strength in terms of the local longitudinal weight. -/
theorem Regular.incident (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (z : Vertex Y n) :
    ∑ e with z ∈ (F.graph n hh hr).pair e, (F.graph n hh hr).weight e ≤
      D * r + 2 * h z.2 := by
  let G := F.graph n hh hr
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun e ↦ G.col (G.src e) = G.col (G.dst e))]
  refine add_le_add (vertical_bound g.degree hh hr z _ ?_ ?_) (F.horizontal_bound hh hr z _ ?_ ?_)
  · exact fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  · exact fun _ he ↦ (Finset.mem_filter.mp he).2
  · exact fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  exact fun _ he ↦ (Finset.mem_filter.mp he).2

omit [Nonempty Y] in
/-- Sum the boundary budgets over their endpoints in S. -/
theorem Regular.boundary (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (S : Finset (Vertex Y n)) :
    let G := F.graph n hh hr
    ∑ e ∈ crossingTerms G.pair S, G.weight e ≤ ∑ z ∈ S, (D * r + 2 * h z.2) := by
  dsimp only
  refine (F.sum_touch hh hr _ S ?_).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  · intro e he
    obtain ⟨z,hz,hs⟩ := (mem_crossingTerms.mp he).1
    exact ⟨z,hs,hz⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.subset_univ _))
    (fun e _ _ ↦ (F.graph n hh hr).nonneg e)).trans (g.incident hh hr z)

private theorem Regular.local_mass (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hw : 8 * (p : ℝ) * w * F.speed h r ≤ r)
    (y : Y) : ∑ z ∈ F.ball y (2 * w), h z ≤ 2 * F.speed h r := by
  have hs : F.ball y (2*w) ⊆ Finset.univ.filter (fun z ↦ F.depth y z ≤ p * (2*w)) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g.reach y z).trans
      (Nat.mul_le_mul_left _ (mem_ball.mp hz))⟩
  have hm := mass_nonneg (F := F) hh y (p * (2*w))
  have h' := F.score_le_speed hh hr y (p * (2*w))
  rw [score, div_le_iff₀ (by positivity)] at h'
  push_cast at h'
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ ↦ hh z)).trans ?_
  change F.mass h y (p * (2*w)) ≤ _
  apply le_of_mul_le_mul_right _ hr
  linarith only [h', mul_le_mul_of_nonneg_right hw hm]

private theorem rate_bound (h₁ : 1 ≤ b) (h₂ : Real.log (2 * C + 1) ≤ b) (hw : 0 < w)
    (hb : (C + 1 : ℝ) * A * w * Real.exp (-(w / 2 : ℝ)) ≤ 1) (hr : 0 < r) (L : ℝ) :
    windowRate A C D w L r ≤ 44 * b * D * r / w + 30 * L := by
  unfold windowRate
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ D * r),
    mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ D * r),
    mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ D * r)]

/-- Comparison constant depending on the stretch, degree and threshold. -/
noncomputable def factor (p D : ℕ) (b : ℝ) : ℝ :=
  640 * p * D * b + 60

/-- Any potential on the columns changing by at most one per step.
The input can occupy every column of nonpositive potential. -/
theorem Regular.comm_le_level (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hp : ∃ y, 0 < h y)
    (hu : PulseControl (F.graph n hh hr).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (hl : Window.EdgeBound (F.graph n hh hr) (fun z ↦ ℓ z.1))
    {S : Finset (Vertex Y n)} (ha : P ∈ supportedOperators X S) (hs : ∀ z ∈ S, ℓ z.1 ≤ 0)
    (hb : B ∈ supportedOperators X {x}) :
    ‖evolve U P t * B - B * evolve U P t‖ ≤ 2 * ‖P‖ * ‖B‖ *
      Real.exp (factor p D b * F.speed h r * t - ℓ x.1) := by
  obtain ⟨y, hy⟩ := hp
  have hv := hy.trans_le (F.weight_le_speed hh hr y)
  have hq := g.stretch
  have hD := g.positive
  have hη := g.size
  have hη' : 0 < b := by linarith
  let v := F.speed h r
  let w := ⌊r / (8 * p * v)⌋₊
  have hd : 0 < 8 * (p : ℝ) * v := by unfold v; positivity
  have hupper : r ≤ 8 * (p : ℝ) * v * (w + 1 : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)).le
  have h0 := ht.1
  rcases le_total (w : ℝ) (4 * b) with hw | hw
  · have hi (z : Vertex Y n) :
        ∑ e with z ∈ (F.graph n hh hr).pair e, (F.graph n hh hr).weight e ≤
          D * r + 2 * v := by
      exact (g.incident hh hr z).trans (by gcongr; exact F.weight_le_speed hh hr z.2)
    have hv' : 0 < D * r + 2 * v := by unfold v; positivity
    refine (Window.incident_level hl hv' hi hu ht ha hs hb).trans ?_
    gcongr 2 * ‖P‖ * ‖B‖ * Real.exp (?_ * t - _)
    have hU : r ≤ 8 * (p : ℝ) * v * (5 * b) :=
      hupper.trans (mul_le_mul_of_nonneg_left (by linarith only [hw, hη]) hd.le)
    change 16 * _ ≤ factor p D b * v
    unfold factor
    have hv' : 0 < v := hv
    linarith only [mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) D), hv']
  have hw' : 0 < w := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hlow : 8 * (p : ℝ) * w * v ≤ r := by
    rw [mul_right_comm _ (w : ℝ), mul_comm]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_pos hr hd).le)
  have hx : ({x} : Finset _) ⊆ F.receiver x w := by
    rw [Finset.singleton_subset_iff, receiver, Finset.mem_product, Finset.mem_singleton, mem_ball]
    simp [F.center]
  obtain ⟨A, C, hwc, hlog, hbuf⟩ := g.scales w hw
  refine (hwc.comm_le_level g.positive g.degree hh hr hw' (g.local_mass hh hr hlow) hu ht hl ha hs
    (supportedOperators_mono hx hb)).trans ?_
  gcongr 2 * ‖P‖ * ‖B‖ * Real.exp (?_ * t - _)
  refine (rate_bound g.size hlog hw' hbuf hr _).trans ?_
  have hr' : r / w ≤ 10 * (p : ℝ) * v := by
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left
      (show (w + 1 : ℝ) ≤ 5 / 4 * w by linarith only [hw, hη]) hd.le
    exact (hupper.trans hm).trans_eq (by ring)
  rw [mul_div_assoc]
  change _ ≤ factor p D b * v
  unfold factor
  have hv' : 0 < v := hv
  have hd' : 0 ≤ (p : ℝ) * D * b * v := by positivity
  change 44 * _ * _ * _ + 30 * (2 * v) ≤ _
  linarith only [hd', mul_le_mul_of_nonneg_left hr'
    (show 0 ≤ 44 * b * D by positivity)]

/-- Arbitrary controls and local dimensions, with a sender occupying
any number of columns on the left and a one-site test on the right. -/
theorem Regular.comm_le_speed (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hp : ∃ y, 0 < h y)
    (hu : PulseControl (F.graph n hh hr).Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : P ∈ supportedOperators X (left (F.graph n hh hr).col (a + 1)))
    (hb : B ∈ supportedOperators X {x}) :
    ‖evolve U P t * B - B * evolve U P t‖ ≤ 2 * ‖P‖ * ‖B‖ *
      Real.exp (factor p D b * F.speed h r * t - (x.1.val - (a : ℝ))) := by
  exact g.comm_le_level hh hr hp hu ht (ℓ := fun i ↦ (i.val : ℝ) - a)
    (.column _ a) ha (fun _ hz ↦ sub_nonpos.mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_filter.mp hz).2))) hb

/-- A signal of any bias obeys the same bound, even in the presence
of entanglement in the initial state. -/
theorem Regular.sends_le (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hp : ∃ y, 0 < h y)
    {bias : ℝ} (hs : (F.graph n hh hr).Sends z x t bias) :
    bias ≤ Real.exp (factor p D b * F.speed h r * t - (x.1.val - (z.1.val : ℝ))) := by
  obtain ⟨ht, U, P, B, hu, hx, hy, ha, hb, he⟩ := hs.exists_comm
  have hm : ({z} : Finset _) ⊆ left (F.graph n hh hr).col (z.1.val + 1) := by
    simp [left, graph]
  have hc := g.comm_le_speed hh hr hp hu ⟨ht, le_rfl⟩ (supportedOperators_mono hm hx) hy
  rw [ha, hb, mul_one, mul_one] at hc
  exact le_of_mul_le_mul_left (he.trans hc) (by norm_num)

/-- **Optimal transmission time on a cylinder.** Optimize the total
longitudinal strength in a ball against the cost of reaching its
vertices. Up to geometric constants, this determines the time for a
perfect bit from the first to the last column. The construction also
broadcasts to all intermediate columns and gives coherent transfer
and exchange with auxiliary qubits restored. -/
theorem Regular.optimal_transmission_time (g : F.Regular p D b)
    (n : ℕ) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hp : ∃ y, 0 < h y) :
    let v := F.speed h r
    (∃ y, (F.graph n hh hr).Connects (line n y) 0 n (Real.pi * n / (4 * v))) ∧
    ∀ (z x : Vertex Y n) (t : ℝ), z.1.val = 0 → x.1.val = n →
      (F.graph n hh hr).Sends z x t 1 → n ≤ factor p D b * v * t := by
  refine ⟨F.connects_speed n hh hr hp, fun z x t hz hx hs ↦ ?_⟩
  have hc := g.sends_le hh hr hp hs
  rw [hz, hx, Nat.cast_zero, sub_zero] at hc
  exact sub_nonneg.mp (Real.one_le_exp_iff.mp hc)

end Fibre

end ManyBody.WeakLink
