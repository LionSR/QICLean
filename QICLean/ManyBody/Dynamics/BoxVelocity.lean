/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Cylinder
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Transmission across finite products of paths

A weighted count of centers at each mesh size composes by multiplication.
With the path distance in the product this gives an optimal communication
time comparison with a quadratic factor in the transverse dimension.
There is no dependence on the side lengths in this factor.

* `NetBound.optimal_transmission_time` permits nonuniform longitudinal budgets.
* `box_growth` gives the estimates for a canonical box of arbitrary side lengths.
* `existsUnique_balanced` finds the scalar speed scale for uniform budgets
  by clipping the individual lengths to a common accessible transverse range.
* `BoxGrowth.connects` and `BoxGrowth.sends_le` bracket the operational speed.
* `cube_transmission_time` makes the crossover formula explicit for equal widths.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink
namespace Fibre

variable {Y E Z I : Type*} (F : Fibre Y E) (G : Fibre Z I)

/-- Cartesian product of transverse graphs with additive distances.
Each edge moves just one coordinate. -/
def prod : Fibre (Y × Z) ((E × Z) ⊕ (Y × I)) where
  src
    | .inl (e,z) => (F.src e,z)
    | .inr (y,i) => (y,G.src i)
  dst
    | .inl (e,z) => (F.dst e,z)
    | .inr (y,i) => (y,G.dst i)
  radius a b := F.radius a.1 b.1 + G.radius a.2 b.2
  center a := by simp [F.center, G.center]
  step a e := by
    rcases e with ⟨e,z⟩ | ⟨y,i⟩
    · have h := F.step a.1 e
      dsimp
      omega
    have h := G.step a.2 i
    dsimp
    omega
  depth a b := F.depth a.1 b.1 + G.depth a.2 b.2
  zero a := by simp [F.zero, G.zero]
  parent a b hn := by
    by_cases h : b.1 = a.1
    · obtain ⟨i, hi⟩ := G.parent a.2 b.2 fun h' ↦ hn (Prod.ext h h')
      refine ⟨Sum.inr (b.1, i), ?_⟩
      rcases hi with ⟨he, hm⟩ | ⟨he, hm⟩
      · exact Or.inl ⟨Prod.ext rfl he, Nat.add_lt_add_left hm _⟩
      exact Or.inr ⟨Prod.ext rfl he, Nat.add_lt_add_left hm _⟩
    obtain ⟨e, he⟩ := F.parent a.1 b.1 h
    refine ⟨Sum.inl (e, b.2), ?_⟩
    rcases he with ⟨he, hm⟩ | ⟨he, hm⟩
    · exact Or.inl ⟨Prod.ext he rfl, Nat.add_lt_add_right hm _⟩
    exact Or.inr ⟨Prod.ext he rfl, Nat.add_lt_add_right hm _⟩

variable [Fintype Y] [DecidableEq Y] [Fintype E]
  [Fintype Z] [DecidableEq Z] [Fintype I]

/-- A weighted count of centers at every mesh size. A point at
distance d can be approximated to radius q·s with a center of
cost at most d/(s+1). The sum of exponential weights is bounded
uniformly in the mesh size, including s = 0. -/
structure NetBound (q : ℕ) : Prop where
  /-- Positive dimension. -/
  dimension : 0 < q
  /-- Preparation and propagation use the same distance. -/
  distance : ∀ y z, F.depth y z = F.radius y z
  /-- The degree is at most twice the dimension. -/
  degree : ∀ y, (F.incident y).card ≤ 2 * q
  /-- Weighted coverings at all integral scales. -/
  net : ∀ y s, ∃ (S : Finset Y) (c : Y → ℕ),
    (∑ x ∈ S, Real.exp (-(c x : ℝ) / 16)) ≤ Real.exp (4 * q) ∧
    ∀ z, ∃ x ∈ S, (s + 1) * c x ≤ F.radius y z ∧ F.radius x z ≤ q * s

variable {F G} {q p d w : ℕ}

private theorem degree_prod (a : Y × Z) :
    ((F.prod G).incident a).card ≤ (F.incident a.1).card + (G.incident a.2).card := by
  classical
  let f (e : E) : (E × Z) ⊕ (Y × I) := .inl (e,a.2)
  let g (i : I) : (E × Z) ⊕ (Y × I) := .inr (a.1,i)
  have hs : (F.prod G).incident a ⊆
      (F.incident a.1).image f ∪ (G.incident a.2).image g := by
    rintro (⟨e,z⟩ | ⟨y,i⟩) he
    · have he := (Finset.mem_filter.mp he).2
      change (F.src e,z) = a ∨ (F.dst e,z) = a at he
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          he.imp (congrArg Prod.fst) (congrArg Prod.fst)⟩
      have hz : z = a.2 := he.elim (congrArg Prod.snd) (congrArg Prod.snd)
      simp [f, hz]
    have he := (Finset.mem_filter.mp he).2
    change (y,G.src i) = a ∨ (y,G.dst i) = a at he
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ?_, ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        he.imp (congrArg Prod.snd) (congrArg Prod.snd)⟩
    have hy : y = a.1 := he.elim (congrArg Prod.fst) (congrArg Prod.fst)
    simp [g, hy]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-- Dimensions add under Cartesian products, with no change in the
constants of the weighted estimate. -/
theorem NetBound.prod (hf : F.NetBound q) (hg : G.NetBound p) :
    (F.prod G).NetBound (q + p) where
  dimension := Nat.add_pos_left hf.dimension _
  distance _ _ := by simp [Fibre.prod, hf.distance, hg.distance]
  degree a := by
    rw [Nat.mul_add]
    exact (degree_prod a).trans (Nat.add_le_add (hf.degree a.1) (hg.degree a.2))
  net a s := by
    obtain ⟨S,u,hu,hS⟩ := hf.net a.1 s
    obtain ⟨T,v,hv,hT⟩ := hg.net a.2 s
    refine ⟨S ×ˢ T, fun x ↦ u x.1 + v x.2, ?_, ?_⟩
    · rw [Finset.sum_product, Nat.cast_add, mul_add, Real.exp_add]
      refine le_trans ?_ (mul_le_mul hu hv
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← Real.exp_add, Nat.cast_add]
      apply Real.exp_le_exp.mpr
      dsimp
      linarith
    intro z
    obtain ⟨x, hx, hx', h₁⟩ := hS z.1
    obtain ⟨y, hy, hy', h₂⟩ := hT z.2
    refine ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_, ?_⟩
    · rw [Nat.mul_add]
      exact Nat.add_le_add hx' hy'
    rw [Nat.add_mul]
    exact Nat.add_le_add h₁ h₂

private theorem NetBound.cover (hf : F.NetBound q) (y : Y) (s k w L : ℕ)
    (hu : 2 * w ≤ (s + 1) * L) (hr : q * s ≤ k) :
    ∃ T : Finset Y, (T.card : ℝ) ≤ Real.exp (4 * q + (L : ℝ) / 16) ∧
      ∀ z ∈ F.ball y (2 * w), ∃ x ∈ T, z ∈ F.ball x k := by
  obtain ⟨S, c, hs, hc⟩ := hf.net y s
  let T := S.filter fun x ↦ c x ≤ L
  refine ⟨T, ?_, ?_⟩
  · have h : (T.card : ℝ) * Real.exp (-(L : ℝ) / 16) ≤ Real.exp (4 * q) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (show T ⊆ S from
        Finset.filter_subset _ _)
        (fun _ _ _ ↦ (Real.exp_pos _).le)).trans hs)
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have := (Finset.mem_filter.mp hx).2
      gcongr
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(L : ℝ) / 16))
    rw [← Real.exp_add, show (4 * q + (L : ℝ) / 16) + -(L : ℝ) / 16 = 4 * q by ring]
    exact h
  intro z hz
  obtain ⟨x, hx, hx', hz'⟩ := hc z
  have hL := Nat.le_of_mul_le_mul_left (hx'.trans ((mem_ball.mp hz).trans hu)) s.succ_pos
  exact ⟨x, Finset.mem_filter.mpr ⟨hx,hL⟩, mem_ball.mpr (hz'.trans hr)⟩

private theorem NetBound.scale (hf : F.NetBound q) (w : ℕ) :
    F.Scale w ⌊Real.exp (4 * q + (2 * w : ℝ) / 16)⌋₊ ⌊Real.exp (5 * q)⌋₊ where
  volume y := by
    obtain ⟨T,hT,hc⟩ := hf.cover y 0 0 w (2*w) (by simp) (by simp)
    have hs : F.ball y (2*w) ⊆ T := by
      intro z hz
      obtain ⟨x,hx,hx'⟩ := hc z hz
      have he := depth_eq_zero_iff.mp (show F.depth x z = 0 by
        rw [hf.distance]
        exact Nat.eq_zero_of_le_zero (mem_ball.mp hx'))
      exact he.symm ▸ hx
    push_cast at hT
    exact (Finset.card_le_card hs).trans (Nat.le_floor hT)
  cover y := by
    have hq := hf.dimension
    have hw : 2 * w ≤ (w / q + 1) * (2 * q) := by
      have hl := Nat.lt_mul_div_succ w hq
      rw [mul_left_comm, mul_comm (w / q + 1)]
      exact Nat.mul_le_mul_left _ hl.le
    obtain ⟨T,hT,hc⟩ := hf.cover y (w/q) w w (2*q) hw (Nat.mul_div_le w q)
    refine ⟨T, Nat.le_floor (hT.trans (Real.exp_le_exp.mpr ?_)), hc⟩
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) q)]

private theorem exp_width (w : ℕ) : (w : ℝ) ≤ Real.exp (2 + (w : ℝ) / 8) := by
  have he : 8 ≤ Real.exp 3 := by
    rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have h : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans (by norm_num : (8:ℝ) ≤ 2 * 2 * 2) (by gcongr)
  rw [show 2 + (w : ℝ) / 8 = 3 + ((w : ℝ) / 8 - 1) by ring, Real.exp_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul he
    (Real.add_one_le_exp ((w : ℝ) / 8 - 1)) (by linarith [(Nat.cast_nonneg (α := ℝ) w)])
    (Real.exp_pos _).le)

/-- The weighted estimate gives a threshold only linear in dimension.
In particular the time comparison factor is 15360 q² + 60. -/
theorem NetBound.regular (hf : F.NetBound q) : F.Regular 1 (2*q) (12 * q) := by
  have hq := hf.dimension
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  refine ⟨by decide, by linarith, by omega, fun y z ↦ by simp [hf.distance],
    hf.degree, fun w hw ↦ ⟨_, _, hf.scale w, ?_, ?_⟩⟩
  · have hc := Nat.floor_le (Real.exp_pos (5 * q)).le
    have h₁ : 1 ≤ Real.exp (5 * q) := Real.one_le_exp_iff.mpr (by positivity)
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    calc
      _ ≤ 3 * Real.exp (5 * q) := by linarith only [hc, h₁]
      _ ≤ Real.exp 2 * Real.exp (5 * q) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hc := Nat.floor_le (Real.exp_pos (5 * q)).le
  have h₁ : 1 ≤ Real.exp (5 * q) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : (⌊Real.exp (5 * q)⌋₊ : ℝ) + 1 ≤ Real.exp (1 + 5 * q) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h₂ (Nat.floor_le (Real.exp_pos _).le) (by positivity)
      (Real.exp_pos _).le) (exp_width w) (by positivity) (by positivity)) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

/-- Distance between two vertices of a path. -/
def pathDist (y z : Fin (d + 1)) := (y.val - z.val) + (z.val - y.val)

/-- A path of d bonds and d + 1 sites, with ordinary path distance. -/
def path (d : ℕ) : Fibre (Fin (d + 1)) (Fin d) where
  src i := i.castSucc
  dst i := i.succ
  radius := pathDist
  center y := by simp [pathDist]
  step y i := by simp only [pathDist, Fin.val_succ, Fin.val_castSucc]; omega
  depth := pathDist
  zero y := by simp [pathDist]
  parent y z hn := by
    rcases lt_or_gt_of_ne (show z.val ≠ y.val by exact fun h ↦ hn (Fin.ext h)) with hz | hz
    · refine ⟨⟨z.val, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
      simp only [pathDist, Fin.val_succ]
      omega
    refine ⟨⟨z.val-1, by omega⟩, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
    · simp only [Fin.val_succ]
      omega
    simp only [pathDist, Fin.val_castSucc]
    omega

private theorem path_degree (y : Fin (d + 1)) : ((path d).incident y).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (fun e : Fin d ↦ e.val)
    (t := {y.val - 1, y.val}) ?_ (fun _ _ _ _ he ↦ Fin.ext he)).trans Finset.card_le_two
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  simp only [path, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at he
  change i.val ∈ ({y.val - 1, y.val} : Finset ℕ)
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem geometric (n : ℕ) : ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ) / 16) ≤ 17 := by
  let a := Real.exp (-(1 / 16))
  have he : a ≤ 16 / 17 := by
    unfold a
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 16)]
  have h₁ : 0 < a := Real.exp_pos _
  have h₂ (j : ℕ) : Real.exp (-(j : ℝ) / 16) = a^j := by
    unfold a
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp_rw [h₂]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 - a)
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg h₁.le n]

private theorem path_exp : (34 : ℝ) ≤ Real.exp 4 := by
  rw [show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
  have he : 5 / 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact le_trans (by norm_num : (34:ℝ) ≤ (5 / 2 * (5 / 2)) * (5 / 2 * (5 / 2))) (by gcongr)

/-- Points spaced s + 1 apart on either side of a given site give
the required nets on every finite path. -/
theorem path_netBound (d : ℕ) : (path d).NetBound 1 where
  dimension := Nat.one_pos
  distance _ _ := rfl
  degree := path_degree
  net y s := by
    let S := Finset.univ.filter fun z ↦ (s+1) ∣ pathDist y z
    let c (z : Fin (d + 1)) := pathDist y z / (s+1)
    have hc (z) (hz : z ∈ S) : (s+1) * c z = pathDist y z :=
      Nat.mul_div_cancel' (Finset.mem_filter.mp hz).2
    refine ⟨S, c, ?_, ?_⟩
    · let f (z : Fin (d + 1)) := (decide (y.val ≤ z.val), c z)
      let g (p : Bool × ℕ) := Real.exp (-(p.2 : ℝ) / 16)
      have hinj : Set.InjOn f S := by
        intro x hx z hz he
        have hs : (y.val ≤ x.val) ↔ (y.val ≤ z.val) := by
          simpa [f] using congrArg Prod.fst he
        have hc' : c x = c z := congrArg Prod.snd he
        have hd : pathDist y x = pathDist y z := by rw [← hc x hx, ← hc z hz, hc']
        unfold pathDist at hd
        omega
      have hs : S.image f ⊆ Finset.univ ×ˢ Finset.range (d+1) := by
        intro p hp
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
          ((Nat.div_le_self (pathDist y z) (s+1)).trans_lt (by unfold pathDist; omega))⟩
      change ∑ z ∈ S, g (f z) ≤ _
      rw [← Finset.sum_image hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ ↦ (Real.exp_pos _).le)).trans ?_
      rw [Finset.sum_product, Fintype.sum_bool, Nat.cast_one, mul_one]
      exact (add_le_add (geometric _) (geometric _)).trans (by norm_num; exact path_exp)
    intro z
    let k := (s+1) * c z
    have hk : k ≤ pathDist y z := Nat.mul_div_le _ _
    have hk' : pathDist y z < k + (s+1) := by
      simp only [k, c, ← Nat.mul_succ]
      exact Nat.lt_mul_div_succ _ (by omega)
    have hd : (s+1) ∣ k := dvd_mul_right _ _
    rcases le_total y.val z.val with h | h
    · let x : Fin (d + 1) := ⟨y.val+k, by unfold pathDist at hk; omega⟩
      have he : pathDist y x = k := by simp [pathDist, x]
      have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hd⟩
      refine ⟨x, hx, by rw [hc x hx,he]; exact hk, ?_⟩
      simp only [path, pathDist, x, one_mul]
      unfold pathDist at hk hk'
      omega
    let x : Fin (d + 1) := ⟨y.val-k, by omega⟩
    have he : pathDist y x = k := by
      simp only [pathDist, x]
      unfold pathDist at hk
      omega
    have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hd⟩
    refine ⟨x, hx, by rw [hc x hx,he]; exact hk, ?_⟩
    simp only [path, pathDist, x, one_mul]
    unfold pathDist at hk hk'
    omega

variable {n : ℕ} {h : Y → ℝ} {r : ℝ}

/-- **Quadratic comparison on arbitrary products.** Choose the best
line and implement a perfect broadcast, transfer and exchange there.
The obstruction applies to arbitrary signal protocols between any
two sites of the end columns, even with nonuniform row strengths. -/
theorem NetBound.optimal_transmission_time [Nonempty Y] (hf : F.NetBound q) (n : ℕ)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hp : ∃ y, 0 < h y) :
    let v := F.speed h r
    (∃ y, (F.graph n hh hr).Connects (line n y) 0 n (Real.pi * n / (4 * v))) ∧
    ∀ (z x : Vertex Y n) (t : ℝ), z.1.val = 0 → x.1.val = n →
      (F.graph n hh hr).Sends z x t 1 → n ≤ (15360 * (q : ℝ)^2 + 60) * v * t := by
  have he : factor 1 (2*q) (12*q) = 15360 * (q : ℝ)^2 + 60 := by
    unfold factor
    push_cast
    ring
  rw [← he]
  exact hf.regular.optimal_transmission_time n hh hr hp

/-- Number of sites in a box with transverse side lengths dᵢ + 1
when every side is clipped to length x. Allow real x for interpolation. -/
noncomputable def volume (ds : List ℕ) (x : ℝ) :=
  (ds.map fun d : ℕ ↦ min ((d : ℝ) + 1) x).prod

/-- Geometric estimates inherited by products of paths, including
bounds at the crossover scales of unequal side lengths. -/
structure BoxGrowth (F : Fibre Y E) (ds : List ℕ) : Prop extends F.NetBound ds.length where
  /-- A box of radius w lies in the ball of radius qw. -/
  lower : ∀ y (w : ℕ), volume ds (w + 1 : ℝ) ≤ (F.ball y (ds.length * w)).card
  /-- The ball of radius w lies in a box of side 2w + 1. -/
  upper : ∀ y (w : ℕ), ((F.ball y w).card : ℝ) ≤ volume ds (2 * w + 1 : ℝ)

private theorem path_card (y : Fin (d + 1)) (w : ℕ) :
    min (d+1) (w+1) ≤ ((path d).ball y w).card ∧
      ((path d).ball y w).card ≤ min (d+1) (2*w+1) := by
  let a : Fin (d+1) := ⟨y.val-w, by omega⟩
  let b : Fin (d+1) := ⟨min d (y.val+w), by omega⟩
  have he : (path d).ball y w = Finset.Icc a b := by
    ext z
    rw [mem_ball, Finset.mem_Icc]
    simp only [path, pathDist, Fin.le_def, a, b]
    omega
  rw [he, Fin.card_Icc]
  unfold a b
  dsimp
  omega

/-- The base case of the product bounds. -/
theorem path_boxGrowth (d : ℕ) : (path d).BoxGrowth [d] where
  toNetBound := path_netBound d
  lower y w := by
    simp only [volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil, zero_add, one_mul]
    exact_mod_cast (path_card y w).1
  upper y w := by
    simp only [volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact_mod_cast (path_card y w).2

variable {ds es : List ℕ}

/-- Combine any two rectangular cross-sections, in arbitrary order. -/
theorem BoxGrowth.prod (hf : F.BoxGrowth ds) (hg : G.BoxGrowth es) :
    (F.prod G).BoxGrowth (ds ++ es) where
  toNetBound := by rw [List.length_append]; exact hf.toNetBound.prod hg.toNetBound
  lower y w := by
    have hs : (F.ball y.1 (ds.length*w)) ×ˢ (G.ball y.2 (es.length*w)) ⊆
        (F.prod G).ball y ((ds ++ es).length * w) := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
      rw [mem_ball, List.length_append, Nat.add_mul]
      exact Nat.add_le_add (mem_ball.mp h₁) (mem_ball.mp h₂)
    have hv (d : List ℕ) : 0 ≤ volume d (w + 1 : ℝ) := by
      unfold volume
      exact List.prod_nonneg fun x hx ↦ by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; positivity
    rw [volume, List.map_append, List.prod_append]
    refine (mul_le_mul (hf.lower y.1 w) (hg.lower y.2 w) (hv es) (by positivity)).trans ?_
    rw [← Nat.cast_mul, ← Finset.card_product]
    exact Nat.cast_le.mpr (Finset.card_le_card hs)
  upper y w := by
    have hs : (F.prod G).ball y w ⊆ F.ball y.1 w ×ˢ G.ball y.2 w := by
      intro z hz
      have h : F.radius y.1 z.1 + G.radius y.2 z.2 ≤ w := mem_ball.mp hz
      exact Finset.mem_product.mpr ⟨mem_ball.mpr (by omega), mem_ball.mpr (by omega)⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
    rw [Finset.card_product, Nat.cast_mul, volume, List.map_append, List.prod_append]
    exact mul_le_mul (hf.upper y.1 w) (hg.upper y.2 w) (by positivity)
      ((Nat.cast_nonneg _).trans (hf.upper y.1 w))

/-- Clipped volume is nonnegative at nonnegative scale. -/
theorem volume_nonneg (ds : List ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ volume ds u := by
  exact List.prod_nonneg fun x hx ↦ by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; positivity

/-- At scale one only the center is charged. -/
theorem volume_one (ds : List ℕ) : volume ds 1 = 1 := by
  induction ds with
  | nil => simp [volume]
  | cons d ds ih =>
    change min ((d : ℝ)+1) 1 * volume ds 1 = 1
    rw [ih, min_eq_right (by simp), one_mul]

/-- Clipped volume is monotone in the scale. -/
theorem volume_mono (ds : List ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    volume ds x ≤ volume ds y := by
  induction ds with
  | nil => simp [volume]
  | cons d ds ih =>
    change min ((d : ℝ)+1) x * volume ds x ≤ min ((d : ℝ)+1) y * volume ds y
    have hy := hx.trans hxy
    exact mul_le_mul (min_le_min_left _ hxy) ih (volume_nonneg _ hx) (by positivity)

/-- Rescaling the accessible radius by c costs at most c to the
number of factors, including through all clipping crossovers. -/
theorem volume_scale (ds : List ℕ) {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 1 ≤ c) (h : y ≤ c * x) :
    volume ds y ≤ c ^ ds.length * volume ds x := by
  have hc' := zero_le_one.trans hc
  induction ds with
  | nil => simp [volume]
  | cons d ds ih =>
    have hm : min ((d : ℝ)+1) y ≤ c * min ((d : ℝ)+1) x := by
      rcases le_total ((d : ℝ)+1) x with h'|h'
      · rw [min_eq_left h']
        exact (min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) hc)
      rw [min_eq_right h']
      exact (min_le_right _ _).trans h
    change min ((d : ℝ)+1) y * volume ds y ≤ c ^ (ds.length + 1) *
      (min ((d : ℝ)+1) x * volume ds x)
    exact (mul_le_mul hm ih (volume_nonneg _ hy) (by positivity)).trans_eq (by
      rw [pow_succ]; ring)

private theorem volume_continuous (ds : List ℕ) : Continuous (volume ds) := by
  induction ds with
  | nil => exact continuous_const (X := ℝ) (y := (1:ℝ))
  | cons d ds ih =>
    change Continuous (fun x ↦ min ((d : ℝ)+1) x * volume ds x)
    exact (continuous_const.min continuous_id).mul ih

/-- At speed u one longitudinal step allows a transverse distance r/u.
The effective row count clips each side of the box to this length,
with at least one row retained. -/
def Balanced (ds : List ℕ) (h r u : ℝ) : Prop :=
  h ≤ u ∧ u = h * volume ds (max 1 (r/u))

variable {j u : ℝ}

private theorem volume_anti (ds : List ℕ) (hj : 0 < j) (hr : 0 < r) {x y : ℝ}
    (hx : j ≤ x) (hxy : x ≤ y) :
    j * volume ds (max 1 (r/y)) ≤ j * volume ds (max 1 (r/x)) :=
  mul_le_mul_of_nonneg_left (volume_mono ds (by positivity)
    (max_le_max_left _ (div_le_div_of_nonneg_left hr.le (hj.trans_le hx) hxy))) hj.le

/-- The balance equation specifies a unique rate for arbitrary finite
side lengths, without searching over lattice sites or preparation depths. -/
theorem existsUnique_balanced (ds : List ℕ) (hj : 0 < j) (hr : 0 < r) :
    ∃! u, Balanced ds j r u := by
  let a := j * volume ds (max 1 (r/j))
  have hja : j ≤ a := by
    have ht := volume_mono ds (by norm_num : (0:ℝ) ≤ 1) (le_max_left 1 (r/j))
    rw [volume_one] at ht
    exact le_mul_of_one_le_right hj.le ht
  let f (x : ℝ) := x - j * volume ds (max 1 (r/x))
  have hf : ContinuousOn f (Icc j a) := by
    refine continuousOn_id.sub (continuousOn_const.mul
      ((volume_continuous ds).comp_continuousOn ?_))
    exact (continuous_const.max continuous_id).comp_continuousOn
      (continuousOn_const.div continuousOn_id
      fun _ hx ↦ (hj.trans_le hx.1).ne')
  have hl : 0 ∈ Icc (f j) (f a) :=
    ⟨sub_nonpos.mpr hja, sub_nonneg.mpr (volume_anti ds hj hr le_rfl hja)⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hja hf hl
  have h' : u = j * volume ds (max 1 (r/u)) := sub_eq_zero.mp he
  refine ⟨u, ⟨hu.1,h'⟩, fun v hv ↦ ?_⟩
  rcases le_total u v with huv | hvu
  · exact le_antisymm (hv.2.le.trans ((volume_anti ds hj hr hu.1 huv).trans_eq h'.symm)) huv
  exact le_antisymm hvu (h'.le.trans ((volume_anti ds hj hr hv.1 hvu).trans_eq hv.2.symm))

variable [Nonempty Y]

omit [Nonempty Y] in
private theorem mass_const {q : ℕ} (hf : F.NetBound q) (y : Y) (k : ℕ) :
    F.mass (fun _ ↦ j) y k = j * (F.ball y k).card := by
  simp [mass, ball, hf.distance, nsmul_eq_mul, mul_comm]

omit [Nonempty Y] in
private theorem BoxGrowth.mass_lower (hf : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) (y : Y) :
    ∃ k : ℕ, u ≤ F.mass (fun _ ↦ j) y k ∧ (k : ℝ) * u ≤ ds.length * r := by
  let a := max 1 (r/u)
  let w := ⌈a⌉₊ - 1
  have hu := hj.trans_le hb.1
  have h₁ : a ≤ (w + 1 : ℝ) := by
    apply le_trans (Nat.le_ceil _)
    exact_mod_cast (show ⌈a⌉₊ ≤ w + 1 by omega)
  have hw : (w : ℝ) < a := by
    have ha : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact Nat.lt_ceil.mp (show w < ⌈a⌉₊ by have := Nat.ceil_pos.mpr ha; omega)
  refine ⟨ds.length*w, ?_, ?_⟩
  · rw [mass_const hf.toNetBound]
    exact hb.2.le.trans (mul_le_mul_of_nonneg_left
      ((volume_mono ds (by positivity : 0 ≤ a) h₁).trans (hf.lower y w)) hj.le)
  have h₂ : (w : ℝ) * u ≤ r := by
    rcases lt_or_ge 1 (r/u) with h | h
    · rw [show a = r/u from max_eq_right h.le] at hw
      exact ((lt_div_iff₀ hu).mp hw).le
    rw [show a = 1 from max_eq_left h] at hw
    have hw' : w < 1 := by exact_mod_cast hw
    rw [show w = 0 by omega, Nat.cast_zero, zero_mul]
    exact hr.le
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)

omit [Nonempty Y] in
private theorem BoxGrowth.exists_score (hf : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) (y : Y) :
    ∃ k, 0 < F.mass (fun _ ↦ j) y k ∧
      u ≤ (2 * ds.length + 1 : ℝ) * F.score (fun _ ↦ j) r y k := by
  obtain ⟨k, h₁, h₂⟩ := hf.mass_lower hj hr hb y
  have hm := (hj.trans_le hb.1).trans_le h₁
  refine ⟨k, hm, ?_⟩
  rw [score, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ hr.le, mul_le_mul_of_nonneg_right h₂ hm.le]

/-- The balanced rate is attainable up to a linear factor in the
number of transverse dimensions, even for unequal side lengths. -/
theorem BoxGrowth.balance_le (hf : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) :
    u ≤ (2 * ds.length + 1 : ℝ) * F.speed (fun _ ↦ j) r := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨k, _, he⟩ := hf.exists_score hj hr hb y
  exact he.trans (mul_le_mul_of_nonneg_left (F.score_le_speed (fun _ ↦ hj.le) hr y k)
    (by positivity))

/-- A ball of depth k cannot beat either its own longitudinal strength
or the cost of preparation. These bounds meet at the balanced scale. -/
theorem BoxGrowth.speed_le (hf : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) :
    F.speed (fun _ ↦ j) r ≤ 3 / 2 * u := by
  obtain ⟨y,k,he⟩ := F.speed_eq_score (fun _ ↦ j) r
  have hu := hj.trans_le hb.1
  let m := F.mass (fun _ ↦ j) y k
  have hm : 0 ≤ m := by unfold m; rw [mass_const hf.toNetBound]; positivity
  have hs : F.speed (fun _ ↦ j) r * (r + 2 * k * m) = m * r := by
    rw [he, score]
    exact div_mul_cancel₀ _ (by positivity : 0 < r + 2 * k * m).ne'
  have hn : 0 ≤ F.speed (fun _ ↦ j) r := hj.le.trans (F.weight_le_speed (fun _ ↦ hj.le) hr y)
  by_cases h : (2 * k + 1 : ℝ) ≤ max 1 (r/u)
  · have hl : m ≤ u := by
      unfold m
      rw [mass_const hf.toNetBound]
      exact (mul_le_mul_of_nonneg_left
        ((hf.upper y k).trans (volume_mono ds (by positivity) h)) hj.le).trans_eq hb.2.symm
    have hv : F.speed (fun _ ↦ j) r ≤ m := by
      apply le_of_mul_le_mul_right _ hr
      rw [← hs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    linarith
  have hk : 0 < k := by
    by_contra! hk'
    simp [Nat.eq_zero_of_le_zero hk'] at h
  have h := (not_le.mp h).le
  have h₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h₂ : r ≤ 3 * k * u := (div_le_iff₀ hu).mp
    ((le_max_right _ _).trans (h.trans (by linarith)))
  rcases hm.eq_or_lt with hm | hm
  · rw [← hm, mul_zero, add_zero, zero_mul] at hs
    rw [(mul_eq_zero.mp hs).resolve_right hr.ne']
    positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * k * m)
  linarith only [hs, mul_le_mul_of_nonneg_right h₂ hm.le, mul_nonneg hn hr.le]

omit [Nonempty Y] in
/-- The same speed scale works on every designated line, including
at corners. No choice of endpoint based on the control is needed. -/
theorem BoxGrowth.connects_segment (hf : F.BoxGrowth ds) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) (y : Y) :
    ∃ T, T * u ≤ (2 * ds.length + 1 : ℝ) * Real.pi * ↑(b - a) / 4 ∧
      (F.graph n (fun _ ↦ hj.le) hr).Connects (line n y) a b T := by
  obtain ⟨k, hm, he⟩ := hf.exists_score hj hr hb y
  refine ⟨_, ?_, F.connects_segment hab hbn (fun _ ↦ hj.le) hr y k hm⟩
  have hs : 0 < F.score (fun _ ↦ j) r y k := by unfold score; positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ Real.pi * (↑(b - a) : ℝ) by positivity)]

omit [Nonempty Y] in
/-- A connection between the two boundary columns. -/
theorem BoxGrowth.connects (hf : F.BoxGrowth ds) (n : ℕ) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) (y : Y) :
    ∃ T, T * u ≤ (2 * ds.length + 1 : ℝ) * Real.pi * n / 4 ∧
      (F.graph n (fun _ ↦ hj.le) hr).Connects (line n y) 0 n T := by
  simpa using hf.connects_segment (Nat.zero_le n) (le_refl n) hj hr hb y

/-- All single-site signals in the box obey the same longitudinal
speed scale, for arbitrary time dependence of the control. -/
theorem BoxGrowth.sends_le (hf : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r u) {z x : Vertex Y n} {t bias : ℝ}
    (hs : (F.graph n (fun _ ↦ hj.le) hr).Sends z x t bias) :
    bias ≤ Real.exp ((23040 * (ds.length : ℝ)^2 + 90) * u * t -
      (x.1.val - (z.1.val : ℝ))) := by
  have hp : ∃ _ : Y, 0 < j := ⟨z.2,hj⟩
  refine (hf.regular.sends_le (fun _ ↦ hj.le) hr hp hs).trans ?_
  obtain ⟨ht, _⟩ := hs.exists_comm
  gcongr Real.exp (?_ * t - _)
  have he := mul_le_mul_of_nonneg_left (hf.speed_le hj hr hb)
    (show 0 ≤ 15360 * (ds.length : ℝ)^2 + 60 by positivity)
  unfold factor
  push_cast
  linarith only [he]

/-- The common-width case has a closed formula, including the
thin-cylinder crossover and slow transverse motion. -/
noncomputable def cubeRate (q d : ℕ) (j r : ℝ) :=
  min (j * (d + 1 : ℝ)^q) (max j ((j * r^q) ^ ((q + 1 : ℝ)⁻¹)))

private theorem balanced_eq_cubeRate (hb : Balanced (List.replicate q d) j r u)
    (hj : 0 < j) (hr : 0 < r) : u = cubeRate q d j r := by
  have hu := hj.trans_le hb.1
  let z := (j * r^q) ^ ((q + 1 : ℝ)⁻¹)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ^ (q+1) = j * r^q := by
    simpa [z] using Real.rpow_inv_natCast_pow (show 0 ≤ j * r^q by positivity)
      (Nat.succ_ne_zero q)
  have hu' := hb.2
  rw [volume, List.map_replicate, List.prod_replicate] at hu'
  have hv : u ≤ j * (d + 1 : ℝ)^q := hu'.le.trans (by gcongr; exact min_le_left _ _)
  change u = min _ (max j z)
  rcases le_total (r/u) 1 with h₁ | h₁
  · rw [max_eq_left h₁, min_eq_right (by simp), one_pow, mul_one] at hu'
    have h₂ : z ≤ u := by
      rw [← pow_le_pow_iff_left₀ hz.le hu.le (Nat.succ_ne_zero q), hz', pow_succ, mul_comm _ u]
      have hr' := (div_le_one hu).mp h₁
      gcongr
      exact hb.1
    rw [max_eq_left (h₂.trans hu'.le), min_eq_right (hu'.ge.trans hv), hu']
  rw [max_eq_right h₁] at hu'
  rcases le_total (d + 1 : ℝ) (r/u) with h₂ | h₂
  · rw [min_eq_left h₂] at hu'
    have h₃ : u ≤ z := by
      rw [← pow_le_pow_iff_left₀ hu.le hz.le (Nat.succ_ne_zero q), hz', pow_succ, mul_comm _ u]
      have he := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hu).mp h₂) q
      rw [mul_pow] at he
      calc
        _ = j * ((d + 1 : ℝ)^q * u^q) := by rw [← mul_assoc, ← hu']
        _ ≤ _ := mul_le_mul_of_nonneg_left he hj.le
    rw [min_eq_left (hu'.ge.trans (h₃.trans (le_max_right _ _)))]
    exact hu'
  rw [min_eq_right h₂, div_pow, ← mul_div_assoc, eq_div_iff (by positivity)] at hu'
  have h₃ : u = z := by
    apply le_antisymm
    · rw [← pow_le_pow_iff_left₀ hu.le hz.le (Nat.succ_ne_zero q), hz', pow_succ, mul_comm _ u, hu']
    rw [← pow_le_pow_iff_left₀ hz.le hu.le (Nat.succ_ne_zero q), hz', pow_succ, mul_comm _ u, hu']
  rw [← h₃, max_eq_right hb.1, min_eq_right hv]

/-- For q transverse axes each of length d+1 and strictly positive
strengths, the speed scale is the minimum of total cut capacity and
the larger of j and the (q+1)-st root of j·r^q. -/
theorem balanced_cubeRate (q d : ℕ) (hj : 0 < j) (hr : 0 < r) :
    Balanced (List.replicate q d) j r (cubeRate q d j r) := by
  obtain ⟨u, hu, _⟩ := existsUnique_balanced (List.replicate q d) hj hr
  rwa [← balanced_eq_cubeRate hu hj hr]

/-- Sites of the transverse box with side lengths d+1 followed by
one more side of length e+1 for each e in ds. -/
def BoxSite : ℕ → List ℕ → Type
  | d, [] => Fin (d+1)
  | d, e :: es => Fin (d+1) × BoxSite e es

/-- Edges of the same box, changing one coordinate by one step. -/
def BoxEdge : ℕ → List ℕ → Type
  | d, [] => Fin d
  | d, e :: es => (Fin d × BoxSite e es) ⊕ (Fin (d+1) × BoxEdge e es)

instance boxSiteFintype : ∀ {d ds}, Fintype (BoxSite d ds)
  | _, [] => inferInstanceAs (Fintype (Fin _))
  | _, e :: es =>
    letI := @boxSiteFintype e es
    inferInstanceAs (Fintype (_ × _))

instance boxSiteDecidableEq : ∀ {d ds}, DecidableEq (BoxSite d ds)
  | _, [] => inferInstanceAs (DecidableEq (Fin _))
  | _, e :: es =>
    letI := @boxSiteDecidableEq e es
    inferInstanceAs (DecidableEq (_ × _))

instance boxSiteNonempty : ∀ {d ds}, Nonempty (BoxSite d ds)
  | _, [] => inferInstanceAs (Nonempty (Fin (_+1)))
  | _, e :: es =>
    letI := @boxSiteNonempty e es
    inferInstanceAs (Nonempty (_ × _))

instance boxEdgeFintype : ∀ {d ds}, Fintype (BoxEdge d ds)
  | _, [] => inferInstanceAs (Fintype (Fin _))
  | _, e :: es =>
    letI := @boxEdgeFintype e es
    inferInstanceAs (Fintype ((_ × _) ⊕ (_ × _)))

/-- The canonical product of one or more finite paths. -/
def box : ∀ d ds, Fibre (BoxSite d ds) (BoxEdge d ds)
  | d, [] => path d
  | d, e :: es => (path d).prod (box e es)

/-- The geometric comparison applies to boxes in every positive
transverse dimension, with no restriction on side lengths. -/
theorem box_growth : ∀ d ds, (box d ds).BoxGrowth (d :: ds)
  | d, [] => path_boxGrowth d
  | d, e :: es => (path_boxGrowth d).prod (box_growth e es)

/-- **Anisotropic boxes in arbitrary dimension.** For q transverse
paths with d+1 sites and common positive budgets j horizontally
and r transversely, use the closed rate u of cubeRate. Every line
supports the protocol. Even a single perfect bit between arbitrary
sites in the two end columns requires time Ω(n/u) at fixed q. -/
theorem cube_transmission_time (hq : 0 < q) (d n : ℕ) (hj : 0 < j) (hr : 0 < r) :
    let ds := List.replicate (q-1) d
    let G := (box d ds).graph n (fun _ ↦ hj.le) hr
    let u := cubeRate q d j r
    (∀ y, ∃ T, T * u ≤ (2 * q + 1 : ℝ) * Real.pi * n / 4 ∧
      G.Connects (line n y) 0 n T) ∧
    ∀ (z x : Vertex (BoxSite d ds) n) (t : ℝ), z.1.val = 0 → x.1.val = n →
      G.Sends z x t 1 → n ≤ (23040 * (q : ℝ)^2 + 90) * u * t := by
  let ds := List.replicate (q-1) d
  have he : d :: ds = List.replicate q d := by
    conv_rhs => rw [show q = (q-1)+1 by omega, List.replicate_succ]
  have hg := box_growth d ds
  rw [he] at hg
  have hb := balanced_cubeRate q d hj hr
  refine ⟨fun y ↦ ?_, fun z x t hz hx hs ↦ ?_⟩
  · simpa only [List.length_replicate] using hg.connects n hj hr hb y
  have ht := hg.sends_le hj hr hb hs
  rw [hz, hx, Nat.cast_zero, sub_zero, List.length_replicate] at ht
  exact sub_nonneg.mp (Real.one_le_exp_iff.mp ht)

end Fibre

end ManyBody.WeakLink
