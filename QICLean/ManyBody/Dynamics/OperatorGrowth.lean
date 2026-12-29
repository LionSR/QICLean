/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OperatorWeight
public import QICLean.ManyBody.Dynamics.BoxVelocity

/-!
# Growth of a local operator on finite graphs

The coefficient gained by a simultaneous pulse depends only on the
number of sites visited and the angle of rotation. At each length
scale, propagate from a sparse set of seeds chosen at twice that scale.
This makes it possible to fill a prescribed number of sites, in any
finite graph with a uniform lower bound on the size of metric balls.

* `Realized.spreads` needs no upper growth or degree assumption.
* `BoxGrowth.spreads` specializes it to cubes with D ≥ 2, giving a word
  on n sites of amplitude at least exp(-O(n / r^(D-1))) in time O(r/j).

Compare McDonough, Yin, Lucas and Zhang, arXiv:2502.02652, §6, for
upper bounds by sums of operators of bounded weight.
-/

@[expose] public section

namespace ManyBody.WeakLink
namespace Fibre

variable {V I E : Type*} [DecidableEq V] {F : Fibre V I} {G : LayeredGraph V E}
  {x y z : V} {n k r R D C : ℕ} {j t a p : ℝ}

/-- The graph has a spanning set of edges of strength at least j,
with the distance on that subgraph given by F.radius. -/
structure Realized (F : Fibre V I) (G : LayeredGraph V E) (j : ℝ) : Prop where
  /-- The depth and the radius are both the path distance. -/
  distance : ∀ x y, F.depth x y = F.radius x y
  /-- Each edge is available at strength j. -/
  edge : ∀ i, ∃ e, G.pair e = {F.src i,F.dst i} ∧ j ≤ G.weight e

private theorem Realized.parent (h : F.Realized G j) (hne : y ≠ x) :
    ∃ z, F.radius x z < F.radius x y ∧ (∀ u, F.radius u z ≤ F.radius u y + 1 ∧
      F.radius u y ≤ F.radius u z + 1) ∧ ∃ e, G.pair e = {z,y} ∧ j ≤ G.weight e := by
  obtain ⟨i,hi⟩ := F.parent x y hne
  obtain ⟨e,he,hj⟩ := h.edge i
  rcases hi with ⟨rfl,hd⟩ | ⟨rfl,hd⟩
  · rw [h.distance,h.distance] at hd
    exact ⟨_,hd,fun u ↦ (F.step u i).symm,e,he.trans (Finset.pair_comm _ _),hj⟩
  rw [h.distance,h.distance] at hd
  exact ⟨_,hd,fun u ↦ F.step u i,e,he,hj⟩

private theorem Realized.via (h : F.Realized G j) (x y z : V) :
    F.radius x y ≤ F.radius x z + F.radius y z := by
  induction z using WellFounded.induction (measure (F.radius y)).wf with
  | h z ih =>
    by_cases he : z = y
    · simp [he]
    obtain ⟨v,hv,hm,_⟩ := h.parent he
    have hj := ih v hv
    have hk := (hm x).1
    omega

private theorem Realized.symm (h : F.Realized G j) (x y : V) :
    F.radius x y = F.radius y x := by
  have a := h.via x y x
  have b := h.via y x y
  rw [F.center] at a b
  omega

private theorem Realized.tri (h : F.Realized G j) (x y z : V) :
    F.radius x z ≤ F.radius x y + F.radius y z := by
  rw [h.symm y z]
  exact h.via x z y

private theorem Realized.move (h : F.Realized G j) (x y : V) (k : ℕ) :
    ∃ z, F.radius x z ≤ F.radius x y - k ∧ F.radius y z ≤ k := by
  induction k generalizing y with
  | zero => exact ⟨y,le_rfl,(F.center _).le⟩
  | succ k ih =>
    by_cases he : y = x
    · exact ⟨x,by simp [F.center],by simp [he,F.center]⟩
    obtain ⟨v,hv,hm,_⟩ := h.parent he
    obtain ⟨z,hz,hd⟩ := ih v
    have hu := h.tri y v z
    have ht := (hm y).1
    rw [F.center] at ht
    exact ⟨z,by omega,by omega⟩

private theorem Realized.route (h : F.Realized G j) (hk : F.radius x y ≤ k) :
    ∃ w : ℕ → V, w 0 = x ∧ w k = y ∧ ∀ l < k, w l = w (l+1) ∨
      ∃ e, G.pair e = {w l,w (l+1)} ∧ j ≤ G.weight e := by
  induction k generalizing y with
  | zero =>
    have he : y = x := depth_eq_zero_iff.mp (by rw [h.distance]; omega)
    exact ⟨fun _ ↦ y,he,rfl,by simp⟩
  | succ k ih =>
    by_cases he : y = x
    · exact ⟨fun _ ↦ y,he,rfl,fun _ _ ↦ .inl rfl⟩
    obtain ⟨z,hz,_,he⟩ := h.parent he
    obtain ⟨w,hw,hw',hr⟩ := ih (y:=z) (by omega)
    refine ⟨fun l ↦ if l ≤ k then w l else y,by simp [hw],by simp,?_⟩
    intro l hl
    by_cases he' : l = k
    · subst l
      simpa [hw'] using Or.inr (a := z = y) he
    simpa [show l ≤ k by omega,show l+1 ≤ k by omega] using hr l (by omega)

variable [Fintype V] {S T : Finset V}

/-- A uniform lower bound on the volume of each proper ball.
There is no constraint on a ball covering the entire space. -/
def LowerGrowth (F : Fibre V I) (D C : ℕ) : Prop :=
  0 < C ∧ ∀ x r, F.ball x r ≠ Finset.univ → (r + 1) ^ D ≤ C * (F.ball x r).card

private structure Nearest (F : Fibre V I) (x : V) (R : ℕ) (S : Finset V) : Prop where
  root : x ∈ S
  inner : ∀ y, F.radius x y < R → y ∈ S
  outer : S ⊆ F.ball x R
  far : ∃ y, R ≤ F.radius x y

private theorem Realized.nearest (h : F.Realized G j) (x : V)
    (hn : 0 < n) (hn' : n ≤ Fintype.card V) :
    ∃ R S, Nearest F x R S ∧ S.card = n := by
  classical
  have hV : ∃ r, n ≤ (F.ball x r).card := by
    have he : F.ball x (Finset.univ.sup (F.radius x)) = Finset.univ :=
      Finset.eq_univ_of_forall fun y ↦ mem_ball.mpr (Finset.le_sup (Finset.mem_univ y))
    exact ⟨_,he.symm ▸ (show n ≤ Finset.univ.card by simpa using hn')⟩
  let R := Nat.find hV
  have hr : n ≤ (F.ball x R).card := Nat.find_spec hV
  by_cases he : R = 0
  · have hu : F.ball x 0 = {x} := by
      ext y
      rw [mem_ball, Nat.le_zero, ← h.distance, depth_eq_zero_iff, Finset.mem_singleton]
    rw [he,hu,Finset.card_singleton] at hr
    exact ⟨0,{x},⟨by simp,by simp,hu.ge,⟨x,Nat.zero_le _⟩⟩,by simp; omega⟩
  have hm : (F.ball x (R-1)).card < n := Nat.lt_of_not_ge (Nat.find_min hV
    (show R - 1 < R by omega))
  have ht : F.ball x (R-1) ⊆ F.ball x R :=
    fun y hy ↦ mem_ball.mpr ((mem_ball.mp hy).trans (Nat.sub_le _ _))
  obtain ⟨S,ha,hb,hc⟩ := Finset.exists_subsuperset_card_eq ht hm.le hr
  refine ⟨R,S,⟨ha (mem_ball.mpr (by simp [F.center])),?_,hb,?_⟩,hc⟩
  · exact fun y hy ↦ ha (mem_ball.mpr (by omega))
  by_contra! hf
  have hu : F.ball x (R-1) = Finset.univ :=
    Finset.eq_univ_of_forall fun y ↦ mem_ball.mpr (by have := hf y; omega)
  rw [hu,Finset.card_univ] at hm
  omega

omit [Fintype V] in
private theorem Realized.packing (h : F.Realized G j) (S : Finset V) (r : ℕ) :
    ∃ A ⊆ S, (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r ≤ F.radius u v) ∧
      ∀ y ∈ S, ∃ u ∈ A, F.radius u y < r ∨ y = u := by
  classical
  let sep (A : Finset V) := ∀ u ∈ A, ∀ v ∈ A, u ≠ v → r ≤ F.radius u v
  let B := S.powerset.filter sep
  have hb : B.Nonempty := ⟨∅,by simp [B,sep]⟩
  obtain ⟨A,ha,hmax⟩ := B.exists_max_image Finset.card hb
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ha
  have ht := Finset.mem_powerset.mp hs
  refine ⟨A,ht,hp,?_⟩
  intro y hy
  by_contra! hh
  have hno : y ∉ A := fun he ↦ (hh y he).2 rfl
  have hi : insert y A ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy ht),?_⟩
    intro u hu v hv hn
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hn rfl).elim
    · rw [h.symm]
      exact (hh v hv').1
    · exact (hh u hu').1
    exact hp u hu' v hv' hn
  have hq := hmax _ hi
  rw [Finset.card_insert_of_notMem hno] at hq
  omega

private theorem Realized.patch (h : F.Realized G j) (hg : F.LowerGrowth D C)
    (hs : Nearest F x R S) (hy : y ∈ S) (hr : 0 < r) (hr' : r ≤ R) :
    ∃ P : Finset V, P ⊆ S ∧ (∀ v ∈ P, 2 * F.radius y v < r) ∧
      r ^ D ≤ 6 ^ D * C * P.card := by
  by_cases ht : r ≤ 6
  · refine ⟨{y},Finset.singleton_subset_iff.mpr hy,by simp [F.center,hr],?_⟩
    rw [Finset.card_singleton,mul_one]
    exact (Nat.pow_le_pow_left ht D).trans (Nat.le_mul_of_pos_right _ hg.1)
  let b := (r-3) / 4
  have hb : 2*(b+1+b) < r := by unfold b; omega
  have hrb : r ≤ 6 * (b+1) := by unfold b; omega
  obtain ⟨z,hz,hd⟩ := h.move x y (b+1)
  have ha (v : V) (hv : v ∈ F.ball z b) : F.radius x v < R := by
    have h₀ := mem_ball.mp (hs.outer hy)
    have h₁ := mem_ball.mp hv
    have h₂ := h.tri x z v
    omega
  have hu : F.ball z b ≠ Finset.univ := by
    obtain ⟨u,hu⟩ := hs.far
    exact fun he ↦ hu.not_gt (ha u (he.symm ▸ Finset.mem_univ _))
  refine ⟨F.ball z b,fun v hv ↦ hs.inner v (ha v hv),?_,?_⟩
  · intro v hv
    have h₀ := mem_ball.mp hv
    have h₁ := h.tri y z v
    omega
  refine (Nat.pow_le_pow_left hrb D).trans ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (hg.2 z b hu)

private theorem Realized.cover (h : F.Realized G j) (hg : F.LowerGrowth D C)
    (hs : Nearest F x R S) (hr : 0 < r) (hr' : r ≤ R) :
    ∃ A ⊆ S, (∀ y ∈ S, ∃ u ∈ A, F.radius u y < r) ∧
      A.card * r ^ D ≤ 6 ^ D * C * S.card := by
  classical
  obtain ⟨A,hs',ha,hc⟩ := h.packing S r
  refine ⟨A,hs',?_,?_⟩
  · intro y hy
    obtain ⟨u,hu,hd⟩ := hc y hy
    exact ⟨u,hu,hd.elim id (fun he ↦ by simp [he,F.center,hr])⟩
  choose! P hp hd hm using fun y hy ↦ h.patch hg hs (hs' (x:=y) hy) hr hr'
  have hdis : (A : Set V).PairwiseDisjoint P := by
    rw [Finset.pairwiseDisjoint_iff]
    rintro u hu v hv ⟨z,hz⟩
    obtain ⟨hu',hv'⟩ := Finset.mem_inter.mp hz
    by_contra hn
    have h₁ := ha u hu v hv hn
    have h₂ := hd u hu z hu'
    have h₃ := hd v hv z hv'
    have h₄ := h.via u v z
    omega
  have hsub : A.biUnion P ⊆ S := by
    intro v hv
    obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp hv
    exact hp u hu he
  calc
    _ = ∑ _u ∈ A, r ^ D := by simp
    _ ≤ ∑ u ∈ A, 6 ^ D * C * (P u).card := Finset.sum_le_sum hm
    _ = 6 ^ D * C * (A.biUnion P).card := by rw [← Finset.mul_sum,Finset.card_biUnion hdis]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

private theorem budget_half (M r D : ℕ) (hr : 0 < r) (hD : 2 ≤ D) :
    2 * (M / (2*r) ^ (D-1)) ≤ M / r ^ (D-1) := by
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm 2, mul_assoc]
  refine le_trans ?_ (Nat.div_mul_le_self M ((2*r) ^ (D-1)))
  refine Nat.mul_le_mul_left _ ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

private theorem budget_sites (M r D : ℕ) (hr : 0 < r) (hD : 2 ≤ D) {l : ℕ}
    (h : l * r ^ D ≤ M) : 2 * r * l ≤ 2 * (M / r ^ (D-1)) := by
  rw [mul_assoc, mul_comm r l]
  apply Nat.mul_le_mul_left
  rw [Nat.le_div_iff_mul_le (by positivity), mul_assoc,← pow_succ', Nat.sub_add_cancel (by omega)]
  exact h

private theorem cover_gain (hp : 0 ≤ p) (h₁ : p ≤ 1) {m M l : ℕ}
    (hm : 2 * m ≤ M) (hl : l ≤ 2 * M) :
    (p/4) ^ (4*M) ≤ (p/4/4) ^ (4*m) * p ^ l := by
  calc
    _ = (p/4/4) ^ (2*M) * p ^ (2*M) := by
      rw [← mul_pow,show p/4/4*p = (p/4)^2 by ring, ← pow_mul]
      ring_nf
    _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one (by positivity) (by linarith) (by omega))
      (pow_le_pow_of_le_one hp h₁ hl) (by positivity) (by positivity)

variable [Fintype E]

private theorem Realized.spread_paths (h : F.Realized G j) (hj : 0 < j)
    (hp : 0 ≤ p) (h₁ : p ≤ 1) (ha : 0 ≤ a) (hs : G.Spreads x S t a)
    (ht : ∀ v ∈ T, ∃ u ∈ S, F.radius u v ≤ k) :
    G.Spreads x T (t + k * (Real.pi / (4 * j) * p)) (a * p ^ (k * T.card)) := by
  classical
  have : Nonempty V := ⟨x⟩
  choose! u hu hd using ht
  choose! w hw hw' hr using fun v hv ↦ h.route (hd v hv)
  exact hs.walks T w ha hj hp h₁ (fun v hv ↦ by rw [hw v hv]; exact hu v hv) hr
    fun v hv ↦ ⟨v,hv,k,le_rfl,(hw' v hv).symm⟩

private theorem Realized.seeds (h : F.Realized G j) (hg : F.LowerGrowth D C)
    (hs : Nearest F x R S) (hD : 2 ≤ D) (hj : 0 < j) {r : ℕ} (hr : 0 < r)
    {p : ℝ} (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    ∃ A, (∀ y ∈ S, ∃ u ∈ A, F.radius u y < r) ∧
      G.Spreads x A (Real.pi * (r * p) / j)
        ((p/4) ^ (4 * (6 ^ D * C * S.card / r ^ (D-1)))) := by
  by_cases he : R < r
  · refine ⟨{x},fun y hy ↦ ⟨x,Finset.mem_singleton_self _,
      (mem_ball.mp (hs.outer hy)).trans_lt he⟩,?_⟩
    exact (LayeredGraph.spreads_root G x).mono (Finset.Subset.refl _) (by positivity)
      (pow_le_one₀ (by positivity) (by linarith))
  obtain ⟨A,hs',ha,hc⟩ := h.cover hg hs hr (le_of_not_gt he)
  obtain ⟨B,hb,hc'⟩ := Realized.seeds h hg hs hD hj (by positivity : 0 < 2 * r)
    (by positivity : 0 ≤ p/4) (by linarith)
  have ht (y : V) (hy : y ∈ A) : ∃ u ∈ B, F.radius u y ≤ 2*r := by
    obtain ⟨u,hu,hd⟩ := hb y (hs' hy)
    exact ⟨u,hu,hd.le⟩
  have he' := h.spread_paths hj hp h₁ (by positivity) hc' ht
  refine ⟨A,ha,he'.mono (Finset.Subset.refl _) (le_of_eq ?_)
    (cover_gain hp h₁ (budget_half _ _ _ hr hD) (budget_sites _ _ _ hr hD hc))⟩
  push_cast
  ring
termination_by R + 1 - r
decreasing_by omega

/-- Fill n sites around any output, for any n up to the total size.
For p = 1 the logarithmic loss is O(n / r^(D-1)) in time O(r/j).
At r = 1 the time can instead be arbitrarily short. -/
theorem Realized.spreads (h : F.Realized G j) (hg : F.LowerGrowth D C)
    (hD : 2 ≤ D) (hj : 0 < j) (x : V) (hn : 0 < n) (hn' : n ≤ Fintype.card V)
    (hr : 0 < r) (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    ∃ S : Finset V, S.card = n ∧ G.Spreads x S (Real.pi * (r * p + (r - 1 : ℝ) / 4) / j)
      ((p / 4) ^ (4 * (6 ^ D * C * n / r ^ (D-1)))) := by
  obtain ⟨R,S,hs,hc⟩ := h.nearest x hn hn'
  obtain ⟨A,ha,hs'⟩ := h.seeds hg hs hD hj hr hp h₁
  have ht (v : V) (hv : v ∈ S) : ∃ u ∈ A, F.radius u v ≤ r-1 := by
    obtain ⟨u,hu,hd⟩ := ha v hv
    exact ⟨u,hu,by omega⟩
  have hd := h.spread_paths hj zero_le_one le_rfl (by positivity) hs' ht
  simp only [one_pow,mul_one,hc] at hd
  refine ⟨S,hc,hd.mono (Finset.Subset.refl _) (le_of_eq ?_) le_rfl⟩
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  ring

variable [Fintype I] {d : ℕ}

omit [Fintype E] in
/-- A cube has the required lower growth at all scales, including at
its boundary. Its side length does not enter the growth constant. -/
theorem BoxGrowth.lowerGrowth (h : F.BoxGrowth (List.replicate D d)) :
    F.LowerGrowth D (D ^ D) := by
  have hd : 0 < D := by simpa using h.dimension
  refine ⟨by positivity,?_⟩
  intro x r hr
  have hcard : Fintype.card V ≤ (d+1) ^ D := by
    let s := Finset.univ.sup (F.radius x)
    have he : F.ball x s = Finset.univ :=
      Finset.eq_univ_of_forall fun y ↦ mem_ball.mpr (Finset.le_sup (Finset.mem_univ y))
    have hu := h.upper x s
    rw [he,Finset.card_univ,volume,List.map_replicate,List.prod_replicate] at hu
    have : (Fintype.card V : ℝ) ≤ (d + 1 : ℝ)^D := hu.trans (by gcongr; exact min_le_left _ _)
    exact_mod_cast this
  have hm := h.lower x (r / D)
  rw [List.length_replicate,volume,List.map_replicate,List.prod_replicate] at hm
  have hl : min (d+1) (r / D+1) ^ D ≤ (F.ball x r).card := by
    refine le_trans ?_ (Finset.card_le_card (show F.ball x (D * (r/D)) ⊆ F.ball x r from
      fun y hy ↦ mem_ball.mpr ((mem_ball.mp hy).trans (Nat.mul_div_le _ _))))
    exact_mod_cast hm
  have hi : r / D+1 ≤ d+1 := by
    by_contra! hlt
    rw [min_eq_left hlt.le] at hl
    exact hr (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ]
      exact hcard.trans hl))
  rw [min_eq_right hi] at hl
  have hr' : r+1 ≤ D * (r/D+1) := Nat.succ_le_of_lt
    (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
  exact (Nat.pow_le_pow_left hr' D).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hl)

omit [Fintype V] [Fintype E] [Fintype I] in
/-- The product distance counts both longitudinal and transverse steps. -/
theorem realized_graph (h : ∀ x y, F.depth x y = F.radius x y) (d : ℕ)
    {w : V → ℝ} {s : ℝ} (hw : ∀ v, 0 ≤ w v) (hs : 0 < s)
    (hw' : ∀ v, j ≤ w v) (hs' : j ≤ s) :
    ((path d).prod F).Realized (F.graph d hw hs) j := by
  constructor
  · exact fun x y ↦ congrArg (_ + ·) (h x.2 y.2)
  rintro (⟨i,y⟩ | ⟨i,e⟩)
  · exact ⟨Sum.inl (i,y),rfl,hw' _⟩
  exact ⟨Sum.inr (i,e),rfl,hs'⟩

omit [Fintype E] in
/-- All hypercubes of dimension at least two, arbitrary output and
an arbitrary number of sites. -/
theorem BoxGrowth.spreads (h : F.BoxGrowth (List.replicate D d)) (hD : 1 ≤ D)
    (hj : 0 < j) (x : Vertex V d) (hn : 0 < n) (hn' : n ≤ Fintype.card (Vertex V d))
    (hr : 0 < r) (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    let q := D + 1
    ∃ S : Finset (Vertex V d), S.card = n ∧
      (F.graph d (fun _ ↦ hj.le) hj).Spreads x S (Real.pi * (r * p + (r - 1 : ℝ) / 4) / j)
        ((p / 4) ^ (4 * (6 ^ q * q ^ q * n / r ^ D))) := by
  have hg : ((path d).prod F).BoxGrowth (List.replicate (D + 1) d) := by
    rw [List.replicate_succ]
    exact (path_boxGrowth d).prod h
  exact (realized_graph h.distance d (fun _ ↦ hj.le) hj (fun _ ↦ le_rfl) le_rfl).spreads
    hg.lowerGrowth (by omega) hj x hn hn' hr hp h₁

end Fibre

end ManyBody.WeakLink
