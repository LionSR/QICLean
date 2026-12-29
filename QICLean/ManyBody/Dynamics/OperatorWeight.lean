/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CooperativeSignal
public import QICLean.ManyBody.Sites.LeastSupport
import QICLean.Analysis.Order.DensityMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Growing an operator with prescribed support

A product of two-site pulses places an explicit component of a local
Heisenberg observable on every site reached by a branching schedule.
Attaching a new child costs precisely a factor sin(2jt) in the coefficient,
even when several children use the same parent. The projection is computed
by a normalized trace. No approximation or limit of short pulses is needed.

On a square of L² sites one may first fill a sparse dyadic grid, then
finish each cell at full strength. For L = 2^k d, this gives weight L²
in time O(d/j) with amplitude at least exp(-O(L²/d)).

## References

* B. T. McDonough, C. Yin, A. Lucas and C. Zhang, arXiv:2502.02652, §6.
* G. Bouch, arXiv:1011.1875, and H. Tasaki, arXiv:2412.16912, on
  counting growth histories of embedded trees.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink.LayeredGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {G : LayeredGraph V E} {x y v : V} {S T : Finset V} {t a j s : ℝ}

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ
local notation "Axis" => Matrix (Fin 2) (Fin 2) ℂ
local notation "dimQ" => (Fintype.card (Config Q) : ℂ)

variable {X Z : Axis} {A B P R : Matrix (Config (fun _ : V ↦ Fin 2))
  (Config (fun _ : V ↦ Fin 2)) ℂ}

/-- A binary observable on S that anticommutes with X at every site
of S. In particular it is orthogonal to any term missing such a site. -/
structure Word (X : Axis) (S : Finset V) (P : Op) : Prop where
  /-- The observable acts inside S. -/
  support : P ∈ supportedOperators Q S
  /-- The observable is Hermitian. -/
  hermitian : P.IsHermitian
  /-- The two possible measurement outcomes are ±1. -/
  square : P * P = 1
  /-- Every site of S occurs nontrivially. -/
  anti : ∀ x ∈ S, placeAt x X * P = -(P * placeAt x X)

/-- B is supported in S and has normalized trace coefficient a
against a binary observable of full support on S. -/
def HasCoefficient (X : Axis) (S : Finset V) (B : Op) (a : ℝ) : Prop :=
  B ∈ supportedOperators Q S ∧ ∃ P : Op, Word X S P ∧ (P * B).trace = a * dimQ

/-- Interchange the two axes of a frame. -/
theorem Frame.swap (f : Frame X Z) : Frame Z X :=
  ⟨f.uz, f.ux, f.hz, f.hx, by rw [f.anti, neg_neg]⟩

/-- The local involution associated with a frame. -/
theorem Frame.sq (f : Frame X Z) (x : V) :
    placeAt (X := Q) x X * placeAt x X = 1 := by
  have hu : placeAt (X := Q) x X ∈ unitary Op := placeAt_mem_unitaryGroup f.ux
  simpa only [star_eq_conjTranspose, (isHermitian_placeAt (X := Q) (v := x) f.hx).eq]
    using Unitary.star_mul_self_of_mem hu

private theorem Frame.placed_anti (f : Frame X Z) (x : V) :
    placeAt (X := Q) x X * placeAt x Z = -(placeAt x Z * placeAt x X) := by
  rw [← placeAt_mul, ← placeAt_mul, f.anti, placeAt_neg, neg_neg]

/-- Odd observables have zero pairing with any operator that misses a site. -/
theorem Word.orthogonal (h : Word X S P) (f : Frame X Z) (hx : x ∈ S)
    (hc : Commute (placeAt x X) B) : (P * B).trace = 0 := by
  let L := placeAt (X := Q) x X
  have he : (L * (P * B) * L).trace = (P * B).trace := by
    rw [trace_mul_cycle, show L * L = 1 from f.sq x, Matrix.one_mul]
  have ha : L * (P * B) * L = -(P * B) := by
    rw [← Matrix.mul_assoc L, h.anti x hx, neg_mul, neg_mul,
      Matrix.mul_assoc P, hc.eq, Matrix.mul_assoc P, Matrix.mul_assoc B,
      show L * L = 1 from f.sq x, Matrix.mul_one]
  rw [ha, trace_neg] at he
  exact neg_eq_self.mp he

/-- Tracelessness at any nonempty support. -/
theorem Word.trace_zero (h : Word X S P) (f : Frame X Z) (hx : x ∈ S) : P.trace = 0 := by
  simpa using h.orthogonal f hx (Commute.one_right _)

private theorem site_commute (A : Axis) (x y : V) :
    Commute (placeAt (X := Q) x A) (placeAt y A) := by
  by_cases h : x = y
  · exact h ▸ Commute.refl _
  exact commute_of_mem_supportedOperators_of_disjoint
    (placeAt_mem_supportedOperators _ _) (placeAt_mem_supportedOperators _ _)
    (Finset.disjoint_singleton.mpr h)

private noncomputable def branch (X Z : Axis) (x y : V) : Op :=
  placeAt x X * placeAt y Z

private theorem branch_spec (f : Frame X Z) (hxy : x ≠ y) :
    let R := branch X Z x y
    R.IsHermitian ∧ R * R = 1 ∧ R ∈ supportedOperators Q {x,y} ∧ ‖R‖ ≤ 1 := by
  exact pauli_product
    ⟨isHermitian_placeAt f.hx, placeAt_mem_unitaryGroup f.ux⟩
    ⟨isHermitian_placeAt f.hz, placeAt_mem_unitaryGroup f.uz⟩
    (placeAt_mem_supportedOperators _ _) (placeAt_mem_supportedOperators _ _) hxy

private theorem Word.branch_anti (h : Word X S P) (hx : x ∈ S) (hy : y ∉ S) :
    branch X Z x y * P = -(P * branch X Z x y) := by
  have hc := commute_of_mem_supportedOperators_of_disjoint h.support
    (placeAt_mem_supportedOperators (X := Q) y Z) (Finset.disjoint_singleton_right.mpr hy)
  rw [branch, Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, h.anti x hx,
    neg_mul, Matrix.mul_assoc]

private theorem Word.attach (h : Word X S P) (f : Frame X Z) (hx : x ∈ S) (hy : y ∉ S) :
    Word X (insert y S) (Complex.I • (P * branch X Z x y)) := by
  have hn : x ≠ y := fun e ↦ hy (e ▸ hx)
  obtain ⟨hr,hs,hm,_⟩ := branch_spec f hn
  have ha := h.branch_anti (Z := Z) hx hy
  refine ⟨?_,?_,?_,fun z hz ↦ ?_⟩
  · refine (supportedOperators Q _).smul_mem
      (mul_mem (supportedOperators_mono (Finset.subset_insert _ _) h.support)
        (supportedOperators_mono ?_ hm)) _
    simp [Finset.insert_subset_iff, hx]
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, h.hermitian.eq, hr.eq, ha]
    simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (branch X Z x y), ha, neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc P, hs, Matrix.mul_one, h.square, neg_neg]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
    rcases Finset.mem_insert.mp hz with hz | hz
    · subst z
      have hp := commute_of_mem_supportedOperators_of_disjoint h.support
        (placeAt_mem_supportedOperators (X := Q) y X) (Finset.disjoint_singleton_right.mpr hy)
      rw [← Matrix.mul_assoc, ← hp.eq, Matrix.mul_assoc, branch,
        ← Matrix.mul_assoc (placeAt (X := Q) y X), (site_commute X y x).eq,
        Matrix.mul_assoc (placeAt (X := Q) x X), f.placed_anti, Matrix.mul_neg, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    have hn : z ≠ y := fun e ↦ hy (e ▸ hz)
    have hc : Commute (placeAt z X) (branch X Z x y) :=
      (site_commute X z x).mul_right
        (commute_of_mem_supportedOperators_of_disjoint (placeAt_mem_supportedOperators _ _)
          (placeAt_mem_supportedOperators _ _) (Finset.disjoint_singleton.mpr hn))
    rw [← Matrix.mul_assoc, h.anti z hz, neg_mul, Matrix.mul_assoc,
      hc.eq, Matrix.mul_assoc]

private theorem reverse_rotation (hr : R.IsHermitian) (hs : R * R = 1)
    (ha : R * P = -(P * R)) (j t : ℝ) :
    let A := Complex.I • (P * R)
    let U := involutionPulse R j t
    U * A * Uᴴ = Real.cos (2 * (j * t)) • A + Real.sin (2 * (j * t)) • P := by
  let D := Complex.I • (P * R)
  have hd : R * D = -(D * R) := by
    unfold D
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ha,
      neg_mul, smul_neg]
  have hm : Complex.I • (D * R) = -P := by
    unfold D
    rw [Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.mul_assoc, hs, Matrix.mul_one]
  have hu : (involutionPulse R j t)ᴴ = involutionPulse R (-j) t := by
    simp [involutionPulse, conjTranspose_smul, hr.eq]
  have h := conjugate_pulse hr hs hd (-j) t
  dsimp only at h
  rw [← hu, conjTranspose_conjTranspose, hm, neg_mul, mul_neg, Real.sin_neg, Real.cos_neg,
    neg_smul, smul_neg, neg_neg] at h
  exact h

private theorem HasCoefficient.attach (h : HasCoefficient X S B a) (f : Frame X Z)
    (hx : x ∈ S) (hy : y ∉ S) (j t : ℝ) :
    let U := involutionPulse (branch X Z x y) j t
    HasCoefficient X (insert y S) (Uᴴ * B * U) (a * Real.sin (2 * (j * t))) := by
  obtain ⟨hb,P,hP,he⟩ := h
  let R := branch X Z x y
  obtain ⟨hr,hs,hm,_⟩ := branch_spec f (show x ≠ y from fun e ↦ hy (e ▸ hx))
  let U := involutionPulse R j t
  have hu : U ∈ supportedOperators Q (insert y S) :=
    pulse_supported (supportedOperators_mono (by simp [Finset.insert_subset_iff, hx]) hm) _ _
  have hA := hP.attach f hx hy
  have hz := hA.orthogonal f (Finset.mem_insert_self _ _)
    (commute_of_mem_supportedOperators_of_disjoint hb (placeAt_mem_supportedOperators _ _)
      (Finset.disjoint_singleton_right.mpr hy)).symm
  refine ⟨mul_mem (mul_mem (star_mem hu)
    (supportedOperators_mono (Finset.subset_insert _ _) hb)) hu, _, hA, ?_⟩
  rw [← Matrix.mul_assoc, trace_mul_comm _ U, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    reverse_rotation hr hs (hP.branch_anti hx hy), Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul (Real.sin _), trace_add, trace_smul, hz, smul_zero,
    zero_add, trace_smul, he, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The precise coefficient for a commuting layer of parent-child pulses.
The sine factor is charged only once for each new site. -/
theorem HasCoefficient.round (h : HasCoefficient X S B a) (f : Frame X Z)
    (p : V → V) (hx : ∀ y ∈ T, p y ∈ S) (hy : ∀ y ∈ T, y ∉ S) (j t : ℝ) :
    let H := ∑ y ∈ T, j • (placeAt (X := Q) (p y) X * placeAt y Z)
    let U := H.hermitianUnitaryPath t
    HasCoefficient X (T ∪ S) (Uᴴ * B * U) (a * Real.sin (2 * (j * t)) ^ T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa [hermitianUnitaryPath] using h
  | @insert y T hyt ih =>
    have hm := Finset.mem_insert_self y T
    have hv := hx _ hm
    have hw := hy _ hm
    have hn : p y ≠ y := fun e ↦ hw (e ▸ hv)
    have hs := (branch_spec f hn).2.1
    have hc : Commute (j • branch X Z (p y) y) (∑ z ∈ T, j • branch X Z (p z) z) := by
      refine Commute.sum_right _ _ _ fun z hz ↦ ?_
      have h₁ : p y ≠ z := fun e ↦ hy _ (Finset.mem_insert_of_mem hz) (e ▸ hv)
      have h₂ : y ≠ p z := fun e ↦ hw (e.symm ▸ hx _ (Finset.mem_insert_of_mem hz))
      have h₃ : y ≠ z := fun e ↦ hyt (e.symm ▸ hz)
      exact ((copy_comm (fun _ ↦ X) Z p h₁ h₂ h₃).smul_left j).smul_right j
    have hi := ih (fun z hz ↦ hx z (Finset.mem_insert_of_mem hz))
      (fun z hz ↦ hy z (Finset.mem_insert_of_mem hz))
    have hp := hi.attach f (Finset.mem_union_right _ hv)
      (show y ∉ T ∪ S by simp [hyt,hw]) j t
    dsimp only
    unfold branch at hc hs
    rw [Finset.sum_insert hyt, add_comm, hermitianUnitaryPath_add_of_commute _ _ hc.symm,
      path_involution hs, Finset.insert_union, Finset.card_insert_of_notMem hyt, pow_succ]
    simpa only [branch, conjTranspose_mul, Matrix.mul_assoc, mul_assoc] using hp

/-- At time zero the local Pauli itself has coefficient one. -/
theorem Frame.coefficient (f : Frame X Z) (x : V) :
    HasCoefficient X {x} (placeAt x Z) 1 := by
  have hz := placeAt_mem_supportedOperators (X := Q) x Z
  refine ⟨hz, _, ⟨hz,isHermitian_placeAt f.hz,f.swap.sq x,?_⟩,?_⟩
  · intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact f.placed_anti _
  simp [f.swap.sq]

/-- A local observable acquires a component on at least the sites S.
The budget t is an upper bound on the duration and a is a lower bound
on its normalized trace coefficient. -/
def Spreads (G : LayeredGraph V E) (x : V) (S : Finset V) (t a : ℝ) : Prop :=
  ∀ X Z : Axis, Frame X Z → ∃ (W : Op) (D : Finset V) (τ b : ℝ),
    x ∈ D ∧ S ⊆ D ∧ τ ≤ t ∧ a ≤ b ∧ Schedule G.Allowed τ W ∧
      HasCoefficient X D (Wᴴ * placeAt x Z * W) b

theorem spreads_root (G : LayeredGraph V E) (x : V) : G.Spreads x {x} 0 1 := by
  intro X Z f
  refine ⟨1,{x},0,1,Finset.mem_singleton_self _,Finset.Subset.refl _,le_rfl,le_rfl,.nil,?_⟩
  simpa using f.coefficient x

theorem Spreads.mono {b : ℝ} (h : G.Spreads x S t a)
    (hs : T ⊆ S) (ht : t ≤ s) (hb : b ≤ a) : G.Spreads x T s b := by
  intro X Z f
  obtain ⟨W,D,τ,c,hx,hd,hτ,hc,hW,he⟩ := h X Z f
  exact ⟨W,D,τ,c,hx,hs.trans hd,hτ.trans ht,hb.trans hc,hW,he⟩

/-- A round pays only for new children, including the case in which
a prescribed route passes through already occupied sites. -/
theorem Spreads.round (h : G.Spreads x S t a) (ha : 0 ≤ a) (hj : 0 < j)
    (ht : 0 ≤ s) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ Real.sin (2 * (j * s)))
    (hr : ∀ y ∈ T, ∃ z ∈ S, ∃ e, G.pair e = {z,y} ∧ j ≤ G.weight e)
    {N : ℕ} (hn : T.card ≤ N) :
    G.Spreads x (T ∪ S) (t + s) (a * p ^ N) := by
  classical
  have : Nonempty V := ⟨x⟩
  choose! q hq he using hr
  intro X Z f
  obtain ⟨W,D,τ,b,hx,hd,hτ,hb,hW,hc⟩ := h X Z f
  let A := T \ D
  have hq' (y : V) (hy : y ∈ A) : q y ∈ D := hd (hq y (Finset.mem_sdiff.mp hy).1)
  have hy' (y : V) (hy : y ∈ A) : y ∉ D := (Finset.mem_sdiff.mp hy).2
  have hg := fan_allowed (G := G) (D := fun _ ↦ X) ⟨f.hz, f.uz⟩ (fun _ ↦ ⟨f.hx, f.ux⟩)
    hj hq' hy' (fun y hy ↦ he y (Finset.mem_sdiff.mp hy).1)
  have hw := (Schedule.single hg hg.hermitian ht).trans hW
  refine ⟨_,A ∪ D,_,b * Real.sin (2 * (j * s)) ^ A.card,Finset.mem_union_right _ hx,
    ?_,?_,?_,hw,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · by_cases h' : z ∈ D
      · exact Finset.mem_union_right _ h'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h'⟩)
    exact Finset.mem_union_right _ (hd hz)
  · rwa [add_comm, add_le_add_iff_right]
  · refine mul_le_mul hb ?_ (by positivity) (ha.trans hb)
    exact (pow_le_pow_of_le_one hp (hp'.trans (Real.sin_le_one _))
      ((Finset.card_le_card Finset.sdiff_subset).trans hn)).trans
        (pow_le_pow_left₀ hp hp' _)
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using hc.round f q hq' hy' j s

/-- A sequence of rounds with at most M new children per round.
Using fraction p of the full rotation time costs at most a factor
p for each site. The entering and exiting sets may overlap. -/
theorem Spreads.layers {D : ℕ → Finset V} {k M : ℕ}
    (h : G.Spreads x (D 0) t a) (ha : 0 ≤ a) (hj : 0 < j)
    {p : ℝ} (hp : 0 ≤ p) (h₁ : p ≤ 1)
    (hr : ∀ i < k, ∀ y ∈ D (i + 1) \ D i, ∃ z ∈ D i, ∃ e,
      G.pair e = {z,y} ∧ j ≤ G.weight e)
    (hn : ∀ i < k, (D (i + 1) \ D i).card ≤ M) :
    G.Spreads x (D k) (t + k * (Real.pi / (4 * j) * p)) (a * p ^ (k * M)) := by
  have hs : p ≤ Real.sin (2 * (j * (Real.pi / (4 * j) * p))) := by
    rw [show 2 * (j * (Real.pi / (4 * j) * p)) = Real.pi / 2 * p by field_simp; ring]
    refine le_trans ?_ (Real.mul_le_sin (by positivity)
      (mul_le_of_le_one_right (by positivity) h₁))
    exact le_of_eq (by field_simp)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hi := ih (fun i hi ↦ hr i (by omega)) (fun i hi ↦ hn i (by omega))
    have ht := hi.round (by positivity) hj (by positivity) hp hs
      (hr k k.lt_succ_self) (hn k k.lt_succ_self)
    refine ht.mono ?_ (le_of_eq ?_) (le_of_eq ?_)
    · intro y hy
      by_cases hy' : y ∈ D k
      · exact Finset.mem_union_right _ hy'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy,hy'⟩)
    · push_cast
      ring
    rw [Nat.succ_mul, pow_add, mul_assoc]

/-- Parallel walks may pause, cross or share vertices. The charge
depends only on the total number of proposed steps. -/
theorem Spreads.walks {ι : Type*} (I : Finset ι) (w : ι → ℕ → V) {k : ℕ}
    (h : G.Spreads x S t a) (ha : 0 ≤ a) (hj : 0 < j) {p : ℝ} (hp : 0 ≤ p) (h₁ : p ≤ 1)
    (hw : ∀ i ∈ I, w i 0 ∈ S)
    (hr : ∀ i ∈ I, ∀ l < k, w i l = w i (l + 1) ∨
      ∃ e, G.pair e = {w i l, w i (l + 1)} ∧ j ≤ G.weight e)
    (ht : ∀ z ∈ T, ∃ i ∈ I, ∃ l ≤ k, z = w i l) :
    G.Spreads x T (t + k * (Real.pi / (4 * j) * p)) (a * p ^ (k * I.card)) := by
  classical
  let D (l : ℕ) := S ∪ (I ×ˢ Finset.range (l + 1)).image (fun i ↦ w i.1 i.2)
  have hm (l : ℕ) (i : ι) (hi : i ∈ I) (r : ℕ) (hr : r ≤ l) : w i r ∈ D l :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,r),
      Finset.mem_product.mpr ⟨hi,Finset.mem_range.mpr (by change r < l + 1; omega)⟩,rfl⟩)
  have hD : D 0 ⊆ S := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hy
    obtain ⟨⟨i,r⟩,hi,rfl⟩ := Finset.mem_image.mp hy
    have hu : r ∈ Finset.range 1 := (Finset.mem_product.mp hi).2
    obtain rfl : r = 0 := by simpa using hu
    exact hw i (Finset.mem_product.mp hi).1
  have he (l : ℕ) : D (l + 1) \ D l ⊆ I.image (fun i ↦ w i (l + 1)) := by
    intro z hz
    obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (hn (Finset.mem_union_left _ hz)).elim
    obtain ⟨⟨i,r⟩,hi,rfl⟩ := Finset.mem_image.mp hz
    have hu : r < l + 1+1 := Finset.mem_range.mp (Finset.mem_product.mp hi).2
    have hi' : i ∈ I := (Finset.mem_product.mp hi).1
    have hl : ¬ r ≤ l := fun hle ↦ hn (hm l i hi' r hle)
    obtain rfl : r = l + 1 := by omega
    exact Finset.mem_image_of_mem _ hi'
  refine Spreads.mono (S := D k)
    ((h.mono hD le_rfl le_rfl).layers ha hj hp h₁ ?_ ?_) ?_ le_rfl le_rfl
  · intro l hl z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (he l hz)
    rcases hr i hi l hl with hstay | he
    · exact ((Finset.mem_sdiff.mp hz).2 (hstay ▸ hm l i hi l le_rfl)).elim
    exact ⟨_,hm l i hi l le_rfl,he⟩
  · exact fun l _ ↦ (Finset.card_le_card (he l)).trans Finset.card_image_le
  intro z hz
  obtain ⟨i,hi,l,hl,rfl⟩ := ht z hz
  exact hm k i hi l hl

/-! ## Dyadic growth in two dimensions -/

/-- An embedded square of side L with edge budgets at least j.
Additional interactions are harmless since the protocol may turn them off. -/
structure Square (G : LayeredGraph V E) (w : ℕ → ℕ → V) (L : ℕ) (j : ℝ) : Prop where
  /-- Distinct sites in the square. -/
  injective : ∀ i k i' k', i < L → k < L → i' < L → k' < L →
    w i k = w i' k' → i = i' ∧ k = k'
  /-- Horizontal bonds. -/
  row : ∀ i k, i + 1 < L → k < L → ∃ e, G.pair e = {w i k, w (i + 1) k} ∧ j ≤ G.weight e
  /-- Vertical bonds. -/
  col : ∀ i k, i < L → k + 1 < L → ∃ e, G.pair e = {w i k, w i (k + 1)} ∧ j ≤ G.weight e

variable {w : ℕ → ℕ → V} {L m n d e k : ℕ} {p : ℝ}

/-- A rectangular lattice of m by n points with strides d and e. -/
def lattice (w : ℕ → ℕ → V) (m n d e : ℕ) : Finset V :=
  (Finset.range m ×ˢ Finset.range n).image fun z ↦ w (z.1 * d) (z.2 * e)

omit [Fintype V] in
private theorem mem_lattice {z : V} :
    z ∈ lattice w m n d e ↔ ∃ i < m, ∃ l < n, z = w (i * d) (l * e) := by
  constructor
  · intro hz
    obtain ⟨⟨i,l⟩,hi,rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_product, Finset.mem_range] at hi
    exact ⟨i,hi.1,l,hi.2,rfl⟩
  rintro ⟨i,hi,l,hl,rfl⟩
  exact Finset.mem_image.mpr ⟨(i,l),by simp [hi,hl],rfl⟩

omit [Fintype V] in
private theorem flip_lattice :
    lattice (Function.swap w) n m e d = lattice w m n d e := by
  ext z
  simp only [mem_lattice, Function.swap]
  exact ⟨fun ⟨l,hl,i,hi,hz⟩ ↦ ⟨i,hi,l,hl,hz⟩,fun ⟨i,hi,l,hl,hz⟩ ↦ ⟨l,hl,i,hi,hz⟩⟩

omit [Fintype V] [Fintype E] in
private theorem Square.flip (h : G.Square w L j) : G.Square (Function.swap w) L j :=
  ⟨fun i k r s hi hk hr hs he ↦ (h.injective k i s r hk hi hs hr he).symm,
    fun i k hi hk ↦ h.col k i hk hi,fun i k hi hk ↦ h.row k i hk hi⟩

omit [Fintype V] [Fintype E] in
/-- Number of sites in the embedded region. -/
theorem Square.card (h : G.Square w L j) : (lattice w L L 1 1).card = L ^ 2 := by
  rw [lattice, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_range, pow_two]
  rintro ⟨i,k⟩ hi ⟨r,s⟩ hr he
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, mul_one] at hi hr he
  exact Prod.ext_iff.mpr (h.injective _ _ _ _ hi.1 hi.2 hr.1 hr.2 he)

private theorem Square.refine_row (h : G.Square w L j)
    (hm : m * (k * d) ≤ L) (hn : n * e ≤ L)
    (hd : 0 < d) (he : 0 < e) (hk : 0 < k) (hj : 0 < j)
    (hp : 0 ≤ p) (h₁ : p ≤ 1) (ha : 0 ≤ a)
    (hs : G.Spreads x (lattice w m n (k * d) e) t a) :
    G.Spreads x (lattice w (m * k) n d e)
      (t + ((k - 1)*d : ℕ) * (Real.pi / (4 * j) * p)) (a * p ^ ((k - 1)*d*(m * n))) := by
  let I := Finset.range m ×ˢ Finset.range n
  let u := fun (z : ℕ × ℕ) l ↦ w (z.1 * (k * d) + l) (z.2 * e)
  have hc : I.card = m * n := by simp [I]
  rw [← hc]
  refine hs.walks I u ha hj hp h₁ ?_ ?_ ?_
  · rintro ⟨i,r⟩ hi
    simp only [I, Finset.mem_product, Finset.mem_range] at hi
    exact mem_lattice.mpr ⟨i,hi.1,r,hi.2,rfl⟩
  · rintro ⟨i,r⟩ hi l hl
    simp only [I, Finset.mem_product, Finset.mem_range] at hi
    right
    refine h.row (i * (k * d) + l) (r * e) ?_ ((Nat.mul_lt_mul_of_pos_right hi.2 he).trans_le hn)
    have h₀ := Nat.mul_le_mul_right (k * d) hi.1
    have ht := Nat.mul_lt_mul_of_pos_right (show k - 1 < k by omega) hd
    rw [Nat.succ_mul] at h₀
    omega
  · intro z hz
    obtain ⟨i,hi,r,hr,rfl⟩ := mem_lattice.mp hz
    have hq := (Nat.div_lt_iff_lt_mul hk).mpr hi
    have hl := Nat.mod_lt i hk
    refine ⟨(i / k,r),by simp [I,hq,hr],i % k * d,Nat.mul_le_mul_right _ (by omega),?_⟩
    dsimp [u]
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']

private theorem Square.refine_grid (h : G.Square w L j) (hm : m * (k * d) ≤ L)
    (hd : 0 < d) (hk : 0 < k) (hj : 0 < j) (hp : 0 ≤ p) (h₁ : p ≤ 1) (ha : 0 ≤ a)
    (hs : G.Spreads x (lattice w m m (k * d) (k * d)) t a) :
    G.Spreads x (lattice w (m * k) (m * k) d d)
      (t + 2 * ((k - 1) * d : ℕ) * (Real.pi / (4 * j) * p))
      (a * p ^ ((k - 1) * d * (k + 1) * m ^ 2)) := by
  have hh := h.refine_row hm hm hd (by positivity) hk hj hp h₁ ha hs
  rw [← flip_lattice] at hh
  have hn : (m * k) * d ≤ L := by rwa [mul_assoc]
  have hv := h.flip.refine_row hm hn hd hd hk hj hp h₁ (by positivity) hh
  rw [flip_lattice] at hv
  refine hv.mono (Finset.Subset.refl _) (le_of_eq (by ring)) (le_of_eq ?_)
  rw [mul_assoc a, ← pow_add]
  congr 2
  ring

private theorem half_loss (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (N : ℕ) :
    (p / 4) ^ (8 * N) ≤ ((p / 4) / 4) ^ (4 * N) * p ^ (3 * N) := by
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have he : (p / 4) ^ 8 = (((p / 4) / 4) ^ 4 * p ^ 3) * p := by ring
  rw [he]
  exact mul_le_of_le_one_right (by positivity) h₁

private theorem Square.dyadic (h : G.Square w L j) (k d : ℕ) (hm : 2 ^ k * d ≤ L)
    (hd : 0 < d) (hj : 0 < j) (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    G.Spreads (w 0 0) (lattice w (2 ^ k) (2 ^ k) d d)
      (Real.pi * d * p / j) ((p / 4) ^ (2 * d * 4 ^ k)) := by
  induction k generalizing d p with
  | zero =>
    refine (spreads_root G (w 0 0)).mono ?_ (by positivity)
      (pow_le_one₀ (by positivity) (by linarith))
    simp [lattice]
  | succ k ih =>
    have hm' : 2 ^ k * (2 * d) ≤ L := by rwa [pow_succ, mul_assoc] at hm
    have hi := ih (2 * d) hm' (by positivity) (p := p / 4) (by positivity) (by linarith)
    have hu := h.refine_grid hm' hd (by norm_num) hj hp h₁ (by positivity) hi
    rw [pow_succ]
    refine hu.mono (Finset.Subset.refl _) (le_of_eq ?_) ?_
    · norm_num
      ring
    have hsq : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
    rw [hsq, pow_succ, show 2 * d * (4 ^ k * 4) = 8 * (d * 4 ^ k) by ring,
      show 2 * (2 * d) * 4 ^ k = 4 * (d * 4 ^ k) by ring,
      show (2 - 1) * d * (2 + 1) * 4 ^ k = 3 * (d * 4 ^ k) by norm_num; ring]
    exact half_loss hp h₁ _

/-- **Area divided by time in the exponent.** In a square of side
2^k d the protocol produces a full-support component of coefficient at
least (p/4)^(2d 4^k). The duration is at most π(dp+(d-1)/2)/j. In
particular d=1 permits arbitrarily short times. -/
theorem Square.spreads (h : G.Square w (2 ^ k * d) j)
    (hd : 0 < d) (hj : 0 < j) (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    G.Spreads (w 0 0) (lattice w (2 ^ k * d) (2 ^ k * d) 1 1)
      (Real.pi * (d * p + (d - 1 : ℝ)/2) / j) ((p / 4) ^ (2 * d * 4 ^ k)) := by
  have hi := h.dyadic k d le_rfl hd hj hp h₁
  have hm : 2 ^ k * (d * 1) ≤ 2 ^ k * d := by simp
  have hu := h.refine_grid hm (by norm_num) hd hj zero_le_one le_rfl
    (a := (p / 4) ^ (2 * d * 4 ^ k)) (by positivity) (by simpa using hi)
  rw [one_pow] at hu
  refine hu.mono (Finset.Subset.refl _) (le_of_eq ?_) (by rw [mul_one])
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  ring

/-- A full-support word annihilates the entire space spanned by terms
of smaller weight. The terms may have different supports. -/
theorem Word.trace_low (h : Word X S P) (f : Frame X Z)
    (hk : k < S.card) (ha : A ∈ weightAtMostOperators Q k) : (P * A).trace = 0 := by
  rw [weightAtMostOperators_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem A ha =>
    change A.opWeight ≤ k at ha
    have hn : ¬ S ⊆ A.opSupport :=
      fun hs ↦ (Nat.not_le_of_lt hk) ((Finset.card_le_card hs).trans ha)
    obtain ⟨z,hz,hs⟩ := Finset.not_subset.mp hn
    exact h.orthogonal f hz (commute_of_mem_supportedOperators_of_disjoint
      (placeAt_mem_supportedOperators _ _) (isSupportedOn_opSupport A)
      (Finset.disjoint_singleton_left.mpr hs))
  | zero => simp
  | add A B _ _ hA hB => rw [Matrix.mul_add, trace_add, hA, hB, add_zero]
  | smul c A _ hA => rw [Matrix.mul_smul, trace_smul, hA, smul_zero]

open scoped ComplexOrder in
/-- A certificate for the operator-norm distance from all approximations
of weight strictly smaller than the reached set. -/
theorem HasCoefficient.distance (h : HasCoefficient X S B a) (f : Frame X Z)
    (hk : k < S.card) (ha : A ∈ weightAtMostOperators Q k) : a ≤ ‖B - A‖ := by
  obtain ⟨_,P,hP,he⟩ := h
  have hu : P ∈ unitary Op := by
    exact Matrix.mem_unitaryGroup_iff.mpr (by
      rw [star_eq_conjTranspose, hP.hermitian.eq, hP.square])
  have hh := (Matrix.PosSemidef.one (n := Config Q) (R := ℂ)).norm_trace_mul_le (P * (B - A))
  rw [Matrix.one_mul, CStarRing.norm_mem_unitary_mul _ hu, Matrix.mul_sub, trace_sub, he,
    hP.trace_low f hk ha, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, trace_one, Complex.natCast_re, mul_comm] at hh
  exact (le_abs_self a).trans ((mul_le_mul_iff_right₀ (by positivity :
    (0:ℝ) < Fintype.card (Config Q))).mp hh)

/-- One schedule defeats every sum of terms with fewer than n sites
per term. The coefficient is tested against the same word throughout. -/
theorem Spreads.distance (h : G.Spreads x S t a) (hn : n ≤ S.card) (f : Frame X Z) :
    ∃ (W : Op) (s : ℝ), Schedule G.Allowed s W ∧ s ≤ t ∧
      ∀ l < n, ∀ A ∈ weightAtMostOperators Q l, a ≤ ‖Wᴴ * placeAt x Z * W - A‖ := by
  obtain ⟨W,D,s,b,_,hD,hs,hb,hW,hc⟩ := h _ _ f
  refine ⟨W,s,hW,hs,fun l hl A ha ↦ hb.trans (hc.distance f ?_ ha)⟩
  exact hl.trans_le (hn.trans (Finset.card_le_card hD))

/-- Lower bound against every sum of terms missing at least one site
by cardinality. No bound is imposed on their number, norms or ranges. -/
theorem Square.distance (h : G.Square w (2 ^ k * d) j)
    (hd : 0 < d) (hj : 0 < j) (hp : 0 ≤ p) (h₁ : p ≤ 1) (f : Frame X Z) :
    ∃ (W : Op) (t : ℝ), Schedule G.Allowed t W ∧
      t ≤ Real.pi * (d * p + (d - 1 : ℝ) / 2) / j ∧
      ∀ l < (2 ^ k * d) ^ 2, ∀ A ∈ weightAtMostOperators Q l,
        (p / 4) ^ (2 * d * 4 ^ k) ≤ ‖Wᴴ * placeAt (w 0 0) Z * W - A‖ := by
  exact (h.spreads hd hj hp h₁).distance h.card.ge f

end ManyBody.WeakLink.LayeredGraph
