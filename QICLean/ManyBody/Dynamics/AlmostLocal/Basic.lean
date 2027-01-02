/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.LocalExpectation
import QICLean.ManyBody.Dynamics.DecayFunction.Factor
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.RegionShell

/-!
# Almost local observables

An observable `A` of a finite quantum lattice system is almost local at a site `x`, with power `q`
and constant `c`, when `‖A‖ ≤ c` and the localizing expectation `E` onto the ball of radius `l`
about `x` satisfies `‖A - E_{B_l(x)}(A)‖ ≤ c (l + 1)^{-q}` for every `l`. A sum `∑ₓ Kₓ` of
observables, each almost local at its site, is an extensive operator with rapidly decaying terms.
This file proves, with constants that do not depend on the system, that

* the commutator of an observable almost local at `x` with such a sum is almost local at `x`;
* an automorphism that spreads strictly local observables slowly preserves almost local observables.

The constants depend on the growth of the balls only.

The systems are bundled, so that statements can be made for a family of systems, such as all finite
volumes of one lattice, with one constant for the whole family.

## Main definitions

* `ManyBody.LatticeSystem` — finitely many sites on a graph, with a net of observables and the
  expectations that localize them.
* `ManyBody.LatticeSystem.HasBallGrowth` — balls of radius `r` have at most `κ (r + 1)^D` sites.
* `ManyBody.LatticeSystem.IsLocalAt` — almost local observables.

## Main results

* `ManyBody.LatticeSystem.IsLocalAt.norm_commutator_le` — decay of the commutator of two almost
  local observables in the distance of their sites.
* `ManyBody.LatticeSystem.exists_isLocalAt_commutator_sum` — the commutator with a sum.
* `ManyBody.LatticeSystem.exists_isLocalAt_of_spread` — automorphisms.

## References

* Bachmann, De Roeck and Fraas, arXiv:1705.02838, Lemma `lem:IntComm` and Lemma `lem:IofPhi`, where
  the same closure properties are proved for interactions.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV un

/-- **A finite quantum lattice system**: finitely many sites on a graph, a net of observables in a
matrix algebra, and the expectations that localize the observables. For a spin system these are the
supported operators and the normalized partial traces; the even operators of lattice fermions are
another example. -/
structure LatticeSystem where
  /-- The sites. -/
  V : Type uV
  [fintypeV : Fintype V]
  [decidableEqV : DecidableEq V]
  /-- The graph whose distance measures locality. -/
  graph : SimpleGraph V
  /-- The basis of the Hilbert space. -/
  n : Type un
  [fintypeN : Fintype n]
  [decidableEqN : DecidableEq n]
  /-- The observables of a region. -/
  region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)
  /-- The operators of a region that commute with the observables of disjoint regions. -/
  field : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)
  /-- The expectation onto a region. -/
  expect : Finset V → Matrix n n ℂ → Matrix n n ℂ
  [isObservableNet : IsObservableNet region field]
  [isLocalExpectation : IsLocalExpectation region field expect]

namespace LatticeSystem

attribute [instance] fintypeV decidableEqV fintypeN decidableEqN isObservableNet isLocalExpectation

/-- The operators of the system. -/
abbrev Op (S : LatticeSystem.{uV, un}) : Type un := Matrix S.n S.n ℂ

/-- **Polynomial growth of the balls**: a ball of radius `r` has at most `κ (r + 1)^D` sites. This
is the condition that the lattice is `D`-dimensional in arXiv:1705.02838, eq. `ddim`. -/
def HasBallGrowth (S : LatticeSystem.{uV, un}) (κ : ℝ) (D : ℕ) : Prop :=
  ∀ (x : S.V) (r : ℕ), ((graphBall S.graph x r).card : ℝ) ≤ κ * ((r : ℝ) + 1) ^ D

/-- **Almost local observables.** The observable `A` has norm at most `c`, and its expectation onto
the ball of radius `l` about `x` approximates it up to `c (l + 1)^{-q}`. -/
structure IsLocalAt (S : LatticeSystem.{uV, un}) (x : S.V) (q : ℕ) (c : ℝ) (A : S.Op) : Prop where
  /-- `A` is an observable. -/
  mem : A ∈ S.region Finset.univ
  /-- The norm bound. -/
  norm_le : ‖A‖ ≤ c
  /-- The localization error. -/
  sub_le : ∀ l : ℕ, ‖A - S.expect (graphBall S.graph x l) A‖ ≤ c / ((l : ℝ) + 1) ^ q

variable {S : LatticeSystem.{uV, un}}

section Expect

variable (S) in
theorem expect_isLinearMap (D : Finset S.V) : IsLinearMap ℂ (S.expect D) :=
  IsLocalExpectation.isLinearMap (region := S.region) D

theorem norm_expect_le (D : Finset S.V) (A : S.Op) : ‖S.expect D A‖ ≤ ‖A‖ :=
  IsLocalExpectation.norm_le (region := S.region) D A

theorem expect_mem {D : Finset S.V} {A : S.Op} (hA : A ∈ S.region Finset.univ) :
    S.expect D A ∈ S.region D := IsLocalExpectation.mem D A hA

theorem region_mono {D D' : Finset S.V} (h : D ⊆ D') {A : S.Op} (hA : A ∈ S.region D) :
    A ∈ S.region D' := IsLocalNet.mono h hA

/-- An observable of a region is approximated by its expectation onto a larger region at least half
as well as by any observable of a smaller one. -/
theorem norm_sub_expect_le {D D' : Finset S.V} (h : D ⊆ D') (A : S.Op) {B : S.Op}
    (hB : B ∈ S.region D) : ‖A - S.expect D' A‖ ≤ 2 * ‖A - B‖ :=
  IsLocalExpectation.norm_sub_le_two_mul_norm_sub (𝓡 := S.region) D' A (region_mono h hB)

end Expect

/-- The norm of a commutator. -/
theorem norm_commutator_le_two_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le A B, norm_mul_le B A, mul_comm ‖A‖ ‖B‖]

/-- The commutator changes little when both factors do. -/
theorem norm_commutator_sub_commutator_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B A' B' : Matrix n n ℂ) :
    ‖(A * B - B * A) - (A' * B' - B' * A')‖ ≤ 2 * ‖A - A'‖ * ‖B‖ + 2 * ‖A'‖ * ‖B - B'‖ := by
  have h : (A * B - B * A) - (A' * B' - B' * A') =
      ((A - A') * B - B * (A - A')) + (A' * (B - B') - (B - B') * A') := by noncomm_ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_commutator_le_two_mul _ _)
    (norm_commutator_le_two_mul _ _))

namespace IsLocalAt

variable {x y : S.V} {q : ℕ} {c d : ℝ} {A B : S.Op}

theorem nonneg (h : S.IsLocalAt x q c A) : 0 ≤ c := (norm_nonneg A).trans h.norm_le

theorem mono_const (h : S.IsLocalAt x q c A) (hcd : c ≤ d) : S.IsLocalAt x q d A :=
  ⟨h.mem, h.norm_le.trans hcd, fun l ↦ (h.sub_le l).trans (by gcongr)⟩

theorem mono_power (h : S.IsLocalAt x q c A) {q' : ℕ} (hq : q' ≤ q) : S.IsLocalAt x q' c A :=
  ⟨h.mem, h.norm_le, fun l ↦ (h.sub_le l).trans (div_le_div_of_nonneg_left h.nonneg (by positivity)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) l]) hq))⟩

theorem add (hA : S.IsLocalAt x q c A) (hB : S.IsLocalAt x q d B) :
    S.IsLocalAt x q (c + d) (A + B) := by
  refine ⟨add_mem hA.mem hB.mem, (norm_add_le _ _).trans (add_le_add hA.norm_le hB.norm_le),
    fun l ↦ ?_⟩
  rw [(S.expect_isLinearMap _).map_add, add_sub_add_comm, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hA.sub_le l) (hB.sub_le l))

theorem smul (hA : S.IsLocalAt x q c A) (z : ℂ) : S.IsLocalAt x q (‖z‖ * c) (z • A) := by
  refine ⟨SMulMemClass.smul_mem z hA.mem, ?_, fun l ↦ ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hA.norm_le (norm_nonneg z)
  · rw [(S.expect_isLinearMap _).map_smul, ← smul_sub, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hA.sub_le l) (norm_nonneg z)

theorem zero (hc : 0 ≤ c) : S.IsLocalAt x q c 0 :=
  ⟨zero_mem _, by simpa using hc, fun l ↦ by
    rw [(S.expect_isLinearMap _).map_zero, sub_zero, norm_zero]; positivity⟩

/-- An almost local observable is unchanged by the expectation onto a ball of radius at least the
number of sites. -/
theorem expect_eq_self (hA : S.IsLocalAt x q c A) (hq : 1 ≤ q) {l : ℕ}
    (hl : Fintype.card S.V ≤ l) : S.expect (graphBall S.graph x l) A = A := by
  have h := _root_.ManyBody.regionExpectation_graphNeighborhood_eq_self (E := S.expect)
    (G := S.graph) (S := {x}) (A := A) (ε := fun l ↦ c / ((l : ℝ) + 1) ^ q)
    (Filter.Tendsto.div_atTop tendsto_const_nhds
      ((Filter.tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hq)).comp
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))
    (fun l ↦ by simpa using hA.sub_le l) hl
  simpa using h

/-- If balls of radius `m` about the two sites are disjoint, the commutator is at most
`4 c d (m + 1)^{-q}`. -/
theorem norm_commutator_le_of_disjoint (hA : S.IsLocalAt x q c A) (hB : S.IsLocalAt y q d B) {m : ℕ}
    (hm : Disjoint (graphBall S.graph x m) (graphBall S.graph y m)) :
    ‖A * B - B * A‖ ≤ 4 * c * d / ((m : ℝ) + 1) ^ q := by
  have hc := hA.nonneg
  have hd := hB.nonneg
  have h0 := (IsLocalNet.commute_of_disjoint hm (expect_mem hA.mem) (expect_mem hB.mem)).eq
  have h := norm_commutator_sub_commutator_le A B (S.expect (graphBall S.graph x m) A)
    (S.expect (graphBall S.graph y m) B)
  rw [h0, sub_self, sub_zero] at h
  refine h.trans ?_
  have h1 := mul_le_mul (hA.sub_le m) hB.norm_le (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul ((norm_expect_le (graphBall S.graph x m) A).trans hA.norm_le)
    (hB.sub_le m) (norm_nonneg _) hc
  have h3 : 4 * c * d / ((m : ℝ) + 1) ^ q =
      2 * (c / ((m : ℝ) + 1) ^ q * d) + 2 * (c * (d / ((m : ℝ) + 1) ^ q)) := by ring
  rw [h3]
  linarith

/-- **The commutator of two almost local observables** decays with the distance of their sites. -/
theorem norm_commutator_le (hA : S.IsLocalAt x q c A) (hB : S.IsLocalAt y q d B) (hq : 1 ≤ q) :
    ‖A * B - B * A‖ ≤ 4 * c * d * 3 ^ q * stretchedDecayFunction 0 1 q (S.graph.edist x y) := by
  have hc := hA.nonneg
  have hd := hB.nonneg
  have hdisj (m : ℕ) (hm : ((2 * m : ℕ) : ℕ∞) < S.graph.edist x y) :
      Disjoint (graphBall S.graph x m) (graphBall S.graph y m) := by
    refine Finset.disjoint_left.mpr fun z hz hz' ↦ hm.not_ge ?_
    rw [mem_graphBall] at hz hz'
    rw [SimpleGraph.edist_comm] at hz'
    refine S.graph.edist_triangle.trans ((add_le_add hz hz').trans ?_)
    push_cast
    rw [two_mul]
  generalize hr : S.graph.edist x y = r at hdisj ⊢
  cases r with
  | top =>
    rw [stretchedDecayFunction_top, mul_zero]
    refine ge_of_tendsto' (x := Filter.atTop) (f := fun m : ℕ ↦ 4 * c * d / ((m : ℝ) + 1) ^ q) ?_
      fun m ↦ hA.norm_commutator_le_of_disjoint hB (hdisj m (ENat.natCast_lt_top _))
    exact Filter.Tendsto.div_atTop tendsto_const_nhds
      ((Filter.tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hq)).comp
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  | coe r =>
    have hF : stretchedDecayFunction 0 1 q (r : ℕ∞) = 1 / ((r : ℝ) + 1) ^ q := by
      rw [stretchedDecayFunction_natCast]; simp
    rw [hF]
    rcases r.eq_zero_or_pos with rfl | hr0
    · have h := (norm_commutator_le_two_mul A B).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        hA.norm_le zero_le_two) hB.norm_le (norm_nonneg _) (by positivity))
      have h2 : (1 : ℝ) ≤ 3 ^ q := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, zero_add, one_pow, div_one, mul_one]
      nlinarith [mul_nonneg hc hd]
    · have h := hA.norm_commutator_le_of_disjoint hB (hdisj ((r - 1) / 2) (by
        exact_mod_cast (show 2 * ((r - 1) / 2) < r by lia)))
      refine h.trans ?_
      rw [mul_one_div, mul_div_assoc (4 * c * d), div_eq_mul_inv (4 * c * d)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← div_pow, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ q
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ three_pos]
      have : r + 1 ≤ ((r - 1) / 2 + 1) * 3 := by lia
      exact_mod_cast this

end IsLocalAt

/-! ### Sums over the sites -/

/-- Spheres are not larger than balls. -/
theorem HasBallGrowth.card_sphere_le {κ : ℝ} {D : ℕ} (hS : S.HasBallGrowth κ D) (x : S.V) (d : ℕ) :
    ((Finset.univ.filter fun y ↦ S.graph.edist x y = d).card : ℝ) ≤ κ * ((d : ℝ) + 1) ^ D := by
  refine le_trans ?_ (hS x d)
  exact Nat.cast_le.mpr (Finset.card_le_card fun y hy ↦
    mem_graphBall.mpr (Finset.mem_filter.mp hy).2.le)

/-- The sum of `(d(x, y) + 1)^{-(D + 2)}` over the sites `y` is bounded by the growth constant. -/
theorem HasBallGrowth.sum_le {κ : ℝ} {D : ℕ} (hS : S.HasBallGrowth κ D) (x : S.V) :
    ∑ y, stretchedDecayFunction 0 1 (D + 2) (S.graph.edist x y) ≤ 2 * |κ| :=
  sum_stretchedDecayFunction_le le_rfl hS.card_sphere_le x

/-- Powers of the distance split. -/
theorem stretchedDecayFunction_zero_add (p q : ℕ) (r : ℕ∞) :
    stretchedDecayFunction 0 1 ((p + q : ℕ) : ℝ) r =
      stretchedDecayFunction 0 1 p r * stretchedDecayFunction 0 1 q r := by
  cases r with
  | top => simp
  | coe r =>
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast,
      stretchedDecayFunction_natCast]
    simp only [Real.rpow_natCast, zero_mul, neg_zero, Real.exp_zero, pow_add]
    field_simp

/-- **The commutator with an extensive operator is almost local.** If `A` is almost local at `x` and
every `L y` is almost local at `y`, with a power larger by `D + 2`, then `[A, ∑ L y]` is almost
local at `x`. The constant depends on the growth of the balls and the power only.
Bachmann, De Roeck and Fraas, arXiv:1705.02838, Lemma `lem:IntComm`, for interactions. -/
theorem IsLocalAt.commutator_sum {κ : ℝ} {D : ℕ} (hS : S.HasBallGrowth κ D) {x : S.V} {q : ℕ}
    {c d : ℝ} {A : S.Op} {L : S.V → S.Op} (hA : S.IsLocalAt x (q + (D + 2)) c A)
    (hL : ∀ y, S.IsLocalAt y (q + (D + 2)) d (L y)) :
    S.IsLocalAt x q (16 * |κ| * 3 ^ (q + (D + 2)) * 2 ^ q * (c * d))
      (A * ∑ y, L y - (∑ y, L y) * A) := by
  set Q := q + (D + 2) with hQ
  set F : ℕ∞ → ℝ := stretchedDecayFunction 0 1 ((D + 2 : ℕ) : ℝ) with hFdef
  have hc := hA.nonneg
  have hd : 0 ≤ d := (hL x).nonneg
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hsum : A * ∑ y, L y - (∑ y, L y) * A = ∑ y, (A * L y - L y * A) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have hF (r) : 0 ≤ F r := stretchedDecayFunction_nonneg 0 1 _ r
  have hpair (y) : ‖A * L y - L y * A‖ ≤ 4 * c * d * 3 ^ Q *
      (stretchedDecayFunction 0 1 q (S.graph.edist x y) * F (S.graph.edist x y)) := by
    rw [hFdef, ← stretchedDecayFunction_zero_add]
    exact hA.norm_commutator_le (hL y) (by lia)
  have hN : ∑ y, F (S.graph.edist x y) ≤ 2 * |κ| := by exact_mod_cast hS.sum_le x
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
  have h3Q : (1 : ℝ) ≤ 3 ^ Q := one_le_pow₀ (by norm_num)
  have h23 : (2 : ℝ) ^ Q ≤ 3 ^ Q := pow_le_pow_left₀ zero_le_two (by norm_num) Q
  have hcd : 0 ≤ c * d := mul_nonneg hc hd
  rw [hsum]
  refine ⟨sum_mem fun y _ ↦ sub_mem (mul_mem hA.mem (hL y).mem) (mul_mem (hL y).mem hA.mem), ?_,
    fun l ↦ ?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun y ↦ 4 * c * d * 3 ^ Q *
      F (S.graph.edist x y)) fun y _ ↦ (hpair y).trans ?_).trans ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hF _)
        (stretchedDecayFunction_le_one le_rfl (by positivity) _)) (by positivity)
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hN (by positivity)).trans ?_
      have h1 : 0 ≤ |κ| * (c * d) * 3 ^ Q := by positivity
      nlinarith
  · set h := l / 2 with hh
    have hl : (l : ℝ) + 1 ≤ 2 * ((h : ℝ) + 1) := by exact_mod_cast (show l + 1 ≤ 2 * (h + 1) by lia)
    have hterm (y) : ‖(A * L y - L y * A) - S.expect (graphBall S.graph x l)
        (A * L y - L y * A)‖ ≤ 8 * (c * d) * 3 ^ Q * (2 ^ q / ((l : ℝ) + 1) ^ q) *
          F (S.graph.edist x y) := by
      by_cases hy : S.graph.edist x y ≤ h
      · -- the sites near `x`: replace both factors by observables of the ball of radius `l`
        set A' := S.expect (graphBall S.graph x l) A
        set L' := S.expect (graphBall S.graph y h) (L y)
        have hsub : graphBall S.graph y h ⊆ graphBall S.graph x l := fun z hz ↦ by
          rw [mem_graphBall] at hz ⊢
          exact S.graph.edist_triangle.trans ((add_le_add hy hz).trans (by
            exact_mod_cast (show h + h ≤ l by lia)))
        have hA' : A' ∈ S.region (graphBall S.graph x l) := expect_mem hA.mem
        have hL' : L' ∈ S.region (graphBall S.graph x l) :=
          region_mono hsub (expect_mem (hL y).mem)
        refine (norm_sub_expect_le subset_rfl _
          (sub_mem (mul_mem hA' hL') (mul_mem hL' hA'))).trans ?_
        have h1 := norm_commutator_sub_commutator_le A (L y) A' L'
        have h2 := mul_le_mul (hA.sub_le l) (hL y).norm_le (norm_nonneg _) (by positivity)
        have h3 := mul_le_mul ((norm_expect_le (graphBall S.graph x l) A).trans hA.norm_le)
          ((hL y).sub_le h) (norm_nonneg _) hc
        have h4 : 1 / ((h : ℝ) + 1) ^ Q ≤ 2 ^ Q / ((l : ℝ) + 1) ^ Q := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hl Q
        have h5 : 1 / ((l : ℝ) + 1) ^ Q ≤ 1 / ((l : ℝ) + 1) ^ q * F (S.graph.edist x y) := by
          rw [hQ, pow_add, ← one_div_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h6 := antitone_stretchedDecayFunction le_rfl zero_le_one ((D + 2 : ℕ) : ℝ)
            (Nat.cast_nonneg _) (hy.trans (Nat.cast_le.mpr (show h ≤ l by lia)))
          refine le_trans (le_of_eq ?_) h6
          rw [stretchedDecayFunction_natCast]
          simp only [Real.rpow_natCast, zero_mul, neg_zero, Real.exp_zero]
        have h7 : c / ((l : ℝ) + 1) ^ Q * d + c * (d / ((h : ℝ) + 1) ^ Q) ≤
            (c * d) * (2 * 3 ^ Q) * (1 / ((l : ℝ) + 1) ^ Q) := by
          have h8 := mul_le_mul_of_nonneg_left h4 hcd
          have h9 : 0 ≤ (c * d) * (1 / ((l : ℝ) + 1) ^ Q) := by positivity
          have h10 : c * (d / ((h : ℝ) + 1) ^ Q) = c * d * (1 / ((h : ℝ) + 1) ^ Q) := by ring
          have h11 : c / ((l : ℝ) + 1) ^ Q * d = c * d * (1 / ((l : ℝ) + 1) ^ Q) := by ring
          have h12 : c * d * (2 ^ Q / ((l : ℝ) + 1) ^ Q) =
            (c * d * (1 / ((l : ℝ) + 1) ^ Q)) * 2 ^ Q := by ring
          rw [h10, h11]
          rw [h12] at h8
          nlinarith
        have h13 := mul_le_mul_of_nonneg_left h5
          (show 0 ≤ (c * d) * (2 * 3 ^ Q) by positivity)
        have h14 : 0 ≤ c * d * 3 ^ Q * (1 / ((l : ℝ) + 1) ^ q) * F (S.graph.edist x y) :=
          mul_nonneg (by positivity) (hF _)
        calc 2 * ‖(A * L y - L y * A) - (A' * L' - L' * A')‖
            ≤ 4 * (c / ((l : ℝ) + 1) ^ Q * d + c * (d / ((h : ℝ) + 1) ^ Q)) := by linarith
          _ ≤ 8 * (c * d * 3 ^ Q * (1 / ((l : ℝ) + 1) ^ q) * F (S.graph.edist x y)) := by linarith
          _ ≤ 8 * (c * d * 3 ^ Q * (1 / ((l : ℝ) + 1) ^ q) * F (S.graph.edist x y)) * 2 ^ q :=
            le_mul_of_one_le_right (by positivity) h2q
          _ = _ := by ring
      · -- the sites far from `x`: the commutator itself is small
        have h1 := norm_sub_le (A * L y - L y * A)
          (S.expect (graphBall S.graph x l) (A * L y - L y * A))
        have h2 := norm_expect_le (graphBall S.graph x l) (A * L y - L y * A)
        have h3 : stretchedDecayFunction 0 1 (q : ℝ) (S.graph.edist x y) ≤
            2 ^ q / ((l : ℝ) + 1) ^ q := by
          refine (antitone_stretchedDecayFunction le_rfl zero_le_one (q : ℝ) (Nat.cast_nonneg _)
            (not_le.mp hy).le).trans ?_
          rw [stretchedDecayFunction_natCast]
          simp only [Real.rpow_natCast, zero_mul, neg_zero, Real.exp_zero]
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hl q
        have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3
          (hF (S.graph.edist x y))) (show 0 ≤ 4 * c * d * 3 ^ Q by positivity)
        calc _ ≤ 2 * (4 * c * d * 3 ^ Q * (2 ^ q / ((l : ℝ) + 1) ^ q * F (S.graph.edist x y))) := by
              linarith [hpair y]
          _ = _ := by ring
    have hE : S.expect (graphBall S.graph x l) (∑ y, (A * L y - L y * A)) =
        ∑ y, S.expect (graphBall S.graph x l) (A * L y - L y * A) :=
      map_sum ((S.expect_isLinearMap (graphBall S.graph x l)).mk' _) _ _
    rw [hE, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ ↦ hterm y).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hN (by positivity)).trans (le_of_eq ?_)
    ring

/-- **Automorphisms that spread observables slowly preserve almost locality.** -/
theorem IsLocalAt.of_spread {κ : ℝ} {D : ℕ} (hS : S.HasBallGrowth κ D) {x : S.V} {q : ℕ}
    {c b : ℝ} {A : S.Op} (hA : S.IsLocalAt x q c A) (hb : 0 ≤ b) {τ : S.Op → S.Op}
    (hsub : ∀ A B, τ (A - B) = τ A - τ B) (hnorm : ∀ A, ‖τ A‖ = ‖A‖)
    (hmem : ∀ A ∈ S.region Finset.univ, τ A ∈ S.region Finset.univ)
    (hτ : ∀ X : Finset S.V, ∀ B ∈ S.region X, ∀ l : ℕ,
      ‖τ B - S.expect (graphNeighborhood S.graph X l) (τ B)‖ ≤
        ‖B‖ * X.card * (b / ((l : ℝ) + 1) ^ (q + D))) :
    S.IsLocalAt x q (2 ^ (q + 1) * (1 + |κ| * b) * c) (τ A) := by
  have hc := hA.nonneg
  have h2q : (1 : ℝ) ≤ 2 ^ (q + 1) := one_le_pow₀ one_le_two
  have hκ : 0 ≤ |κ| * b := by positivity
  refine ⟨hmem A hA.mem, ?_, fun l ↦ ?_⟩
  · rw [hnorm]
    exact hA.norm_le.trans (le_mul_of_one_le_left hc (one_le_mul_of_one_le_of_one_le h2q
      (by linarith)))
  set m := l / 2 with hm
  set A' := S.expect (graphBall S.graph x m) A with hA'
  set X := graphBall S.graph x m with hX
  have hA'X : A' ∈ S.region X := expect_mem hA.mem
  have hsubset : graphNeighborhood S.graph X m ⊆ graphBall S.graph x l := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := mem_graphNeighborhood.mp hz
    rw [hX, mem_graphBall] at hy
    rw [mem_graphBall]
    exact S.graph.edist_triangle.trans ((add_le_add hy hyz).trans (by
      exact_mod_cast (show m + m ≤ l by lia)))
  have hl : (l : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show l + 1 ≤ 2 * (m + 1) by lia)
  have hmq : 1 / ((m : ℝ) + 1) ^ q ≤ 2 ^ q / ((l : ℝ) + 1) ^ q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hl q
  have hA'mem : A' ∈ S.region Finset.univ := region_mono (Finset.subset_univ _) hA'X
  refine (norm_sub_expect_le hsubset (τ A) (expect_mem (hmem A' hA'mem))).trans ?_
  have h1 : ‖τ A - τ A'‖ ≤ c / ((m : ℝ) + 1) ^ q := by
    rw [← hsub, hnorm]; exact hA.sub_le m
  have h2 := hτ X A' hA'X m
  have h3 : ‖A'‖ * X.card * (b / ((m : ℝ) + 1) ^ (q + D)) ≤
      c * (|κ| * b) * (1 / ((m : ℝ) + 1) ^ q) := by
    have h4 : (X.card : ℝ) ≤ |κ| * ((m : ℝ) + 1) ^ D :=
      (hS x m).trans (mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity))
    have h5 := mul_le_mul ((norm_expect_le X A).trans hA.norm_le) h4 (Nat.cast_nonneg _) hc
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
    rw [pow_add]
    field_simp
  have h6 : ‖τ A - S.expect (graphNeighborhood S.graph X m) (τ A')‖ ≤
      (1 + |κ| * b) * c * (1 / ((m : ℝ) + 1) ^ q) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (τ A') _).trans ((add_le_add h1
      (h2.trans h3)).trans (le_of_eq ?_))
    ring
  have h7 := mul_le_mul_of_nonneg_left hmq (show 0 ≤ (1 + |κ| * b) * c by positivity)
  calc _ ≤ 2 * ((1 + |κ| * b) * c * (2 ^ q / ((l : ℝ) + 1) ^ q)) := by linarith
    _ = _ := by rw [pow_succ]; ring

/-- **The commutator of an extensive operator with a spread observable.** Let `B` be approximated by
its expectation onto the neighbourhood of radius `l` of `X` up to `b (l + 1)^{-(D + 2)}` for every
`l ≥ L`. Its commutator with a sum of almost local observables is bounded by the number of sites
within a distance of order `L` of `X`, up to a multiple of the number of sites of `X`. -/
theorem norm_commutator_sum_le_of_spread {κ : ℝ} {D : ℕ} (hS : S.HasBallGrowth κ D) {c : ℝ}
    {r : S.V → S.Op} (hr : ∀ x, S.IsLocalAt x (D + 2) c (r x)) {X : Finset S.V} {B : S.Op}
    (hBm : B ∈ S.region Finset.univ) {β b : ℝ} (hB : ‖B‖ ≤ β) (hb : 0 ≤ b) (L : ℕ)
    (hs : ∀ l, L ≤ l → ‖B - S.expect (graphNeighborhood S.graph X l) B‖ ≤
      b / ((l : ℝ) + 1) ^ (D + 2)) :
    ‖(∑ x, r x) * B - B * ∑ x, r x‖ ≤
      |c| * X.card * (2 * |κ| * (2 * (L : ℝ) + 2) ^ D * β + 4 * |κ| * 3 ^ (D + 2) * (β + b)) := by
  have hβ : 0 ≤ β := (norm_nonneg B).trans hB
  set F : ℕ∞ → ℝ := stretchedDecayFunction 0 1 ((D + 2 : ℕ) : ℝ) with hFdef
  have hF0 (d) : 0 ≤ F d := stretchedDecayFunction_nonneg 0 1 _ d
  have hr' (x) : S.IsLocalAt x (D + 2) |c| (r x) := (hr x).mono_const (le_abs_self c)
  set N := graphNeighborhood S.graph X (2 * L + 1) with hN
  -- a term whose ball of radius `l` is disjoint from the neighbourhood
  have hdisj (x : S.V) (l : ℕ) (hl : L ≤ l) (hx : ∀ y ∈ X, ((2 * l : ℕ) : ℕ∞) < S.graph.edist x y) :
      ‖r x * B - B * r x‖ ≤ 2 * |c| * (β + b) / ((l : ℝ) + 1) ^ (D + 2) := by
    have hd : Disjoint (graphBall S.graph x l) (graphNeighborhood S.graph X l) := by
      refine Finset.disjoint_left.mpr fun z hz hz' ↦ ?_
      obtain ⟨y, hy, hzy⟩ := mem_graphNeighborhood.mp hz'
      refine (hx y hy).not_ge ?_
      rw [mem_graphBall] at hz
      rw [SimpleGraph.edist_comm] at hzy
      refine S.graph.edist_triangle.trans ((add_le_add hz hzy).trans ?_)
      push_cast
      rw [two_mul]
    have h0 := (IsLocalNet.commute_of_disjoint hd (expect_mem (hr x).mem) (expect_mem hBm)).eq
    have h := norm_commutator_sub_commutator_le (r x) B (S.expect (graphBall S.graph x l) (r x))
      (S.expect (graphNeighborhood S.graph X l) B)
    rw [h0, sub_self, sub_zero] at h
    have h1 := (hr' x).sub_le l
    have h2 := (norm_expect_le (graphBall S.graph x l) (r x)).trans (hr' x).norm_le
    calc _ ≤ 2 * (|c| / ((l : ℝ) + 1) ^ (D + 2)) * β +
          2 * |c| * (b / ((l : ℝ) + 1) ^ (D + 2)) :=
          h.trans (add_le_add (by gcongr) (by gcongr; exact hs l hl))
      _ = _ := by ring
  have hout (x : S.V) (hx : x ∉ N) :
      ‖r x * B - B * r x‖ ≤ 2 * |c| * (β + b) * 3 ^ (D + 2) * ∑ y ∈ X, F (S.graph.edist x y) := by
    have hRHS : 0 ≤ 2 * |c| * (β + b) * 3 ^ (D + 2) * ∑ y ∈ X, F (S.graph.edist x y) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ hF0 _)
    by_cases htop : ∀ y ∈ X, S.graph.edist x y = ⊤
    · refine le_trans ?_ hRHS
      refine ge_of_tendsto (x := Filter.atTop)
        (f := fun m : ℕ ↦ 2 * |c| * (β + b) / ((m : ℝ) + 1) ^ (D + 2))
        (Filter.Tendsto.div_atTop tendsto_const_nhds
          ((Filter.tendsto_pow_atTop (by lia)).comp
            (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))) ?_
      filter_upwards [Filter.eventually_ge_atTop L] with m hm
      exact hdisj x m hm fun y hy ↦ by rw [htop y hy]; exact ENat.natCast_lt_top _
    · push Not at htop
      obtain ⟨y₀, hy₀, hne⟩ := htop
      obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image X (fun y ↦ S.graph.edist x y) ⟨y₀, hy₀⟩
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top hne (hmin y₀ hy₀))
      have hdL : 2 * L + 1 < d := by
        by_contra h
        refine hx (mem_graphNeighborhood.mpr ⟨y, hy, ?_⟩)
        rw [SimpleGraph.edist_comm, ← hd]
        exact_mod_cast not_lt.mp h
      refine (hdisj x ((d - 1) / 2) (by lia) fun z hz ↦ lt_of_lt_of_le ?_ (hmin z hz)).trans ?_
      · change ((2 * ((d - 1) / 2) : ℕ) : ℕ∞) < S.graph.edist x y
        rw [← hd]
        exact_mod_cast (show 2 * ((d - 1) / 2) < d by lia)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun y ↦ F (S.graph.edist x y)) (fun y _ ↦ hF0 _) hy) (by positivity))
        simp only [← hd, hFdef, stretchedDecayFunction_natCast, Real.rpow_natCast, zero_mul,
          neg_zero, Real.exp_zero]
        rw [mul_assoc _ (3 ^ (D + 2)), mul_one_div, div_eq_mul_inv (2 * |c| * (β + b))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← div_pow, ← inv_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (D + 2)
        rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ three_pos]
        have : d + 1 ≤ ((d - 1) / 2 + 1) * 3 := by lia
        exact_mod_cast this
  have hcard : (N.card : ℝ) ≤ X.card * (|κ| * (2 * (L : ℝ) + 2) ^ D) := by
    have h1 : N ⊆ X.biUnion fun y ↦ graphBall S.graph y (2 * L + 1) := fun z hz ↦ by
      obtain ⟨y, hy, hzy⟩ := mem_graphNeighborhood.mp hz
      exact Finset.mem_biUnion.mpr ⟨y, hy, mem_graphBall.mpr hzy⟩
    calc (N.card : ℝ) ≤ ∑ y ∈ X, ((graphBall S.graph y (2 * L + 1)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ X, |κ| * (2 * (L : ℝ) + 2) ^ D := by
          refine Finset.sum_le_sum fun y _ ↦ (hS y _).trans ?_
          have h2 : (((2 * L + 1 : ℕ) : ℝ) + 1) = 2 * (L : ℝ) + 2 := by push_cast; ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hin (x : S.V) : ‖r x * B - B * r x‖ ≤ 2 * |c| * β :=
    (norm_commutator_le_two_mul _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hr' x).norm_le
      zero_le_two) hB (norm_nonneg _) (by positivity))
  have hsplit : (∑ x, r x) * B - B * ∑ x, r x = ∑ x, (r x * B - B * r x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  calc _ ≤ ∑ x, ‖r x * B - B * r x‖ := by rw [hsplit]; exact norm_sum_le _ _
    _ = ∑ x ∈ N, ‖r x * B - B * r x‖ + ∑ x ∈ Nᶜ, ‖r x * B - B * r x‖ :=
        (Finset.sum_add_sum_compl N _).symm
    _ ≤ ∑ _x ∈ N, 2 * |c| * β + ∑ x ∈ Nᶜ,
          2 * |c| * (β + b) * 3 ^ (D + 2) * ∑ y ∈ X, F (S.graph.edist x y) :=
        add_le_add (Finset.sum_le_sum fun x _ ↦ hin x)
          (Finset.sum_le_sum fun x hx ↦ hout x (Finset.mem_compl.mp hx))
    _ ≤ X.card * (|κ| * (2 * (L : ℝ) + 2) ^ D) * (2 * |c| * β) +
          2 * |c| * (β + b) * 3 ^ (D + 2) * (X.card * (2 * |κ|)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        refine add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
          Finset.sum_nonneg fun y _ ↦ hF0 _).trans ?_
        rw [Finset.sum_comm, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ ?_
        simp only [S.graph.edist_comm (v := y)]
        exact_mod_cast hS.sum_le y
    _ = _ := by ring

end LatticeSystem

end ManyBody
