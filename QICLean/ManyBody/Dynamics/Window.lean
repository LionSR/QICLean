/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Pulse
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.ManyBody.Sites.Twirl
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import QICLean.ManyBody.Dynamics.HeisenbergEvolution

/-!
# Localized tests for propagation in anisotropic networks

Estimate a signal in one direction while charging rapid motion in another
direction at a reduced rate. Each local test has a core and a buffer of
width w. A parameter s measures how far the test can extend into its buffer.
Its longitudinal weight is discounted by exp(-penalty * s).

Maximize a commutator over all such tests. If the cores cover each enlarged
support cheaply enough, a maximizer still has space in its buffer. Transport
that test backwards with just the fast part of the Hamiltonian, increasing s
at a rate controlled by the local interactions. In the commutator derivative
the fast part cancels. A second rotating frame selects which observable
to commute with each remaining term. This leaves the local rate multiplied
by the penalty, plus the charge for these terms. No time slicing or time
regularity of the generator is needed.

## Main results

* `Spare.maximizer` gives slack in the support constraints at a maximum.
* `LocalRate.of_sum` controls transverse motion by sums incident to single sites.
* `Test.external_le` charges for weak interactions and for the rim of the buffer.
* `Test.edge_le` uses the error of just one site on a crossing interaction.
* `Test.interaction_le` uses only a cover of the interaction's support.
* `gauge_le` is a differential comparison along absolutely continuous paths.
* `control_comm_le` applies the bound to time-dependent Hamiltonian controls.
-/

@[expose] public section

open Matrix Set Metric Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace ManyBody.WeakLink

/-- A finite family of windows. Position measures progress in the direction
of interest. Radius measures transverse distance from the core of a window. -/
structure Window (V I : Type*) where
  /-- Distance that can be spent spreading in the transverse directions. -/
  width : ℕ
  /-- The buffer has positive thickness. -/
  pos : 0 < width
  /-- Penalty for expanding the test. -/
  penalty : ℝ
  /-- A larger test is no more expensive to bound. -/
  nonneg : 0 ≤ penalty
  /-- Longitudinal position of each window. -/
  level : I → ℝ
  /-- Transverse distance to a window's core on the sites of the system. -/
  radius : I → V → ℕ

namespace Window

variable {V I : Type*} [Fintype V] [DecidableEq V] [Finite I]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem expectation_inter {D S : Finset V} {A : Op}
    (hA : A ∈ supportedOperators X S) :
    regionExpectation D A ∈ supportedOperators X (D ∩ S) := by
  let B := regionExpectation D A
  have he : ‖B - regionExpectation (D ∩ S) B‖ ≤ 0 := by
    have h := norm_sub_regionExpectation_le (D ∩ S) B 0 fun y hy U hU _ ↦ by
      by_cases hd : y ∈ D
      · have hs : y ∉ S := fun h ↦ hy (Finset.mem_inter.mpr ⟨hd, h⟩)
        have hc := commute_of_mem_supportedOperators_of_disjoint hA hU
          (Finset.disjoint_singleton_right.mpr hs)
        have hU' := supportedOperators_mono (Finset.singleton_subset_iff.mpr hd) hU
        have h₁ := regionExpectation_mul_mul (A := A) hU' (one_mem _)
        have h₂ := regionExpectation_mul_mul (A := A) (one_mem _) hU'
        rw [← hc.eq, mul_one, mul_one] at h₁
        rw [one_mul, one_mul] at h₂
        change ‖B * U - U * B‖ ≤ 0
        unfold B
        rw [← h₁, ← h₂, sub_self, norm_zero]
      have hc := commute_of_mem_supportedOperators_of_disjoint
        (regionExpectation_mem_supportedOperators D A) hU
        (Finset.disjoint_singleton_right.mpr hd)
      rw [hc.eq, sub_self, norm_zero]
      exact le_rfl
    simpa using h
  have h := sub_eq_zero.mp (norm_le_zero_iff.mp he)
  change B ∈ supportedOperators X (D ∩ S)
  rw [h]
  exact regionExpectation_mem_supportedOperators _ _

omit [Finite I] in
private theorem localize_cover (A : Op) (D : I → Finset V) (s : Finset I) (δ : I → ℝ)
    (h : ∀ i ∈ s, ‖A - regionExpectation (D i)ᶜ A‖ ≤ δ i) :
    ∃ B ∈ supportedOperators X (s.biUnion D)ᶜ, ‖A - B‖ ≤ ∑ i ∈ s, δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, by simp [supportedOperators_univ], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B, hB, hb⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    rw [Finset.biUnion_insert, Finset.compl_union, Finset.sum_insert hi]
    refine ⟨_, expectation_inter hB, ?_⟩
    let K := (D i)ᶜ
    refine (norm_sub_le_norm_sub_add_norm_sub A (regionExpectation K A) _).trans ?_
    rw [← regionExpectation_sub]
    exact add_le_add (h i (Finset.mem_insert_self _ _))
      ((norm_regionExpectation_le (A - B)).trans hb)

private theorem localize_sites (B : Op) (s : Finset V) (δ : ℝ)
    (h : ∀ y ∈ s, ‖B - regionExpectation {y}ᶜ B‖ ≤ δ) :
    ∃ C ∈ supportedOperators X sᶜ, ‖B - C‖ ≤ s.card * δ := by
  have he := localize_cover B (fun y ↦ {y}) s (fun _ ↦ δ) h
  simpa [nsmul_eq_mul] using he

variable (W : Window V I)

/-- Test supports with no buffer. -/
def core (i : I) := left (W.radius i) 1

/-- Enlarged supports used while propagating a test. -/
def shell (i : I) := left (W.radius i) (W.width + 1)

/-- A localized observable, allowed to spread a distance τ into the buffer.
The constraints use the norm lost on averaging out each individual site. -/
def Test (i : I) (τ : ℝ) (B : Op) : Prop :=
  B ∈ supportedOperators X (W.shell i) ∧ ‖B‖ ≤ 1 ∧
    ∀ y : V, ‖B - regionExpectation {y}ᶜ B‖ ≤ 2 * Real.exp (τ - W.radius i y)

/-- The compact domain for the test parameter and operator. -/
def choices (i : I) : Set (ℝ × Op) :=
  {z | z.1 ∈ Icc (0 : ℝ) (W.width / 2 : ℝ) ∧ W.Test i z.1 z.2}

omit [Finite I] in
private theorem compact_choices (i : I) : IsCompact (W.choices (X := X) i) := by
  have hB : IsClosed {B : Op | B ∈ supportedOperators X (W.shell i)} := by
    have he : {B : Op | B ∈ supportedOperators X (W.shell i)} =
        {B : Op | regionExpectation (W.shell i) B = B} := by
      ext B
      exact ⟨fun h ↦ regionExpectation_of_mem_supportedOperators h,
        fun h ↦ by
          change regionExpectation (W.shell i) B = B at h
          rw [← h]
          exact regionExpectation_mem_supportedOperators _ _⟩
    rw [he]
    exact isClosed_eq (regionExpectationCLM _).continuous continuous_id
  refine ((isCompact_Icc (a := 0) (b := (W.width / 2 : ℝ))).prod
    (isCompact_closedBall (0 : Op) 1)).of_isClosed_subset ?_ ?_
  · have hc : Continuous (fun z : ℝ × Op ↦ z.1) := continuous_fst
    have hd : Continuous (fun z : ℝ × Op ↦ z.2) := continuous_snd
    simp only [choices, Test, ofPred_and, ofPred_forall]
    refine ((isClosed_Icc (a := 0) (b := (W.width / 2 : ℝ))).preimage hc).inter
      ((hB.preimage hd).inter ((isClosed_le hd.norm (continuous_const (y := 1))).inter ?_))
    refine isClosed_iInter fun y ↦ isClosed_le
      (continuous_snd.sub ((regionExpectationCLM (X := X) {y}ᶜ).continuous.comp
        continuous_snd)).norm ?_
    exact continuous_const.mul (continuous_fst.sub continuous_const).rexp
  rintro z ⟨hτ, _, hn, _⟩
  exact ⟨hτ, by rw [mem_closedBall, dist_zero_right]; exact hn⟩

/-- Scores of all admissible tests against A. -/
noncomputable def values (A : Op) : Set ℝ :=
  ⋃ i : I, (fun z : ℝ × Op ↦ Real.exp (W.level i - W.penalty * z.1) *
    ‖A * z.2 - z.2 * A‖) '' W.choices i

/-- Maximum weighted commutator over the localized tests in all windows. -/
noncomputable def gauge (A : Op) := sSup (W.values A)

private theorem compact_values (A : Op) : IsCompact (W.values A) := by
  refine isCompact_iUnion fun i ↦ (W.compact_choices i).image ?_
  fun_prop

variable {W} {i : I} {s : ℝ}

variable {A B : Matrix (Config X) (Config X) ℂ}

omit [Finite I] in
/-- A norm-one test on the core uses no buffer. -/
theorem test_core (hB : B ∈ supportedOperators X (W.core i)) (hn : ‖B‖ ≤ 1) :
    W.Test i 0 B := by
  have hsub : W.core i ⊆ W.shell i := by
    intro x hx
    simp only [core, shell, left, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le (Nat.succ_le_succ (Nat.zero_le _))⟩
  refine ⟨supportedOperators_mono hsub hB, hn, fun y ↦ ?_⟩
  by_cases hy : y ∈ W.core i
  · have h0 : W.radius i y = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (Finset.mem_filter.mp hy).2)
    rw [h0, Nat.cast_zero, sub_zero, Real.exp_zero, mul_one]
    exact (norm_sub_le _ _).trans (by linarith [norm_regionExpectation_le (D := {y}ᶜ) B])
  have h := regionExpectation_of_mem_supportedOperators
    (supportedOperators_mono (Finset.subset_compl_comm.mp
      (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hy))) hB)
  rw [h, sub_self, norm_zero]
  positivity

/-- Every admissible commutator is controlled by the same gauge. -/
theorem Test.le_gauge (h : W.Test i s B) (hs : s ∈ Icc (0 : ℝ) (W.width / 2 : ℝ))
    (A : Op) :
    Real.exp (W.level i - W.penalty * s) * ‖A * B - B * A‖ ≤ W.gauge A :=
  le_csSup (W.compact_values A).bddAbove (mem_iUnion.mpr
    ⟨i, (s,B), ⟨hs, h⟩, rfl⟩)

/-- Tests on the core are charged only the longitudinal weight. -/
theorem core_le_gauge (hB : B ∈ supportedOperators X (W.core i)) (hn : ‖B‖ ≤ 1) (A : Op) :
    Real.exp (W.level i) * ‖A * B - B * A‖ ≤ W.gauge A := by
  simpa only [mul_zero, sub_zero] using
    (test_core hB hn).le_gauge ⟨le_rfl, by positivity⟩ A

/-- Read out the gauge against an arbitrary observable on the core. -/
theorem comm_le_gauge (hB : B ∈ supportedOperators X (W.core i)) (A : Op) :
    Real.exp (W.level i) * ‖A * B - B * A‖ ≤ W.gauge A * ‖B‖ := by
  by_cases h : B = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have hm : ‖B‖⁻¹ • B ∈ supportedOperators X (W.core i) := by
    rw [← Complex.coe_smul]
    exact (supportedOperators X _).smul_mem hB _
  have he := core_le_gauge hm (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hn.ne']) A
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_left_comm, ← div_eq_inv_mul] at he
  exact (div_le_iff₀ hn).mp he

variable [Nonempty I]

private theorem maximizer (W : Window V I) (A : Op) :
    ∃ i s B, s ∈ Icc (0 : ℝ) (W.width / 2 : ℝ) ∧ W.Test i s B ∧
      W.gauge A = Real.exp (W.level i - W.penalty * s) * ‖A * B - B * A‖ := by
  have h : (W.values A).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_, mem_iUnion.mpr ⟨i, (0, 0), ⟨⟨le_rfl, by positivity⟩,
      test_core (zero_mem _) (by simp)⟩, rfl⟩⟩
  obtain ⟨i, ⟨s, B⟩, ⟨hs, hB⟩, he⟩ := mem_iUnion.mp ((W.compact_values A).sSup_mem h)
  exact ⟨i, s, B, hs, hB, he.symm⟩

/-- Nonnegativity of the localized commutator gauge. -/
theorem gauge_nonneg (W : Window V I) (A : Op) : 0 ≤ W.gauge A := by
  obtain ⟨_, _, _, _, _, he⟩ := W.maximizer A
  rw [he]
  positivity

omit [Nonempty I] in
private theorem score_sub (hB : W.Test i s B) (hs : s ∈ Icc (0 : ℝ) (W.width / 2 : ℝ))
    (A C : Op) :
    Real.exp (W.level i - W.penalty * s) * ‖A * B - B * A‖ - W.gauge C ≤
      2 * Real.exp (W.level i) * ‖A - C‖ := by
  refine (sub_le_sub_left (hB.le_gauge hs C) _).trans ?_
  rw [← mul_sub, mul_assoc, mul_left_comm]
  calc
    _ ≤ Real.exp (W.level i - W.penalty * s) *
        ‖(A * B - B * A) - (C * B - B * C)‖ := by
      exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (Real.exp_pos _).le
    _ = Real.exp (W.level i - W.penalty * s) * ‖(A - C) * B - B * (A - C)‖ := by
      rw [sub_mul, mul_sub]
      congr 2
      abel
    _ ≤ Real.exp (W.level i) * (2 * ‖B‖ * ‖A - C‖) :=
      mul_le_mul (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg W.nonneg hs.1)))
        (norm_commutator_le _ _) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc 2]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hB.2.1

/-- The gauge is Lipschitz even though the maximizing test can change. -/
theorem gauge_lipschitz (W : Window V I) :
    ∃ K, LipschitzWith K (W.gauge (X := X)) := by
  obtain ⟨c,hc⟩ := (Set.finite_range W.level).bddAbove
  have h (A B : Op) : W.gauge A - W.gauge B ≤ 2 * Real.exp c * ‖A - B‖ := by
    obtain ⟨i,s,C,hs,ht,he⟩ := W.maximizer A
    rw [he]
    refine (score_sub ht hs A B).trans ?_
    gcongr
    exact hc (mem_range_self _)
  refine ⟨⟨2 * Real.exp c, by positivity⟩, LipschitzWith.of_dist_le_mul fun A B ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨h A B, by rw [norm_sub_rev]; exact h B A⟩

/-- An input supported away from every positive window starts with no
exponential cost. -/
theorem gauge_initial (h : ∀ i, 0 < W.level i →
    A ∈ supportedOperators X (W.shell i)ᶜ) : W.gauge A ≤ 2 * ‖A‖ := by
  obtain ⟨i,s,B,hs,ht,he⟩ := W.maximizer A
  rw [he]
  rcases le_or_gt (W.level i) 0 with hi | hi
  · refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      ((sub_le_self _ (mul_nonneg W.nonneg hs.1)).trans hi))).trans
      ((norm_commutator_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ht.2.1)
      (norm_nonneg _)
  rw [(commute_of_mem_supportedOperators_of_disjoint (h i hi) ht.1 disjoint_compl_left).eq,
    sub_self, norm_zero, mul_zero]
  positivity

/-- A cover of D by cores, charged at their relative longitudinal weights. -/
def Covered (W : Window V I) (i : I) (D : Finset V) (K : ℝ) : Prop :=
  ∃ s : Finset I, D ⊆ s.biUnion W.core ∧
    ∑ j ∈ s, Real.exp (W.level i - W.level j) ≤ K

/-- A possibly nonlocal observable is controlled by the total weight of a
cover of its support. Overlaps among the cores are allowed. -/
theorem Covered.comm_le {D : Finset V} {K : ℝ} (h : W.Covered i D K)
    (hB : B ∈ supportedOperators X D) (A : Op) :
    Real.exp (W.level i) * ‖A * B - B * A‖ ≤ 2 * K * ‖B‖ * W.gauge A := by
  obtain ⟨s, hs, hK⟩ := h
  have hd (j : I) (_ : j ∈ s) :
      ‖A - regionExpectation (W.core j)ᶜ A‖ ≤ Real.exp (-W.level j) * W.gauge A := by
    refine norm_sub_regionExpectation_le_of_compl _ _ fun U hu hU ↦ ?_
    rw [compl_compl] at hu
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
    exact core_le_gauge hu (CStarRing.norm_le_one_of_mem_unitary hU) A
  obtain ⟨C, hc, hdist⟩ := localize_cover A W.core s _ hd
  have he := commute_of_mem_supportedOperators_of_disjoint hc
    (supportedOperators_mono hs hB) disjoint_compl_left
  have hdist' : Real.exp (W.level i) * ‖A - C‖ ≤ K * W.gauge A := by
    refine (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le).trans ?_
    rw [← Finset.sum_mul, ← mul_assoc, Finset.mul_sum]
    simp_rw [← Real.exp_add, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right hK (W.gauge_nonneg A)
  have hcomm : A * B - B * A = (A - C) * B - B * (A - C) := by
    rw [sub_mul, mul_sub, he.eq]
    abel
  rw [hcomm]
  refine (mul_le_mul_of_nonneg_left (norm_commutator_le _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hdist' (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq (by ring)

/-- At full buffer use, the weight is too small to improve on testing the
cores directly. This ensures that a maximizing test can still be expanded. -/
def Spare (W : Window V I) : Prop :=
  ∀ i : I, ∃ K : ℝ, W.Covered i (W.shell i) K ∧
    2 * K < Real.exp (W.penalty * (W.width / 2 : ℝ))

/-- Existence of a maximizing test with room for a small further expansion. -/
theorem Spare.maximizer (h : W.Spare) (A : Op) :
    ∃ i s B, s ∈ Ico (0 : ℝ) (W.width / 2 : ℝ) ∧ W.Test i s B ∧
      W.gauge A = Real.exp (W.level i - W.penalty * s) * ‖A * B - B * A‖ := by
  rcases (W.gauge_nonneg A).eq_or_lt with hm | hm
  · obtain ⟨i⟩ := ‹Nonempty I›
    have hp := W.pos
    exact ⟨i, 0, 0, ⟨le_rfl, by positivity⟩, test_core (zero_mem _) (by simp), by simp [← hm]⟩
  obtain ⟨i, s, B, hs, ht, he⟩ := W.maximizer A
  refine ⟨i, s, B, ⟨hs.1, hs.2.lt_of_ne ?_⟩, ht, he⟩
  intro hfull
  subst s
  obtain ⟨K, hc, hK⟩ := h i
  rw [Real.exp_sub, div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne'] at he
  have hK' : 0 ≤ K := by
    obtain ⟨s, _, h⟩ := hc
    exact (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans h
  have h' := (hc.comm_le ht.1 A).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) ht.2.1) hm.le)
  rw [← he, mul_comm] at h'
  exact (not_lt_of_ge h') (mul_lt_mul_of_pos_right hK hm)

section Interaction

variable {H K : Matrix (Config X) (Config X) ℂ} {R L : ℝ}

/-- Error in commuting the generator past the average over site y. -/
noncomputable def errorAt (y : V) (K B : Op) :=
  regionExpectation {y}ᶜ (K * B - B * K) -
    (K * regionExpectation {y}ᶜ B - regionExpectation {y}ᶜ B * K)

/-- A local bound on the spread within the window. It charges only the
terms that touch the site being averaged out. -/
def LocalRate (p : V → ℕ) (R : ℝ) (K : Op) : Prop :=
  ∀ (y : V) (B : Op) (δ : ℝ), 0 ≤ δ →
    (∀ z, p y ≤ p z + 1 → ‖B - regionExpectation {z}ᶜ B‖ ≤ δ) →
    ‖errorAt y K B‖ ≤ R * δ

private theorem errorAt_zero {y : V} (hK : K ∈ supportedOperators X {y}ᶜ) (B : Op) :
    errorAt y K B = 0 := by
  have h₁ := regionExpectation_mul_mul (A := B) hK (one_mem _)
  have h₂ := regionExpectation_mul_mul (A := B) (one_mem _) hK
  rw [mul_one, mul_one] at h₁
  rw [one_mul, one_mul] at h₂
  rw [errorAt, regionExpectation_sub, h₁, h₂, sub_self]

private theorem comm_local {S : Finset V} {C : Op} (hK : K ∈ supportedOperators X S)
    (hC : C ∈ supportedOperators X Sᶜ) (B : Op) :
    ‖K * B - B * K‖ ≤ 2 * ‖B - C‖ * ‖K‖ := by
  have hc := (commute_of_mem_supportedOperators_of_disjoint hK hC disjoint_compl_right).eq
  refine le_trans (le_of_eq ?_) (norm_commutator_le K (B - C))
  rw [mul_sub, sub_mul, hc]
  congr 1
  abel

private theorem errorAt_le {y : V} {S : Finset V} {δ : ℝ}
    (hK : K ∈ supportedOperators X S) (hy : y ∈ S)
    (hb : ∀ z ∈ S, ‖B - regionExpectation {z}ᶜ B‖ ≤ δ) :
    ‖errorAt y K B‖ ≤ (4 * S.card - 2 : ℝ) * ‖K‖ * δ := by
  let D := ({y} : Finset V)ᶜ
  obtain ⟨C,hc,h⟩ := localize_sites B (S.erase y) δ fun z hz ↦ hb z (Finset.mem_of_mem_erase hz)
  have he : regionExpectation D C ∈ supportedOperators X Sᶜ := by
    refine supportedOperators_mono ?_ (expectation_inter hc)
    intro z hz
    simp only [D, Finset.mem_inter, Finset.mem_compl, Finset.mem_singleton,
      Finset.mem_erase] at hz
    exact Finset.mem_compl.mpr fun h ↦ hz.2 ⟨hz.1, h⟩
  have hd : ‖regionExpectation D B - regionExpectation D C‖ ≤ ((S.card : ℝ) - 1) * δ := by
    rw [← regionExpectation_sub]
    rw [Finset.card_erase_of_mem hy, Nat.cast_sub (Finset.card_pos.mpr ⟨y, hy⟩),
      Nat.cast_one] at h
    exact (norm_regionExpectation_le _).trans h
  let P := regionExpectation D B
  let Q := K * P - P * K
  have hQ : ‖Q‖ ≤ 2 * (((S.card : ℝ) - 1) * δ) * ‖K‖ :=
    (comm_local hK he P).trans (by gcongr)
  have hB : ‖regionExpectation D (K * B - B * K) - regionExpectation D Q‖ ≤
      2 * δ * ‖K‖ := by
    rw [← regionExpectation_sub, show K * B - B * K - Q =
      K * (B - P) - (B - P) * K by unfold Q; noncomm_ring]
    exact (norm_regionExpectation_le _).trans ((norm_commutator_le _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y hy)
        (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (regionExpectation D Q) _).trans
    ((add_le_add hB ((norm_sub_le _ _).trans
      (add_le_add ((norm_regionExpectation_le _).trans hQ) hQ))).trans_eq ?_)
  ring

/-- A sufficient local rate for an interaction of range one in the
transverse coordinate. The relevant quantity is the largest weighted
sum of incident terms at a single vertex. -/
theorem LocalRate.of_sum {E : Type*} (T : Finset E) (S : E → Finset V)
    (F : E → Op) {p : V → ℕ}
    (hF : ∀ e ∈ T, F e ∈ supportedOperators X (S e))
    (hp : ∀ e ∈ T, ∀ y ∈ S e, ∀ z ∈ S e, p y ≤ p z + 1)
    (hr : ∀ y, ∑ e ∈ T with y ∈ S e, (4 * (S e).card - 2 : ℝ) * ‖F e‖ ≤ R) :
    LocalRate p R (∑ e ∈ T, F e) := by
  intro y B δ hd hb
  have hsum : errorAt y (∑ e ∈ T, F e) B = ∑ e ∈ T, errorAt y (F e) B := by
    simp only [errorAt, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← regionExpectationCLM_apply, map_sum]
    simp only [regionExpectationCLM_apply, ← Finset.sum_sub_distrib]
  rw [hsum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hr y) hd))
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split
  · rename_i hy
    exact errorAt_le (hF e he) hy fun z hz ↦ hb z (hp e he y hy z hz)
  · rename_i hy
    rw [errorAt_zero (supportedOperators_mono
      (Finset.subset_compl_comm.mp (Finset.singleton_subset_iff.mpr
        (Finset.mem_compl.mpr hy))) (hF e he)), norm_zero]

omit [Finite I] [Nonempty I] in
private theorem Test.comm_far {S : Finset V} (h : W.Test i s B)
    (hs : s ≤ (W.width / 2 : ℝ)) (hK : K ∈ supportedOperators X S)
    (hp : ∀ y ∈ S, W.width ≤ W.radius i y) :
    ‖K * B - B * K‖ ≤ 2 * (S.card * (2 * Real.exp (-(W.width / 2 : ℝ)))) * ‖K‖ := by
  obtain ⟨C, hC, hc⟩ := localize_sites B S (2 * Real.exp (-(W.width / 2 : ℝ)))
    (fun y hy ↦ (h.2.2 y).trans (by
      have h' : (W.width : ℝ) ≤ W.radius i y := by exact_mod_cast hp y hy
      gcongr
      linarith))
  exact (comm_local hK hC B).trans (by gcongr)

/-- Error remaining when B is transported by K, and the commutator
itself by H−Y, with P = H−K. Choosing Y = 0 or Y = P on any one
term places the inner commutator on the most favorable side. -/
noncomputable def commError (P Y A B : Op) :=
  A * (P * B - B * P) - (P * B - B * P) * A -
    (Y * (A * B - B * A) - (A * B - B * A) * Y)

/-- An internal Hamiltonian K moves the test at local rate R. The
second Hermitian operator Y selects a frame for the commutator.
Only the residual error is charged at rate L. -/
def Budget (W : Window V I) (R L : ℝ) (H : Op) : Prop :=
  H.IsHermitian ∧ ∀ i : I, ∃ K Y : Op,
    K.IsHermitian ∧ Y.IsHermitian ∧ K ∈ supportedOperators X (W.shell i) ∧
    LocalRate (W.radius i) R K ∧
    ∀ s ∈ Icc (0 : ℝ) (W.width / 2 : ℝ), ∀ B : Op, W.Test i s B → ∀ A : Op,
      Real.exp (W.level i) * ‖commError (H - K) Y A B‖ ≤ L * W.gauge A

/-- Estimate the charge of the remainder. Ignore terms M disjoint from
the window. Pay for the weak couplings Y throughout the window and for the
strong couplings Z only at its outer rim S, with a suppression factor. -/
theorem Test.external_le {M Y Z : Op} {S D : Finset V} {c : ℝ}
    (h : W.Test i s B) (hs : s ≤ (W.width / 2 : ℝ))
    (he : H - K = M + Y + Z) (hM : M ∈ supportedOperators X (W.shell i)ᶜ)
    (hY : Y ∈ supportedOperators X D) (hZ : Z ∈ supportedOperators X S)
    (hp : ∀ y ∈ S, W.width ≤ W.radius i y) (hS : S ⊆ D) (hD : W.shell i ⊆ D)
    (hc : W.Covered i D c) (hcn : 0 ≤ c)
    (hL : 4 * c * (‖Y‖ + S.card * (2 * Real.exp (-(W.width / 2 : ℝ))) * ‖Z‖) ≤ L)
    (A : Op) :
    let F := (H - K) * B - B * (H - K)
    Real.exp (W.level i) * ‖A * F - F * A‖ ≤ L * W.gauge A := by
  let F := (H - K) * B - B * (H - K)
  have hf : F = Y * B - B * Y + (Z * B - B * Z) := by
    have hm := (commute_of_mem_supportedOperators_of_disjoint hM h.1 disjoint_compl_left).eq
    unfold F
    rw [he, add_mul, add_mul, mul_add, mul_add, hm]
    abel
  have hb := supportedOperators_mono hD h.1
  have hz := supportedOperators_mono hS hZ
  have hF : F ∈ supportedOperators X D := by
    rw [hf]
    exact add_mem (sub_mem (mul_mem hY hb) (mul_mem hb hY))
      (sub_mem (mul_mem hz hb) (mul_mem hb hz))
  refine (hc.comm_le hF A).trans (mul_le_mul_of_nonneg_right ?_ (W.gauge_nonneg A))
  have hy : ‖Y * B - B * Y‖ ≤ 2 * ‖Y‖ :=
    (norm_commutator_le _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) h.2.1) (norm_nonneg _))
  rw [hf]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hy (h.comm_far hs hZ hp))) (by positivity : 0 ≤ 2 * c)).trans ?_
  exact le_trans (le_of_eq (by ring)) hL

omit [Finite I] [Nonempty I] in
/-- Adding one site costs at most one extra core, even if the cover
already contained that core. -/
theorem Covered.add_site {D : Finset V} {c : ℝ} {x : V} {j : I}
    (h : W.Covered i D c) (hx : x ∈ W.core j) :
    W.Covered i (insert x D) (c + Real.exp (W.level i - W.level j)) := by
  classical
  obtain ⟨s, hs, hc⟩ := h
  refine ⟨insert j s, ?_, ?_⟩
  · rw [Finset.insert_subset_iff, Finset.biUnion_insert]
    exact ⟨Finset.mem_union_left _ hx, hs.trans Finset.subset_union_right⟩
  by_cases hj : j ∈ s
  · rw [Finset.insert_eq_of_mem hj]
    exact hc.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [Finset.sum_insert hj, add_comm]
  exact add_le_add_left hc _

/-- If an interaction touches the enlarged support at just one site,
only the error at that site is charged. The cost of a whole neighboring
window is unnecessary. -/
theorem Test.edge_le {S D : Finset V} {x : V} {c : ℝ}
    (h : W.Test i s B) (hK : K ∈ supportedOperators X S)
    (hx : ∀ y ∈ S, y ∈ W.shell i → y = x)
    (hS : S ⊆ D) (hD : W.shell i ⊆ D) (hc : W.Covered i D c) (hcn : 0 ≤ c)
    (A : Op) :
    let F := K * B - B * K
    Real.exp (W.level i) * ‖A * F - F * A‖ ≤
      4 * c * min 1 (2 * Real.exp (s - W.radius i x)) * ‖K‖ * W.gauge A := by
  have hh : regionExpectation {x}ᶜ B ∈ supportedOperators X Sᶜ := by
    refine supportedOperators_mono ?_ (expectation_inter (D := {x}ᶜ) h.1)
    intro y hy
    obtain ⟨hy, hy'⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_compl.mpr fun he ↦
      (Finset.mem_compl.mp hy) (Finset.mem_singleton.mpr (hx y he hy'))
  have h₁ : ‖K * B - B * K‖ ≤ 2 * 1 * ‖K‖ := (comm_local hK (zero_mem _) B).trans (by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2.1
      (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _))
  have h₂ := (comm_local hK hh B).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.2.2 x) (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _))
  have hk := supportedOperators_mono hS hK
  have hb := supportedOperators_mono hD h.1
  have hf := sub_mem (mul_mem hk hb) (mul_mem hb hk)
  refine (hc.comm_le hf A).trans (mul_le_mul_of_nonneg_right ?_ (W.gauge_nonneg A))
  rcases le_total 1 (2 * Real.exp (s - W.radius i x)) with he | he
  · rw [min_eq_left he]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * c)).trans_eq (by ring)
  rw [min_eq_right he]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * c)).trans_eq (by ring)

/-- Use the interaction itself as a correction to the frame. Only its
support needs to be covered, even if the test occupies many cores. -/
theorem Test.interaction_le {S : Finset V} {c : ℝ}
    (h : W.Test i s B) (hK : K ∈ supportedOperators X S) (hc : W.Covered i S c)
    (A : Op) :
    Real.exp (W.level i) * ‖commError K K A B‖ ≤ 4 * c * ‖K‖ * W.gauge A := by
  rw [show commError K K A B = (A * K - K * A) * B - B * (A * K - K * A) by
    unfold commError; noncomm_ring]
  have hm := (norm_commutator_le (A * K - K * A) B).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h.2.1) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hc.comm_le hK A)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Interaction

section Derivative

private theorem eventually_of_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {c : ℝ} (hf : HasDerivAt f v 0) (hz : f 0 = 0)
    (hc : ‖v‖ < c) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f t‖ ≤ t * c := by
  have ht := (hf.tendsto_slope_zero.norm.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds hc)
  filter_upwards [ht, self_mem_nhdsWithin] with t h hpos
  change 0 < t at hpos
  change ‖t⁻¹ • (f (0 + t) - f 0)‖ < c at h
  rw [norm_smul, zero_add, hz, sub_zero, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ hpos] at h
  exact h.le

private theorem slope_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {g : ℝ → ℝ} {m c : ℝ}
    (hf : HasDerivAt f v 0) (hz : f 0 = 0) (hg : HasDerivAt g m 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t - g 0 ≤ c * ‖f t‖) : m ≤ c * ‖v‖ := by
  refine le_of_tendsto_of_tendsto (hg.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0))
    ((hf.tendsto_slope_zero.norm.mono_left (nhdsGT_le_nhdsNE 0)).const_mul c) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hpos
  change 0 < t at hpos
  simp only [zero_add, hz, sub_zero, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    smul_eq_mul]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

variable {K H : Matrix (Config X) (Config X) ℂ} {R L t : ℝ}

private theorem rotate_back (K B : Op) :
    HasDerivAt (fun u ↦ heisenbergEvolution (-K) u B) (-Complex.I • (K * B - B * K)) 0 := by
  refine (hasDerivAt_exp_conjugation_variable (Complex.I • (-K))
    (hasDerivAt_const 0 B)).congr_deriv ?_
  rw [zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, add_zero,
    smul_neg, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, ← neg_sub', ← smul_sub, neg_smul]

private noncomputable def transported (W : Window V I) (i : I) (K B : Op) (u : ℝ) : Op :=
  regionExpectation (W.shell i) (heisenbergEvolution (-K) u B)

omit [Finite I] [Nonempty I] in
private theorem Test.transport_zero (h : W.Test i s B) (K : Op) :
    W.transported i K B 0 = B := by
  simp [transported, heisenbergEvolution, regionExpectation_of_mem_supportedOperators h.1]

omit [Finite I] [Nonempty I] in
private theorem Test.deriv_transport (h : W.Test i s B)
    (hk : K ∈ supportedOperators X (W.shell i)) :
    HasDerivAt (W.transported i K B) (-Complex.I • (K * B - B * K)) 0 := by
  have hm := sub_mem (mul_mem hk h.1) (mul_mem h.1 hk)
  have h' := ((regionExpectationCLM (X := X) (W.shell i)).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt 0 (rotate_back K B)
  refine h'.congr_deriv ?_
  change regionExpectation (W.shell i) (-Complex.I • (K * B - B * K)) = _
  rw [regionExpectation_smul, regionExpectation_of_mem_supportedOperators hm]

omit [Finite I] [Nonempty I] in
private theorem Test.transport_site (h : W.Test i s B)
    (hk : K ∈ supportedOperators X (W.shell i)) (hh : K.IsHermitian)
    (hr : LocalRate (W.radius i) R K) (hp : 0 < R) (y : V) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ‖W.transported i K B u - regionExpectation {y}ᶜ (W.transported i K B u)‖ ≤
        2 * Real.exp (s + 3 * R * u - W.radius i y) := by
  let τ := s - W.radius i y
  let δ := 2 * Real.exp τ
  have hδ : 0 < δ := by unfold δ; positivity
  have herror : ‖Complex.I • errorAt y K B‖ < 3 * R * δ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (hr y B (δ * Real.exp 1) (by positivity) (fun z hz ↦
      (h.2.2 z).trans ?_)).trans_lt ?_
    · unfold δ τ
      rw [mul_assoc, ← Real.exp_add]
      have h' : (W.radius i y : ℝ) ≤ W.radius i z + 1 := by exact_mod_cast hz
      gcongr
      linarith
    · rw [← mul_assoc, mul_comm 3, mul_right_comm R δ]
      gcongr
      exact Real.exp_one_lt_three
  let D := ({y} : Finset V)ᶜ
  let P := W.transported i K B
  let Q := B - regionExpectation D B
  let f (u : ℝ) := P u - regionExpectation D (P u) - heisenbergEvolution (-K) u Q
  have hz : f 0 = 0 := by simp [f, P, h.transport_zero, heisenbergEvolution, Q]
  have hP := h.deriv_transport hk
  have hE := ((regionExpectationCLM (X := X) D).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt 0 hP
  have hf : HasDerivAt f (Complex.I • errorAt y K B) 0 := by
    refine ((hP.sub hE).sub (rotate_back K Q)).congr_deriv ?_
    change -Complex.I • (K * B - B * K) - regionExpectation D
      (-Complex.I • (K * B - B * K)) - -Complex.I • (K * Q - Q * K) = _
    rw [regionExpectation_smul]
    simp only [neg_smul, errorAt, Q, D, mul_sub, sub_mul, smul_sub]
    abel
  filter_upwards [eventually_of_slope hf hz herror] with u hu
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub (P u - regionExpectation D (P u))
    (heisenbergEvolution (-K) u Q) 0)
  rw [sub_zero, sub_zero, norm_heisenbergEvolution hh.neg] at h₁
  refine h₁.trans ((add_le_add hu (h.2.2 y)).trans ?_)
  rw [show s + 3 * R * u - W.radius i y = τ + 3 * R * u by unfold τ; ring,
    Real.exp_add, ← mul_assoc 2]
  change u * (3 * R * δ) + δ ≤ δ * Real.exp _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (3 * R * u)) hδ.le)
  ring

omit [Finite I] [Nonempty I] in
private theorem Test.transport (h : W.Test i s B) (hs : s ∈ Ico (0 : ℝ) (W.width / 2 : ℝ))
    (hk : K ∈ supportedOperators X (W.shell i)) (hh : K.IsHermitian)
    (hr : LocalRate (W.radius i) R K) (hp : 0 < R) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      s + 3 * R * u ∈ Icc (0 : ℝ) (W.width / 2 : ℝ) ∧
      W.Test i (s + 3 * R * u) (W.transported i K B u) := by
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), s + 3 * R * u < W.width / 2 :=
    ((show Continuous (fun u ↦ s + 3 * R * u) by fun_prop).continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0)).eventually (gt_mem_nhds (by simpa using hs.2))
  filter_upwards [self_mem_nhdsWithin, he,
    eventually_all.mpr (h.transport_site hk hh hr hp)] with u hu hu' hy
  change 0 < u at hu
  refine ⟨⟨add_nonneg hs.1 (by positivity), hu'.le⟩,
    regionExpectation_mem_supportedOperators _ _, ?_, hy⟩
  exact (norm_regionExpectation_le _).trans ((norm_heisenbergEvolution hh.neg u B).le.trans h.2.1)

variable {F : ℝ → Matrix (Config X) (Config X) ℂ}

omit [Finite I] [Nonempty I] in
private theorem Test.deriv_commutator (h : W.Test i s B)
    (hk : K ∈ supportedOperators X (W.shell i))
    (hf : HasDerivAt F (Complex.I • (H * F t - F t * H)) t) (Y : Op) :
    let P := W.transported i K B
    HasDerivAt (fun u ↦ F (t - u) * P u - P u * F (t - u) -
      heisenbergEvolution (-(H - Y)) u (F t * B - B * F t))
      (Complex.I • commError (H - K) Y (F t) B) 0 := by
  have hf' : HasDerivAt (fun u ↦ F (t - u)) (-Complex.I • (H * F t - F t * H)) 0 := by
    have h' : HasDerivAt F (Complex.I • (H * F t - F t * H)) (t - 0) := by
      rw [sub_zero]
      exact hf
    refine (h'.scomp (h := fun u ↦ t - u) 0 ((hasDerivAt_id' 0).const_sub t)).congr_deriv ?_
    rw [neg_one_smul, neg_smul]
  have hp := h.deriv_transport hk
  refine (((hf'.mul hp).sub (hp.mul hf')).sub
    (rotate_back (H - Y) (F t * B - B * F t))).congr_deriv ?_
  rw [h.transport_zero, sub_zero]
  simp only [neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, ← smul_neg,
    ← smul_add, ← smul_sub]
  congr 1
  unfold commError
  noncomm_ring

private theorem deriv_gauge (hw : W.Spare) (hH : W.Budget R L H) (hr : 0 < R)
    (hf : HasDerivAt F (Complex.I • (H * F t - F t * H)) t)
    (hd : DifferentiableAt ℝ (fun u ↦ W.gauge (F u)) t) :
    deriv (fun u ↦ W.gauge (F u)) t ≤ (3 * W.penalty * R + L) * W.gauge (F t) := by
  obtain ⟨i, s, B, hs, hB, he⟩ := hw.maximizer (F t)
  obtain ⟨hh, h⟩ := hH
  obtain ⟨K, Y, hk, hy, hK, hR, hL⟩ := h i
  let P := W.transported i K B
  let f (u : ℝ) := F (t - u) * P u - P u * F (t - u) -
    heisenbergEvolution (-(H - Y)) u (F t * B - B * F t)
  let m (x : ℝ) := W.gauge (F x)
  let a := 3 * W.penalty * R
  let c := Real.exp (W.level i - W.penalty * s)
  have hc := Real.exp_pos (W.level i - W.penalty * s)
  have hz : f 0 = 0 := by simp [f, P, hB.transport_zero, heisenbergEvolution]
  have hm : HasDerivAt (fun u ↦ m (t - u)) (-deriv m t) 0 := by
    have hm' : HasDerivAt m (deriv m t) (t - 0) := by rw [sub_zero]; exact hd.hasDerivAt
    refine (hm'.scomp (h := fun u ↦ t - u) 0 ((hasDerivAt_id' 0).const_sub t)).congr_deriv ?_
    rw [neg_one_smul]
  let g (u : ℝ) := -(Real.exp (a * u) * m (t - u))
  have hg : HasDerivAt g (deriv m t - a * m t) 0 := by
    refine ((((hasDerivAt_id' 0).const_mul a).exp.mul hm).neg).congr_deriv ?_
    simp only [mul_zero, sub_zero, Real.exp_zero]
    ring
  have hb : ∀ᶠ u in 𝓝[>] (0 : ℝ), g u - g 0 ≤ c * ‖f u‖ := by
    filter_upwards [hB.transport hs hK hk hR hr] with u hu
    have h₁ := mul_le_mul_of_nonneg_left (hu.2.le_gauge hu.1 (F (t - u)))
      (Real.exp_pos (a * u)).le
    rw [← mul_assoc, ← Real.exp_add,
      show a * u + (W.level i - W.penalty * (s + 3 * R * u)) = W.level i - W.penalty * s by
        unfold a; ring] at h₁
    let C := F (t - u) * P u - P u * F (t - u)
    have h₂ := norm_sub_norm_le (heisenbergEvolution (-(H - Y)) u (F t * B - B * F t)) C
    rw [norm_heisenbergEvolution (hh.sub hy).neg, norm_sub_rev _ C] at h₂
    change c * ‖C‖ ≤ Real.exp (a * u) * m (t - u) at h₁
    have h₃ : m t - c * ‖C‖ ≤ c * ‖f u‖ := by
      change W.gauge (F t) - _ ≤ _
      rw [he, ← mul_sub]
      exact mul_le_mul_of_nonneg_left h₂ hc.le
    simp only [g, mul_zero, sub_zero, Real.exp_zero, one_mul, neg_sub_neg]
    exact (sub_le_sub_left h₁ _).trans h₃
  have h' := slope_le_norm (hB.deriv_commutator hK hf Y) hz hg hb
  rw [norm_smul, Complex.norm_I, one_mul] at h'
  have h'' : c * ‖commError (H - K) Y (F t) B‖ ≤ L * m t := by
    refine le_trans ?_ (hL s ⟨hs.1, hs.2.le⟩ B hB (F t))
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg W.nonneg hs.1))) (norm_nonneg _)
  change deriv m t ≤ (a + L) * m t
  linarith only [h'.trans h'']

/-- **Window propagation bound.** The cost of transverse motion enters
only through the product of the local rate with the penalty for enlarging
a test. A width-dependent penalty can therefore suppress fast internal
couplings while leaving the longitudinal weight unchanged. -/
theorem gauge_le (hw : W.Spare) (hr : 0 < R) (ht : 0 ≤ t)
    (hf : AbsolutelyContinuousOnInterval F 0 t)
    (hg : ∀ᵐ x, x ∈ Icc (0 : ℝ) t → ∃ H : Op, W.Budget R L H ∧
      HasDerivAt F (Complex.I • (H * F x - F x * H)) x) :
    W.gauge (F t) ≤ W.gauge (F 0) * Real.exp ((3 * W.penalty * R + L) * t) := by
  let v := 3 * W.penalty * R + L
  let m (x : ℝ) := W.gauge (F x)
  let e (x : ℝ) := Real.exp (-(v * x))
  obtain ⟨_, hl⟩ := W.gauge_lipschitz (X := X)
  have hm : AbsolutelyContinuousOnInterval m 0 t := hl.comp_absolutelyContinuousOnInterval hf
  have he : AbsolutelyContinuousOnInterval e 0 t :=
    (show ContDiff ℝ 1 e by unfold e; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hac := hm.mul he
  have h : m t * e t - m 0 * e 0 ≤ 0 := by
    change (m * e) t - (m * e) 0 ≤ 0
    rw [← hac.integral_deriv_eq_sub]
    refine (intervalIntegral.integral_mono_ae_restrict ht hac.intervalIntegrable_deriv
      (intervalIntegrable_const (c := (0 : ℝ))) ?_).trans_eq (by simp)
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hm.ae_differentiableAt, hg] with x hd hex hx
    rw [uIcc_of_le ht] at hd
    obtain ⟨H, hH, h'⟩ := hex hx
    have hder : deriv m x ≤ v * m x := deriv_gauge hw hH hr h' (hd hx)
    have he' : HasDerivAt e (e x * -v) x := by
      exact (((hasDerivAt_id' x).const_mul v).neg.exp).congr_deriv (by simp [e])
    change deriv (m * e) x ≤ (0 : ℝ)
    rw [((hd hx).hasDerivAt.mul he').deriv]
    have hp : 0 < e x := Real.exp_pos _
    nlinarith only [mul_le_mul_of_nonneg_right hder hp.le]
  simp only [e, mul_zero, Real.exp_zero, div_one, Real.exp_neg, ← div_eq_mul_inv,
    sub_nonpos] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

/-- A receiver on the core of a single window. -/
theorem comm_le (hw : W.Spare) (hr : 0 < R) (ht : 0 ≤ t)
    (hf : AbsolutelyContinuousOnInterval F 0 t)
    (hg : ∀ᵐ x, x ∈ Icc (0 : ℝ) t → ∃ H : Op, W.Budget R L H ∧
      HasDerivAt F (Complex.I • (H * F x - F x * H)) x)
    (ha : ∀ j, 0 < W.level j → F 0 ∈ supportedOperators X (W.shell j)ᶜ)
    (hb : B ∈ supportedOperators X (W.core i)) :
    ‖F t * B - B * F t‖ ≤ 2 * ‖F 0‖ * ‖B‖ *
      Real.exp ((3 * W.penalty * R + L) * t - W.level i) := by
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀' (Real.exp_pos _)]
  refine (comm_le_gauge hb _).trans ?_
  refine (mul_le_mul_of_nonneg_right (gauge_le hw hr ht hf hg) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gauge_initial ha)
    (norm_nonneg _)) (Real.exp_pos _).le

/-- A direct bound for Hamiltonian controls and arbitrary observables. The
budgets only concern the instantaneous generators, which can depend on time. -/
theorem control_comm_le {P : Op → Prop} {U : ℝ → Op} {T : ℝ}
    (hw : W.Spare) (hr : 0 < R) (ht : t ∈ Icc (0 : ℝ) T)
    (hu : PulseControl P T U) (hp : ∀ H, P H → W.Budget R L H)
    (ha : ∀ j, 0 < W.level j → A ∈ supportedOperators X (W.shell j)ᶜ)
    (hb : B ∈ supportedOperators X (W.core i)) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ *
      Real.exp ((3 * W.penalty * R + L) * t - W.level i) := by
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  obtain ⟨K, hK⟩ := hu.lip
  have hac := (hK.mono hsub).absolutelyContinuousOnInterval
  have he : AbsolutelyContinuousOnInterval (evolve U A) 0 t := by
    have hstar : ContDiff ℝ 1 (fun v : Op ↦ vᴴ) := (starL ℝ).contDiff
    have hf := (contDiff_id.mul (contDiff_const (c := A))).mul hstar
    obtain ⟨_,hl⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide)
      (convex_closedBall (0 : Op) 1) (isCompact_closedBall _ _)
    refine hl.comp_absolutelyContinuousOnInterval ?_ hac
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact CStarRing.norm_le_one_of_mem_unitary (hu.unitary x (hsub hx))
  have h0 : evolve U A 0 = A := by simp [evolve, hu.start]
  have hg : ∀ᵐ x, x ∈ Icc (0 : ℝ) t → ∃ H : Op, W.Budget R L H ∧
      HasDerivAt (evolve U A) (Complex.I • (H * evolve U A x - evolve U A x * H)) x := by
    filter_upwards [hu.generator] with x hx hx'
    obtain ⟨H, hH, hd⟩ := hx (hsub (Icc_subset_uIcc hx'))
    exact ⟨H, hp _ hH, deriv_evolve (hp _ hH).1 hd A⟩
  simpa only [h0] using comm_le hw hr ht.1 he hg (by rw [h0]; exact ha) hb

end Derivative

end Window

end ManyBody.WeakLink
