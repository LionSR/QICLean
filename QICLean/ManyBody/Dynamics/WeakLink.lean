/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.Cut
public import QICLean.ManyBody.Sites.RegionExpectation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.PosDef
import QICLean.Analysis.Exponential.ProjectedEvolution
import QICLean.ManyBody.Dynamics.CutPropagator
import QICLean.ManyBody.Sites.Twirl
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A speed limit from the sum of reciprocal bond strengths

For a chain with nearest-neighbour couplings bounded by Jᵢ, any signal of fixed
positive size needs time at least a constant times the sum of 1/Jᵢ over the intervening
bonds. The constant is uniform in the site dimensions and in the time dependence of
the controls. More generally, capped reciprocal strengths give an exponential bound.
The proof estimates the commutator after projecting one observable onto a half chain.
Differentiating brings down the bond across the cut, with one propagation factor on
each side. Combining two different time scales makes the delays add.

## Main results

* `ManyBody.WeakLink.IsEvolution.comm_mul_sum_inv_le` gives the reciprocal-sum speed limit.
* `ManyBody.WeakLink.bounds_of_costs` gives exponential bounds with arbitrary weights.
* `ManyBody.WeakLink.IsEvolution.comm_mul_prod_le` gives a factor for each intervening bond.
* `ManyBody.WeakLink.Bounds.splice` adds the two delays with a correction for the bond.
* `ManyBody.WeakLink.IsEvolution.of_interaction` verifies the hypothesis for range-one terms.

## References

* C. L. Baldwin, A. Ehrenberg, A. Y. Guo and A. V. Gorshkov, *Disordered Lieb-Robinson
  bounds in one dimension*, arXiv:2208.05509, (5), (38) and the question after (78).
-/

@[expose] public section

open Matrix Metric Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology ComplexOrder

namespace ManyBody.WeakLink

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation in the frame of the solution of `U' = i H U`. -/
noncomputable def evolve (U : ℝ → Matrix n n ℂ) (A : Matrix n n ℂ) (t : ℝ) :=
  U t * A * (U t)ᴴ

private theorem norm_evolve {U : ℝ → Matrix n n ℂ} {t : ℝ}
    (hu : U t ∈ unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    ‖evolve U A t‖ = ‖A‖ := by
  rw [evolve, ← star_eq_conjTranspose, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

omit [DecidableEq n] in
/-- Differentiating an observable in the moving unitary frame. -/
theorem deriv_evolve {U : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {t : ℝ}
    (hH : H.IsHermitian) (hU : HasDerivAt U (Complex.I • (H * U t)) t) (A : Matrix n n ℂ) :
    HasDerivAt (evolve U A)
      (Complex.I • (H * evolve U A t - evolve U A t * H)) t := by
  classical
  have hstar : HasDerivAt (fun t ↦ (U t)ᴴ) (Complex.I • (H * U t))ᴴ t := hU.star
  refine ((hU.mul_const A).mul hstar).congr_deriv ?_
  simp only [evolve, conjTranspose_smul, conjTranspose_mul, hH.eq, Complex.star_def,
    Complex.conj_I, smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc, smul_add,
    smul_neg, mul_neg, sub_eq_add_neg]

private theorem abs_deriv_le_of_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} {g' : E} {t : ℝ} (hg : HasDerivAt g g' t)
    (hfg : ∀ r, dist (f r) (f t) ≤ dist (g r) (g t)) :
    |deriv f t| ≤ ‖g'‖ := by
  by_cases hf : DifferentiableAt ℝ f t
  · rw [← Real.norm_eq_abs]
    refine le_of_tendsto_of_tendsto' hf.hasDerivAt.tendsto_slope_zero.norm
      hg.tendsto_slope_zero.norm fun r ↦ ?_
    rw [norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hfg _) (norm_nonneg _)
  · rw [deriv_zero_of_not_differentiableAt hf, abs_zero]
    exact norm_nonneg _

section Localization

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D : Finset V}

local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem displacement_le_integral {f g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t) (hg : Continuous g)
    (h : ∀ᵐ r, r ∈ Icc s t → |deriv f r| ≤ g r) :
    |f t - f s| ≤ ∫ r in s..t, g r := by
  rw [← hf.integral_deriv_eq_sub]
  refine (intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_ae_restrict hst hf.intervalIntegrable_deriv.abs
      (hg.intervalIntegrable _ _) ?_)
  exact (ae_restrict_iff' measurableSet_Icc).mpr h

private theorem forward_displacement {f : ℝ → ℝ} {s t L K : ℝ}
    (hst : s ≤ t) (hL : 0 < L) (hK : 0 ≤ K) (D : ℝ)
    (hf : AbsolutelyContinuousOnInterval f s t)
    (h : ∀ᵐ r, r ∈ Icc s t → |deriv f r| ≤ K * Real.exp ((r - s) / L - D)) :
    f s - f t ≤ K * L * Real.exp ((t - s) / L - D) := by
  let g r := K * Real.exp ((r - s) / L - D)
  have hg : Continuous g := by unfold g; fun_prop
  have hd (r : ℝ) : HasDerivAt (fun y ↦ K * L * Real.exp ((y - s) / L - D)) (g r) r := by
    refine (((((hasDerivAt_id' r).sub_const s).div_const L).sub_const D).exp.const_mul
      (K * L)).congr_deriv ?_
    unfold g
    field_simp
  have hi := displacement_le_integral hst hf hg h
  rw [abs_sub_comm, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
    (hg.intervalIntegrable _ _)] at hi
  exact (le_abs_self _).trans (hi.trans (sub_le_self _ (by positivity)))

private theorem backward_displacement {f : ℝ → ℝ} {s t L K : ℝ}
    (hst : s ≤ t) (hL : 0 < L) (hK : 0 ≤ K) (D : ℝ)
    (hf : AbsolutelyContinuousOnInterval f s t) (h0 : f t = 0)
    (h : ∀ᵐ r, r ∈ Icc s t → |deriv f r| ≤ K * Real.exp ((t - r) / L - D)) :
    f s ≤ K * L * Real.exp ((t - s) / L - D) := by
  let g r := K * Real.exp ((t - r) / L - D)
  have hg : Continuous g := by unfold g; fun_prop
  have hd (r : ℝ) : HasDerivAt (fun y ↦ -(K * L * Real.exp ((t - y) / L - D))) (g r) r := by
    refine ((((((hasDerivAt_id' r).const_sub t).div_const L).sub_const D).exp.const_mul
      (K * L)).neg).congr_deriv ?_
    unfold g
    field_simp
  have hi := displacement_le_integral hst hf hg h
  rw [h0, zero_sub, abs_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
    (hg.intervalIntegrable _ _), neg_sub_neg] at hi
  exact (le_abs_self _).trans (hi.trans (sub_le_self _ (by positivity)))

/-- Sites strictly before the position `c`. Multiple sites may have the same position. -/
def left (p : V → ℕ) (c : ℕ) := Finset.univ.filter fun v ↦ p v < c

omit [DecidableEq V] in
private theorem left_mono {a b : ℕ} (p : V → ℕ) (h : a ≤ b) :
    left p a ⊆ left p b := by
  intro v hv
  simp only [left, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact lt_of_lt_of_le hv h

/-- At the cut just before `c`, write `H = L + M + W`. The first two terms are on
opposite sides and the last acts on columns `c-1,c`. Only the last norm is charged. -/
def HasBond (p : V → ℕ) (c : ℕ) (J : ℝ) (H : Op) : Prop :=
  ∃ L M W : Op, L ∈ supportedOperators X (left p c) ∧
    M ∈ supportedOperators X (left p c)ᶜ ∧
    W ∈ supportedOperators X (left p (c - 1))ᶜ ∧
    W ∈ supportedOperators X (left p (c + 1)) ∧
    W.IsHermitian ∧ ‖W‖ ≤ J ∧ L + M + W = H

/-- Evolution on a finite chain, allowing arbitrary time dependence. We use the
Schrödinger equation almost everywhere and absolute continuity of the propagator.
The initial unitary is immaterial. -/
structure IsEvolution (p : V → ℕ) (J : ℕ → ℝ) (T : ℝ) (U : ℝ → Op) : Prop where
  /-- The path is absolutely continuous. -/
  ac : AbsolutelyContinuousOnInterval U 0 T
  /-- The path is unitary. -/
  unitary : ∀ t ∈ Icc 0 T, U t ∈ _root_.unitary Op
  /-- A local Hermitian generator at almost every time. -/
  generator : ∀ᵐ t, t ∈ Icc 0 T → ∃ H : Op, H.IsHermitian ∧
    HasDerivAt U (Complex.I • (H * U t)) t ∧ ∀ c : ℕ, 0 < c → HasBond p c (J c) H

/-- A bound between the ends of the interval of positions `[a,b)`, uniform over time
subintervals. The operators in the fixed frame can be arbitrary, subject to the two
support conditions in the moving frame. -/
def Bounds (p : V → ℕ) (U : ℝ → Op) (T : ℝ) (a b : ℕ) (L d : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ A B : Op,
    evolve U A s ∈ supportedOperators X (left p (a + 1)) →
    evolve U B t ∈ supportedOperators X (left p (b - 1))ᶜ →
    ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ * Real.exp ((t - s) / L - d)

variable {p : V → ℕ} {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ} {J : ℕ → ℝ}
  {a b c : ℕ} {L L₁ L₂ d d₁ d₂ : ℝ}

private theorem evolve_inverse {v : Op} (hv : v ∈ unitary Op) (B : Op) :
    v * (vᴴ * B * v) * vᴴ = B := by
  have h : v * vᴴ = 1 := Unitary.mul_star_self_of_mem hv
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]

private theorem norm_comm_evolve {r : ℝ} (hr : U r ∈ unitary Op) (A B : Op) :
    ‖evolve U A r * evolve U B r - evolve U B r * evolve U A r‖ = ‖A * B - B * A‖ := by
  have h : (U r)ᴴ * U r = 1 := Unitary.star_mul_self_of_mem hr
  have hc (C : Op) : (U r)ᴴ * (U r * C) = C := by rw [← mul_assoc, h, one_mul]
  refine Eq.trans ?_ (norm_evolve (U := U) (t := r) hr (A * B - B * A))
  simp only [evolve, mul_sub, sub_mul, mul_assoc, hc]

private theorem Bounds.apply_left (h : Bounds p U T a b L d) (hu : IsEvolution p J T U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {A W : Op}
    (hA : evolve U A s ∈ supportedOperators X (left p (a + 1)))
    (hW : W ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ‖W * evolve U A t - evolve U A t * W‖ ≤
      2 * ‖A‖ * ‖W‖ * Real.exp ((t - s) / L - d) := by
  have hU := hu.unitary t ⟨hs.trans hst, ht⟩
  let B := (U t)ᴴ * W * U t
  have he : evolve U B t = W := evolve_inverse hU W
  have hn : ‖B‖ = ‖W‖ := (norm_evolve (U := U) (t := t) hU B).symm.trans (congrArg norm he)
  have hb := h s t hs hst ht A B hA (he.symm ▸ hW)
  rw [← norm_comm_evolve (U := U) (r := t) hU, he, hn, norm_sub_rev] at hb
  exact hb

private theorem Bounds.apply_right (h : Bounds p U T a b L d) (hu : IsEvolution p J T U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {B W : Op}
    (hW : W ∈ supportedOperators X (left p (a + 1)))
    (hB : evolve U B t ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ‖W * evolve U B s - evolve U B s * W‖ ≤
      2 * ‖W‖ * ‖B‖ * Real.exp ((t - s) / L - d) := by
  have hU := hu.unitary s ⟨hs, hst.trans ht⟩
  let A := (U s)ᴴ * W * U s
  have he : evolve U A s = W := evolve_inverse hU W
  have hn : ‖A‖ = ‖W‖ := (norm_evolve (U := U) (t := s) hU A).symm.trans (congrArg norm he)
  have ha := h s t hs hst ht A B (he.symm ▸ hW) hB
  rw [← norm_comm_evolve (U := U) (r := s) hU, he, hn] at ha
  exact ha

/-- The initial commutator bound, with nonpositive delay. -/
theorem bounds_of_nonpos (hL : 0 < L) (hd : d ≤ 0) : Bounds p U T a b L d := by
  intro s t _ hst _ A B _ _
  have he := Real.one_le_exp_iff.mpr
    (sub_nonneg.mpr (hd.trans (div_nonneg (sub_nonneg.mpr hst) hL.le)))
  rw [norm_sub_rev]
  exact (norm_commutator_le _ _).trans (le_mul_of_one_le_right (by positivity) he)

/-- A bound persists if the delay decreases. -/
theorem Bounds.mono (h : Bounds p U T a b L d₁) (hd : d₂ ≤ d₁) :
    Bounds p U T a b L d₂ := by
  intro s t hs hst ht A B hA hB
  exact (h s t hs hst ht A B hA hB).trans (by gcongr)

/-- Apply the interval estimate to an observable evolved from time zero. -/
theorem Bounds.comm_le (h : Bounds p U T a b L d) (hu : IsEvolution p J T U)
    (h0 : U 0 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) {A B : Op}
    (hA : A ∈ supportedOperators X (left p (a + 1)))
    (hB : B ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ * Real.exp (t / L - d) := by
  have hA' : evolve U A 0 ∈ supportedOperators X (left p (a + 1)) := by
    simpa [evolve, h0] using hA
  simpa only [sub_zero, norm_sub_rev (B * _)] using h.apply_left hu le_rfl ht.1 ht.2 hA' hB

variable {ι : Type*} [Fintype ι] {S : ι → Finset V}

/-- For a nearest-neighbor interaction, only the sum of terms crossing the cut is
charged. In particular there is no bound on terms confined to one column. -/
theorem HasBond.of_interaction {Φ : Interaction X S}
    (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hr : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, p x ≤ p y + 1)
    (hc : ‖Φ.partialHamiltonian (crossingTerms S (left p c))‖ ≤ J c) :
    HasBond p c (J c) Φ.hamiltonian := by
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, LocalInteraction.isHermitian_partialHamiltonian
    (fun i _ ↦ hΦ i), hc, Φ.partialHamiltonian_inside_add_outside_add_crossing (left p c)⟩
  · exact Φ.partialHamiltonian_mem fun _ hi ↦ mem_insideTerms.mp hi
  · exact Φ.partialHamiltonian_mem fun _ hi ↦
      Finset.subset_compl_iff_disjoint_right.mpr (mem_outsideTerms.mp hi).2
  · refine Φ.partialHamiltonian_mem fun i hi x hx ↦ ?_
    obtain ⟨_, y, hy, hy'⟩ := mem_crossingTerms.mp hi
    have := hr i y hy x hx
    simp only [left, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    omega
  · refine Φ.partialHamiltonian_mem fun i hi x hx ↦ ?_
    obtain ⟨⟨y, hy, hy'⟩, _⟩ := mem_crossingTerms.mp hi
    have := hr i x hx y hy
    simp only [left, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    omega

/-- Apply the cut criterion to a time-dependent interaction of range one. -/
theorem IsEvolution.of_interaction {Φ : ℝ → Interaction X S}
    (hac : AbsolutelyContinuousOnInterval U 0 T)
    (hu : ∀ t ∈ Icc 0 T, U t ∈ _root_.unitary Op)
    (hr : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, p x ≤ p y + 1)
    (he : ∀ᵐ t, t ∈ Icc 0 T → (∀ i, ((Φ t).term i).IsHermitian) ∧
      HasDerivAt U (Complex.I • ((Φ t).hamiltonian * U t)) t ∧
      ∀ c : ℕ, 0 < c → ‖(Φ t).partialHamiltonian (crossingTerms S (left p c))‖ ≤ J c) :
    IsEvolution p J T U := by
  refine ⟨hac, hu, ?_⟩
  filter_upwards [he] with t ht h
  obtain ⟨hΦ, hd, hj⟩ := ht h
  exact ⟨_, Interaction.isHermitian_hamiltonian hΦ, hd, fun c hc ↦
    HasBond.of_interaction hΦ hr (hj c hc)⟩

/-- A constant Hamiltonian satisfying the cut criterion generates an admissible path. -/
theorem IsEvolution.of_constant {H : Op} (hH : H.IsHermitian)
    (hj : ∀ c : ℕ, 0 < c → HasBond p c (J c) H) :
    IsEvolution p J T H.hermitianUnitaryPath := by
  refine ⟨(H.contDiff_hermitianUnitaryPath 1).contDiffOn.absolutelyContinuousOnInterval,
    fun t _ ↦ Matrix.mem_unitaryGroup_iff.mpr (hermitianUnitaryPath_mul_conjTranspose H hH t), ?_⟩
  filter_upwards with t _
  refine ⟨H, hH, ?_, hj⟩
  rw [← smul_mul_assoc]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) t

/-- The trace over the complement is cyclic with respect to operators on it. -/
private theorem expectation_commutator_compl {M : Op}
    (hM : M ∈ supportedOperators X Dᶜ) (A : Op) :
    regionExpectation D (M * A - A * M) = 0 := by
  let C := regionExpectation D (M * A - A * M)
  have hC : Cᴴ ∈ supportedOperators X D :=
    star_mem (regionExpectation_mem_supportedOperators D (M * A - A * M))
  have hc := (commute_of_mem_supportedOperators_of_disjoint hC hM disjoint_compl_right).eq
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change (Cᴴ * regionExpectation D (M * A - A * M)).trace = 0
  have he := regionExpectation_mul_mul (A := M * A - A * M) hC (one_mem _)
  rw [mul_one, mul_one] at he
  rw [← he, trace_regionExpectation, mul_sub, trace_sub, trace_mul_cycle' _ A M, ← mul_assoc,
    hc, mul_assoc, sub_self]

private noncomputable def defect (D : Finset V) (H A : Op) :=
  regionExpectation D (H * A - A * H) -
    (H * regionExpectation D A - regionExpectation D A * H)

private theorem defect_at_bond {L M : Op} (hL : L ∈ supportedOperators X D)
    (hM : M ∈ supportedOperators X Dᶜ) (W A : Op) :
    defect D (L + M + W) A = defect D W A := by
  have hc := (commute_of_mem_supportedOperators_of_disjoint hM
    (regionExpectation_mem_supportedOperators D A) disjoint_compl_left).eq
  have he := expectation_commutator_compl hM A
  rw [regionExpectation_sub, sub_eq_zero] at he
  have hl := regionExpectation_mul_mul (A := A) hL (one_mem _)
  have hr := regionExpectation_mul_mul (A := A) (one_mem _) hL
  rw [mul_one, mul_one] at hl
  rw [one_mul, one_mul] at hr
  simp only [defect, add_mul, mul_add, regionExpectation_add, regionExpectation_sub, hl, hr, he, hc]
  abel

private noncomputable def projectedComm (D : Finset V) (U : ℝ → Op) (A B : Op) (t : ℝ) :=
  regionExpectation D (evolve U A t) * evolve U B t -
    evolve U B t * regionExpectation D (evolve U A t)

private theorem ac_projectedComm (hu : IsEvolution p J T U) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (D : Finset V) (A B : Op) :
    AbsolutelyContinuousOnInterval (fun r ↦ ‖projectedComm D U A B r‖) s t := by
  have hsub : uIcc s t ⊆ Icc 0 T := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs ht
  have hu' : AbsolutelyContinuousOnInterval U s t := hu.ac.mono (hsub.trans Icc_subset_uIcc)
  let f (v : Op) := regionExpectation D (v * A * vᴴ) * (v * B * vᴴ) -
    v * B * vᴴ * regionExpectation D (v * A * vᴴ)
  have hstar : ContDiff ℝ 1 (fun v : Op ↦ vᴴ) := (starL ℝ).contDiff
  have he : ContDiff ℝ 1 (regionExpectation (X := X) D) :=
    ((regionExpectationCLM (X := X) D).restrictScalars ℝ).contDiff
  have hf : ContDiff ℝ 1 f := by
    have hA := he.comp ((contDiff_id.mul (contDiff_const (c := A))).mul hstar)
    have hB := (contDiff_id.mul (contDiff_const (c := B))).mul hstar
    exact (hA.mul hB).sub (hB.mul hA)
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : Op) 1) (isCompact_closedBall _ _)
  have hm : MapsTo U (uIcc s t) (closedBall 0 1) := by
    intro r hr
    rw [mem_closedBall, dist_zero_right]
    exact CStarRing.norm_le_one_of_mem_unitary (hu.unitary r (hsub hr))
  exact lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
    (hK.comp_absolutelyContinuousOnInterval hm hu')

private theorem abs_deriv_projectedComm {t : ℝ} {H : Op} (hh : H.IsHermitian)
    (hu : HasDerivAt U (Complex.I • (H * U t)) t) (D : Finset V) (A B : Op) :
    |deriv (fun r ↦ ‖projectedComm D U A B r‖) t| ≤
      ‖defect D H (evolve U A t) * evolve U B t -
        evolve U B t * defect D H (evolve U A t)‖ := by
  have hA := deriv_evolve hh hu A
  have hB := deriv_evolve hh hu B
  have hE : HasDerivAt (fun r ↦ regionExpectation D (evolve U A r))
      (Complex.I • regionExpectation D (H * evolve U A t - evolve U A t * H)) t := by
    rw [← regionExpectation_smul]
    exact ((regionExpectationCLM (X := X) D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hA
  let F (r : ℝ) := heisenbergEvolution H (r - t) (projectedComm D U A B t)
  have hF : HasDerivAt F
      (Complex.I • (H * projectedComm D U A B t - projectedComm D U A B t * H)) t := by
    have h := hasDerivAt_exp_conjugation_variable (Complex.I • H)
      (hasDerivAt_const (t - t) (projectedComm D U A B t))
    refine (HasDerivAt.scomp (h := fun r ↦ r - t) t h
      ((hasDerivAt_id' t).sub_const t)).congr_deriv ?_
    rw [one_smul, sub_self, zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul,
      mul_one, add_zero, smul_mul_assoc, mul_smul_comm, smul_sub]
  have he : F t = projectedComm D U A B t := by simp [F, heisenbergEvolution]
  have hd : HasDerivAt (fun r ↦ projectedComm D U A B r - F r)
      (Complex.I • (defect D H (evolve U A t) * evolve U B t -
        evolve U B t * defect D H (evolve U A t))) t := by
    refine (((hE.mul hB).sub (hB.mul hE)).sub hF).congr_deriv ?_
    simp only [projectedComm, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub]
    congr 1
    unfold defect
    noncomm_ring
  refine (abs_deriv_le_of_dist hd fun r ↦ ?_).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])
  rw [he, sub_self, dist_zero_right, Real.dist_eq]
  have hi : ‖F r‖ = ‖projectedComm D U A B t‖ := norm_heisenbergEvolution hh _ _
  rw [← hi]
  exact abs_norm_sub_norm_le _ _

private theorem norm_defect_le {S : Finset V} {A W : Op} {η : ℝ}
    (hS : Dᶜ ⊆ S) (hW : W ∈ supportedOperators X S)
    (hA : ∀ Z ∈ supportedOperators X S, ‖Z * A - A * Z‖ ≤ η * ‖Z‖) :
    ‖defect D W A‖ ≤ 2 * η * ‖W‖ := by
  let L := LinearMap.mulLeft ℝ W - LinearMap.mulRight ℝ W
  have hc := (convex_closedBall (0 : Op) (η * ‖W‖)).linear_preimage L
  have he : ‖W * regionExpectation D A - regionExpectation D A * W‖ ≤ η * ‖W‖ := by
    change ‖L (regionExpectation D A)‖ ≤ _
    rw [← dist_zero_right, ← Metric.mem_closedBall, ← Set.mem_preimage]
    refine regionExpectation_mem_of_convex D A hc fun U hU hu ↦ ?_
    have hU' : U ∈ supportedOperators X S := supportedOperators_mono hS hU
    have h := hA (star U * W * U) (mul_mem (mul_mem (star_mem hU') hW) hU')
    rw [CStarRing.norm_mul_mem_unitary _ hu,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)] at h
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖W * (U * A * star U) - (U * A * star U) * W‖ ≤ _
    rw [← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),
      ← CStarRing.norm_mul_mem_unitary _ hu]
    simp only [mul_sub, sub_mul, mul_assoc, ← mul_assoc (star U) U,
      Unitary.star_mul_self_of_mem hu, one_mul, mul_one] at h ⊢
    exact h
  unfold defect
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_regionExpectation_le _).trans (hA _ hW)) he).trans_eq (by ring))

private theorem Bounds.defect_le (h : Bounds p U T a c L d) (hu : IsEvolution p J T U)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) {A W : Op}
    (hA : evolve U A s ∈ supportedOperators X (left p (a + 1)))
    (hW : W ∈ supportedOperators X (left p (c - 1))ᶜ) :
    ‖defect (left p c) W (evolve U A r)‖ ≤
      4 * ‖A‖ * ‖W‖ * min 1 (Real.exp ((r - s) / L - d)) := by
  let e := Real.exp ((r - s) / L - d)
  change _ ≤ 4 * ‖A‖ * ‖W‖ * min 1 e
  rw [show 4 * ‖A‖ * ‖W‖ * min 1 e = 2 * (2 * ‖A‖ * min 1 e) * ‖W‖ by ring]
  have he : 0 < e := Real.exp_pos _
  refine norm_defect_le (Finset.compl_subset_compl.mpr
    (left_mono p (Nat.sub_le c 1))) hW fun Z hZ ↦ ?_
  rw [mul_right_comm, mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((norm_commutator_le _ _).trans ?_) (h.apply_left hu hs hsr hr hA hZ)
  rw [norm_evolve (U := U) (t := r) (hu.unitary _ ⟨hs.trans hsr, hr⟩)]

private theorem defect_mem {A W : Op} (hW : W ∈ supportedOperators X (left p (c + 1))) :
    defect (left p c) W A ∈ supportedOperators X (left p (c + 1)) := by
  have hE (B : Op) := supportedOperators_mono (left_mono p (Nat.le_succ c))
    (regionExpectation_mem_supportedOperators (left p c) B)
  exact sub_mem (hE _) (sub_mem (mul_mem hW (hE _)) (mul_mem (hE _) hW))

private theorem deriv_bound (h₁ : Bounds p U T a c L₁ d₁)
    (h₂ : Bounds p U T c b L₂ d₂) (hu : IsEvolution p J T U) (hc : 0 < c)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {A B : Op}
    (hA : evolve U A s ∈ supportedOperators X (left p (a + 1)))
    (hB : evolve U B t ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ∀ᵐ r, r ∈ Icc s t →
      |deriv (fun y ↦ ‖projectedComm (left p c) U A B y‖) r| ≤
        8 * ‖A‖ * ‖B‖ * J c * min 1 (Real.exp ((r - s) / L₁ - d₁)) *
          Real.exp ((t - r) / L₂ - d₂) := by
  filter_upwards [hu.generator] with r hr hst
  obtain ⟨H, hh, hd, hg⟩ := hr (Icc_subset_Icc hs ht hst)
  obtain ⟨P, Q, W, hP, hQ, hW, hW', _, hj, he⟩ := hg c hc
  have he' : defect (left p c) H (evolve U A r) = defect (left p c) W (evolve U A r) := by
    rw [← he, defect_at_bond hP hQ]
  refine (abs_deriv_projectedComm hh hd _ _ _).trans ?_
  rw [he']
  refine (h₂.apply_right hu (hs.trans hst.1) hst.2 ht (defect_mem hW') hB).trans ?_
  have h := h₁.defect_le hu hs hst.1 (hst.2.trans ht) hA hW
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc
    _ ≤ 2 * (4 * ‖A‖ * J c * min 1 (Real.exp ((r - s) / L₁ - d₁))) * ‖B‖ := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _)
      gcongr
    _ = _ := by ring

/-- Convolution of two exponential estimates. Bounding the earlier factor also by
one preserves its full delay when its time scale is doubled. -/
private theorem two_scale_displacement {f : ℝ → ℝ} {s t K : ℝ}
    (hst : s ≤ t) (hL : 0 < L) (hK : 0 ≤ K) (hd : 0 ≤ d₁)
    (hf : AbsolutelyContinuousOnInterval f s t) (h0 : f t = 0)
    (h : ∀ᵐ r, r ∈ Icc s t → |deriv f r| ≤
      K * min 1 (Real.exp ((r - s) / (L / 2) - d₁)) * Real.exp ((t - r) / L - d₂)) :
    f s ≤ 2 * K * L * Real.exp ((t - s) / L - (d₁ / 2 + d₂)) := by
  let u := min t (s + L * (d₁ / 2))
  have hsu : s ≤ u := le_min hst (le_add_of_nonneg_right (by positivity))
  have hut : u ≤ t := min_le_left _ _
  let e := Real.exp ((t - s) / L - (d₁ / 2 + d₂))
  have hl : f s - f u ≤ K * L * e := by
    let D := d₁ + d₂ - (t - s) / L
    have hsu' : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hut
    have hac := hf.mono (c := s) (d := u) (by
      rwa [uIcc_of_le hsu, uIcc_of_le hst])
    refine le_trans (forward_displacement hsu hL hK D hac ?_) ?_
    · filter_upwards [h] with r hr hru
      refine (hr (hsu' hru)).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hK) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, div_div_eq_mul_div]
      congr 2
      unfold D
      ring
    · have h1 : (u - s) / L ≤ d₁ / 2 := by
        rw [div_le_iff₀ hL]
        linarith only [show u ≤ s + L * (d₁ / 2) from min_le_right _ _]
      unfold e D
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith only [h1]
  have hr : f u ≤ K * L * e := by
    rcases le_total t (s + L * (d₁ / 2)) with hu | hu
    · rw [show u = t from min_eq_left hu, h0]
      unfold e
      positivity
    have hut' : Icc u t ⊆ Icc s t := Icc_subset_Icc hsu le_rfl
    have hac := hf.mono (c := u) (d := t) (by
      rwa [uIcc_of_le hut, uIcc_of_le hst])
    refine le_trans (backward_displacement hut hL hK d₂ hac h0 ?_) ?_
    · filter_upwards [h] with r hr hru
      refine (hr (hut' hru)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK (min_le_left _ _))
        (Real.exp_pos _).le
    · unfold e
      rw [show u = s + L * (d₁ / 2) from min_eq_right hu]
      exact le_of_eq (by congr 2; field_simp; ring)
  change _ ≤ 2 * K * L * e
  linarith only [hl, hr]

/-- Join two intervals across a weak bond. The right time scale is twice the left.
The two delays add in full, and the bond contributes another `L * g`. -/
theorem Bounds.splice (h₁ : Bounds p U T a c (L / 2) d₁)
    (h₂ : Bounds p U T c b L d₂) (hu : IsEvolution p J T U)
    (hac : a < c) (hcb : c < b) (hL : 0 < L) (hd : 0 ≤ d₁)
    (hj : 0 ≤ J c) {g : ℝ} (hg : 8 * J c * L ≤ Real.exp (-g)) :
    Bounds p U T a b L (d₁ / 2 + d₂ + g) := by
  intro s t hs hst ht A B hA hB
  have hB' := supportedOperators_mono
    (Finset.compl_subset_compl.mpr (left_mono p (by omega : c ≤ b - 1))) hB
  have hz : ‖projectedComm (left p c) U A B t‖ = 0 := by
    have hc := (commute_of_mem_supportedOperators_of_disjoint
      (regionExpectation_mem_supportedOperators (left p c) (evolve U A t)) hB'
      disjoint_compl_right).eq
    rw [projectedComm, hc, sub_self, norm_zero]
  have he : ‖projectedComm (left p c) U A B s‖ = ‖A * B - B * A‖ := by
    rw [projectedComm, regionExpectation_of_mem_supportedOperators
      (supportedOperators_mono (left_mono p hac) hA)]
    exact norm_comm_evolve (U := U) (r := s) (hu.unitary _ ⟨hs, hst.trans ht⟩) A B
  let z := (t - s) / L - (d₁ / 2 + d₂)
  rw [← he]
  refine (two_scale_displacement hst hL (by positivity : 0 ≤ 8 * ‖A‖ * ‖B‖ * J c) hd
    (ac_projectedComm hu hs hst ht _ _ _) hz
    (deriv_bound h₁ h₂ hu (by omega) hs ht hA hB)).trans ?_
  calc
    _ = 2 * ‖A‖ * ‖B‖ * (8 * J c * L * Real.exp z) := by unfold z; ring
    _ ≤ 2 * ‖A‖ * ‖B‖ * (Real.exp (-g) * Real.exp z) := by gcongr
    _ = _ := by rw [mul_comm (Real.exp (-g)), ← Real.exp_add, sub_add_eq_sub_sub]; rfl

/-- Increase the time scale while preserving the delay. For times after the
delay, use the trivial bound on the commutator. -/
theorem Bounds.widen {P : ℝ} (h : Bounds p U T a b L₁ (P / L₁))
    (hL : 0 < L₁) (hL' : L₁ ≤ L₂) : Bounds p U T a b L₂ (P / L₂) := by
  intro s t hs hst ht A B hA hB
  rw [← sub_div]
  by_cases hp : P ≤ t - s
  · rw [norm_sub_rev]
    exact (norm_commutator_le _ _).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr hp) (hL.le.trans hL'))))
  have hb := h s t hs hst ht A B hA hB
  rw [← sub_div] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [div_le_div_iff₀ hL (hL.trans_le hL')]
  exact mul_le_mul_of_nonpos_left hL' (sub_nonpos.mpr (le_of_not_ge hp))

private theorem sum_split_bond (w : ℕ → ℝ) (hac : a < c) (hcb : c < b) :
    ∑ i ∈ Finset.Ioo a b, w i =
      (∑ i ∈ Finset.Ioo a c, w i) + w c + ∑ i ∈ Finset.Ioo c b, w i := by
  have he : ∀ x y : ℕ, Finset.Ioo x y = Finset.Ico (x + 1) y :=
    fun x y ↦ (Finset.Ico_succ_left_eq_Ioo x y).symm
  rw [he, he, he, ← Finset.sum_Ico_succ_top hac, Finset.sum_Ico_consecutive _ (by omega) hcb]

/-- **Additive propagation delays for an arbitrary chain.** Assign each intervening
bond a weight and a gain with `w i ≤ L` and `16 * J i * w i ≤ exp (-(g i))`.
The delay is at least the sum of the products of the weights and gains. -/
theorem bounds_of_weights (hu : IsEvolution p J T U) (hJ : ∀ i, 0 ≤ J i)
    {w : ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hL : 0 < L)
    (hw : ∀ i ∈ Finset.Ioo a b, 0 ≤ w i ∧ w i ≤ L ∧
      16 * J i * w i ≤ Real.exp (-(g i))) :
    Bounds p U T a b L ((∑ i ∈ Finset.Ioo a b, g i * w i) / L) := by
  classical
  induction hn : b - a using Nat.strong_induction_on generalizing a b L with
  | ind n ih =>
    by_cases hz : ∑ i ∈ Finset.Ioo a b, g i * w i = 0
    · exact bounds_of_nonpos hL (by rw [hz]; simp)
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Ioo a b) w ⟨i, hi⟩
    have hne : w i ≠ 0 := fun h ↦ hi' (by rw [h, mul_zero])
    have hpos : 0 < w j := (lt_of_le_of_ne (hw i hi).1 (Ne.symm hne)).trans_le (hmax i hi)
    let P := (Finset.Ioo a b).filter fun k ↦ w j / 2 < w k
    have hP : P.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, by linarith⟩⟩
    let c := P.min' hP
    obtain ⟨hc, hbig⟩ := Finset.mem_filter.mp (P.min'_mem hP)
    obtain ⟨hac, hcb⟩ := Finset.mem_Ioo.mp hc
    change a < c at hac
    change c < b at hcb
    change w j / 2 < w c at hbig
    have hw₁ (k : ℕ) (hk : k ∈ Finset.Ioo a c) :
        0 ≤ w k ∧ w k ≤ w j / 2 ∧ 16 * J k * w k ≤ Real.exp (-(g k)) := by
      have hk' := Finset.Ioo_subset_Ioo le_rfl hcb.le hk
      refine ⟨(hw k hk').1, le_of_not_gt fun h ↦ ?_, (hw k hk').2.2⟩
      exact (Finset.mem_Ioo.mp hk).2.not_ge (P.min'_le k (Finset.mem_filter.mpr ⟨hk', h⟩))
    have hw₂ (k : ℕ) (hk : k ∈ Finset.Ioo c b) :
        0 ≤ w k ∧ w k ≤ w j ∧ 16 * J k * w k ≤ Real.exp (-(g k)) := by
      have hk' := Finset.Ioo_subset_Ioo hac.le le_rfl hk
      exact ⟨(hw k hk').1, hmax k hk', (hw k hk').2.2⟩
    have h₁ := ih (c - a) (by omega) (a := a) (b := c) (L := w j / 2)
      (by positivity) hw₁ rfl
    have h₂ := ih (b - c) (by omega) (a := c) (b := b) (L := w j) hpos hw₂ rfl
    have hjc : 8 * J c * w j ≤ Real.exp (-(g c)) := by
      have hjc' : 16 * J c * w c ≤ Real.exp (-(g c)) := (hw c hc).2.2
      linarith only [hjc', mul_le_mul_of_nonneg_left hbig.le (hJ c)]
    have hs : 0 ≤ ∑ k ∈ Finset.Ioo a c, g k * w k :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (hg k) (hw₁ k hk).1
    refine Bounds.widen (L₁ := w j) ?_ hpos (hw j hj).2.1
    apply (h₁.splice h₂ hu hac hcb hpos (by positivity) (hJ c) hjc).mono
    rw [sum_split_bond (fun k ↦ g k * w k) hac hcb]
    have hmax' : w c ≤ w j := hmax c hc
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hmax' (hg c)]

/-- A convenient rescaling. Every nonnegative cost bounded by the reciprocal
bond strength can be used, and the exponent counts the total cost divided by the cap. -/
theorem bounds_of_costs (hu : IsEvolution p J T U) (hJ : ∀ i, 0 ≤ J i)
    {w : ℕ → ℝ} {g M : ℝ} (hg : 0 ≤ g) (hM : 0 < M)
    (hw : ∀ i ∈ Finset.Ioo a b, 0 ≤ w i ∧ w i ≤ M ∧ J i * w i ≤ 1) :
    Bounds p U T a b (M / (16 * Real.exp g)) (g * (∑ i ∈ Finset.Ioo a b, w i) / M) := by
  let C := 16 * Real.exp g
  have hc : 0 < C := by unfold C; positivity
  have hw' (i : ℕ) (hi : i ∈ Finset.Ioo a b) :
      0 ≤ w i / C ∧ w i / C ≤ M / C ∧ 16 * J i * (w i / C) ≤ Real.exp (-g) := by
    obtain ⟨h₁, h₂, h₃⟩ := hw i hi
    refine ⟨by positivity, by gcongr, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ hc, Real.exp_neg]
    unfold C
    rw [mul_comm 16 (Real.exp g), ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    linarith only [h₃]
  have h := bounds_of_weights hu hJ (fun _ ↦ hg) (by positivity : 0 < M / C) hw'
  rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc, div_div_div_cancel_right₀ hc.ne'] at h
  exact h

/-- **A speed limit weighted by the reciprocal bond strengths.** Every
nonnegative assignment with `J i * w i ≤ 1` yields a linear bound. A positive
normalized signal requires time at least the total weight times the signal
divided by `16e`. In particular a bond of strength zero blocks every signal. -/
theorem IsEvolution.comm_mul_sum_le (hu : IsEvolution p J T U) (hJ : ∀ i, 0 ≤ J i)
    {w : ℕ → ℝ} (hw : ∀ i ∈ Finset.Ioo a b, 0 ≤ w i ∧ J i * w i ≤ 1)
    (h0 : U 0 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) {A B : Op}
    (hA : A ∈ supportedOperators X (left p (a + 1)))
    (hB : B ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ‖evolve U A t * B - B * evolve U A t‖ * (∑ i ∈ Finset.Ioo a b, w i) ≤
      2 * ‖A‖ * ‖B‖ * (16 * Real.exp 1 * t) := by
  let S := ∑ i ∈ Finset.Ioo a b, w i
  let C := 2 * ‖A‖ * ‖B‖
  let σ := ‖evolve U A t * B - B * evolve U A t‖
  change σ * S ≤ C * (16 * Real.exp 1 * t)
  have ht' := ht.1
  have hC : 0 ≤ C := by unfold C; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ (hw i hi).1
  rcases hS.eq_or_lt with he | hS
  · rw [← he, mul_zero]; positivity
  have hs : 0 ≤ σ := norm_nonneg _
  rcases hs.eq_or_lt with he | hs
  · rw [← he, zero_mul]; positivity
  have hub : σ ≤ C := by
    unfold σ C
    rw [norm_sub_rev]
    exact (norm_commutator_le _ _).trans_eq
      (by rw [norm_evolve (U := U) (t := t) (hu.unitary _ ht)])
  have hc := hs.trans_le hub
  let q := σ / C
  have hq : 0 < q := div_pos hs hc
  have hq' : q ≤ 1 := (div_le_one hc).mpr hub
  let g := 1 - Real.log q
  have hg : 0 ≤ g := sub_nonneg.mpr ((Real.log_nonpos hq.le hq').trans (by norm_num))
  have hw' (i : ℕ) (hi : i ∈ Finset.Ioo a b) : 0 ≤ w i ∧ w i ≤ S ∧ J i * w i ≤ 1 :=
    ⟨(hw i hi).1, Finset.single_le_sum (fun j hj ↦ (hw j hj).1) hi, (hw i hi).2⟩
  have hb := (bounds_of_costs hu hJ hg hS hw').comm_le hu h0 ht hA hB
  have hsig : q ≤ Real.exp (t / (S / (16 * Real.exp g)) - g * S / S) :=
    (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hb)
  have hl := Real.log_le_log hq hsig
  rw [Real.log_exp, div_div_eq_mul_div, mul_div_cancel_right₀ _ hS.ne'] at hl
  have hd := (le_div_iff₀ hS).mp (le_sub_iff_add_le.mp hl)
  rw [show Real.log q + g = 1 by unfold g; ring, one_mul,
    show Real.exp g = Real.exp 1 / q by rw [show g = 1 - Real.log q from rfl,
      Real.exp_sub, Real.exp_log hq], ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hq] at hd
  calc
    _ = C * (S * q) := by unfold q; field_simp
    _ ≤ C * (t * (16 * Real.exp 1)) := mul_le_mul_of_nonneg_left hd hC
    _ = _ := by ring

/-- The time required for a fixed signal is bounded below by a constant times
the sum of reciprocal strengths, for arbitrary inhomogeneous chains. -/
theorem IsEvolution.comm_mul_sum_inv_le (hu : IsEvolution p J T U) (hJ : ∀ i, 0 < J i)
    (h0 : U 0 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) {A B : Op}
    (hA : A ∈ supportedOperators X (left p (a + 1)))
    (hB : B ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ‖evolve U A t * B - B * evolve U A t‖ * (∑ i ∈ Finset.Ioo a b, (J i)⁻¹) ≤
      2 * ‖A‖ * ‖B‖ * (16 * Real.exp 1 * t) := by
  exact hu.comm_mul_sum_le (fun i ↦ (hJ i).le) (w := fun i ↦ (J i)⁻¹)
    (fun i _ ↦ ⟨(inv_pos.mpr (hJ i)).le, (mul_inv_cancel₀ (hJ i).ne').le⟩) h0 ht hA hB

private theorem log_factor (hL : 0 < L) {j z : ℝ} (hj : 0 ≤ j) (hz : 0 ≤ z)
    (hb : 16 * j * L * z ≤ Real.exp (-1)) :
    ∃ g w : ℝ, 0 ≤ g ∧ 0 ≤ w ∧ w ≤ L ∧ 16 * j * w ≤ Real.exp (-g) ∧
      Real.log (1 + z) ≤ g * w / L := by
  rcases le_total z 1 with h | h
  · refine ⟨1, L * z, zero_le_one, by positivity, mul_le_of_le_one_right hL.le h, ?_, ?_⟩
    · rwa [← mul_assoc]
    rw [one_mul, mul_div_cancel_left₀ _ hL.ne']
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + z)
  refine ⟨Real.log (1 + z), L, Real.log_nonneg (by linarith), hL.le, le_rfl, ?_, ?_⟩
  · rw [Real.exp_neg, Real.exp_log (by positivity), ← one_div, le_div_iff₀ (by positivity)]
    have h1 : 16 * j * L * (1 + z) ≤ 2 * (16 * j * L * z) := by
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16 * j * L)]
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hb
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine h1.trans (le_trans ?_ hb)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  rw [mul_div_cancel_right₀ _ hL.ne']

/-- A product estimate, valid for every positive Laplace parameter. Each bond
contributes its own factor, with no choice of a subset or a common truncation. -/
theorem IsEvolution.comm_mul_prod_le (hu : IsEvolution p J T U) (hJ : ∀ i, 0 ≤ J i)
    {w : ℕ → ℝ} (hw : ∀ i ∈ Finset.Ioo a b, 0 ≤ w i ∧ J i * w i ≤ 1)
    {r : ℝ} (hr : 0 < r) (h0 : U 0 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) {A B : Op}
    (hA : A ∈ supportedOperators X (left p (a + 1)))
    (hB : B ∈ supportedOperators X (left p (b - 1))ᶜ) :
    ‖evolve U A t * B - B * evolve U A t‖ *
        (∏ i ∈ Finset.Ioo a b, (1 + r * w i / (16 * Real.exp 1))) ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (r * t) := by
  let z (i : ℕ) := r * w i / (16 * Real.exp 1)
  have hz (i : ℕ) (hi : i ∈ Finset.Ioo a b) : 0 ≤ z i := by
    have := (hw i hi).1
    unfold z
    positivity
  have hp (i : ℕ) : ∃ g v : ℝ, 0 ≤ g ∧ (i ∈ Finset.Ioo a b →
      0 ≤ v ∧ v ≤ r⁻¹ ∧ 16 * J i * v ≤ Real.exp (-g) ∧ Real.log (1 + z i) ≤ g * v / r⁻¹) := by
    by_cases hi : i ∈ Finset.Ioo a b
    · have h : 16 * J i * r⁻¹ * z i ≤ Real.exp (-1) := by
        unfold z
        rw [Real.exp_neg]
        field_simp
        exact (hw i hi).2
      obtain ⟨g, v, hg, hv⟩ := log_factor (by positivity) (hJ i) (hz i hi) h
      exact ⟨g, v, hg, fun _ ↦ hv⟩
    exact ⟨0, 0, le_rfl, fun h ↦ (hi h).elim⟩
  choose g v hg hv using hp
  have hb : Bounds p U T a b r⁻¹ (∑ i ∈ Finset.Ioo a b, Real.log (1 + z i)) := by
    refine (bounds_of_weights hu hJ hg (inv_pos.mpr hr) (a := a) (b := b) (w := v)
      (fun i hi ↦ ⟨(hv i hi).1, (hv i hi).2.1, (hv i hi).2.2.1⟩)).mono ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi ↦ (hv i hi).2.2.2
  have he (i : ℕ) (hi : i ∈ Finset.Ioo a b) : 0 < 1 + z i :=
    add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)
  have h := hb.comm_le hu h0 ht hA hB
  rw [div_inv_eq_mul, mul_comm t, Real.exp_sub, Real.exp_sum,
    Finset.prod_congr rfl (fun i hi ↦ Real.exp_log (he i hi)), ← mul_div_assoc,
    le_div_iff₀ (Finset.prod_pos he)] at h
  exact h

end Localization

universe u v

/-- The normalized operator-norm commutator between columns at the ends of
`[a,b)` is at most `ε` up to time `t`, uniformly over admissible controls. -/
def SignalBound (J : ℕ → ℝ) (a b : ℕ) (t ε : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ}
    {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ},
    IsEvolution p J T U → U 0 = 1 →
    ∀ s ∈ Icc (0 : ℝ) T, s ≤ t → ∀ A B : Matrix (Config X) (Config X) ℂ,
      A ∈ supportedOperators X (left p (a + 1)) →
      B ∈ supportedOperators X (left p (b - 1))ᶜ →
      ‖evolve U A s * B - B * evolve U A s‖ ≤ 2 * ‖A‖ * ‖B‖ * ε

/-- A uniform signal bound persists at shorter times and with larger error. -/
theorem SignalBound.mono {J : ℕ → ℝ} {a b : ℕ} {t t' ε ε' : ℝ}
    (h : SignalBound.{u, v} J a b t ε) (ht : t' ≤ t) (hε : ε ≤ ε') :
    SignalBound.{u, v} J a b t' ε' := by
  intro V _ _ X _ _ p U T hu h0 s hs hst A B hA hB
  exact (h hu h0 s hs (hst.trans ht) A B hA hB).trans
    (mul_le_mul_of_nonneg_left hε (by positivity))

end ManyBody.WeakLink
