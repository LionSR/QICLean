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
# Propagation through a weak link

Cut a chain once in space and once in time. Evolve the two observables towards the time
of the cut. Each stays close to its own side up to the integral of its commutator with
the bond. For exponential bounds on the two subintervals this adds the two time delays.
The estimate holds in operator norm for absolutely continuous unitary propagators.

## Main results

* `ManyBody.WeakLink.bounds_of_few_misses` gives a criterion in terms of dyadic windows.
* `ManyBody.WeakLink.Bounds.join` adds the two delays with a correction for the bond.
* `ManyBody.WeakLink.IsEvolution.of_interaction` verifies the hypothesis for range-one terms.
* `ManyBody.WeakLink.Bounds.comm_le` bounds the evolved commutator from time zero.

## References

* C. L. Baldwin, A. Ehrenberg, A. Y. Guo and A. V. Gorshkov, *Disordered Lieb-Robinson
  bounds in one dimension*, arXiv:2208.05509, (5), (38) and the question after (78).
-/

@[expose] public section

open Matrix Metric Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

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

private theorem ac_evolve {U : ℝ → Matrix n n ℂ} {s t : ℝ}
    (hu : ∀ r ∈ uIcc s t, U r ∈ unitary (Matrix n n ℂ))
    (hac : AbsolutelyContinuousOnInterval U s t) (A : Matrix n n ℂ) :
    AbsolutelyContinuousOnInterval (evolve U A) s t := by
  have h : LipschitzOnWith (2 * ‖A‖₊) (fun W : Matrix n n ℂ ↦ W * A * Wᴴ)
      (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun W hW Z hZ ↦ ?_
    have hW' : W ∈ unitary (Matrix n n ℂ) := hW
    have hZ' : Z ∈ unitary (Matrix n n ℂ) := hZ
    have h := CStarRing.norm_star_mul_mul_sub_star_mul_mul_le
      (Unitary.star_mem hW') (Unitary.star_mem hZ') A
    rw [star_star, star_star, ← star_sub, norm_star] at h
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
    exact h
  exact h.comp_absolutelyContinuousOnInterval hu hac

omit [DecidableEq n] in
private theorem deriv_evolve {U : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {t : ℝ}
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

private def localBall (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (D : Finset V) (R : ℝ) : Set (Matrix (Config X) (Config X) ℂ) :=
  {A | A ∈ supportedOperators X D ∧ ‖A‖ ≤ R}

private theorem best_local (D : Finset V) {R : ℝ} (hR : 0 ≤ R) (A : Op) :
    ∃ B ∈ localBall X D R, infDist A (localBall X D R) = dist A B := by
  have hc : IsClosed (localBall X D R) :=
    (supportedOperators X D).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.inter
      (isClosed_le continuous_norm continuous_const)
  exact hc.exists_infDist_eq_dist ⟨0, zero_mem _, by simpa⟩ A

private theorem local_dist_le {L M : Op} (hL : L ∈ supportedOperators X D)
    (hM : M ∈ supportedOperators X Dᶜ) (hH : (L + M).IsHermitian)
    (t : ℝ) {R : ℝ} (hR : 0 ≤ R) (A : Op) :
    infDist (heisenbergEvolution (L + M) t A) (localBall X D R) ≤
      infDist A (localBall X D R) := by
  obtain ⟨B, ⟨hB, hBR⟩, h⟩ := best_local D hR A
  have hB' : heisenbergEvolution (L + M) t B ∈ localBall X D R := by
    refine ⟨?_, (norm_heisenbergEvolution hH t B).trans_le hBR⟩
    rw [heisenbergEvolution_add_of_commute
      (commute_of_mem_supportedOperators_of_disjoint hL hM disjoint_compl_right)
      (commute_of_mem_supportedOperators_of_disjoint hM hB disjoint_compl_left)]
    exact mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators hL t) hB)
      (hermitianUnitaryPath_mem_supportedOperators hL (-t))
  refine (infDist_le_dist_of_mem hB').trans ?_
  rw [h, dist_eq_norm, dist_eq_norm, ← norm_heisenbergEvolution hH t (A - B)]
  simp only [heisenbergEvolution, mul_sub, sub_mul, le_refl]

private theorem local_dist_eq {L M : Op} (hL : L ∈ supportedOperators X D)
    (hM : M ∈ supportedOperators X Dᶜ) (hH : (L + M).IsHermitian)
    (t : ℝ) {R : ℝ} (hR : 0 ≤ R) (A : Op) :
    infDist (heisenbergEvolution (L + M) t A) (localBall X D R) =
      infDist A (localBall X D R) := by
  refine le_antisymm (local_dist_le hL hM hH t hR A) ?_
  have h := local_dist_le hL hM hH (-t) hR (heisenbergEvolution (L + M) t A)
  have hi : heisenbergEvolution (L + M) (-t) (heisenbergEvolution (L + M) t A) = A := by
    let K := L + M
    have hc : K.hermitianUnitaryPath (-t) * K.hermitianUnitaryPath t = 1 := by
      rw [← hermitianUnitaryPath_add, neg_add_cancel, hermitianUnitaryPath_zero]
    change heisenbergEvolution K (-t) (heisenbergEvolution K t A) = A
    rw [heisenbergEvolution, heisenbergEvolution, neg_neg, ← mul_assoc, ← mul_assoc,
      hc, one_mul, mul_assoc, hc, mul_one]
  rwa [hi] at h

private theorem abs_deriv_infDist_le {L M W : Op} {U : ℝ → Op} {t : ℝ}
    (hL : L ∈ supportedOperators X D) (hM : M ∈ supportedOperators X Dᶜ)
    (hH : (L + M).IsHermitian) (hHW : (L + M + W).IsHermitian)
    (hU : HasDerivAt U (Complex.I • ((L + M + W) * U t)) t) (A : Op) :
    |deriv (fun r ↦ infDist (evolve U A r) (localBall X D ‖A‖)) t| ≤
      ‖W * evolve U A t - evolve U A t * W‖ := by
  let F (r : ℝ) := heisenbergEvolution (L + M) (r - t) (evolve U A t)
  have hF : HasDerivAt F
      (Complex.I • ((L + M) * evolve U A t - evolve U A t * (L + M))) t := by
    have h := hasDerivAt_exp_conjugation_variable (Complex.I • (L + M))
      (hasDerivAt_const (t - t) (evolve U A t))
    refine (HasDerivAt.scomp (h := fun r ↦ r - t) t h
      ((hasDerivAt_id' t).sub_const t)).congr_deriv ?_
    rw [one_smul, sub_self, zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul,
      mul_one, add_zero, smul_mul_assoc, mul_smul_comm, smul_sub]
  have he : F t = evolve U A t := by simp [F, heisenbergEvolution]
  have hd : HasDerivAt (fun r ↦ evolve U A r - F r)
      (Complex.I • (W * evolve U A t - evolve U A t * W)) t := by
    refine ((deriv_evolve hHW hU A).sub hF).congr_deriv ?_
    rw [← smul_sub, add_mul, mul_add]
    congr 1
    abel
  refine (abs_deriv_le_of_dist hd fun r ↦ ?_).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])
  rw [he, sub_self, dist_zero_right, ← dist_eq_norm]
  have hi : infDist (F r) (localBall X D ‖A‖) =
      infDist (evolve U A t) (localBall X D ‖A‖) :=
    local_dist_eq hL hM hH _ (norm_nonneg _) _
  rw [← hi]
  simpa using (lipschitz_infDist_pt (localBall X D ‖A‖)).dist_le_mul (evolve U A r) (F r)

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
    (hf : AbsolutelyContinuousOnInterval f s t) (h0 : f s = 0)
    (h : ∀ᵐ r, r ∈ Icc s t → |deriv f r| ≤ K * Real.exp ((r - s) / L - D)) :
    f t ≤ K * L * Real.exp ((t - s) / L - D) := by
  let g r := K * Real.exp ((r - s) / L - D)
  have hg : Continuous g := by unfold g; fun_prop
  have hd (r : ℝ) : HasDerivAt (fun y ↦ K * L * Real.exp ((y - s) / L - D)) (g r) r := by
    refine (((((hasDerivAt_id' r).sub_const s).div_const L).sub_const D).exp.const_mul
      (K * L)).congr_deriv ?_
    unfold g
    field_simp
  have hi := displacement_le_integral hst hf hg h
  rw [h0, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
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

private theorem commutator_le_of_local_dist {A B : Op} {P Q a b : ℝ}
    (hA : ‖A‖ = P) (hB : ‖B‖ = Q)
    (h₁ : infDist A (localBall X D P) ≤ a) (h₂ : infDist B (localBall X Dᶜ Q) ≤ b) :
    ‖A * B - B * A‖ ≤ 2 * Q * a + 2 * P * b := by
  subst P Q
  obtain ⟨C, ⟨hC, hCA⟩, hc⟩ := best_local D (norm_nonneg A) A
  obtain ⟨F, ⟨hF, _⟩, hf⟩ := best_local Dᶜ (norm_nonneg B) B
  rw [hc, dist_eq_norm] at h₁
  rw [hf, dist_eq_norm] at h₂
  have he : A * B - B * A =
      ((A - C) * B - B * (A - C)) + (C * (B - F) - (B - F) * C) := by
    have h := (commute_of_mem_supportedOperators_of_disjoint hC hF disjoint_compl_right).eq
    rw [sub_mul, mul_sub, mul_sub, sub_mul, h]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_commutator_le _ _).trans ?_) ?_)
  · gcongr
  · rw [norm_sub_rev]
    exact (norm_commutator_le _ _).trans (by gcongr)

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

private theorem ac_distance (hu : IsEvolution p J T U) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (A : Op) (D : Finset V) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ infDist (evolve U A r) (localBall X D ‖A‖)) s t := by
  have hsub : uIcc s t ⊆ Icc 0 T := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs ht
  have hu' : AbsolutelyContinuousOnInterval U s t := hu.ac.mono (hsub.trans Icc_subset_uIcc)
  have he := ac_evolve (U := U) (s := s) (t := t)
    (fun r hr ↦ hu.unitary r (hsub hr)) hu' A
  exact (lipschitz_infDist_pt (localBall X D ‖A‖)).comp_absolutelyContinuousOnInterval he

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

private theorem Bounds.distance_left (h : Bounds p U T a c L d) (hu : IsEvolution p J T U)
    (hac : a < c) (hL : 0 < L) (hJ : 0 ≤ J c)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {A : Op}
    (hA : evolve U A s ∈ supportedOperators X (left p (a + 1))) :
    infDist (evolve U A t) (localBall X (left p c) ‖A‖) ≤
      2 * ‖A‖ * J c * L * Real.exp ((t - s) / L - d) := by
  refine forward_displacement hst hL (by positivity) d (ac_distance hu hs hst ht A _) ?_ ?_
  · exact infDist_zero_of_mem
      ⟨supportedOperators_mono (left_mono p hac) hA,
        (norm_evolve (U := U) (t := s) (hu.unitary s ⟨hs, hst.trans ht⟩) A).le⟩
  · filter_upwards [hu.generator] with r hr
    rintro ⟨hsr, hrt⟩
    obtain ⟨H, hH, hd, hbond⟩ := hr ⟨hs.trans hsr, hrt.trans ht⟩
    obtain ⟨P, Q, W, hP, hQ, hW, _, hw, hn, rfl⟩ := hbond c (by omega)
    have hpq : (P + Q).IsHermitian := by simpa using hH.sub hw
    exact (abs_deriv_infDist_le hP hQ hpq hH hd A).trans
      ((h.apply_left hu hs hsr (hrt.trans ht) hA hW).trans (by gcongr))

private theorem Bounds.distance_right (h : Bounds p U T c b L d) (hu : IsEvolution p J T U)
    (hc : 0 < c) (hcb : c < b) (hL : 0 < L) (hJ : 0 ≤ J c)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {B : Op}
    (hB : evolve U B t ∈ supportedOperators X (left p (b - 1))ᶜ) :
    infDist (evolve U B s) (localBall X (left p c)ᶜ ‖B‖) ≤
      2 * J c * ‖B‖ * L * Real.exp ((t - s) / L - d) := by
  refine backward_displacement hst hL (by positivity) d (ac_distance hu hs hst ht B _) ?_ ?_
  · exact infDist_zero_of_mem
      ⟨supportedOperators_mono (Finset.compl_subset_compl.mpr (left_mono p (by omega))) hB,
        (norm_evolve (U := U) (t := t) (hu.unitary t ⟨hs.trans hst, ht⟩) B).le⟩
  · filter_upwards [hu.generator] with r hr
    rintro ⟨hsr, hrt⟩
    obtain ⟨H, hH, hd, hbond⟩ := hr ⟨hs.trans hsr, hrt.trans ht⟩
    obtain ⟨P, Q, W, hP, hQ, _, hW, hw, hn, he⟩ := hbond c hc
    rw [add_comm P Q] at he
    subst H
    have hqp : (Q + P).IsHermitian := by simpa using hH.sub hw
    have hp : P ∈ supportedOperators X (left p c)ᶜᶜ := by simpa
    exact (abs_deriv_infDist_le hQ hp hqp hH hd B).trans
      ((h.apply_right hu (hs.trans hsr) hrt ht hW hB).trans (by gcongr))

private theorem distance_le_of_commutator {A : Op} {R δ : ℝ} (hA : ‖A‖ = R)
    (h : ∀ W ∈ supportedOperators X Dᶜ, W ∈ unitary Op → ‖W * A - A * W‖ ≤ δ) :
    infDist A (localBall X D R) ≤ δ := by
  have hmem : regionExpectation D A ∈ localBall X D R :=
    ⟨regionExpectation_mem_supportedOperators _ _, (norm_regionExpectation_le A).trans_eq hA⟩
  refine (infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm]
  exact norm_sub_regionExpectation_le_of_compl _ _ fun W hw hU ↦
    (norm_sub_rev _ _).trans_le (h W hw hU)


private theorem Bounds.left_at_cut (h : Bounds p U T a c L d) (hu : IsEvolution p J T U)
    (hac : a < c) (hL : 0 < L) (hJ : 0 ≤ J c)
    {s t z : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {A : Op}
    (hA : evolve U A s ∈ supportedOperators X (left p (a + 1)))
    (hz : t = s ∨ (t - s) / L - d ≤ z) :
    infDist (evolve U A t) (localBall X (left p c) ‖A‖) ≤
      min (2 * J c * L) 2 * (‖A‖ * Real.exp z) := by
  rcases hz with rfl | hz
  · rw [infDist_zero_of_mem (s := localBall X (left p c) ‖A‖)
      (x := evolve U A t) ⟨supportedOperators_mono (left_mono p hac) hA,
        (norm_evolve (U := U) (t := t) (hu.unitary t ⟨hs, ht⟩) A).le⟩]
    positivity
  rw [min_mul_of_nonneg _ _ (by positivity)]
  refine le_min ((h.distance_left hu hac hL hJ hs hst ht hA).trans ?_) ?_
  · rw [show 2 * ‖A‖ * J c * L = 2 * J c * L * ‖A‖ by ring, mul_assoc]
    gcongr
  refine distance_le_of_commutator
    (norm_evolve (U := U) (t := t) (hu.unitary t ⟨hs.trans hst, ht⟩) A) fun W hw huw ↦ ?_
  have hw' := supportedOperators_mono (Finset.compl_subset_compl.mpr
    (left_mono p (Nat.sub_le c 1))) hw
  refine (h.apply_left hu hs hst ht hA hw').trans ?_
  have := CStarRing.norm_le_one_of_mem_unitary huw
  calc
    _ ≤ 2 * ‖A‖ * 1 * Real.exp z := by gcongr
    _ = _ := by ring

private theorem Bounds.right_at_cut (h : Bounds p U T c b L d) (hu : IsEvolution p J T U)
    (hc : 0 < c) (hcb : c < b) (hL : 0 < L) (hJ : 0 ≤ J c)
    {s t z : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {B : Op}
    (hB : evolve U B t ∈ supportedOperators X (left p (b - 1))ᶜ)
    (hz : s = t ∨ (t - s) / L - d ≤ z) :
    infDist (evolve U B s) (localBall X (left p c)ᶜ ‖B‖) ≤
      min (2 * J c * L) 2 * (‖B‖ * Real.exp z) := by
  rcases hz with rfl | hz
  · rw [infDist_zero_of_mem (s := localBall X (left p c)ᶜ ‖B‖)
      (x := evolve U B s) ⟨supportedOperators_mono
        (Finset.compl_subset_compl.mpr (left_mono p (by omega))) hB,
        (norm_evolve (U := U) (t := s) (hu.unitary s ⟨hs, ht⟩) B).le⟩]
    positivity
  rw [min_mul_of_nonneg _ _ (by positivity)]
  refine le_min ((h.distance_right hu hc hcb hL hJ hs hst ht hB).trans ?_) ?_
  · rw [show 2 * J c * ‖B‖ * L = 2 * J c * L * ‖B‖ by ring, mul_assoc]
    gcongr
  refine distance_le_of_commutator
    (norm_evolve (U := U) (t := s) (hu.unitary s ⟨hs, hst.trans ht⟩) B) fun W hw huw ↦ ?_
  rw [compl_compl] at hw
  have hw' := supportedOperators_mono (left_mono p (Nat.le_succ c)) hw
  refine (h.apply_right hu hs hst ht hw' hB).trans ?_
  have := CStarRing.norm_le_one_of_mem_unitary huw
  calc
    _ ≤ 2 * 1 * ‖B‖ * Real.exp z := by gcongr
    _ = _ := by ring


private theorem split_time {s t z : ℝ} (hst : s ≤ t) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hz : t - s ≤ L₁ * (z + d₁) + L₂ * (z + d₂)) :
    ∃ r, s ≤ r ∧ r ≤ t ∧ (r = s ∨ (r - s) / L₁ - d₁ ≤ z) ∧
      (r = t ∨ (t - r) / L₂ - d₂ ≤ z) := by
  by_cases h : s + L₁ * (z + d₁) ≤ s
  · refine ⟨s, le_rfl, hst, .inl rfl, .inr ?_⟩
    rw [sub_le_iff_le_add, div_le_iff₀ h₂]
    linarith
  by_cases h' : t ≤ s + L₁ * (z + d₁)
  · refine ⟨t, hst, le_rfl, .inr ?_, .inl rfl⟩
    rw [sub_le_iff_le_add, div_le_iff₀ h₁]
    linarith
  refine ⟨s + L₁ * (z + d₁), le_of_not_ge h, le_of_not_ge h', .inr ?_, .inr ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ h₁]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h₂]
    linarith

/-- Join two bounds across a bond. The time delays add. A bond of strength
below `1 / (2 * (L₁ + L₂))` earns an extra delay, with a bounded loss even at
arbitrarily strong bonds. -/
theorem Bounds.join (h₁ : Bounds p U T a c L₁ d₁) (h₂ : Bounds p U T c b L₂ d₂)
    (hu : IsEvolution p J T U) (hac : a < c) (hcb : c < b)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hJ : 0 ≤ J c) {g : ℝ}
    (hd : (L₁ + L₂) * d ≤ L₁ * d₁ + L₂ * d₂)
    (hg : min (2 * J c * L₁) 2 + min (2 * J c * L₂) 2 ≤ Real.exp (-g)) :
    Bounds p U T a b (L₁ + L₂) (d + g) := by
  intro s t hs hst ht A B hA hB
  let z := (t - s) / (L₁ + L₂) - d
  have hid : (L₁ + L₂) * (z + d) = t - s := by
    unfold z
    rw [sub_add_cancel, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, hsr, hrt, hz₁, hz₂⟩ :=
    split_time (d₁ := d₁) (d₂ := d₂) (z := z) hst hL₁ hL₂ (by linarith only [hd, hid])
  have ha := h₁.left_at_cut hu hac hL₁ hJ hs hsr (hrt.trans ht) hA hz₁
  have hb := h₂.right_at_cut hu (by omega) hcb hL₂ hJ (hs.trans hsr) hrt ht hB hz₂
  have hr := hu.unitary r ⟨hs.trans hsr, hrt.trans ht⟩
  rw [← norm_comm_evolve (U := U) (r := r) hr A B]
  refine (commutator_le_of_local_dist (norm_evolve (U := U) (t := r) hr A)
    (norm_evolve (U := U) (t := r) hr B) ha hb).trans ?_
  calc
    _ = 2 * ‖A‖ * ‖B‖ * Real.exp z *
        (min (2 * J c * L₁) 2 + min (2 * J c * L₂) 2) := by ring
    _ ≤ 2 * ‖A‖ * ‖B‖ * Real.exp z * Real.exp (-g) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, sub_add_eq_sub_sub]; rfl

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

end Localization

section Scales

/-! ## Weak bonds at several scales -/

/-- A window of bond positions near `x` on scale `2^k`. For a fixed direction the
windows are disjoint. A left window can be shortened by the end of the chain. -/
def window (x : ℕ) (right : Bool) (k : ℕ) : Finset ℕ :=
  if right then Finset.Ico (x + 2 * 2 ^ k) (x + 3 * 2 ^ k)
  else Finset.Ico (x - 3 * 2 ^ k) (x - 2 * 2 ^ k)

/-- Scales below `N` at which a full window contains no bond of strength at most
`K / 2^k`. -/
noncomputable def misses (J : ℕ → ℝ) (K : ℝ) (N x : ℕ) (right : Bool) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun k ↦
    2 ^ k ≤ (window x right k).card ∧ ∀ c ∈ window x right k, K / 2 ^ k < J c

variable {J : ℕ → ℝ} {K : ℝ} {a b c k N x m n : ℕ} {right : Bool}

theorem mem_misses : k ∈ misses J K N x right ↔ k < N ∧
    2 ^ k ≤ (window x right k).card ∧ ∀ c ∈ window x right k, K / 2 ^ k < J c := by
  classical
  simp [misses]

/-- A scale can be encountered several times as the interval shrinks. Its contribution
decreases by at least one each time the construction has to use a strong bond. -/
private def penalty (F : Finset ℕ) (m : ℕ) := ∑ k ∈ F, min 16 (m / 2 ^ k)

private theorem penalty_le (F : Finset ℕ) (m : ℕ) : penalty F m ≤ 16 * F.card := by
  calc
    _ ≤ ∑ _k ∈ F, 16 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = _ := by simp [mul_comm]

private theorem penalty_mono (F : Finset ℕ) (h : n ≤ m) : penalty F n ≤ penalty F m :=
  Finset.sum_le_sum fun _ _ ↦ min_le_min_left _ (Nat.div_le_div_right h)

private theorem penalty_step {F : Finset ℕ} (hk : k ∈ F)
    (hm : m < 16 * 2 ^ k) (hn : n + 2 ^ k ≤ m) :
    penalty F n + 1 ≤ penalty F m := by
  have hs : 0 < 2 ^ k := by positivity
  have ha := Nat.div_le_div_right (c := 2 ^ k) hn
  rw [Nat.add_div_right _ hs] at ha
  have hb := (Nat.div_lt_iff_lt_mul hs).mpr hm
  have hc := penalty_mono (F.erase k) (by omega : n ≤ m)
  unfold penalty at *
  rw [← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add F (fun j ↦ min 16 (m / 2 ^ j)) hk]
  omega

private theorem scale_exists (hm : 8 ≤ m) (hN : m < 2 ^ N) :
    ∃ k < N, 8 * 2 ^ k ≤ m ∧ m < 16 * 2 ^ k := by
  let k := Nat.log 2 (m / 8)
  have hl : 2 ^ k ≤ m / 8 := Nat.pow_log_le_self 2 (by omega)
  have hh : m / 8 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hh
  exact ⟨k, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ k < 2 ^ N),
    by omega, by omega⟩

private def balanced (a b c : ℕ) : Prop :=
  a < c ∧ c < b ∧ b - a ≤ 8 * (c - a) ∧ b - a ≤ 8 * (b - c)

private theorem missed_scale (hk : k < N) (hl : 8 * 2 ^ k ≤ b - a)
    (hh : b - a < 16 * 2 ^ k) (h : ¬∃ c, balanced a b c ∧ J c ≤ K / 2 ^ k)
    (hax : a ≤ x) (hxb : x < b) :
    k ∈ misses J K N x true ∪ misses J K N x false := by
  have hJ (c : ℕ) (hc : balanced a b c) : K / 2 ^ k < J c :=
    lt_of_not_ge fun h' ↦ h ⟨c, hc, h'⟩
  have hs : 0 < 2 ^ k := by positivity
  rw [Finset.mem_union, mem_misses, mem_misses]
  by_cases hx : 2 * x ≤ a + b
  · left
    refine ⟨hk, ?_, fun c hc ↦ hJ c ?_⟩
    · simp only [window, ite_true, Nat.card_Ico]
      omega
    · simp only [window, ite_true, Finset.mem_Ico] at hc
      unfold balanced
      omega
  · right
    refine ⟨hk, ?_, fun c hc ↦ hJ c ?_⟩
    · simp only [window, Bool.false_eq_true, ite_false, Nat.card_Ico]
      omega
    · simp only [window, Bool.false_eq_true, ite_false, Finset.mem_Ico] at hc
      unfold balanced
      omega

variable {τ D : ℝ}

private theorem gain_of_weak {j : ℝ} (hτ : 0 < τ) (hj : 0 ≤ j)
    (hj' : j ≤ K / 2 ^ k) (hs : m < 16 * 2 ^ k)
    (hK : 32 * K * τ ≤ Real.exp (-D)) :
    2 * j * (τ * m) ≤ Real.exp (-D) := by
  have hm : (m : ℝ) ≤ 16 * 2 ^ k := by exact_mod_cast hs.le
  have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp hj'
  calc
    _ ≤ 2 * j * (τ * (16 * 2 ^ k)) := by gcongr
    _ = 32 * (j * 2 ^ k) * τ := by ring
    _ ≤ 32 * K * τ := by gcongr
    _ ≤ _ := hK

private theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact (show (4 : ℝ) = 2 * 2 by norm_num).le.trans (by gcongr)

private theorem choose_cut {W : ℕ} (hJ : ∀ i, 0 ≤ J i) (hτ : 0 < τ)
    (hK : 32 * K * τ ≤ Real.exp (-D))
    (hk : k < N) (hl : 8 * 2 ^ k ≤ b - a) (hh : b - a < 16 * 2 ^ k)
    (hW : ∀ x ∈ Finset.Ico a b, penalty (misses J K N x true ∪ misses J K N x false)
      (b - a) ≤ W) :
    ∃ (c W' : ℕ) (g : ℝ), balanced a b c ∧
      (2 * J c * (τ * (b - a : ℕ)) ≤ Real.exp (-g) ∨ 4 ≤ Real.exp (-g)) ∧
      D - (D + 2) * W = g - (D + 2) * W' ∧
      ∀ x ∈ Finset.Ico a b, ∀ n, n + 2 ^ k ≤ b - a →
        penalty (misses J K N x true ∪ misses J K N x false) n ≤ W' := by
  by_cases h : ∃ c, balanced a b c ∧ J c ≤ K / 2 ^ k
  · obtain ⟨c, hc, hj⟩ := h
    refine ⟨c, W, D, hc, .inl (gain_of_weak hτ (hJ c) hj hh hK), rfl, ?_⟩
    exact fun x hx n hn ↦ (penalty_mono _ (by omega : n ≤ b - a)).trans (hW x hx)
  have hs : 0 < 2 ^ k := by positivity
  have hstep (x : ℕ) (hx : x ∈ Finset.Ico a b) (n : ℕ) (hn : n + 2 ^ k ≤ b - a) :
      penalty (misses J K N x true ∪ misses J K N x false) n + 1 ≤ W := by
    obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp hx
    exact (penalty_step (missed_scale hk hl hh h hax hxb) hh hn).trans (hW x hx)
  have hp := hstep a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) 0 (by omega)
  refine ⟨(a + b) / 2, W - 1, -2, ?_, .inr ?_, ?_, fun x hx n hn ↦ ?_⟩
  · unfold balanced
    omega
  · rw [neg_neg]
    exact four_le_exp_two
  · rw [Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]
    ring
  · have := hstep x hx n hn
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p : V → ℕ} {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ}

private theorem bounds_on_scales (hu : IsEvolution p J T U)
    (hJ : ∀ i, 0 ≤ J i) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hK : 32 * K * τ ≤ Real.exp (-D))
    {d W : ℕ} (hl : 8 ^ d ≤ b - a) (hh : b - a < 2 ^ N)
    (hW : ∀ x ∈ Finset.Ico a b, penalty (misses J K N x true ∪ misses J K N x false)
      (b - a) ≤ W) :
    Bounds p U T a b (τ * (b - a : ℕ)) (D * d - (D + 2) * W) := by
  induction d generalizing a b W with
  | zero =>
    have : 0 < b - a := (by simpa using hl : 1 ≤ b - a)
    refine bounds_of_nonpos (by positivity) ?_
    simp only [Nat.cast_zero, mul_zero, zero_sub, neg_nonpos]
    positivity
  | succ d ih =>
    rw [pow_succ] at hl
    have hpow : 0 < 8 ^ d := by positivity
    obtain ⟨k, hk, hs, hs'⟩ := scale_exists (by omega : 8 ≤ b - a) hh
    obtain ⟨c, W', g, ⟨hac, hcb, h₁, h₂⟩, hg, he, hw⟩ :=
      choose_cut hJ hτ hK hk hs hs' hW
    have hL := ih (a := a) (b := c) (W := W') (by omega) (by omega)
      (fun x hx ↦ hw x (Finset.Ico_subset_Ico le_rfl hcb.le hx) _ (by omega))
    have hR := ih (a := c) (b := b) (W := W') (by omega) (by omega)
      (fun x hx ↦ hw x (Finset.Ico_subset_Ico hac.le le_rfl hx) _ (by omega))
    have hc₁ : 0 < c - a := by omega
    have hc₂ : 0 < b - c := by omega
    have hadd : τ * (b - a : ℕ) = τ * (c - a : ℕ) + τ * (b - c : ℕ) := by
      rw [← mul_add, ← Nat.cast_add, show c - a + (b - c) = b - a by omega]
    rw [hadd, Nat.cast_succ, show D * (d + 1 : ℝ) - (D + 2) * W =
      D * d - (D + 2) * W' + g by linarith only [he]]
    refine hL.join hR hu hac hcb (by positivity) (by positivity) (hJ c) (by rw [add_mul]) ?_
    rcases hg with hg | hg
    · rw [hadd, mul_add] at hg
      exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hg
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
        ((show (2 : ℝ) + 2 ≤ 4 by norm_num).trans hg)

/-- Propagation through an interval of at least `8^d` columns. If each column sees at
most `W / 16` scales with an empty search for a weak bond, the exponential delay grows
by `D` per level up to a loss `(D+2)W`. No upper bound on the strong bonds is needed. -/
theorem bounds_of_few_misses (hu : IsEvolution p J T U)
    (hJ : ∀ i, 0 ≤ J i) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hK : 32 * K * τ ≤ Real.exp (-D))
    {d W : ℕ} (hl : 8 ^ d ≤ b - a) (hh : b - a < 2 ^ N)
    (hW : ∀ x ∈ Finset.Ico a b,
      16 * (misses J K N x true ∪ misses J K N x false).card ≤ W) :
    Bounds p U T a b (τ * (b - a : ℕ)) (D * d - (D + 2) * W) :=
  bounds_on_scales hu hJ hτ hD hK hl hh fun x hx ↦ (penalty_le _ _).trans (hW x hx)

end Scales

end ManyBody.WeakLink
