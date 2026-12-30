/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.SiteRecursion
public import QICLean.ManyBody.Dynamics.DrivenInteraction
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Sites.Twirl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Propagation controlled by one spatial weight

If the weighted sum at each site is at most `m(t)` times its weight,
the integral of `m` controls the entire propagation. Weights may
vanish on disconnected regions. The growth factor vanishes at zero
time and no on-site term is charged.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}

open Real

theorem siteSum_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ siteSum T a w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Finset.sum_nonneg fun y _ ↦ hw y)

theorem siteSum_const_mul (a : ι → ℝ) (c : ℝ) (x : V) :
    siteSum T a (fun y ↦ c * w y) x = c * siteSum T a w x := by
  unfold siteSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]

/-- The spatial weight grows by the exponential of twice the
integrated rate. Only sites outside the target need a rate estimate. -/
theorem isPropagationMajorant_weight {m : ℝ → ℝ} (hm : Continuous m)
    (hm₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ m t)
    (hc : ∀ k, ContinuousOn (β k) (Icc 0 1))
    (hw : ∀ x, 0 ≤ w x) (hD : ∀ x ∈ D, 1 ≤ w x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ D, siteSum T (fun i ↦ β i t) w x ≤ m t * w x) :
    IsPropagationMajorant T β D (fun t x ↦ exp (2 * ∫ s in (0 : ℝ)..t, m s) * w x) := by
  let F (t : ℝ) := exp (2 * ∫ s in (0 : ℝ)..t, m s)
  have hd (t : ℝ) : HasDerivAt F (2 * (F t * m t)) t :=
    (((hm.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul 2).exp).congr_deriv (by
      unfold F
      simp only [mul_assoc, mul_comm, mul_left_comm])
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have h₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ F t :=
    one_le_exp (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg ht.1
      fun s hs ↦ hm₀ s ⟨hs.1, hs.2.trans ht.2⟩))
  refine ⟨fun x ↦ hF.mul continuous_const, fun t _ x ↦ mul_nonneg (exp_pos _).le (hw x),
    fun t ht x hx ↦ one_le_mul_of_one_le_of_one_le (h₁ t ht) (hD x hx), ?_⟩
  intro t ht x hx
  have he : ∫ s in (0 : ℝ)..t, 2 * (F s * (m s * w x)) = F t * w x - F 0 * w x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ F s * w x) (fun s _ ↦ ((hd s).mul_const (w x)).congr_deriv
        (by simp only [mul_assoc]))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at he
  refine le_trans ?_ he.le
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1 ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) zero_le_two
  · apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    unfold siteSum
    apply continuousOn_finsetSum
    intro i _
    exact ((hc i).mono (Icc_subset_Icc_right ht.2)).mul
      (continuous_finsetSum _ fun _ _ ↦ hF.mul continuous_const).continuousOn
  intro s hs
  rw [siteSum_const_mul]
  exact mul_le_mul_of_nonneg_left (h s ⟨hs.1, hs.2.trans ht.2⟩ x hx) (exp_pos _).le

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A regional trace bound for any supersolution with target the
complement of `D`. This uses the full complement twirl. -/
theorem IsPropagationMajorant.norm_sub_regionExpectation_le
    (hp : IsPropagationMajorant T β Dᶜ p)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hβc : ∀ k, ContinuousOn (β k) (Icc 0 1))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 1 < (T k).card → ‖(Φ t).term k‖ ≤ β k t)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hd : S ⊆ D) (hA : A ∈ supportedOperators X S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation D ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * ∑ x ∈ S, (p t x - p 0 x) := by
  have hh : Disjoint S Dᶜ := disjoint_compl_right.mono_left hd
  refine norm_sub_regionExpectation_le_of_compl _ _ fun B hB hu ↦ ?_
  have h := hp.norm_commutator_le hH hc hβc hβ he hU₀ hU hh hA hB ht
  have he' : 0 ≤ 2 * ‖A‖ * ∑ x ∈ S, (p t x - p 0 x) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx ↦ ?_)
    have hg := hp.growth t ht x (Finset.disjoint_left.mp hh hx)
    exact (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg ht.1 fun r hr ↦
      siteSum_nonneg (hβ r ⟨hr.1, hr.2.trans ht.2⟩)
        (hp.nonneg r ⟨hr.1, hr.2.trans ht.2⟩) x)).trans hg
  rw [mul_right_comm _ ‖B‖] at h
  exact h.trans (mul_le_of_le_one_right he' (CStarRing.norm_le_one_of_mem_unitary hu))

omit [Fintype ι] in
/-- The instantaneous costs are continuous on the interval of the drive. -/
theorem Interaction.continuousOn_multiWeight {I : Set ℝ}
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) I) (k : ι) :
    ContinuousOn (fun t ↦ (Φ t).multiWeight k) I := by
  unfold Interaction.multiWeight
  split_ifs
  · exact (hc k).norm
  exact continuousOn_const

/-- Localization for a continuous, time-dependent interaction, using
its actual multi-site norms at each time. -/
theorem norm_sub_regionExpectation_le_of_siteSum
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x) (hD : ∀ x ∈ Dᶜ, 1 ≤ w x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, siteSum T (Φ t).multiWeight w x ≤ b * w x)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hd : S ⊆ D) (hA : A ∈ supportedOperators X S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation D ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * (exp (2 * b * t) - 1) * ∑ x ∈ S, w x := by
  let γ (k : ι) (s : ℝ) := (Φ s).multiWeight k
  have hγ (k) : ContinuousOn (γ k) (Icc 0 1) := Interaction.continuousOn_multiWeight hc k
  have hp := isPropagationMajorant_weight (T := T) (m := fun _ ↦ b) continuous_const
    (fun _ _ ↦ hb) hγ hw hD (fun s hs x hx ↦ h s hs x (by simpa using hx))
  refine (hp.norm_sub_regionExpectation_le hH hc hγ (fun s _ ↦ (Φ s).multiWeight_nonneg)
    (fun s _ k hk ↦ by rw [show γ k s = ‖(Φ s).term k‖ by
      simp [γ, Interaction.multiWeight, hk]]) hU₀ hU hd hA ht).trans_eq ?_
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_mul, mul_zero,
    exp_zero, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_comm t b, ← mul_assoc 2 b, mul_assoc (2 * ‖A‖) (_ - 1), sub_mul, one_mul]

end ManyBody
