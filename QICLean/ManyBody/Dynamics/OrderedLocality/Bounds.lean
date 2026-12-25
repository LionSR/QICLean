/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Supremum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QICLean.Analysis.Calculus.IntegralGronwall
import QICLean.ManyBody.Dynamics.OrderedLocality.DifferenceBound

/-!
# Locality of dynamics in the ordered norm (Kim, Section 4, Proposition 2)

This module combines Lemma 1 (`ManyBody.orderedNorm_differenceOp_le_locality`) with the
approximate factorization bound (`ManyBody.orderedNorm_pieceEvolution_sub_one_le`) and the
submultiplicative bipartition norm `ManyBody.splitNorm` to prove **Proposition 2
(`prop:locality`)** of Isaac H. Kim (*Global Markov property of quantum Gibbs states*,
`hexagon:2612.03328v1`), Section 4:

* `ManyBody.log_orderedLocalitySup_le_shortTime` — short-time / distance-decay bound (Eq. 370),
* `ManyBody.log_orderedNorm_pieceEvolution_le_linear` — large-time linear bound via `splitNorm`
  (Section 4, lines 374–381),
* `ManyBody.orderedNorm_exp_le_locality` — **Proposition 2 (`prop:locality`)** for all `t : ℝ`,
* `ManyBody.orderedNorm_hermitianUnitaryPath_le_locality` — `Matrix.hermitianUnitaryPath` form.
-/

@[expose] public section

open Matrix MeasureTheory NormedSpace Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace ManyBody

section PropositionLocality

variable {D d : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private theorem siteRegionDist_le_regionDist_add_of_diam
    {A Z : Finset (integerBox a b)} {y : integerBox a b} {r_H : ℕ}
    (hA : A.Nonempty) (hyZ : y ∈ Z)
    (hdiam : ∀ u ∈ Z, ∀ v ∈ Z, l1Dist u.val v.val ≤ r_H) :
    siteRegionDist A y ≤ regionDist A Z + r_H := by
  have hAZ : (A ×ˢ Z).Nonempty := ⟨(hA.choose, y), Finset.mem_product.mpr ⟨hA.choose_spec, hyZ⟩⟩
  obtain ⟨⟨u, z⟩, huz, huz_eq⟩ :=
    Finset.exists_mem_eq_inf' hAZ fun p : integerBox a b × integerBox a b ↦ l1Dist p.1.val p.2.val
  obtain ⟨huA, hzZ⟩ := Finset.mem_product.mp huz
  have hreg : regionDist A Z = l1Dist u.val z.val := by
    simp only [regionDist, hAZ, ↓reduceDIte, ← huz_eq]
  calc siteRegionDist A y
      ≤ l1Dist u.val y.val := siteRegionDist_le huA y
    _ ≤ l1Dist u.val z.val + l1Dist z.val y.val := l1Dist_triangle u.val z.val y.val
    _ ≤ regionDist A Z + r_H := by rw [hreg]; exact Nat.add_le_add_left (hdiam z hzZ y hyZ) _

private theorem orderedNorm_differenceOp_KR_le
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} (hr : 1 ≤ r_H) (hdist : r_H < regionDist A C)
    {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hβJ : 0 < β * J)
    (P : List (LocalStep X r_H J)) (K : LocalTermFamily X r_H J) {u : ℝ} (hu : 0 ≤ u) :
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    let η := (1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    let B_D := ((1 + Real.exp (-(1 / (r_H : ℝ)))) / (1 - Real.exp (-(1 / (r_H : ℝ))))) ^ D
    β * orderedNorm A B C (differenceOp B C β P u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B)))) ≤
      ((1 / 2) * B_D * (boxBoundary A).card * Real.exp (-(η * (regionDist A C : ℝ))) * v ^ 2 *
        (u * Real.exp (v * u))) * orderedLocalitySup X A B C r_H J β u := by
  intro v η B_D
  have hcov := union_AB_BC_eq_univ hcover
  have hAC_pos : 0 < regionDist A C := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hdist.le
  have hA : A.Nonempty := (nonempty_of_regionDist_pos hAC_pos).1
  have hAC_disj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    have h1 : regionDist A C ≤ l1Dist x.val x.val := regionDist_le hxA hxC
    simp at h1; omega
  have hr_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast hr
  have hlog_pos : 0 < Real.log (1 + 1 / (β * J)) :=
    Real.log_pos (by linarith [div_pos one_pos hβJ])
  have hη_nn : 0 ≤ η := div_nonneg (by linarith) hr_pos.le
  let μ := (2 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
  have hμ_eq : μ = η + 1 / (r_H : ℝ) := by simp only [μ, η]; ring
  have hμ_nn : 0 ≤ μ := div_nonneg (by linarith) hr_pos.le
  have hvel_eq : localityStepFactor D d r_H * β * J * Real.exp (μ * (r_H : ℝ)) = v :=
    localityStepFactor_mul_exp_mu_eq D d hr hβJ
  have hv_nn : 0 ≤ v := mul_nonneg (by linarith [one_le_localityVelocityFactor D d r_H])
    (by linarith)
  let G_u := orderedLocalitySup X A B C r_H J β u
  have hG_nn : 0 ≤ G_u := orderedLocalitySup_nonneg hcover r_H J β u
  let SR := Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))
  -- one term of the Hamiltonian, seen from a site `y ∈ C` of its support
  let c := localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) *
    G_u * (v * u) * Real.exp (v * u) * Real.exp (μ * (r_H : ℝ))
  have hM := one_le_localExpansionFactor D d r_H
  have hc : 0 ≤ c := by positivity
  let e (y : integerBox a b) : ℝ := Real.exp (-(μ * (siteRegionDist A y : ℝ)))
  have hterm (y : integerBox a b) (Z : Finset (integerBox a b)) (hy : y ∈ Z) (hZ : Z ⊆ B ∪ C) :
      orderedNorm A B C (differenceOp B C β P u (K.term Z)) ≤ c * (‖K.term Z‖ * e y) := by
    by_cases hdiam : ∀ y₁ ∈ Z, ∀ y₂ ∈ Z, l1Dist y₁.val y₂.val ≤ r_H
    · refine (orderedNorm_differenceOp_le_locality hd hcover hA hr hJ hβ hβJ P hu hZ hdiam
        (K.mem Z)).trans ?_
      have hexp : Real.exp (-(μ * (regionDist A Z : ℝ))) ≤ Real.exp (μ * (r_H : ℝ)) * e y := by
        have hdist : (siteRegionDist A y : ℝ) ≤ (regionDist A Z : ℝ) + (r_H : ℝ) := by
          exact_mod_cast siteRegionDist_le_regionDist_add_of_diam hA hy hdiam
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [hμ_nn, hdist])
      rw [sub_eq_add_neg, Real.exp_add]
      calc _ = localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * G_u * (v * u) *
            Real.exp (v * u) * ‖K.term Z‖ * Real.exp (-(μ * (regionDist A Z : ℝ))) := by ring
        _ ≤ localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * G_u * (v * u) *
            Real.exp (v * u) * ‖K.term Z‖ * (Real.exp (μ * (r_H : ℝ)) * e y) := by gcongr
        _ = _ := by ring
    · simp [K.zero_of_not_diam Z hdiam, differenceOp, pieceHeisenberg, orderedNorm]
  have hsum : orderedNorm A B C
      (differenceOp B C β P u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B)))) ≤
      c * (J * (B_D * (boxBoundary A).card * Real.exp (-(η * (regionDist A C : ℝ))))) := by
    calc _ ≤ ∑ Z with Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B),
            orderedNorm A B C (differenceOp B C β P u (K.term Z)) := by
          simp only [LocalTermFamily.hamOf, differenceOp_sum]
          exact orderedProductNorm_sum_le hcov _ _
      _ ≤ ∑ Z with Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B), ∑ y ∈ C with y ∈ Z, c * (‖K.term Z‖ * e y) := by
          refine Finset.sum_le_sum fun Z hZ ↦ ?_
          obtain ⟨hZBC, hZB⟩ := (Finset.mem_filter.mp hZ).2
          obtain ⟨y, hyZ, hyB⟩ := Finset.not_subset.mp hZB
          exact (hterm y Z hyZ hZBC).trans (Finset.single_le_sum
            (f := fun y ↦ c * (‖K.term Z‖ * e y)) (fun y _ ↦ by positivity) (Finset.mem_filter.mpr
              ⟨(Finset.mem_union.mp (hZBC hyZ)).resolve_left hyB, hyZ⟩))
      _ ≤ ∑ Z, ∑ y ∈ C with y ∈ Z, c * (‖K.term Z‖ * e y) :=
          Finset.sum_le_univ_sum_of_nonneg fun Z ↦ Finset.sum_nonneg fun y _ ↦ by positivity
      _ = ∑ y ∈ C, c * ((∑ Z with y ∈ Z, ‖K.term Z‖) * e y) := by
          simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun Z _ ↦ by split_ifs <;> simp
      _ ≤ ∑ y ∈ C, c * (J * e y) := by gcongr with y; exact K.site_bound y
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          exact sum_exp_neg_siteRegionDist_le hr hη_nn hμ_eq hA hAC_disj
  calc _ ≤ β * (c * (J * (B_D * (boxBoundary A).card *
        Real.exp (-(η * (regionDist A C : ℝ)))))) := by gcongr
    _ = (1 / 2) * (localityStepFactor D d r_H * β * J * Real.exp (μ * (r_H : ℝ))) *
          (B_D * (boxBoundary A).card * Real.exp (-(η * (regionDist A C : ℝ))) *
          v * (u * Real.exp (v * u)) * G_u) := by simp only [c]; unfold localityStepFactor; ring
    _ = _ := by rw [hvel_eq]; ring

/-- **Short-time / distance-decay Gronwall bound** (Kim, Eq. 370):
`log (G_{A:C|B}(t)) ≤ localityPrefactor D d r_H * |∂A| * (v t)^2 * exp (v t - η dist(A, C))`. -/
theorem log_orderedLocalitySup_le_shortTime
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} (hr : 1 ≤ r_H) (hdist : r_H < regionDist A C)
    {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hβJ : 0 < β * J) {t : ℝ} (ht : 0 ≤ t) :
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    let η := (1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    Real.log (orderedLocalitySup X A B C r_H J β t) ≤
      localityPrefactor D d r_H * (boxBoundary A).card *
        ((v * t) ^ 2 * Real.exp (v * t - η * (regionDist A C : ℝ))) := by
  intro v η
  have hcov := union_AB_BC_eq_univ hcover
  have hr_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast hr
  have hv_nn : 0 ≤ v := mul_nonneg (by linarith [one_le_localityVelocityFactor D d r_H])
    (by linarith)
  let B_D : ℝ := ((1 + Real.exp (-(1 / (r_H : ℝ)))) / (1 - Real.exp (-(1 / (r_H : ℝ))))) ^ D
  have hBD_le : B_D ≤ localityPrefactor D d r_H := by
    have hmax : (max r_H 1 : ℝ) = (r_H : ℝ) := by exact_mod_cast max_eq_left hr
    unfold localityPrefactor
    rw [hmax]
    exact le_max_right _ _
  have hBD_nn : 0 ≤ B_D := by
    have h1 : Real.exp (-(1 / (r_H : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos one_pos hr_pos))
    exact pow_nonneg (div_nonneg (by linarith [Real.exp_pos (-(1 / (r_H : ℝ)))]) (by linarith)) D
  let K_gron : ℝ := (1 / 2) * B_D * (boxBoundary A).card *
    Real.exp (-(η * (regionDist A C : ℝ))) * v ^ 2
  have hK_nn : 0 ≤ K_gron := by positivity
  let G : ℝ → ℝ := orderedLocalitySup X A B C r_H J β
  let φ : ℝ → ℝ := fun s ↦ K_gron * (s * Real.exp (v * s))
  have hG_int : IntervalIntegrable G volume 0 t := by
    have hmono : MonotoneOn G (Set.uIcc 0 t) :=
      (monotoneOn_orderedLocalitySup hcover r_H J β).mono
        (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
    exact hmono.intervalIntegrable
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by fun_prop
  have hG_ineq : ∀ s ∈ Set.Icc 0 t, G s ≤ 1 + ∫ u in (0 : ℝ)..s, φ u * G u := by
    intro s hs
    refine csSup_le ⟨orderedNorm A B C 1, [], rfl⟩ ?_
    rintro x ⟨P, rfl⟩
    have hfact := orderedNorm_pieceEvolution_sub_one_le hcover hdist hJ hβ P hs.1
    let f_D : ℝ → ℝ := fun u ↦ orderedNorm A B C
      (differenceOp B C β P u ((activeHam hJ P u).hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))))
    have hf_int : IntervalIntegrable f_D volume 0 s := by
      refine intervalIntegrable_activeHam_comp hJ P hs.1
        (fun K u ↦ orderedNorm A B C
          (differenceOp B C β P u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))))) fun K ↦ ?_
      have h1 := continuous_pieceEvolution (fun _ ↦ True) β P
      have h2 := continuous_pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
      have hD : Continuous (fun u ↦
          differenceOp B C β P u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B)))) :=
        (continuous_const.mul h1).sub
          (h1.mul (((continuous_star.comp h2).mul continuous_const).mul h2))
      exact ((continuous_orderedProductNorm hcov).comp hD).continuousOn
    have hrhs_int : IntervalIntegrable (fun u ↦ φ u * G u) volume 0 s :=
      (hG_int.mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc.mpr (Or.inl ⟨hs.1, hs.2⟩)))).continuousOn_mul
        (by simpa [Set.uIcc_of_le hs.1] using hφ_cont.mono (Set.Icc_subset_Icc_right hs.2))
    refine hfact.trans (add_le_add le_rfl ?_)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs.1 (hf_int.const_mul β) hrhs_int fun u hu ↦
      orderedNorm_differenceOp_KR_le hd hcover hr hdist hJ hβ hβJ P (activeHam hJ P u) hu.1
  have hgron := le_exp_integral_of_le_one_add_integral ht hφ_cont
    (fun s hs ↦ mul_nonneg hK_nn (mul_nonneg hs.1 (Real.exp_pos _).le))
    hG_int hG_ineq
  have hint_u : ∫ u in (0 : ℝ)..t, u = t ^ 2 / 2 := by simp
  have hint_φ : ∫ u in (0 : ℝ)..t, φ u ≤
      localityPrefactor D d r_H * (boxBoundary A).card *
        ((v * t) ^ 2 * Real.exp (v * t - η * (regionDist A C : ℝ))) := by
    have hpt_φ : ∀ u ∈ Set.Icc 0 t, φ u ≤ (K_gron * Real.exp (v * t)) * u := by
      intro u hu
      have hexp_le : Real.exp (v * u) ≤ Real.exp (v * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hv_nn)
      calc φ u = K_gron * (u * Real.exp (v * u)) := rfl
        _ ≤ K_gron * (u * Real.exp (v * t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hu.1) hK_nn
        _ = (K_gron * Real.exp (v * t)) * u := by ring
    have hrhs_int : IntervalIntegrable (fun u : ℝ ↦ (K_gron * Real.exp (v * t)) * u) volume 0 t :=
      (continuous_const.mul continuous_id :
        Continuous fun u : ℝ ↦ (K_gron * Real.exp (v * t)) * u).intervalIntegrable 0 t
    have hle : ∫ u in (0 : ℝ)..t, φ u ≤ (K_gron * Real.exp (v * t)) * (t ^ 2 / 2) := by
      have h1 := intervalIntegral.integral_mono_on ht (hφ_cont.intervalIntegrable_of_Icc ht)
        hrhs_int hpt_φ
      rwa [intervalIntegral.integral_const_mul (K_gron * Real.exp (v * t)), hint_u] at h1
    refine hle.trans ?_
    have heq1 : K_gron * Real.exp (v * t) * (t ^ 2 / 2) =
        ((1 / 4) * B_D) * (boxBoundary A).card *
          ((v * t) ^ 2 * Real.exp (v * t - η * (regionDist A C : ℝ))) := by
      simp only [K_gron, sub_eq_add_neg, Real.exp_add]; ring
    rw [heq1]
    have h14 : (1 / 4 : ℝ) * B_D ≤ localityPrefactor D d r_H := by linarith
    have hnn : 0 ≤ ((boxBoundary A).card : ℝ) *
        ((v * t) ^ 2 * Real.exp (v * t - η * (regionDist A C : ℝ))) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h14 hnn
  have hG_pos : 0 < G t := lt_of_lt_of_le zero_lt_one (one_le_orderedLocalitySup hcover r_H J β t)
  exact (Real.log_le_iff_le_exp hG_pos).mpr (hgron.trans (Real.exp_le_exp.mpr hint_φ))

private theorem splitNorm_crossingHam_le
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    (A : Finset (integerBox a b)) {r_H : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (K : LocalTermFamily X r_H J) :
    splitNorm A (K.hamOf (fun Z ↦ (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A))) ≤
      localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * J * (boxBoundary A).card := by
  -- the crossing terms have small diameter, so they are counted at the boundary of `A`
  have hsum : ∑ Z with (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A), ‖K.term Z‖ ≤
      ((2 * r_H + 1) ^ D : ℝ) * J * (boxBoundary A).card := by
    classical
    let S (Z : Finset (integerBox a b)) : Finset (integerBox a b) :=
      if ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H then Z else ∅
    have hS (Z) : S Z ⊆ Z := by unfold S; split_ifs <;> simp
    rw [← Finset.sum_filter_ne_zero]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ ↦ ?_)
      fun _ _ _ ↦ norm_nonneg _)
      (sum_weight_crossing_le A S (fun Z ↦ ‖K.term Z‖) J r_H (fun _ ↦ norm_nonneg _) hJ
        (fun Z ↦ ?_) fun x ↦ (Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ ↦ ?_)
          fun _ _ _ ↦ norm_nonneg _).trans (K.site_bound x))
    · obtain ⟨hZ, h0⟩ := Finset.mem_filter.mp hZ
      have hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H := by
        by_contra h
        exact h0 (by rw [K.zero_of_not_diam Z h, norm_zero])
      have hSZ : S Z = Z := ite_eq_left hdiam
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hSZ] using hZ
    · unfold S; split_ifs with h
      · exact h
      · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS Z (Finset.mem_filter.mp hZ).2⟩
  have hterm (Z : Finset (integerBox a b)) :
      splitNorm A (K.term Z) ≤ localExpansionFactor D d r_H * ‖K.term Z‖ := by
    by_cases hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H
    · have h1 := orderedProductNorm_mul_left_le_of_supported (Finset.union_compl A) (K.mem Z) 1
      rw [Matrix.mul_one] at h1
      refine h1.trans ((mul_le_of_le_one_right (by positivity)
        (orderedProductNorm_one_le _ _)).trans ?_)
      gcongr
      exact prod_card_sq_le_localExpansionFactor hd hdiam
    · simp [K.zero_of_not_diam Z hdiam, splitNorm]
  have hM := one_le_localExpansionFactor D d r_H
  refine (orderedProductNorm_sum_le (Finset.union_compl A) _ _).trans
    ((Finset.sum_le_sum fun Z _ ↦ hterm Z).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by linarith)).trans_eq ?_
  unfold localBallCard; push_cast; ring

/-- **Large-time linear bound via `splitNorm`** (Kim, Section 4, lines 374–381):
`log (‖U(t)‖_{A:C|B}) ≤ localityPrefactor D d r_H * |∂A| * (v * t)`. -/
theorem log_orderedNorm_pieceEvolution_le_linear
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t) :
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    Real.log (orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t)) ≤
      localityPrefactor D d r_H * (boxBoundary A).card * (v * t) := by
  intro v
  let U := pieceEvolution (fun _ ↦ True) β P
  let UA := pieceEvolution (fun Z ↦ Z ⊆ A) β P
  let UAc := pieceEvolution (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) β P
  let U0 : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ UA s * UAc s
  let W : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (U0 s)ᴴ * U s
  let Kcross (K : LocalTermFamily X r_H J) : Matrix (Config X) (Config X) ℂ :=
    K.hamOf (fun Z ↦ (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A))
  let c : ℝ := localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * J * (boxBoundary A).card
  have hM := one_le_localExpansionFactor D d r_H
  have hc : 0 ≤ c := by positivity
  -- the evolution without the crossing terms preserves the norm
  have hU0_left (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
      splitNorm A (U0 s * M) = splitNorm A M := by
    have hs := pieceEvolution_mem_supportedOperators (X := X) (r_H := r_H) (J := J)
      (p := fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) (fun _ h ↦ h.1) β P s
    simp only [U0, splitNorm, Matrix.mul_assoc]
    rw [orderedProductNorm_mul_unitary_left
        (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s)
        (pieceEvolution_mem_unitaryGroup _ β P s),
      orderedProductNorm_mul_commuting_unitary_left hs hs (pieceEvolution_mem_unitaryGroup _ β P s)]
  have hU0_right (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
      splitNorm A (M * U0 s) = splitNorm A M := by
    have hs := pieceEvolution_mem_supportedOperators (X := X) (r_H := r_H) (J := J)
      (p := fun Z ↦ Z ⊆ A) (fun _ h ↦ h) β P s
    simp only [U0, splitNorm]
    rw [← Matrix.mul_assoc, orderedProductNorm_mul_unitary_right
        (pieceEvolution_mem_supportedOperators (fun _ h ↦ h.1) β P s)
        (pieceEvolution_mem_unitaryGroup _ β P s),
      orderedProductNorm_mul_commuting_unitary_right (by simpa using hs) hs
        (pieceEvolution_mem_unitaryGroup _ β P s)]
  have hU0U0 (s : ℝ) : U0 s * (U0 s)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (mul_mem (pieceEvolution_mem_unitaryGroup _ β P s)
      (pieceEvolution_mem_unitaryGroup _ β P s))
  have hU0_star (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
      splitNorm A ((U0 s)ᴴ * M) = splitNorm A M := by
    rw [← hU0_left s, ← Matrix.mul_assoc, hU0U0, Matrix.one_mul]
  have hU0c : Continuous U0 :=
    (continuous_pieceEvolution _ β P).mul (continuous_pieceEvolution _ β P)
  have hWc : Continuous W := (continuous_star.comp hU0c).mul (continuous_pieceEvolution _ β P)
  have hW_cont : Continuous (fun s ↦ splitNorm A (W s)) :=
    (continuous_orderedProductNorm (Finset.union_compl A)).comp hWc
  have hW_ineq : ∀ s ∈ Set.Icc 0 t,
      splitNorm A (W s) ≤ 1 + ∫ u in (0 : ℝ)..s, (β * c) * splitNorm A (W u) := by
    intro s hs
    calc splitNorm A (W s) = splitNorm A (1 + (W s - 1)) := by rw [add_sub_cancel]
      _ ≤ 1 + splitNorm A (W s - 1) := (orderedProductNorm_add_le (Finset.union_compl A) _ _).trans
          (add_le_add (orderedProductNorm_one_le _ _) le_rfl)
      _ ≤ 1 + β * ∫ u in (0 : ℝ)..s, c * splitNorm A (W u) := by
          simp only [splitNorm]
          rw [interactionPicture_integral_eq A hJ β P hs.1]
          refine add_le_add le_rfl (orderedProductNorm_integral_activeHam_le (Finset.union_compl A)
            hJ hβ P hs.1 (fun K ↦ (((continuous_star.comp hU0c).mul
              (continuous_const (y := Kcross K))).mul hU0c).mul hWc)
            ((continuous_const.mul hW_cont).intervalIntegrable 0 s) fun u _ ↦ ?_)
          refine (splitNorm_mul_le A _ (W u)).trans (mul_le_mul_of_nonneg_right ?_
            (orderedProductNorm_nonneg _ _ _))
          change splitNorm A ((U0 u)ᴴ * Kcross (activeHam hJ P u) * U0 u) ≤ c
          rw [hU0_right, hU0_star]
          exact splitNorm_crossingHam_le hd A hJ (activeHam hJ P u)
      _ = _ := by simp only [intervalIntegral.integral_const_mul]; ring
  have hgron := le_exp_integral_of_le_one_add_integral ht
    (continuousOn_const : ContinuousOn (fun _ ↦ β * c) _) (fun _ _ ↦ mul_nonneg hβ hc)
    (hW_cont.intervalIntegrable 0 t) hW_ineq
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hU0_star] at hgron
  have hAc_sub : Aᶜ ⊆ B ∪ C := fun x hx ↦ by
    have hx_all : x ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ x
    simp only [Finset.mem_compl, Finset.mem_union] at hx hx_all ⊢
    tauto
  have hpos : 0 < orderedNorm A B C (U t) := by
    refine lt_of_lt_of_le ?_ (norm_le_orderedProductNorm (union_AB_BC_eq_univ hcover) _)
    rw [CStarRing.norm_of_mem_unitary (pieceEvolution_mem_unitaryGroup _ β P t)]
    exact one_pos
  refine (Real.log_le_iff_le_exp hpos).mpr ((orderedNorm_le_splitNorm hAc_sub _).trans
    (hgron.trans (Real.exp_le_exp.mpr ?_)))
  have hMV : 0 ≤ (localBallCard D r_H : ℝ) * localExpansionFactor D d r_H := by positivity
  have hβJ : 0 ≤ β * J := mul_nonneg hβ hJ
  have hv : localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * (β * J) ≤ v :=
    calc _ = 1 * ((localBallCard D r_H : ℝ) * localExpansionFactor D d r_H) * (β * J) := by ring
      _ ≤ (2 * Real.exp 2) * ((localBallCard D r_H : ℝ) * localExpansionFactor D d r_H) *
          (1 + β * J) := by
        gcongr
        · linarith [Real.one_le_exp (zero_le_two (α := ℝ))]
        · linarith
      _ = v := by simp only [v, localityVelocityFactor, localityStepFactor]; ring
  have hC0 := one_le_localityPrefactor D d r_H
  have hC0' : 0 ≤ localityPrefactor D d r_H := by linarith
  calc t * (β * c) = 1 * (boxBoundary A).card *
        (localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * (β * J) * t) := by
        simp only [c]; ring
    _ ≤ _ := by
        gcongr

/-- Rewrite relating `NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)` and
`Matrix.hermitianUnitaryPath H (-(β * t))`. -/
theorem exp_neg_I_mul_eq_hermitianUnitaryPath {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (β t : ℝ) :
    NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H) =
      Matrix.hermitianUnitaryPath H (-(β * t)) := by
  unfold Matrix.hermitianUnitaryPath
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  simp only [Complex.ofReal_neg, neg_mul, mul_comm ((β * t : ℝ) : ℂ) Complex.I]

/-- **Proposition 2 (`prop:locality`)** of Isaac H. Kim
(*Global Markov property of quantum Gibbs states*, `hexagon:2612.03328v1`), Section 4:
for any local Hermitian interaction `Φ` of range `r_H ≥ 1` and site norm budget `J` on a finite
integer box `Λ = integerBox a b ⊆ ℤ^D`, tripartition `A ∪ B ∪ C = Λ` with `r_H < dist(A, C)`,
`0 ≤ β`, `0 ≤ J`, `0 < β * J`, and ANY real time `t : ℝ`,
`log ‖exp(-i β t H)‖_{A:C|B} ≤ C₀ · |∂A| · min (v |t|) ((v t)² · exp(v |t| - η dist(A, C)))`. -/
theorem orderedNorm_exp_le_locality
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} (hr : 1 ≤ r_H) (hdist : r_H < regionDist A C)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hβJ : 0 < β * J)
    (hlocal : ∀ x : integerBox a b,
      ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
    (t : ℝ) :
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    let η := (1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    Real.log (orderedNorm A B C
        (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • Φ.hamiltonian))) ≤
      localityPrefactor D d r_H * (boxBoundary A).card *
        min (v * |t|) ((v * t) ^ 2 * Real.exp (v * |t| - η * (regionDist A C : ℝ))) := by
  intro v η
  let K : LocalTermFamily X r_H J := LocalTermFamily.ofInteraction Φ hHerm hdiam hlocal
  have hK_ham : K.hamOf (fun _ ↦ True) = Φ.hamiltonian :=
    LocalTermFamily.totalHam_ofInteraction Φ hHerm hdiam hlocal
  have hexists_P : ∃ P : List (LocalStep X r_H J),
      pieceEvolution (fun _ ↦ True) β P |t| =
        NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • Φ.hamiltonian) := by
    by_cases ht : 0 ≤ t
    · refine ⟨[⟨t, ht, K⟩], ?_⟩
      rw [abs_of_nonneg ht, pieceEvolution_single _ β _ le_rfl, stepEvolution, hK_ham,
        exp_neg_I_mul_eq_hermitianUnitaryPath]
    · have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      refine ⟨[⟨-t, ht', K.neg⟩], ?_⟩
      rw [abs_of_neg (lt_of_not_ge ht), pieceEvolution_single _ β _ le_rfl, stepEvolution,
        LocalTermFamily.hamOf_neg, hK_ham, exp_neg_I_mul_eq_hermitianUnitaryPath]
      unfold Matrix.hermitianUnitaryPath
      congr 1
      simp only [smul_neg, neg_smul, mul_neg, neg_neg]
  obtain ⟨P, hP⟩ := hexists_P
  rw [← hP]
  have hlin := log_orderedNorm_pieceEvolution_le_linear hd hcover hJ hβ P (abs_nonneg t)
  have hshort_sup := log_orderedLocalitySup_le_shortTime (X := X) hd hcover hr hdist hJ hβ hβJ
    (abs_nonneg t)
  have hord_pos : 0 < orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P |t|) := by
    have h1 : (1 : ℝ) = ‖pieceEvolution (fun _ ↦ True) β P |t|‖ :=
      (CStarRing.norm_of_mem_unitary (pieceEvolution_mem_unitaryGroup _ β P |t|)).symm
    have h2 : ‖pieceEvolution (fun _ ↦ True) β P |t|‖ ≤
        orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P |t|) :=
      norm_le_orderedProductNorm (union_AB_BC_eq_univ hcover) _
    linarith
  have hshort : Real.log (orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P |t|)) ≤
      localityPrefactor D d r_H * (boxBoundary A).card *
        ((v * t) ^ 2 * Real.exp (v * |t| - η * (regionDist A C : ℝ))) := by
    have hlog_le : Real.log (orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P |t|)) ≤
        Real.log (orderedLocalitySup X A B C r_H J β |t|) :=
      Real.log_le_log hord_pos
        (orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β P |t|)
    refine hlog_le.trans (hshort_sup.trans_eq ?_)
    have hsq : (v * |t|) ^ 2 = (v * t) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
    rw [hsq]
  rw [mul_min_of_nonneg _ _ (mul_nonneg (localityPrefactor_pos D d r_H).le (Nat.cast_nonneg _))]
  exact le_min hlin hshort

/-- `Matrix.hermitianUnitaryPath` form of **Proposition 2 (`prop:locality`)**. -/
theorem orderedNorm_hermitianUnitaryPath_le_locality
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} (hr : 1 ≤ r_H) (hdist : r_H < regionDist A C)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hβJ : 0 < β * J)
    (hlocal : ∀ x : integerBox a b,
      ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
    (t : ℝ) :
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    let η := (1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    Real.log (orderedNorm A B C (Matrix.hermitianUnitaryPath Φ.hamiltonian (-(β * t)))) ≤
      localityPrefactor D d r_H * (boxBoundary A).card *
        min (v * |t|) ((v * t) ^ 2 * Real.exp (v * |t| - η * (regionDist A C : ℝ))) := by
  rw [← exp_neg_I_mul_eq_hermitianUnitaryPath]
  exact orderedNorm_exp_le_locality hd hcover hr hdist Φ hHerm hdiam hJ hβ hβJ hlocal t

end PropositionLocality

end ManyBody
