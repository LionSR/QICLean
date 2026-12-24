/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Supremum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity.Finset

/-!
# Difference-operator locality bound (Kim, Section 4, Lemma 1)

This module proves Lemma 1 (`lem:local`) of Isaac H. Kim
(*Global Markov property of quantum Gibbs states*, `hexagon:2612.03328v1`), Section 4, via an
`N`-step induction on the Duhamel equation `ManyBody.duhamel_difference_eq` using post-time
conjugation by products of on-site unitaries so that every iteration carries only a single factor
of `ManyBody.orderedLocalitySup`:

* `ManyBody.orderedNorm_propagator_mul_differenceOp_onsite_le_partialSum` — the `N`-step bound,
* `ManyBody.orderedNorm_differenceOp_onsite_le` — the `N → ∞` exponential-tail bound for a
  single-site unitary,
* `ManyBody.orderedNorm_differenceOp_le_locality` — **Lemma 1 (`lem:local`)** for any local
  operator supported on `Z ⊆ B ∪ C` of diameter at most `r_H`.
-/

@[expose] public section

open Matrix MeasureTheory NormedSpace Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace ManyBody

section LemmaLocal

variable {D d : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private theorem orderedNorm_propagator_mul_differenceOp_onsite_base
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} {J β : ℝ} (P : List (LocalStep X r_H J)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : integerBox a b) (hx : x ∈ B ∪ C) (u : Matrix (Config X) (Config X) ℂ)
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u) ≤
      orderedLocalitySup X A B C r_H J β t * 2 := by
  have hcov := union_AB_BC_eq_univ hcover
  let Ptilde := conjAfterSteps u hu_u (fun Z M hM ↦ by
    simpa using onsiteProd_conj_mem_supportedOperators [x] (fun _ ↦ u)
      (by simpa using hu_s) (by simpa using hu_u) Z M hM) P s
  have hconj_ev := pieceEvolution_conjAfterSteps_ge (fun _ ↦ True) u hu_u
    (fun Z M hM ↦ by
      simpa using onsiteProd_conj_mem_supportedOperators [x] (fun _ ↦ u)
        (by simpa using hu_s) (by simpa using hu_u) Z M hM) β P hs hst
  have hterm1_eq : piecePropagator β P t s * (u * pieceEvolution (fun _ ↦ True) β P s) =
      u * pieceEvolution (fun _ ↦ True) β Ptilde t := by
    have huu : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu_u
    dsimp only [Ptilde]
    rw [hconj_ev]
    simp only [piecePropagator, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u uᴴ, huu, Matrix.one_mul]
  have hterm1 : orderedNorm A B C
      (piecePropagator β P t s * (u * pieceEvolution (fun _ ↦ True) β P s)) ≤
      orderedLocalitySup X A B C r_H J β t := by
    rw [hterm1_eq, orderedNorm]
    have honsite := orderedProductNorm_mul_onsite_left hcov [x] (fun _ ↦ u)
      (by simpa using hu_s) (by simpa using hu_u) (pieceEvolution (fun _ ↦ True) β Ptilde t)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
      at honsite
    rw [honsite]
    exact orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β Ptilde t
  have hU' : (pieceEvolution (fun _ ↦ True) β P s)ᴴ *
      pieceEvolution (fun _ ↦ True) β P s = 1 := by
    simpa [star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (pieceEvolution_mem_unitaryGroup _ β P s)
  have hterm2_eq : piecePropagator β P t s *
      (pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s u) =
      pieceEvolution (fun _ ↦ True) β P t * pieceHeisenberg (B ∪ C) β P s u := by
    simp only [piecePropagator, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pieceEvolution (fun _ ↦ True) β P s)ᴴ, hU', Matrix.one_mul]
  have hheis_s : pieceHeisenberg (B ∪ C) β P s u ∈ supportedOperators X (B ∪ C) :=
    mul_mem (mul_mem (star_mem (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s))
      (supportedOperators_mono (Finset.singleton_subset_iff.mpr hx) hu_s))
      (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s)
  have hheis_u : pieceHeisenberg (B ∪ C) β P s u ∈ Matrix.unitaryGroup (Config X) ℂ :=
    mul_mem (mul_mem (Unitary.star_mem (pieceEvolution_mem_unitaryGroup _ β P s)) hu_u)
      (pieceEvolution_mem_unitaryGroup _ β P s)
  have hterm2 : orderedNorm A B C
      (piecePropagator β P t s *
        (pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s u)) ≤
      orderedLocalitySup X A B C r_H J β t := by
    rw [hterm2_eq, orderedNorm, orderedProductNorm_mul_unitary_right hheis_s hheis_u]
    exact orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β P t
  have hsplit : piecePropagator β P t s * differenceOp B C β P s u =
      piecePropagator β P t s * (u * pieceEvolution (fun _ ↦ True) β P s) +
        (-(piecePropagator β P t s *
          (pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s u))) := by
    rw [differenceOp, Matrix.mul_sub, sub_eq_add_neg]
  rw [hsplit]
  calc orderedNorm A B C _
      ≤ orderedNorm A B C (piecePropagator β P t s * (u * pieceEvolution (fun _ ↦ True) β P s)) +
          orderedNorm A B C (-(piecePropagator β P t s *
            (pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s u))) :=
        orderedProductNorm_add_le hcov _ _
    _ = orderedNorm A B C (piecePropagator β P t s * (u * pieceEvolution (fun _ ↦ True) β P s)) +
          orderedNorm A B C (piecePropagator β P t s *
            (pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s u)) := by
        simp only [orderedNorm, orderedProductNorm_neg]
    _ ≤ orderedLocalitySup X A B C r_H J β t + orderedLocalitySup X A B C r_H J β t :=
        add_le_add hterm1 hterm2
    _ = orderedLocalitySup X A B C r_H J β t * 2 := by ring

private theorem orderedNorm_propagator_mul_differenceOp_comm_BC_term
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ) (hA : A.Nonempty)
    {r_H : ℕ} {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) {N : ℕ}
    (ih : ∀ (P : List (LocalStep X r_H J)) {t s : ℝ}, 0 ≤ s → s ≤ t →
      ∀ (y : integerBox a b), y ∈ B ∪ C →
      ∀ (w : Matrix (Config X) (Config X) ℂ),
        w ∈ supportedOperators X {y} → w ∈ Matrix.unitaryGroup (Config X) ℂ →
        orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s w) ≤
          orderedLocalitySup X A B C r_H J β t *
            localityPartialPoly r_H (siteRegionDist A y)
              (localityStepFactor D d r_H * β * J) N s)
    (P : List (LocalStep X r_H J)) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (K : LocalTermFamily X r_H J) (x : integerBox a b) (u : Matrix (Config X) (Config X) ℂ)
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ)
    (Z : Finset (integerBox a b)) (hZBC : Z ⊆ B ∪ C) :
    orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r (matComm u (K.term Z))) ≤
      if x ∈ Z then
        localityStepFactor D d r_H * ‖K.term Z‖ * orderedLocalitySup X A B C r_H J β t *
          localityPartialPoly r_H (siteRegionDist A x - r_H)
            (localityStepFactor D d r_H * β * J) N r
      else 0 := by
  have hcov := union_AB_BC_eq_univ hcover
  let α : ℝ := localityStepFactor D d r_H * β * J
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (by linarith [two_le_localityStepFactor D d r_H]) hβ) hJ
  let G_t := orderedLocalitySup X A B C r_H J β t
  have hG_nonneg : 0 ≤ G_t := orderedLocalitySup_nonneg hcover r_H J β t
  by_cases hxZ : x ∈ Z
  · simp only [hxZ, ↓reduceIte]
    by_cases hdiam : ∀ y₁ ∈ Z, ∀ y₂ ∈ Z, l1Dist y₁.val y₂.val ≤ r_H
    · have hcomm_s : matComm u (K.term Z) ∈ supportedOperators X Z :=
        sub_mem (mul_mem (supportedOperators_mono (Finset.singleton_subset_iff.mpr hxZ) hu_s)
          (K.mem Z))
          (mul_mem (K.mem Z) (supportedOperators_mono (Finset.singleton_subset_iff.mpr hxZ) hu_s))
      have hcomm_norm : ‖matComm u (K.term Z)‖ ≤ 2 * ‖K.term Z‖ := by
        have hu1 : ‖u‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hu_u
        calc ‖u * K.term Z - K.term Z * u‖
            ≤ ‖u * K.term Z‖ + ‖K.term Z * u‖ := norm_sub_le _ _
          _ ≤ ‖u‖ * ‖K.term Z‖ + ‖K.term Z‖ * ‖u‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ 1 * ‖K.term Z‖ + ‖K.term Z‖ * 1 := by nlinarith only [hu1, norm_nonneg (K.term Z)]
          _ = 2 * ‖K.term Z‖ := by ring
      obtain ⟨n, c, w, hw_s, hw_u, heq, hcsum⟩ := exists_onsite_unitary_expansion Z hcomm_s
      have hcsum' : ∑ k, ‖c k‖ ≤ 2 * localExpansionFactor D d r_H * ‖K.term Z‖ := by
        calc ∑ k, ‖c k‖
            ≤ (∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2) * ‖matComm u (K.term Z)‖ := hcsum
          _ ≤ localExpansionFactor D d r_H * (2 * ‖K.term Z‖) :=
              mul_le_mul (prod_card_sq_le_localExpansionFactor hd hdiam) hcomm_norm
                (norm_nonneg _) (by linarith [one_le_localExpansionFactor D d r_H])
          _ = 2 * localExpansionFactor D d r_H * ‖K.term Z‖ := by ring
      have hexp : piecePropagator β P t r * differenceOp B C β P r (matComm u (K.term Z)) =
          ∑ k, c k • (piecePropagator β P t r *
            differenceOp B C β P r (Z.toList.map (w k)).prod) := by
        rw [heq, differenceOp_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [differenceOp_smul, Matrix.mul_smul]
      rw [hexp]
      refine (orderedProductNorm_sum_le hcov Finset.univ _).trans ?_
      have hk_le : ∀ k : Fin n,
          orderedNorm A B C (c k • (piecePropagator β P t r *
            differenceOp B C β P r (Z.toList.map (w k)).prod)) ≤
            ‖c k‖ * ((localBallCard D r_H : ℝ) * G_t *
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) := by
        intro k
        rw [orderedNorm, orderedProductNorm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [differenceOp_list_prod, Finset.mul_sum]
        refine (orderedProductNorm_sum_le hcov Finset.univ _).trans ?_
        have hj_le : ∀ j : Fin (Z.toList.map (w k)).length,
            orderedProductNorm (A ∪ B) (B ∪ C)
              (piecePropagator β P t r *
                (((Z.toList.map (w k)).take j.val).prod *
                  differenceOp B C β P r ((Z.toList.map (w k)).get j) *
                  pieceHeisenberg (B ∪ C) β P r ((Z.toList.map (w k)).drop (j.val + 1)).prod)) ≤
              G_t * localityPartialPoly r_H (siteRegionDist A x - r_H) α N r := by
          intro j
          let l_pre := Z.toList.take j.val
          let l_post := Z.toList.drop (j.val + 1)
          let W_pre := (l_pre.map (w k)).prod
          let W_post := (l_post.map (w k)).prod
          have hj_lt : j.val < Z.toList.length := by simpa using j.isLt
          let y : integerBox a b := Z.toList[j.val]'hj_lt
          have hyZ : y ∈ Z := Finset.mem_toList.mp (List.getElem_mem hj_lt)
          have hpre_eq : ((Z.toList.map (w k)).take j.val).prod = W_pre := by
            simp [W_pre, l_pre, List.map_take]
          have hpost_eq : ((Z.toList.map (w k)).drop (j.val + 1)).prod = W_post := by
            simp [W_post, l_post, List.map_drop]
          have hget_eq : (Z.toList.map (w k)).get j = w k y := by simp [y]
          have hWpre_u : W_pre ∈ Matrix.unitaryGroup (Config X) ℂ :=
            onsiteProd_mem_unitaryGroup l_pre (w k) fun v _ ↦ hw_u k v
          have hWpre_s : ∀ Z' M, M ∈ supportedOperators X Z' →
              W_preᴴ * M * W_pre ∈ supportedOperators X Z' :=
            onsiteProd_conj_mem_supportedOperators l_pre (w k)
              (fun v _ ↦ hw_s k v) (fun v _ ↦ hw_u k v)
          have hWpost_u : W_post ∈ Matrix.unitaryGroup (Config X) ℂ :=
            onsiteProd_mem_unitaryGroup l_post (w k) fun v _ ↦ hw_u k v
          have hWpost_s : W_post ∈ supportedOperators X (B ∪ C) :=
            onsiteProd_mem_supportedOperators_of_subset l_post (w k)
              (fun v hv ↦ hZBC (Finset.mem_toList.mp (List.mem_of_mem_drop hv)))
              (fun v _ ↦ hw_s k v)
          have hheis_post_u :
              pieceHeisenberg (B ∪ C) β P r W_post ∈ Matrix.unitaryGroup (Config X) ℂ :=
            mul_mem (mul_mem (Unitary.star_mem (pieceEvolution_mem_unitaryGroup _ β P r))
              hWpost_u) (pieceEvolution_mem_unitaryGroup _ β P r)
          have hheis_post_s :
              pieceHeisenberg (B ∪ C) β P r W_post ∈ supportedOperators X (B ∪ C) :=
            mul_mem (mul_mem (star_mem (pieceEvolution_mem_supportedOperators (fun _ h ↦ h)
              β P r)) hWpost_s) (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P r)
          let Ptilde := conjAfterSteps W_pre hWpre_u hWpre_s P r
          have hPtilde_le_U : pieceEvolution (fun _ ↦ True) β Ptilde r =
              pieceEvolution (fun _ ↦ True) β P r :=
            pieceEvolution_conjAfterSteps_le _ W_pre hWpre_u hWpre_s β P hr0 le_rfl
          have hPtilde_le_BC : pieceEvolution (fun Z' ↦ Z' ⊆ B ∪ C) β Ptilde r =
              pieceEvolution (fun Z' ↦ Z' ⊆ B ∪ C) β P r :=
            pieceEvolution_conjAfterSteps_le _ W_pre hWpre_u hWpre_s β P hr0 le_rfl
          have hD_eq : differenceOp B C β P r (w k y) = differenceOp B C β Ptilde r (w k y) := by
            simp [differenceOp, pieceHeisenberg, hPtilde_le_U, hPtilde_le_BC]
          have hprop_eq : piecePropagator β P t r * W_pre =
              W_pre * piecePropagator β Ptilde t r := by
            have hge := pieceEvolution_conjAfterSteps_ge (fun _ ↦ True) W_pre hWpre_u hWpre_s
              β P hr0 hrt
            have hWW : W_pre * W_preᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWpre_u
            have hUU : pieceEvolution (fun _ ↦ True) β P r *
                (pieceEvolution (fun _ ↦ True) β P r)ᴴ = 1 :=
              Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P r)
            dsimp only [piecePropagator, Ptilde]
            rw [hge, show pieceEvolution (fun _ ↦ True) β
              (conjAfterSteps W_pre hWpre_u hWpre_s P r) r =
              pieceEvolution (fun _ ↦ True) β P r from hPtilde_le_U]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W_pre W_preᴴ, hWW, Matrix.one_mul, hUU, Matrix.mul_one]
          rw [hpre_eq, hpost_eq, hget_eq, hD_eq]
          have hassoc : piecePropagator β P t r *
              (W_pre * differenceOp B C β Ptilde r (w k y) *
                pieceHeisenberg (B ∪ C) β P r W_post) =
              W_pre * (piecePropagator β Ptilde t r * differenceOp B C β Ptilde r (w k y)) *
                pieceHeisenberg (B ∪ C) β P r W_post := by
            calc piecePropagator β P t r *
                  (W_pre * differenceOp B C β Ptilde r (w k y) *
                    pieceHeisenberg (B ∪ C) β P r W_post)
                = (piecePropagator β P t r * W_pre) * differenceOp B C β Ptilde r (w k y) *
                    pieceHeisenberg (B ∪ C) β P r W_post := by simp only [Matrix.mul_assoc]
              _ = W_pre * (piecePropagator β Ptilde t r *
                    differenceOp B C β Ptilde r (w k y)) *
                    pieceHeisenberg (B ∪ C) β P r W_post := by
                  rw [hprop_eq]; simp only [Matrix.mul_assoc]
          rw [hassoc, orderedProductNorm_mul_unitary_right hheis_post_s hheis_post_u,
            orderedProductNorm_mul_onsite_left hcov l_pre (w k)
              (fun v _ ↦ hw_s k v) (fun v _ ↦ hw_u k v)]
          have hih := ih Ptilde hr0 hrt y (hZBC hyZ) (w k y) (hw_s k y) (hw_u k y)
          have hdist_xy : siteRegionDist A x - r_H ≤ siteRegionDist A y := by
            have htri := siteRegionDist_triangle hA y x
            have hxy : l1Dist y.val x.val ≤ r_H := hdiam y hyZ x hxZ
            omega
          exact hih.trans (mul_le_mul_of_nonneg_left
            (localityPartialPoly_anti_dist r_H hdist_xy hα hr0 N) hG_nonneg)
        calc ∑ j : Fin (Z.toList.map (w k)).length, _
            ≤ ∑ _j : Fin (Z.toList.map (w k)).length,
                G_t * localityPartialPoly r_H (siteRegionDist A x - r_H) α N r :=
              Finset.sum_le_sum fun j _ ↦ hj_le j
          _ = (Z.card : ℝ) *
                (G_t * localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) := by simp
          _ ≤ (localBallCard D r_H : ℝ) * G_t *
                localityPartialPoly r_H (siteRegionDist A x - r_H) α N r := by
              rw [mul_assoc (localBallCard D r_H : ℝ)]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hG_nonneg
                (localityPartialPoly_nonneg r_H _ hα hr0 N))
              exact_mod_cast card_subset_le_of_diam_le hdiam
      calc ∑ k : Fin n, orderedNorm A B C _
          ≤ ∑ k : Fin n, ‖c k‖ * ((localBallCard D r_H : ℝ) * G_t *
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) :=
            Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = (∑ k : Fin n, ‖c k‖) * ((localBallCard D r_H : ℝ) * G_t *
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * localExpansionFactor D d r_H * ‖K.term Z‖) *
              ((localBallCard D r_H : ℝ) * G_t *
                localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) :=
            mul_le_mul_of_nonneg_right hcsum' (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) hG_nonneg)
              (localityPartialPoly_nonneg r_H _ hα hr0 N))
        _ = localityStepFactor D d r_H * ‖K.term Z‖ * G_t *
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r := by
            unfold localityStepFactor; ring
    · have h0 : K.term Z = 0 := K.zero_of_not_diam Z hdiam
      simp [h0, matComm, differenceOp, pieceHeisenberg, orderedNorm]
  · simp only [hxZ, ↓reduceIte]
    have hcomm := commute_of_mem_supportedOperators_of_disjoint hu_s (K.mem Z)
      (Finset.disjoint_singleton_left.mpr hxZ)
    simp [matComm, hcomm.eq, differenceOp, pieceHeisenberg, orderedNorm]

private theorem orderedNorm_propagator_mul_differenceOp_comm_A_term
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ)
    {r_H : ℕ} {J β : ℝ} (P : List (LocalStep X r_H J)) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (K : LocalTermFamily X r_H J) (x : integerBox a b) (u : Matrix (Config X) (Config X) ℂ)
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ)
    (Z : Finset (integerBox a b)) (hZnotBC : ¬ (Z ⊆ B ∪ C)) :
    orderedNorm A B C
        (piecePropagator β P t r * (matComm u (K.term Z) * pieceEvolution (fun _ ↦ True) β P r)) ≤
      if x ∈ Z then
        localityStepFactor D d r_H * ‖K.term Z‖ * orderedLocalitySup X A B C r_H J β t *
          (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0)
      else 0 := by
  have hcov := union_AB_BC_eq_univ hcover
  let G_t := orderedLocalitySup X A B C r_H J β t
  have hG_nonneg : 0 ≤ G_t := orderedLocalitySup_nonneg hcover r_H J β t
  by_cases hxZ : x ∈ Z
  · simp only [hxZ, ↓reduceIte]
    by_cases hdiam : ∀ y₁ ∈ Z, ∀ y₂ ∈ Z, l1Dist y₁.val y₂.val ≤ r_H
    · have hdist_le : siteRegionDist A x ≤ r_H := by
        have hex : ∃ z ∈ Z, z ∉ B ∪ C := by
          by_contra h; push Not at h; exact hZnotBC fun z hz ↦ h z hz
        obtain ⟨z, hzZ, hznotBC⟩ := hex
        have hzA : z ∈ A := by
          have hz_all : z ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ z
          simp only [Finset.mem_union] at hz_all hznotBC
          tauto
        exact (siteRegionDist_le hzA x).trans (hdiam z hzZ x hxZ)
      simp only [hdist_le, ↓reduceIte, mul_one]
      have hcomm_s : matComm u (K.term Z) ∈ supportedOperators X Z :=
        sub_mem (mul_mem (supportedOperators_mono (Finset.singleton_subset_iff.mpr hxZ) hu_s)
          (K.mem Z))
          (mul_mem (K.mem Z) (supportedOperators_mono (Finset.singleton_subset_iff.mpr hxZ) hu_s))
      have hcomm_norm : ‖matComm u (K.term Z)‖ ≤ 2 * ‖K.term Z‖ := by
        have hu1 : ‖u‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hu_u
        calc ‖u * K.term Z - K.term Z * u‖
            ≤ ‖u * K.term Z‖ + ‖K.term Z * u‖ := norm_sub_le _ _
          _ ≤ ‖u‖ * ‖K.term Z‖ + ‖K.term Z‖ * ‖u‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ 1 * ‖K.term Z‖ + ‖K.term Z‖ * 1 := by nlinarith [norm_nonneg (K.term Z)]
          _ = 2 * ‖K.term Z‖ := by ring
      obtain ⟨n, c, w, hw_s, hw_u, heq, hcsum⟩ := exists_onsite_unitary_expansion Z hcomm_s
      have hcsum' : ∑ k, ‖c k‖ ≤ 2 * localExpansionFactor D d r_H * ‖K.term Z‖ := by
        calc ∑ k, ‖c k‖
            ≤ (∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2) * ‖matComm u (K.term Z)‖ := hcsum
          _ ≤ localExpansionFactor D d r_H * (2 * ‖K.term Z‖) :=
              mul_le_mul (prod_card_sq_le_localExpansionFactor hd hdiam) hcomm_norm
                (norm_nonneg _) (by linarith [one_le_localExpansionFactor D d r_H])
          _ = 2 * localExpansionFactor D d r_H * ‖K.term Z‖ := by ring
      have hexp : piecePropagator β P t r *
            (matComm u (K.term Z) * pieceEvolution (fun _ ↦ True) β P r) =
          ∑ k, c k • (piecePropagator β P t r *
            ((Z.toList.map (w k)).prod * pieceEvolution (fun _ ↦ True) β P r)) := by
        rw [heq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul]
      rw [hexp]
      refine (orderedProductNorm_sum_le hcov Finset.univ _).trans ?_
      have hk_le : ∀ k : Fin n,
          orderedNorm A B C (c k • (piecePropagator β P t r *
            ((Z.toList.map (w k)).prod * pieceEvolution (fun _ ↦ True) β P r))) ≤ ‖c k‖ * G_t := by
        intro k
        rw [orderedNorm, orderedProductNorm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        let Wk := (Z.toList.map (w k)).prod
        have hWk_u : Wk ∈ Matrix.unitaryGroup (Config X) ℂ :=
          onsiteProd_mem_unitaryGroup Z.toList (w k) fun v _ ↦ hw_u k v
        have hWk_s : ∀ Z' M, M ∈ supportedOperators X Z' →
            Wkᴴ * M * Wk ∈ supportedOperators X Z' :=
          onsiteProd_conj_mem_supportedOperators Z.toList (w k)
            (fun v _ ↦ hw_s k v) (fun v _ ↦ hw_u k v)
        let Ptilde := conjAfterSteps Wk hWk_u hWk_s P r
        have hge := pieceEvolution_conjAfterSteps_ge (fun _ ↦ True) Wk hWk_u hWk_s β P hr0 hrt
        have hWW : Wk * Wkᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWk_u
        have hrew_k : piecePropagator β P t r * (Wk * pieceEvolution (fun _ ↦ True) β P r) =
            Wk * pieceEvolution (fun _ ↦ True) β Ptilde t := by
          dsimp only [Ptilde]
          rw [hge]; simp only [piecePropagator, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Wk Wkᴴ, hWW, Matrix.one_mul]
        rw [hrew_k, orderedProductNorm_mul_onsite_left hcov Z.toList (w k)
          (fun v _ ↦ hw_s k v) (fun v _ ↦ hw_u k v)]
        exact orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β Ptilde t
      calc ∑ k : Fin n, orderedNorm A B C _
          ≤ ∑ k : Fin n, ‖c k‖ * G_t := Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = (∑ k : Fin n, ‖c k‖) * G_t := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * localExpansionFactor D d r_H * ‖K.term Z‖) * G_t :=
            mul_le_mul_of_nonneg_right hcsum' hG_nonneg
        _ ≤ localityStepFactor D d r_H * ‖K.term Z‖ * G_t := by
            unfold localityStepFactor
            have hV1 : (1 : ℝ) ≤ (localBallCard D r_H : ℝ) := by
              exact_mod_cast one_le_localBallCard D r_H
            have hM0 : (0 : ℝ) ≤ localExpansionFactor D d r_H := by
              linarith [one_le_localExpansionFactor D d r_H]
            have hfac : 2 * localExpansionFactor D d r_H ≤
                2 * (localBallCard D r_H : ℝ) * localExpansionFactor D d r_H := by
                  nlinarith only [hV1, hM0]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)) hG_nonneg
    · have h0 : K.term Z = 0 := K.zero_of_not_diam Z hdiam
      simp [h0, matComm, orderedNorm]
  · simp only [hxZ, ↓reduceIte]
    have hcomm := commute_of_mem_supportedOperators_of_disjoint hu_s (K.mem Z)
      (Finset.disjoint_singleton_left.mpr hxZ)
    simp [matComm, hcomm.eq, orderedNorm]

/-- **Core `N`-step induction** for `U(t, s) D_u(s)` at a single-site unitary `u` at `x ∈ B ∪ C`,
carrying only a single factor of `G_{A:C|B}(t)` regardless of the iteration depth `N`. -/
theorem orderedNorm_propagator_mul_differenceOp_onsite_le_partialSum
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ) (hA : A.Nonempty)
    {r_H : ℕ} {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (N : ℕ) :
    ∀ (P : List (LocalStep X r_H J)) {t s : ℝ}, 0 ≤ s → s ≤ t →
      ∀ (x : integerBox a b), x ∈ B ∪ C →
      ∀ (u : Matrix (Config X) (Config X) ℂ),
        u ∈ supportedOperators X {x} → u ∈ Matrix.unitaryGroup (Config X) ℂ →
        orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u) ≤
          orderedLocalitySup X A B C r_H J β t *
            localityPartialPoly r_H (siteRegionDist A x)
              (localityStepFactor D d r_H * β * J) N s := by
  have hcov := union_AB_BC_eq_univ hcover
  let α : ℝ := localityStepFactor D d r_H * β * J
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (by linarith [two_le_localityStepFactor D d r_H]) hβ) hJ
  induction N with
  | zero =>
    intro P t s hs hst x hx u hu_s hu_u
    simpa [localityPartialPoly] using
      orderedNorm_propagator_mul_differenceOp_onsite_base hcover P hs hst x hx u hu_s hu_u
  | succ N ih =>
    intro P t s hs hst x hx u hu_s hu_u
    let U := pieceEvolution (fun _ ↦ True) β P
    let G_t := orderedLocalitySup X A B C r_H J β t
    have hG_nonneg : 0 ≤ G_t := orderedLocalitySup_nonneg hcover r_H J β t
    let integrand : ℝ → Matrix (Config X) (Config X) ℂ := fun r ↦
      piecePropagator β P t r *
        (differenceOp B C β P r (matComm u ((activeHam hJ P r).hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
          matComm u ((activeHam hJ P r).hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)
    have hcont_K : ∀ K : LocalTermFamily X r_H J, Continuous (fun r ↦
        piecePropagator β P t r *
          (differenceOp B C β P r (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
            matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)) := fun K ↦ by
      have h1 : Continuous U := continuous_pieceEvolution _ β P
      have h2 := continuous_pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
      have hP : Continuous (fun r ↦ piecePropagator β P t r) :=
        continuous_const.mul (continuous_star.comp h1)
      have hD : Continuous (fun r ↦
          differenceOp B C β P r (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C)))) :=
        (continuous_const.mul h1).sub
          (h1.mul (((continuous_star.comp h2).mul continuous_const).mul h2))
      exact hP.mul (hD.add (continuous_const.mul h1))
    have hint_mat : IntervalIntegrable integrand volume 0 s :=
      intervalIntegrable_activeHam_comp hJ P hs _ fun K ↦ (hcont_K K).continuousOn
    have hint_norm : IntervalIntegrable (fun r ↦ orderedNorm A B C (integrand r)) volume 0 s :=
      intervalIntegrable_activeHam_comp hJ P hs _ fun K ↦
        ((continuous_orderedProductNorm hcov).comp (hcont_K K)).continuousOn
    have hpoint : ∀ r ∈ Set.Icc 0 s,
        orderedNorm A B C (integrand r) ≤
          localityStepFactor D d r_H * J * G_t *
            ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) := by
      intro r hr
      let K := activeHam hJ P r
      let S_BC := ∑ Z ∈ Finset.univ.filter (fun Z ↦ Z ⊆ B ∪ C), if x ∈ Z then ‖K.term Z‖ else 0
      let S_A := ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬ (Z ⊆ B ∪ C)), if x ∈ Z then ‖K.term Z‖ else 0
      have hBC_sum : orderedNorm A B C
          (piecePropagator β P t r * differenceOp B C β P r
            (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C)))) ≤
          localityStepFactor D d r_H * S_BC * G_t *
            localityPartialPoly r_H (siteRegionDist A x - r_H) α N r := by
        have hlin : piecePropagator β P t r * differenceOp B C β P r
            (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) =
            ∑ Z ∈ Finset.univ.filter (fun Z ↦ Z ⊆ B ∪ C),
              piecePropagator β P t r * differenceOp B C β P r (matComm u (K.term Z)) := by
          simp only [LocalTermFamily.hamOf, matComm, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_sub_distrib, differenceOp_sum]
        rw [hlin]
        refine (orderedProductNorm_sum_le hcov _ _).trans ?_
        calc ∑ Z ∈ Finset.univ.filter (fun Z ↦ Z ⊆ B ∪ C), _
            ≤ ∑ Z ∈ Finset.univ.filter (fun Z ↦ Z ⊆ B ∪ C),
                if x ∈ Z then
                  localityStepFactor D d r_H * ‖K.term Z‖ * G_t *
                    localityPartialPoly r_H (siteRegionDist A x - r_H) α N r
                else 0 :=
              Finset.sum_le_sum fun Z hZ ↦
                orderedNorm_propagator_mul_differenceOp_comm_BC_term hd hcover hA hJ hβ ih P
                  hr.1 (hr.2.trans hst) K x u hu_s hu_u Z (Finset.mem_filter.mp hZ).2
          _ = localityStepFactor D d r_H * S_BC * G_t *
                localityPartialPoly r_H (siteRegionDist A x - r_H) α N r := by
              simp only [S_BC, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun Z _ ↦ by split_ifs <;> ring
      have hA_sum : orderedNorm A B C
          (piecePropagator β P t r * (matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)) ≤
          localityStepFactor D d r_H * S_A * G_t *
            (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) := by
        have hlin : piecePropagator β P t r *
            (matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r) =
            ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬ (Z ⊆ B ∪ C)),
              piecePropagator β P t r * (matComm u (K.term Z) * U r) := by
          simp only [LocalTermFamily.hamOf, matComm, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
        rw [hlin]
        refine (orderedProductNorm_sum_le hcov _ _).trans ?_
        calc ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬ (Z ⊆ B ∪ C)), _
            ≤ ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬ (Z ⊆ B ∪ C)),
                if x ∈ Z then
                  localityStepFactor D d r_H * ‖K.term Z‖ * G_t *
                    (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0)
                else 0 :=
              Finset.sum_le_sum fun Z hZ ↦
                orderedNorm_propagator_mul_differenceOp_comm_A_term hd hcover P hr.1
                  (hr.2.trans hst) K x u hu_s hu_u Z (Finset.mem_filter.mp hZ).2
          _ = localityStepFactor D d r_H * S_A * G_t *
                (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) := by
              simp only [S_A, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun Z _ ↦ by split_ifs <;> ring
      have hS_BC_nn : 0 ≤ S_BC := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hS_A_nn : 0 ≤ S_A := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hS_tot : S_BC + S_A ≤ J := by
        have hadd : S_BC + S_A = ∑ Z : Finset (integerBox a b), if x ∈ Z then ‖K.term Z‖ else 0 :=
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z ↦ Z ⊆ B ∪ C) _
        rw [hadd, ← Finset.sum_filter]; exact K.site_bound x
      have hc0_nn : (0 : ℝ) ≤ if siteRegionDist A x ≤ r_H then 1 else 0 := by split_ifs <;> norm_num
      have hP_nn : 0 ≤ localityPartialPoly r_H (siteRegionDist A x - r_H) α N r :=
        localityPartialPoly_nonneg r_H _ hα hr.1 N
      have hstep_nn : (0 : ℝ) ≤ localityStepFactor D d r_H := by
        linarith [two_le_localityStepFactor D d r_H]
      have hdecomp : integrand r =
          piecePropagator β P t r * differenceOp B C β P r
            (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
          piecePropagator β P t r * (matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r) := by
        simp [integrand, K, Matrix.mul_add]
      rw [hdecomp]
      calc orderedNorm A B C _
          ≤ orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r
                (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C)))) +
              orderedNorm A B C (piecePropagator β P t r *
                (matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)) :=
            orderedProductNorm_add_le hcov _ _
        _ ≤ localityStepFactor D d r_H * S_BC * G_t *
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r +
            localityStepFactor D d r_H * S_A * G_t *
              (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) :=
            add_le_add hBC_sum hA_sum
        _ ≤ localityStepFactor D d r_H * (S_BC + S_A) * G_t *
              ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
                localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) := by
            have h1 : S_BC * localityPartialPoly r_H (siteRegionDist A x - r_H) α N r +
                S_A * (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) ≤
                (S_BC + S_A) * ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
                  localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) := by
                    nlinarith only [hS_BC_nn, hS_A_nn, hc0_nn, hP_nn]
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hstep_nn hG_nonneg)
            linarith
        _ ≤ localityStepFactor D d r_H * J * G_t *
              ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
                localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_tot hstep_nn) hG_nonneg)
              (add_nonneg hc0_nn hP_nn)
    have hnorm_c : ‖(-(Complex.I * (β : ℂ)))‖ = β := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hβ]
    have hrhs_int : IntervalIntegrable (fun r ↦
        localityStepFactor D d r_H * J * G_t *
          ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
            localityPartialPoly r_H (siteRegionDist A x - r_H) α N r)) volume 0 s :=
      ((continuous_const.intervalIntegrable 0 s).add
        (intervalIntegrable_localityPartialPoly r_H (siteRegionDist A x - r_H) α N s)).const_mul _
    calc orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u)
        = β * orderedNorm A B C (∫ r in (0 : ℝ)..s, integrand r) := by
          simp only [orderedNorm]
          rw [duhamel_difference_eq B C hJ β P t hs u, orderedProductNorm_smul, hnorm_c]
      _ ≤ β * ∫ r in (0 : ℝ)..s, orderedNorm A B C (integrand r) :=
          mul_le_mul_of_nonneg_left (orderedProductNorm_intervalIntegral_le hcov hs hint_mat) hβ
      _ ≤ β * ∫ r in (0 : ℝ)..s,
            localityStepFactor D d r_H * J * G_t *
              ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
                localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hs hint_norm hrhs_int hpoint) hβ
      _ = G_t * ∫ r in (0 : ℝ)..s,
            α * ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
              localityPartialPoly r_H (siteRegionDist A x - r_H) α N r) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          simp only [α]; ring
      _ = G_t * localityPartialPoly r_H (siteRegionDist A x) α (N + 1) s := by
          rw [integral_localityPartialPoly_step r_H (siteRegionDist A x) α N hs]

/-- Sending `N → ∞` in the `N`-step induction yields the exponential-tail bound for a single-site
unitary `u` at `x ∈ B ∪ C`. -/
theorem orderedNorm_differenceOp_onsite_le
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ) (hA : A.Nonempty)
    {r_H : ℕ} {J β μ : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t)
    (x : integerBox a b) (hx : x ∈ B ∪ C) (u : Matrix (Config X) (Config X) ℂ)
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    orderedNorm A B C (differenceOp B C β P t u) ≤
      orderedLocalitySup X A B C r_H J β t *
        Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (localityStepFactor D d r_H * β * J * Real.exp (μ * (r_H : ℝ)) * t) - 1) := by
  let α := localityStepFactor D d r_H * β * J
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (by linarith [two_le_localityStepFactor D d r_H]) hβ) hJ
  let G_t := orderedLocalitySup X A B C r_H J β t
  have hG_nn : 0 ≤ G_t := orderedLocalitySup_nonneg hcover r_H J β t
  have hprop1 : piecePropagator β P t t = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P t)
  have hN : ∀ N : ℕ, orderedNorm A B C (differenceOp B C β P t u) ≤
      G_t * Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1) +
        (2 * G_t) * ((α * t) ^ N / (N.factorial : ℝ)) := by
    intro N
    have hstep := orderedNorm_propagator_mul_differenceOp_onsite_le_partialSum
      hd hcover hA hJ hβ N P ht le_rfl x hx u hu_s hu_u
    rw [hprop1, Matrix.one_mul] at hstep
    have hsum_le :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ siteRegionDist A x ≤ n * r_H),
          (α * t) ^ n / (n.factorial : ℝ) ≤
        Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
          (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1) := by
      have hterm : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ siteRegionDist A x ≤ n * r_H),
          (α * t) ^ n / (n.factorial : ℝ) ≤
            Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
              ((α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ)) := by
        intro n hn
        have hdn : (siteRegionDist A x : ℝ) ≤ (n : ℝ) * (r_H : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hn).2
        have h1 : (1 : ℝ) ≤ Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
            (Real.exp (μ * (r_H : ℝ))) ^ n := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith only [hμ, hdn])
        have hpow : (α * Real.exp (μ * (r_H : ℝ)) * t) ^ n =
            (Real.exp (μ * (r_H : ℝ))) ^ n * (α * t) ^ n := by
          rw [show α * Real.exp (μ * (r_H : ℝ)) * t = Real.exp (μ * (r_H : ℝ)) * (α * t) by ring,
            mul_pow]
        rw [hpow, mul_div_assoc, ← mul_assoc]
        have hnn : 0 ≤ (α * t) ^ n / (n.factorial : ℝ) :=
          div_nonneg (pow_nonneg (mul_nonneg hα ht) n) (Nat.cast_nonneg _)
        simpa using mul_le_mul_of_nonneg_right h1 hnn
      have hsub : ∑ n ∈ Finset.Icc 1 N,
            (α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ) ≤
          Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1 := by
        have hy : 0 ≤ α * Real.exp (μ * (r_H : ℝ)) * t :=
          mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) ht
        have hexp := Real.sum_le_exp_of_nonneg hy (N + 1)
        have hsplit : ∑ n ∈ Finset.range (N + 1),
              (α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ) =
            1 + ∑ n ∈ Finset.Icc 1 N,
              (α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ) := by
          rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            add_comm]
          congr 1
          refine Finset.sum_nbij (· + 1) (fun k hk ↦ by
            simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
            (fun _ _ _ _ h ↦ Nat.succ.inj h)
            (fun m hm ↦ by
              simp only [Finset.mem_coe, Finset.mem_Icc] at hm
              exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by
                dsimp only; omega⟩)
            (fun _ _ ↦ rfl)
        linarith
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ siteRegionDist A x ≤ n * r_H),
              (α * t) ^ n / (n.factorial : ℝ)
          ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ siteRegionDist A x ≤ n * r_H),
              Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
                ((α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
              ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ siteRegionDist A x ≤ n * r_H),
                (α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
              ∑ n ∈ Finset.Icc 1 N,
                (α * Real.exp (μ * (r_H : ℝ)) * t) ^ n / (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦
                div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) ht) _)
                  (Nat.cast_nonneg _)) (Real.exp_pos _).le
        _ ≤ Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
              (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1) :=
            mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
    refine hstep.trans ?_
    unfold localityPartialPoly
    have hmul := mul_le_mul_of_nonneg_left hsum_le hG_nn
    linarith
  have htend : Tendsto (fun N : ℕ ↦
      G_t * Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1) +
        (2 * G_t) * ((α * t) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 (G_t * Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1))) := by
    have h0 := (Real.summable_pow_div_factorial (α * t)).tendsto_atTop_zero.const_mul (2 * G_t)
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hN)

private theorem orderedNorm_differenceOp_onsiteProd_le
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ) (hA : A.Nonempty)
    {r_H : ℕ} {J β μ v : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hv : 0 ≤ v)
    (hvel : localityStepFactor D d r_H * β * J * Real.exp (μ * (r_H : ℝ)) = v)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t)
    {Z : Finset (integerBox a b)} (hZBC : Z ⊆ B ∪ C)
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H)
    (w : integerBox a b → Matrix (Config X) (Config X) ℂ)
    (hw_s : ∀ y, w y ∈ supportedOperators X {y})
    (hw_u : ∀ y, w y ∈ Matrix.unitaryGroup (Config X) ℂ) :
    orderedNorm A B C (differenceOp B C β P t (Z.toList.map w).prod) ≤
      (localBallCard D r_H : ℝ) * orderedLocalitySup X A B C r_H J β t *
        (v * t) * Real.exp (v * t - μ * (regionDist A Z : ℝ)) := by
  have hcov := union_AB_BC_eq_univ hcover
  have hexp_sub : Real.exp (v * t) - 1 ≤ (v * t) * Real.exp (v * t) := by
    have h1 : 1 - v * t ≤ Real.exp (-(v * t)) := by linarith [Real.add_one_le_exp (-(v * t))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (v * t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  rw [differenceOp_list_prod]
  refine (orderedProductNorm_sum_le hcov Finset.univ _).trans ?_
  have hj_le : ∀ j : Fin (Z.toList.map w).length,
      orderedProductNorm (A ∪ B) (B ∪ C)
        (((Z.toList.map w).take j.val).prod *
          differenceOp B C β P t ((Z.toList.map w).get j) *
          pieceHeisenberg (B ∪ C) β P t ((Z.toList.map w).drop (j.val + 1)).prod) ≤
        orderedLocalitySup X A B C r_H J β t * (v * t) *
          Real.exp (v * t - μ * (regionDist A Z : ℝ)) := by
    intro j
    let l_pre := Z.toList.take j.val
    let l_post := Z.toList.drop (j.val + 1)
    have hj_lt : j.val < Z.toList.length := by simpa using j.isLt
    let y : integerBox a b := Z.toList[j.val]'hj_lt
    have hyZ : y ∈ Z := Finset.mem_toList.mp (List.getElem_mem hj_lt)
    have hpre_eq : ((Z.toList.map w).take j.val).prod = (l_pre.map w).prod := by
      simp [l_pre, List.map_take]
    have hpost_eq : ((Z.toList.map w).drop (j.val + 1)).prod = (l_post.map w).prod := by
      simp [l_post, List.map_drop]
    have hget_eq : (Z.toList.map w).get j = w y := by simp [y]
    have hWpost_u : (l_post.map w).prod ∈ Matrix.unitaryGroup (Config X) ℂ :=
      onsiteProd_mem_unitaryGroup l_post w fun v' _ ↦ hw_u v'
    have hWpost_s : (l_post.map w).prod ∈ supportedOperators X (B ∪ C) :=
      onsiteProd_mem_supportedOperators_of_subset l_post w
        (fun v' hv' ↦ hZBC (Finset.mem_toList.mp (List.mem_of_mem_drop hv')))
        (fun v' _ ↦ hw_s v')
    have hheis_post_u : pieceHeisenberg (B ∪ C) β P t (l_post.map w).prod ∈
        Matrix.unitaryGroup (Config X) ℂ :=
      mul_mem (mul_mem (Unitary.star_mem (pieceEvolution_mem_unitaryGroup _ β P t)) hWpost_u)
        (pieceEvolution_mem_unitaryGroup _ β P t)
    have hheis_post_s : pieceHeisenberg (B ∪ C) β P t (l_post.map w).prod ∈
        supportedOperators X (B ∪ C) :=
      mul_mem (mul_mem (star_mem (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P t))
        hWpost_s) (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P t)
    rw [hpre_eq, hpost_eq, hget_eq, orderedProductNorm_mul_unitary_right hheis_post_s hheis_post_u,
      orderedProductNorm_mul_onsite_left hcov l_pre w (fun v' _ ↦ hw_s v') (fun v' _ ↦ hw_u v')]
    have hsite := orderedNorm_differenceOp_onsite_le hd hcover hA hJ hβ hμ P ht y
      (hZBC hyZ) (w y) (hw_s y) (hw_u y)
    rw [hvel] at hsite
    have hdist_le : (regionDist A Z : ℝ) ≤ (siteRegionDist A y : ℝ) := by
      exact_mod_cast regionDist_le_siteRegionDist hyZ
    have hexp_dist : Real.exp (-(μ * (siteRegionDist A y : ℝ))) ≤
        Real.exp (-(μ * (regionDist A Z : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hdist_le hμ))
    have hG_nn := orderedLocalitySup_nonneg (X := X) hcover r_H J β t
    calc orderedProductNorm (A ∪ B) (B ∪ C) (differenceOp B C β P t (w y))
        ≤ orderedLocalitySup X A B C r_H J β t * Real.exp (-(μ * (siteRegionDist A y : ℝ))) *
            (Real.exp (v * t) - 1) := hsite
      _ ≤ orderedLocalitySup X A B C r_H J β t * Real.exp (-(μ * (regionDist A Z : ℝ))) *
            ((v * t) * Real.exp (v * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_dist hG_nn) hexp_sub
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv ht)))
            (mul_nonneg hG_nn (Real.exp_pos _).le)
      _ = orderedLocalitySup X A B C r_H J β t * (v * t) *
            Real.exp (v * t - μ * (regionDist A Z : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  calc ∑ j : Fin (Z.toList.map w).length, _
      ≤ ∑ _j : Fin (Z.toList.map w).length,
          orderedLocalitySup X A B C r_H J β t * (v * t) *
            Real.exp (v * t - μ * (regionDist A Z : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hj_le j
    _ = (Z.card : ℝ) * (orderedLocalitySup X A B C r_H J β t * (v * t) *
          Real.exp (v * t - μ * (regionDist A Z : ℝ))) := by simp
    _ ≤ (localBallCard D r_H : ℝ) * orderedLocalitySup X A B C r_H J β t *
          (v * t) * Real.exp (v * t - μ * (regionDist A Z : ℝ)) := by
        have hcard : (Z.card : ℝ) ≤ (localBallCard D r_H : ℝ) := by
          exact_mod_cast card_subset_le_of_diam_le hdiam
        have hnn : 0 ≤ orderedLocalitySup X A B C r_H J β t * (v * t) *
            Real.exp (v * t - μ * (regionDist A Z : ℝ)) :=
          mul_nonneg (mul_nonneg (orderedLocalitySup_nonneg hcover r_H J β t)
            (mul_nonneg hv ht)) (Real.exp_pos _).le
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcard hnn

/-- **Lemma 1 (`lem:local`)** of Kim (`hexagon:2612.03328v1`, Section 4):
for any operator `M` supported on `Z ⊆ B ∪ C` of diameter at most `r_H`, `t ≥ 0`,
`1 ≤ r_H`, and `0 < β * J`, with `μ = (2 + log (1 + 1 / (β * J))) / r_H` and
`v = localityVelocityFactor D d r_H * (1 + β * J)`,
`‖D_M(t)‖_{A:C|B} ≤ M₀ · V₀ · ‖M‖ · G_{A:C|B}(t) · (v t) · exp (v t - μ dist(A, Z))`. -/
theorem orderedNorm_differenceOp_le_locality
    [∀ v, Nonempty (X v)] (hd : ∀ v, Fintype.card (X v) ≤ d)
    {A B C : Finset (integerBox a b)} (hcover : A ∪ B ∪ C = Finset.univ) (hA : A.Nonempty)
    {r_H : ℕ} (hr : 1 ≤ r_H) {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hβJ : 0 < β * J)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t)
    {Z : Finset (integerBox a b)} (hZBC : Z ⊆ B ∪ C)
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H)
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X Z) :
    let μ := (2 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    orderedNorm A B C (differenceOp B C β P t M) ≤
      localExpansionFactor D d r_H * (localBallCard D r_H : ℝ) * ‖M‖ *
        orderedLocalitySup X A B C r_H J β t *
        (v * t) * Real.exp (v * t - μ * (regionDist A Z : ℝ)) := by
  intro μ v
  have hcov := union_AB_BC_eq_univ hcover
  have hr_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast hr
  have hlog_pos : 0 < Real.log (1 + 1 / (β * J)) :=
    Real.log_pos (by linarith [div_pos one_pos hβJ])
  have hμ_nn : 0 ≤ μ := div_nonneg (by linarith) hr_pos.le
  have hvel_eq : localityStepFactor D d r_H * β * J * Real.exp (μ * (r_H : ℝ)) = v :=
    localityStepFactor_mul_exp_mu_eq D d hr hβJ
  have hv_nn : 0 ≤ v := mul_nonneg (by linarith [one_le_localityVelocityFactor D d r_H])
    (by linarith)
  obtain ⟨n, c, w, hw_s, hw_u, heq, hcsum⟩ := exists_onsite_unitary_expansion Z hM
  have hcsum' : ∑ k, ‖c k‖ ≤ localExpansionFactor D d r_H * ‖M‖ :=
    hcsum.trans (mul_le_mul_of_nonneg_right (prod_card_sq_le_localExpansionFactor hd hdiam)
      (norm_nonneg M))
  have hstep1 : orderedNorm A B C (differenceOp B C β P t M) ≤
      ∑ k : Fin n, orderedNorm A B C
        (differenceOp B C β P t (c k • (Z.toList.map (w k)).prod)) := by
    rw [heq, differenceOp_sum]
    exact orderedProductNorm_sum_le hcov Finset.univ _
  have hstep2 : ∑ k : Fin n, orderedNorm A B C
        (differenceOp B C β P t (c k • (Z.toList.map (w k)).prod)) ≤
      (∑ k : Fin n, ‖c k‖) * ((localBallCard D r_H : ℝ) * orderedLocalitySup X A B C r_H J β t *
        (v * t) * Real.exp (v * t - μ * (regionDist A Z : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [differenceOp_smul, orderedNorm, orderedProductNorm_smul]
    exact mul_le_mul_of_nonneg_left
      (orderedNorm_differenceOp_onsiteProd_le hd hcover hA hJ hβ hμ_nn hv_nn hvel_eq P ht
        hZBC hdiam (w k) (hw_s k) (hw_u k)) (norm_nonneg _)
  have htail_nn : 0 ≤ (localBallCard D r_H : ℝ) * orderedLocalitySup X A B C r_H J β t *
      (v * t) * Real.exp (v * t - μ * (regionDist A Z : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (orderedLocalitySup_nonneg hcover r_H J β t)) (mul_nonneg hv_nn ht)) (Real.exp_pos _).le
  have hstep3 := mul_le_mul_of_nonneg_right hcsum' htail_nn
  refine (hstep1.trans (hstep2.trans hstep3)).trans_eq ?_
  ac_rfl

end LemmaLocal

end ManyBody
