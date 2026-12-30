/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Supremum

/-!
# Difference-operator locality bound (Kim, Section 4, Lemma 1)

This module proves Lemma 1 (`lem:local`) of Isaac H. Kim
(*Global Markov property of quantum Gibbs states*, `hexagon:2612.03328v1`), Section 4, via an
`N`-step induction on the Duhamel equation `ManyBody.duhamel_difference_eq`. An operator on few
sites is a combination of products of on-site unitaries, and a product is treated one site at a
time: conjugating the schedule after time `r` moves an on-site unitary past `U(t, r)`, so that every
iteration carries only a single factor of `ManyBody.orderedLocalitySup`:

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
variable {A B C : Finset (integerBox a b)} {r_H : ℕ} {J β : ℝ}

/-- A unitary `u` on one site moves past the propagator from time `r` on, at the price of
conjugating the schedule after time `r`. -/
private theorem exists_piecePropagator_mul_onsite (β : ℝ) (P : List (LocalStep X r_H J)) {t r : ℝ}
    (hr0 : 0 ≤ r) (hrt : r ≤ t) {x : integerBox a b} {u : Matrix (Config X) (Config X) ℂ}
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    ∃ P' : List (LocalStep X r_H J),
      (∀ (p : Finset (integerBox a b) → Prop) [DecidablePred p],
        pieceEvolution p β P' r = pieceEvolution p β P r) ∧
      ∀ M, piecePropagator β P t r * (u * M) = u * (piecePropagator β P' t r * M) := by
  have hs : ∀ Z M, M ∈ supportedOperators X Z → uᴴ * M * u ∈ supportedOperators X Z :=
    fun Z M hM ↦ by
      simpa using onsiteProd_conj_mem_supportedOperators [x] (fun _ ↦ u)
        (by simpa using hu_s) (by simpa using hu_u) Z M hM
  have hP' (p : Finset (integerBox a b) → Prop) [DecidablePred p] :=
    pieceEvolution_conjAfterSteps_le p u hu_u hs β P hr0 le_rfl
  refine ⟨conjAfterSteps u hu_u hs P r, hP', fun M ↦ ?_⟩
  have huu : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu_u
  have hUU : pieceEvolution (fun _ ↦ True) β P r * (pieceEvolution (fun _ ↦ True) β P r)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P r)
  rw [piecePropagator, piecePropagator, hP',
    pieceEvolution_conjAfterSteps_ge _ u hu_u hs β P hr0 hrt]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u uᴴ, huu, Matrix.one_mul, ← Matrix.mul_assoc (pieceEvolution _ β P r) _ M,
    hUU, Matrix.one_mul]

/-- One unitary on the left at a single site does not change the ordered norm. -/
private theorem orderedNorm_onsite_mul (hcover : A ∪ B ∪ C = Finset.univ) {x : integerBox a b}
    {u : Matrix (Config X) (Config X) ℂ} (hu_s : u ∈ supportedOperators X {x})
    (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) (M : Matrix (Config X) (Config X) ℂ) :
    orderedNorm A B C (u * M) = orderedNorm A B C M := by
  simpa [orderedNorm] using orderedProductNorm_mul_onsite_left (union_AB_BC_eq_univ hcover) [x]
    (fun _ ↦ u) (by simpa using hu_s) (by simpa using hu_u) M

private theorem pieceHeisenberg_mem {Y : Finset (integerBox a b)} (β : ℝ)
    (P : List (LocalStep X r_H J)) (r : ℝ) {W : Matrix (Config X) (Config X) ℂ}
    (hs : W ∈ supportedOperators X Y) (hu : W ∈ Matrix.unitaryGroup (Config X) ℂ) :
    pieceHeisenberg Y β P r W ∈ supportedOperators X Y ∧
      pieceHeisenberg Y β P r W ∈ Matrix.unitaryGroup (Config X) ℂ :=
  have h := pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P r
  have h' := pieceEvolution_mem_unitaryGroup (fun Z ↦ Z ⊆ Y) β P r
  ⟨mul_mem (mul_mem (star_mem h) hs) h, mul_mem (mul_mem (Unitary.star_mem h') hu) h'⟩

/-- `‖U(t, r) W U(r)‖ ≤ G(t)` for a product `W` of on-site unitaries. -/
private theorem orderedNorm_propagator_mul_onsiteProd_le (hcover : A ∪ B ∪ C = Finset.univ)
    (P : List (LocalStep X r_H J)) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    {w : integerBox a b → Matrix (Config X) (Config X) ℂ}
    (hw_s : ∀ y, w y ∈ supportedOperators X {y})
    (hw_u : ∀ y, w y ∈ Matrix.unitaryGroup (Config X) ℂ) (l : List (integerBox a b)) :
    orderedNorm A B C (piecePropagator β P t r *
      ((l.map w).prod * pieceEvolution (fun _ ↦ True) β P r)) ≤
        orderedLocalitySup X A B C r_H J β t := by
  induction l generalizing P with
  | nil =>
    have hUU : (pieceEvolution (fun _ ↦ True) β P r)ᴴ * pieceEvolution (fun _ ↦ True) β P r = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (pieceEvolution_mem_unitaryGroup _ β P r)
    rw [List.map_nil, List.prod_nil, Matrix.one_mul, piecePropagator, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
    exact orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β P t
  | cons y l ih =>
    obtain ⟨P', hP', hmul⟩ := exists_piecePropagator_mul_onsite β P hr0 hrt (hw_s y) (hw_u y)
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, hmul,
      orderedNorm_onsite_mul hcover (hw_s y) (hw_u y), ← hP']
    exact ih P'

/-- If `‖U(t, r) D_w(r)‖ ≤ c` for the on-site unitaries `w` in a product and every schedule, then
the bound for the product is its number of factors times `c`. -/
private theorem orderedNorm_propagator_mul_differenceOp_onsiteProd_le
    (hcover : A ∪ B ∪ C = Finset.univ) {t r c : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    {w : integerBox a b → Matrix (Config X) (Config X) ℂ}
    (hw_s : ∀ y, w y ∈ supportedOperators X {y})
    (hw_u : ∀ y, w y ∈ Matrix.unitaryGroup (Config X) ℂ) (l : List (integerBox a b))
    (hl : ∀ y ∈ l, y ∈ B ∪ C)
    (hc : ∀ (P : List (LocalStep X r_H J)), ∀ y ∈ l,
      orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r (w y)) ≤ c)
    (P : List (LocalStep X r_H J)) :
    orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r (l.map w).prod) ≤
      l.length * c := by
  induction l generalizing P with
  | nil =>
    have h := differenceOp_list_prod B C β P r []
    simp only [List.prod_nil] at h
    simp [h, orderedNorm]
  | cons y l ih =>
    have hy := List.mem_cons_self (a := y) (l := l)
    have hl' : ∀ z ∈ l, z ∈ B ∪ C := fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨P', hP', hmul⟩ := exists_piecePropagator_mul_onsite β P hr0 hrt (hw_s y) (hw_u y)
    have hD (M) : differenceOp B C β P r M = differenceOp B C β P' r M := by
      simp only [differenceOp, pieceHeisenberg, hP']
    obtain ⟨hs, hu⟩ := pieceHeisenberg_mem β P r
      (onsiteProd_mem_supportedOperators_of_subset l w hl' fun z _ ↦ hw_s z)
      (onsiteProd_mem_unitaryGroup l w fun z _ ↦ hw_u z)
    rw [List.map_cons, List.prod_cons, differenceOp_mul, Matrix.mul_add, hmul, hD (l.map w).prod,
      List.length_cons, Nat.cast_succ, add_one_mul]
    refine (orderedProductNorm_add_le (union_AB_BC_eq_univ hcover) _ _).trans (add_le_add ?_ ?_)
    · exact (orderedNorm_onsite_mul hcover (hw_s y) (hw_u y) _).trans_le
        (ih hl' (fun P z hz ↦ hc P z (List.mem_cons_of_mem _ hz)) P')
    · rw [← Matrix.mul_assoc, orderedProductNorm_mul_unitary_right hs hu]
      exact hc P y hy

/-- A linear map bounded by `c` on the products of on-site unitaries over a set `Z` of small
diameter is bounded by `M₀ ‖M‖ c` on every operator `M` on `Z`. -/
private theorem orderedNorm_map_le_of_onsiteProd [∀ v, Nonempty (X v)]
    (hd : ∀ v, Fintype.card (X v) ≤ d) (hcover : A ∪ B ∪ C = Finset.univ)
    {Z : Finset (integerBox a b)} (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H)
    (T : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hc : ∀ w : integerBox a b → Matrix (Config X) (Config X) ℂ,
      (∀ y, w y ∈ supportedOperators X {y}) → (∀ y, w y ∈ Matrix.unitaryGroup (Config X) ℂ) →
      orderedNorm A B C (T (Z.toList.map w).prod) ≤ c)
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X Z) :
    orderedNorm A B C (T M) ≤ localExpansionCost D d r_H * ‖M‖ * c := by
  obtain ⟨n, c', w, hw_s, hw_u, heq, hcsum⟩ := exists_onsite_unitary_expansion_le_prod Z hM
  calc orderedNorm A B C (T M) = orderedNorm A B C (∑ k, c' k • T (Z.toList.map (w k)).prod) := by
        conv_lhs => rw [heq]
        simp only [map_sum, map_smul]
    _ ≤ ∑ k, ‖c' k‖ * c := (orderedProductNorm_sum_le (union_AB_BC_eq_univ hcover) _ _).trans
        (Finset.sum_le_sum fun k _ ↦ by
          rw [orderedProductNorm_smul]
          exact mul_le_mul_of_nonneg_left (hc (w k) (hw_s k) (hw_u k)) (norm_nonneg _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hcsum.trans (mul_le_mul_of_nonneg_right
          (prod_card_le_localExpansionCost hd hdiam) (norm_nonneg M))) hc0

/-- A bound `c` for `‖U(t, r) D_w(r)‖` at the on-site unitaries of `Z ⊆ B ∪ C` gives
`M₀ ‖M‖ V₀ c` for the operators `M` on `Z`. -/
private theorem orderedNorm_propagator_mul_differenceOp_le [∀ v, Nonempty (X v)]
    (hd : ∀ v, Fintype.card (X v) ≤ d) (hcover : A ∪ B ∪ C = Finset.univ) {t r c : ℝ}
    (hr0 : 0 ≤ r) (hrt : r ≤ t) (hc0 : 0 ≤ c) {Z : Finset (integerBox a b)} (hZ : Z ⊆ B ∪ C)
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H)
    (hc : ∀ (P : List (LocalStep X r_H J)), ∀ y ∈ Z, ∀ u ∈ supportedOperators X {y},
      u ∈ Matrix.unitaryGroup (Config X) ℂ →
      orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r u) ≤ c)
    (P : List (LocalStep X r_H J)) {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X Z) :
    orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r M) ≤
      localExpansionCost D d r_H * ‖M‖ * (localBallCard D r_H * c) := by
  let T : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ :=
    { toFun M := piecePropagator β P t r * differenceOp B C β P r M
      map_add' _ _ := by rw [differenceOp_add, Matrix.mul_add]
      map_smul' _ _ := by rw [differenceOp_smul, Matrix.mul_smul]; rfl }
  refine orderedNorm_map_le_of_onsiteProd hd hcover hdiam T (by positivity)
    (fun w hw_s hw_u ↦ ?_) hM
  refine (orderedNorm_propagator_mul_differenceOp_onsiteProd_le hcover hr0 hrt hw_s hw_u Z.toList
    (fun y hy ↦ hZ (Finset.mem_toList.mp hy))
    (fun P y hy ↦ hc P y (Finset.mem_toList.mp hy) _ (hw_s y) (hw_u y)) P).trans ?_
  rw [Finset.length_toList]
  gcongr
  exact card_subset_le_diameterBound_of_diam_le hdiam

/-- The case `N = 0` of the induction. -/
private theorem orderedNorm_propagator_mul_differenceOp_onsite_base
    (hcover : A ∪ B ∪ C = Finset.univ) (P : List (LocalStep X r_H J)) {t s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {x : integerBox a b} (hx : x ∈ B ∪ C) {u : Matrix (Config X) (Config X) ℂ}
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u) ≤
      orderedLocalitySup X A B C r_H J β t * 2 := by
  obtain ⟨P', hP', hmul⟩ := exists_piecePropagator_mul_onsite β P hs hst hu_s hu_u
  have h0 (P : List (LocalStep X r_H J)) : orderedNorm A B C (piecePropagator β P t s *
      pieceEvolution (fun _ ↦ True) β P s) ≤ orderedLocalitySup X A B C r_H J β t := by
    simpa using orderedNorm_propagator_mul_onsiteProd_le (β := β) hcover P hs hst (w := fun _ ↦ 1)
      (fun _ ↦ one_mem _) (fun _ ↦ one_mem _) []
  obtain ⟨h1, h2⟩ := pieceHeisenberg_mem β P s
    (supportedOperators_mono (Finset.singleton_subset_iff.mpr hx) hu_s) hu_u
  rw [differenceOp, Matrix.mul_sub, hmul, ← hP', sub_eq_add_neg, mul_two]
  refine (orderedProductNorm_add_le (union_AB_BC_eq_univ hcover) _ _).trans (add_le_add ?_ ?_)
  · exact (orderedNorm_onsite_mul hcover hu_s hu_u _).trans_le (h0 P')
  · rw [orderedProductNorm_neg, hP', ← Matrix.mul_assoc, orderedProductNorm_mul_unitary_right h1 h2]
    exact h0 P

/-- The bound for one term of the Hamiltonian in the Duhamel integrand. -/
private theorem orderedNorm_duhamel_term_le [∀ v, Nonempty (X v)]
    (hd : ∀ v, Fintype.card (X v) ≤ d) (hcover : A ∪ B ∪ C = Finset.univ) (hA : A.Nonempty)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) {N : ℕ} {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (ih : ∀ (P : List (LocalStep X r_H J)), ∀ y ∈ B ∪ C, ∀ w ∈ supportedOperators X {y},
      w ∈ Matrix.unitaryGroup (Config X) ℂ →
      orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r w) ≤
        orderedLocalitySup X A B C r_H J β t *
          localityPartialPoly r_H (siteRegionDist A y) (localityStepFactor D d r_H * β * J) N r)
    (P : List (LocalStep X r_H J)) (K : LocalTermFamily X r_H J) (x : integerBox a b)
    {u : Matrix (Config X) (Config X) ℂ} (hu_s : u ∈ supportedOperators X {x})
    (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) (Z : Finset (integerBox a b)) :
    orderedNorm A B C (piecePropagator β P t r * if Z ⊆ B ∪ C then
        differenceOp B C β P r (matComm u (K.term Z))
      else matComm u (K.term Z) * pieceEvolution (fun _ ↦ True) β P r) ≤
      if x ∈ Z then ‖K.term Z‖ * (localityStepFactor D d r_H *
        (orderedLocalitySup X A B C r_H J β t * ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
          localityPartialPoly r_H (siteRegionDist A x - r_H)
            (localityStepFactor D d r_H * β * J) N r))) else 0 := by
  have hα : 0 ≤ localityStepFactor D d r_H * β * J :=
    mul_nonneg (mul_nonneg (by linarith [two_le_localityStepFactor D d r_H]) hβ) hJ
  have hG : 0 ≤ orderedLocalitySup X A B C r_H J β t := orderedLocalitySup_nonneg hcover r_H J β t
  have hp := localityPartialPoly_nonneg r_H (siteRegionDist A x - r_H) hα hr0 N
  have hM0 := one_le_localExpansionCost D d r_H
  have hV0 : (1 : ℝ) ≤ localBallCard D r_H := by exact_mod_cast one_le_localBallCard D r_H
  have hzero (h : matComm u (K.term Z) = 0) : orderedNorm A B C (piecePropagator β P t r *
      if Z ⊆ B ∪ C then differenceOp B C β P r (matComm u (K.term Z))
      else matComm u (K.term Z) * pieceEvolution (fun _ ↦ True) β P r) = 0 := by
    simp [h, differenceOp, pieceHeisenberg, orderedNorm]
  by_cases hxZ : x ∈ Z
  swap
  · rw [ite_eq_right hxZ]
    exact (hzero (sub_eq_zero.mpr (commute_of_mem_supportedOperators_of_disjoint hu_s (K.mem Z)
      (Finset.disjoint_singleton_left.mpr hxZ)))).le
  rw [ite_eq_left hxZ]
  by_cases hdiam : ∀ y₁ ∈ Z, ∀ y₂ ∈ Z, l1Dist y₁.val y₂.val ≤ r_H
  swap
  · have h0 : K.term Z = 0 := K.zero_of_not_diam Z hdiam
    rw [hzero (by simp [h0, matComm]), h0, norm_zero, zero_mul]
  have hu' := supportedOperators_mono (Finset.singleton_subset_iff.mpr hxZ) hu_s
  have hs : matComm u (K.term Z) ∈ supportedOperators X Z :=
    sub_mem (mul_mem hu' (K.mem Z)) (mul_mem (K.mem Z) hu')
  have hn : ‖matComm u (K.term Z)‖ ≤ 2 * ‖K.term Z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ hu_u, CStarRing.norm_mul_mem_unitary _ hu_u, two_mul]
  by_cases hZ : Z ⊆ B ∪ C
  · rw [ite_eq_left hZ]
    -- the induction hypothesis at the sites of `Z`, which are within `r_H` of `x`
    refine (orderedNorm_propagator_mul_differenceOp_le hd hcover hr0 hrt (mul_nonneg hG hp) hZ hdiam
      (fun P y hy w hw_s hw_u ↦ (ih P y (hZ hy) w hw_s hw_u).trans ?_) P hs).trans ?_
    · gcongr
      refine localityPartialPoly_anti_dist r_H ?_ hα hr0 N
      have := siteRegionDist_triangle hA y x
      have := hdiam y hy x hxZ
      omega
    · calc _ ≤ localExpansionCost D d r_H * (2 * ‖K.term Z‖) * (localBallCard D r_H *
            (orderedLocalitySup X A B C r_H J β t *
              ((if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) + localityPartialPoly r_H
                (siteRegionDist A x - r_H) (localityStepFactor D d r_H * β * J) N r))) := by
            gcongr
            exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
        _ = _ := by unfold localityStepFactor; ring
  · rw [ite_eq_right hZ]
    -- a term meeting `A` and `x`
    have hx : siteRegionDist A x ≤ r_H := by
      obtain ⟨z, hz, hzBC⟩ := Finset.not_subset.mp hZ
      have hzA : z ∈ A := by
        have : z ∈ A ∪ B ∪ C := hcover ▸ Finset.mem_univ z
        simp only [Finset.mem_union] at this hzBC
        tauto
      exact (siteRegionDist_le hzA x).trans (hdiam z hz x hxZ)
    let T : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ :=
      { toFun M := piecePropagator β P t r * (M * pieceEvolution (fun _ ↦ True) β P r)
        map_add' _ _ := by rw [Matrix.add_mul, Matrix.mul_add]
        map_smul' _ _ := by rw [Matrix.smul_mul, Matrix.mul_smul]; rfl }
    refine (orderedNorm_map_le_of_onsiteProd hd hcover hdiam T hG (fun w hw_s hw_u ↦
      orderedNorm_propagator_mul_onsiteProd_le hcover P hr0 hrt hw_s hw_u _) hs).trans ?_
    rw [ite_eq_left hx]
    calc _ ≤ localExpansionCost D d r_H * (2 * ‖K.term Z‖) * (1 *
            (orderedLocalitySup X A B C r_H J β t * 1)) := by
          rw [one_mul, mul_one]; gcongr
      _ ≤ localExpansionCost D d r_H * (2 * ‖K.term Z‖) * (localBallCard D r_H *
            (orderedLocalitySup X A B C r_H J β t * (1 +
              localityPartialPoly r_H (siteRegionDist A x - r_H)
                (localityStepFactor D d r_H * β * J) N r))) := by
          gcongr
          exact le_add_of_nonneg_right hp
      _ = _ := by unfold localityStepFactor; ring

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
  induction N with
  | zero =>
    intro P t s hs hst x hx u hu_s hu_u
    simpa [localityPartialPoly] using
      orderedNorm_propagator_mul_differenceOp_onsite_base hcover P hs hst hx hu_s hu_u
  | succ N ih =>
    intro P t s hs hst x hx u hu_s hu_u
    set α : ℝ := localityStepFactor D d r_H * β * J with hα_def
    let U := pieceEvolution (fun _ ↦ True) β P
    let G_t := orderedLocalitySup X A B C r_H J β t
    let F (K : LocalTermFamily X r_H J) (r : ℝ) : Matrix (Config X) (Config X) ℂ :=
      piecePropagator β P t r *
        (differenceOp B C β P r (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
          matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)
    let q (r : ℝ) : ℝ := (if siteRegionDist A x ≤ r_H then (1 : ℝ) else 0) +
      localityPartialPoly r_H (siteRegionDist A x - r_H) α N r
    have hcont (K : LocalTermFamily X r_H J) : Continuous (F K) := by
      have h1 : Continuous U := continuous_pieceEvolution _ β P
      have h2 := continuous_pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
      exact (continuous_const.mul (continuous_star.comp h1)).mul
        (((continuous_const.mul h1).sub
          (h1.mul (((continuous_star.comp h2).mul continuous_const).mul h2))).add
          (continuous_const.mul h1))
    have hpoint : ∀ r ∈ Set.Icc 0 s, orderedNorm A B C (F (activeHam hJ P r) r) ≤
        J * (localityStepFactor D d r_H * (G_t * q r)) := by
      intro r hr
      set K := activeHam hJ P r
      have hF : F K r = ∑ Z, piecePropagator β P t r * if Z ⊆ B ∪ C then
          differenceOp B C β P r (matComm u (K.term Z)) else matComm u (K.term Z) * U r := by
        simp only [F, LocalTermFamily.hamOf, matComm, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_sub_distrib, differenceOp_sum, Matrix.mul_add, mul_ite, Finset.sum_ite]
      have hq : 0 ≤ q r := add_nonneg (by split_ifs <;> norm_num)
        (localityPartialPoly_nonneg r_H _ (mul_nonneg (mul_nonneg
          (by linarith [two_le_localityStepFactor D d r_H]) hβ) hJ) hr.1 N)
      rw [hF]
      refine (orderedProductNorm_sum_le hcov _ _).trans ((Finset.sum_le_sum fun Z _ ↦
        orderedNorm_duhamel_term_le hd hcover hA hJ hβ hr.1 (hr.2.trans hst)
          (fun P y hy w ↦ ih P hr.1 (hr.2.trans hst) y hy w) P K x hu_s hu_u Z).trans ?_)
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (K.site_bound x) (mul_nonneg
        (by linarith [two_le_localityStepFactor D d r_H])
        (mul_nonneg (orderedLocalitySup_nonneg hcover r_H J β t) hq))
    have hq_int : IntervalIntegrable q volume 0 s :=
      (continuous_const.intervalIntegrable 0 s).add
        (intervalIntegrable_localityPartialPoly r_H (siteRegionDist A x - r_H) α N s)
    calc orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u)
        ≤ β * ∫ r in (0 : ℝ)..s, J * (localityStepFactor D d r_H * (G_t * q r)) := by
          rw [orderedNorm, duhamel_difference_eq B C hJ β P t hs u]
          exact orderedProductNorm_integral_activeHam_le hcov hJ hβ P hs hcont
            (((hq_int.const_mul _).const_mul _).const_mul _) hpoint
      _ = G_t * ∫ r in (0 : ℝ)..s, α * q r := by
          simp only [intervalIntegral.integral_const_mul, α]; ring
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
  let z := α * Real.exp (μ * (r_H : ℝ)) * t
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) ht
  -- on the terms with `dist(A, x) ≤ n r_H` one trades `(α t)ⁿ` for `e^{-μ dist(A, x)} zⁿ`
  have hterm (n : ℕ) (hn : siteRegionDist A x ≤ n * r_H) :
      (α * t) ^ n / (n.factorial : ℝ) ≤
        Real.exp (-(μ * (siteRegionDist A x : ℝ))) * (z ^ n / (n.factorial : ℝ)) := by
    have hdn : (siteRegionDist A x : ℝ) ≤ (n : ℝ) * (r_H : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (μ * (r_H : ℝ))) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [hμ, hdn])
    calc _ ≤ Real.exp (-(μ * (siteRegionDist A x : ℝ))) * (Real.exp (μ * (r_H : ℝ))) ^ n *
          ((α * t) ^ n / (n.factorial : ℝ)) := le_mul_of_one_le_left (by positivity) h1
      _ = _ := by simp only [z, mul_pow]; ring
  have hN : ∀ N : ℕ, orderedNorm A B C (differenceOp B C β P t u) ≤
      G_t * Real.exp (-(μ * (siteRegionDist A x : ℝ))) * (Real.exp z - 1) +
        (2 * G_t) * ((α * t) ^ N / (N.factorial : ℝ)) := by
    intro N
    have hstep := orderedNorm_propagator_mul_differenceOp_onsite_le_partialSum
      hd hcover hA hJ hβ N P ht le_rfl x hx u hu_s hu_u
    rw [hprop1, Matrix.one_mul] at hstep
    have hsub : ∑ n ∈ Finset.Icc 1 N, z ^ n / (n.factorial : ℝ) ≤ Real.exp z - 1 := by
      have h := Real.sum_le_exp_of_nonneg hz (N + 1)
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N.succ_pos] at h
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
      exact le_sub_iff_add_le'.mpr h
    have hsum : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ siteRegionDist A x ≤ n * r_H),
        (α * t) ^ n / (n.factorial : ℝ) ≤
          Real.exp (-(μ * (siteRegionDist A x : ℝ))) * (Real.exp z - 1) :=
      calc _ ≤ _ := Finset.sum_le_sum fun n hn ↦ hterm n (Finset.mem_filter.mp hn).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity
        _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
    refine hstep.trans ?_
    unfold localityPartialPoly
    linarith [mul_le_mul_of_nonneg_left hsum hG_nn]
  have htend : Tendsto (fun N : ℕ ↦
      G_t * Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1) +
        (2 * G_t) * ((α * t) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 (G_t * Real.exp (-(μ * (siteRegionDist A x : ℝ))) *
        (Real.exp (α * Real.exp (μ * (r_H : ℝ)) * t) - 1))) := by
    have h0 := (Real.summable_pow_div_factorial (α * t)).tendsto_atTop_zero.const_mul (2 * G_t)
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hN)

/-- **Lemma 1 (`lem:local`)** of Kim (`hexagon:2612.03328v1`, Section 4):
for any operator `M` supported on `Z ⊆ B ∪ C` of diameter at most `r_H`, `t ≥ 0`,
`1 ≤ r_H`, and `0 < β * J`, with `μ = (2 + log (1 + 1 / (β * J))) / r_H` and
`v = localityVelocityFactor D d r_H * (1 + β * J)`,
`‖D_M(t)‖_{A:C|B} ≤ M₀ · V₀ · ‖M‖ · G_{A:C|B}(t) · (v t) · exp (v t - μ dist(A, Z))`. -/
theorem orderedNorm_differenceOp_le_locality_cost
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
      localExpansionCost D d r_H * (localBallCard D r_H : ℝ) * ‖M‖ *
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
  have hG := orderedLocalitySup_nonneg (X := X) hcover r_H J β t
  have hone (P : List (LocalStep X r_H J)) : piecePropagator β P t t = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P t)
  have hexp_sub : Real.exp (v * t) - 1 ≤ (v * t) * Real.exp (v * t) := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(v * t))) (Real.exp_pos (v * t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  have h := orderedNorm_propagator_mul_differenceOp_le (β := β) hd hcover ht le_rfl
    (c := orderedLocalitySup X A B C r_H J β t * Real.exp (-(μ * (regionDist A Z : ℝ))) *
      ((v * t) * Real.exp (v * t))) (by positivity) hZBC hdiam (fun P y hy u hu_s hu_u ↦ ?_) P hM
  · rw [hone, Matrix.one_mul] at h
    refine h.trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  · rw [hone, Matrix.one_mul]
    refine (orderedNorm_differenceOp_onsite_le hd hcover hA hJ hβ hμ_nn P ht y (hZBC hy) u hu_s
      hu_u).trans ?_
    rw [hvel_eq]
    have hdist : (regionDist A Z : ℝ) ≤ (siteRegionDist A y : ℝ) := by
      exact_mod_cast regionDist_le_siteRegionDist hy
    have : 0 ≤ Real.exp (v * t) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv_nn ht))
    gcongr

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
  have hv : 0 ≤ v := mul_nonneg (by linarith [one_le_localityVelocityFactor D d r_H])
    (by linarith)
  have hG := orderedLocalitySup_nonneg (X := X) hcover r_H J β t
  refine (orderedNorm_differenceOp_le_locality_cost hd hcover hA hr hJ hβ hβJ P ht hZBC
    hdiam hM).trans ?_
  gcongr
  exact localExpansionCost_le_factor D d r_H

end LemmaLocal

end ManyBody
