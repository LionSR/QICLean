/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Profile

/-!
# Unitary insertion and the product rule with site-dependent costs

Only two properties of a family of schedules are needed to move on-site
unitaries through a propagator. The family is closed under a change of
basis after any given time, and its evolutions have a common ordered
norm bound. Both the unrestricted family and a fixed interaction profile
have these properties.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [SupportRange Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {W : Finset Ω → ℝ} {r_H : ℕ} {J β : ℝ} {A B C : Finset Ω}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A uniform bound for the evolutions of a family of schedules
closed under support-preserving changes of basis after any time. -/
structure ScheduleBound (q : List (LocalStep X r_H J) → Prop)
    (A B C : Finset Ω) (β t g : ℝ) : Prop where
  cover : A ∪ B ∪ C = Finset.univ
  nonneg : 0 ≤ g
  after : ∀ {P}, q P → ∀ (U : Op) (hu : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hs : ∀ Z M, M ∈ supportedOperators X Z → Uᴴ * M * U ∈ supportedOperators X Z)
    (s : ℝ), q (conjAfterSteps U hu hs P s)
  evolution : ∀ {P}, q P → orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t) ≤ g

namespace ScheduleBound

variable {q : List (LocalStep X r_H J) → Prop} {g t : ℝ}

/-- All schedules with the given site budget. -/
theorem all (hcover : A ∪ B ∪ C = Finset.univ) (r : ℕ) (J β t : ℝ) :
    ScheduleBound (fun _ : List (LocalStep X r J) ↦ True) A B C β t
      (orderedLocalitySup X A B C r J β t) where
  cover := hcover
  nonneg := orderedLocalitySup_nonneg hcover r J β t
  after _ _ _ _ _ := trivial
  evolution _ := orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β _ t

/-- Schedules constrained by a common profile. -/
theorem profile (W : Finset Ω → ℝ) (hcover : A ∪ B ∪ C = Finset.univ) (r : ℕ) (J β t : ℝ) :
    ScheduleBound (FollowsProfile (X := X) (r := r) (J := J) W) A B C β t
      (profileSup W X A B C r J β t) where
  cover := hcover
  nonneg := profileSup_nonneg W hcover r J β t
  after h := h.conjAfter
  evolution h := h.le_sup hcover β t

/-- A unitary `u` on one site moves past the propagator from time `r` on, at the price of
conjugating the schedule after time `r`. -/
private theorem move (h : ScheduleBound q A B C β t g)
    {P : List (LocalStep X r_H J)} (hP : q P) {r : ℝ}
    (hr0 : 0 ≤ r) (hrt : r ≤ t) {x : Ω} {u : Op}
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    ∃ P' : List (LocalStep X r_H J), q P' ∧
      (∀ (p : Finset Ω → Prop) [DecidablePred p],
        pieceEvolution p β P' r = pieceEvolution p β P r) ∧
      ∀ M, piecePropagator β P t r * (u * M) = u * (piecePropagator β P' t r * M) := by
  have hs : ∀ Z M, M ∈ supportedOperators X Z → uᴴ * M * u ∈ supportedOperators X Z :=
    fun Z M hM ↦ by
      simpa using onsiteProd_conj_mem_supportedOperators [x] (fun _ ↦ u)
        (by simpa using hu_s) (by simpa using hu_u) Z M hM
  have hP' (p : Finset Ω → Prop) [DecidablePred p] :=
    pieceEvolution_conjAfterSteps_le p u hu_u hs β P hr0 le_rfl
  refine ⟨conjAfterSteps u hu_u hs P r, h.after hP u hu_u hs r, hP', fun M ↦ ?_⟩
  have huu : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu_u
  have hUU : pieceEvolution (fun _ ↦ True) β P r * (pieceEvolution (fun _ ↦ True) β P r)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P r)
  rw [piecePropagator, piecePropagator, hP',
    pieceEvolution_conjAfterSteps_ge _ u hu_u hs β P hr0 hrt]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u uᴴ, huu, Matrix.one_mul, ← Matrix.mul_assoc (pieceEvolution _ β P r) _ M,
    hUU, Matrix.one_mul]

omit [SupportRange Ω] in
/-- One unitary on the left at a single site does not change the ordered norm. -/
private theorem orderedNorm_onsite_mul (hcover : A ∪ B ∪ C = Finset.univ) {x : Ω}
    {u : Op} (hu_s : u ∈ supportedOperators X {x})
    (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) (M : Op) :
    orderedNorm A B C (u * M) = orderedNorm A B C M := by
  simpa [orderedNorm] using orderedProductNorm_mul_onsite_left (union_AB_BC_eq_univ hcover) [x]
    (fun _ ↦ u) (by simpa using hu_s) (by simpa using hu_u) M

private theorem pieceHeisenberg_mem {Y : Finset Ω} (β : ℝ)
    (P : List (LocalStep X r_H J)) (r : ℝ) {W : Op}
    (hs : W ∈ supportedOperators X Y) (hu : W ∈ Matrix.unitaryGroup (Config X) ℂ) :
    pieceHeisenberg Y β P r W ∈ supportedOperators X Y ∧
      pieceHeisenberg Y β P r W ∈ Matrix.unitaryGroup (Config X) ℂ :=
  have h := pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P r
  have h' := pieceEvolution_mem_unitaryGroup (fun Z ↦ Z ⊆ Y) β P r
  ⟨mul_mem (mul_mem (star_mem h) hs) h, mul_mem (mul_mem (Unitary.star_mem h') hu) h'⟩

/-- `‖U(t, r) W U(r)‖ ≤ G(t)` for a product `W` of on-site unitaries. -/
private theorem atom_insert (h : ScheduleBound q A B C β t g)
    {P : List (LocalStep X r_H J)} (hP : q P) {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    {w : Ω → Op}
    (hw_s : ∀ y, w y ∈ supportedOperators X {y})
    (hw_u : ∀ y, w y ∈ Matrix.unitaryGroup (Config X) ℂ) (l : List Ω) :
    orderedNorm A B C (piecePropagator β P t r *
      ((l.map w).prod * pieceEvolution (fun _ ↦ True) β P r)) ≤
        g := by
  induction l generalizing P with
  | nil =>
    have hUU : (pieceEvolution (fun _ ↦ True) β P r)ᴴ * pieceEvolution (fun _ ↦ True) β P r = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (pieceEvolution_mem_unitaryGroup _ β P r)
    rw [List.map_nil, List.prod_nil, Matrix.one_mul, piecePropagator, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
    exact h.evolution hP
  | cons y l ih =>
    obtain ⟨P', hq', hP', hmul⟩ := h.move hP hr0 hrt (hw_s y) (hw_u y)
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, hmul,
      orderedNorm_onsite_mul h.cover (hw_s y) (hw_u y), ← hP']
    exact ih hq'

/-- Each site contributes its own error by the Leibniz identity. -/
private theorem atom_difference (h : ScheduleBound q A B C β t g)
    {r : ℝ} {c : Ω → ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    {w : Ω → Op}
    (hw_s : ∀ y, w y ∈ supportedOperators X {y})
    (hw_u : ∀ y, w y ∈ Matrix.unitaryGroup (Config X) ℂ) (l : List Ω)
    (hl : ∀ y ∈ l, y ∈ B ∪ C)
    (hc : ∀ (P : List (LocalStep X r_H J)), q P → ∀ y ∈ l,
      orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r (w y)) ≤ c y)
    {P : List (LocalStep X r_H J)} (hP : q P) :
    orderedNorm A B C (piecePropagator β P t r * differenceOp B C β P r (l.map w).prod) ≤
      (l.map c).sum := by
  induction l generalizing P with
  | nil =>
    have h := differenceOp_list_prod B C β P r []
    simp only [List.prod_nil] at h
    simp [h, orderedNorm]
  | cons y l ih =>
    have hy := List.mem_cons_self (a := y) (l := l)
    have hl' : ∀ z ∈ l, z ∈ B ∪ C := fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨P', hq', hP', hmul⟩ := h.move hP hr0 hrt (hw_s y) (hw_u y)
    have hD (M) : differenceOp B C β P r M = differenceOp B C β P' r M := by
      simp only [differenceOp, pieceHeisenberg, hP']
    obtain ⟨hs, hu⟩ := pieceHeisenberg_mem β P r
      (onsiteProd_mem_supportedOperators_of_subset l w hl' fun z _ ↦ hw_s z)
      (onsiteProd_mem_unitaryGroup l w fun z _ ↦ hw_u z)
    rw [List.map_cons, List.prod_cons, differenceOp_mul, Matrix.mul_add, hmul, hD (l.map w).prod,
      List.map_cons, List.sum_cons, add_comm (c y)]
    refine (orderedProductNorm_add_le (union_AB_BC_eq_univ h.cover) _ _).trans (add_le_add ?_ ?_)
    · exact (orderedNorm_onsite_mul h.cover (hw_s y) (hw_u y) _).trans_le
        (ih hl' (fun P hp z hz ↦ hc P hp z (List.mem_cons_of_mem _ hz)) hq')
    · rw [← Matrix.mul_assoc, orderedProductNorm_mul_unitary_right hs hu]
      exact hc P hP y hy

/-- The case `N = 0` of the induction. -/
theorem onsite_base (h : ScheduleBound q A B C β t g)
    {P : List (LocalStep X r_H J)} (hP : q P) {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {x : Ω} (hx : x ∈ B ∪ C) {u : Op}
    (hu_s : u ∈ supportedOperators X {x}) (hu_u : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u) ≤
      g * 2 := by
  obtain ⟨P', hq', hP', hmul⟩ := h.move hP hs hst hu_s hu_u
  have h0 {P : List (LocalStep X r_H J)} (hp : q P) : orderedNorm A B C (piecePropagator β P t s *
      pieceEvolution (fun _ ↦ True) β P s) ≤ g := by
    simpa using h.atom_insert hp hs hst (w := fun _ ↦ 1)
      (fun _ ↦ one_mem _) (fun _ ↦ one_mem _) []
  obtain ⟨h1, h2⟩ := pieceHeisenberg_mem β P s
    (supportedOperators_mono (Finset.singleton_subset_iff.mpr hx) hu_s) hu_u
  rw [differenceOp, Matrix.mul_sub, hmul, ← hP', sub_eq_add_neg, mul_two]
  refine (orderedProductNorm_add_le (union_AB_BC_eq_univ h.cover) _ _).trans (add_le_add ?_ ?_)
  · exact (orderedNorm_onsite_mul h.cover hu_s hu_u _).trans_le (h0 hq')
  · rw [orderedProductNorm_neg, hP', ← Matrix.mul_assoc, orderedProductNorm_mul_unitary_right h1 h2]
    exact h0 hP

/-- A local insertion costs at most its coefficient budget times the
uniform bound for the entire schedule. -/
theorem insert_le (h : ScheduleBound q A B C β t g)
    {P : List (LocalStep X r_H J)} (hP : q P) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {M : Op} {Z : Finset Ω} {w : ℝ} (hM : HasOnsiteCost Z M w) :
    orderedNorm A B C (piecePropagator β P t s *
      (M * pieceEvolution (fun _ ↦ True) β P s)) ≤ w * g := by
  let T : Op →ₗ[ℂ] Op :=
    { toFun N := piecePropagator β P t s * (N * pieceEvolution (fun _ ↦ True) β P s)
      map_add' _ _ := by rw [Matrix.add_mul, Matrix.mul_add]
      map_smul' _ _ := by rw [Matrix.smul_mul, Matrix.mul_smul]; rfl }
  exact hM.orderedProductNorm_map_le (union_AB_BC_eq_univ h.cover) T h.nonneg
    fun _ hw hu ↦ h.atom_insert hP hs hst hw hu _

/-- The difference for an operator of cost `w` is bounded by `w`
times the sum of single-site error estimates over its support. -/
theorem difference_le (h : ScheduleBound q A B C β t g)
    {P : List (LocalStep X r_H J)} (hP : q P) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {M : Op} {Z : Finset Ω} {w : ℝ} (hM : HasOnsiteCost Z M w) (hZ : Z ⊆ B ∪ C)
    {c : Ω → ℝ} (h0 : ∀ y, 0 ≤ c y)
    (hc : ∀ (Q : List (LocalStep X r_H J)), q Q → ∀ y ∈ Z, ∀ u ∈ supportedOperators X {y},
      u ∈ Matrix.unitaryGroup (Config X) ℂ →
      orderedNorm A B C (piecePropagator β Q t s * differenceOp B C β Q s u) ≤ c y) :
    orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s M) ≤
      w * ∑ y ∈ Z, c y := by
  let T : Op →ₗ[ℂ] Op :=
    { toFun N := piecePropagator β P t s * differenceOp B C β P s N
      map_add' _ _ := by rw [differenceOp_add, Matrix.mul_add]
      map_smul' _ _ := by rw [differenceOp_smul, Matrix.mul_smul]; rfl }
  refine hM.orderedProductNorm_map_le (union_AB_BC_eq_univ h.cover) T
    (Finset.sum_nonneg fun y _ ↦ h0 y) fun u hu hv ↦ ?_
  have ht := h.atom_difference (c := c) hs hst hu hv Z.toList
    (fun _ hy ↦ hZ (Finset.mem_toList.mp hy))
    (fun Q hQ y hy ↦ hc Q hQ y (Finset.mem_toList.mp hy) _ (hu y) (hv y)) hP
  rwa [← List.sum_toFinset c Z.nodup_toList, Finset.toList_toFinset] at ht

end ScheduleBound

/-- Duhamel comparison with any integrable majorant for the sum of
the individual ordered-norm contributions. -/
theorem orderedNorm_duhamel_le (hcover : A ∪ B ∪ C = Finset.univ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (P : List (LocalStep X r_H J)) {t s : ℝ} (hs : 0 ≤ s)
    (u : Op) {f : ℝ → ℝ} (hint : IntervalIntegrable f volume 0 s)
    (hpoint : ∀ a ∈ Set.Icc 0 s, let K := activeHam hJ P a
      ∑ Z, orderedNorm A B C (piecePropagator β P t a * if Z ⊆ B ∪ C then
        differenceOp B C β P a (matComm u (K.term Z))
        else matComm u (K.term Z) * pieceEvolution (fun _ ↦ True) β P a) ≤ f a) :
    orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u) ≤
      β * ∫ a in (0 : ℝ)..s, f a := by
  let U := pieceEvolution (fun _ ↦ True) β P
  let F (K : LocalTermFamily X r_H J) (a : ℝ) : Op :=
    piecePropagator β P t a *
      (differenceOp B C β P a (matComm u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
        matComm u (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U a)
  have hcont (K : LocalTermFamily X r_H J) : Continuous (F K) := by
    have h1 : Continuous U := continuous_pieceEvolution _ β P
    have h2 := continuous_pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
    exact (continuous_const.mul (continuous_star.comp h1)).mul
      (((continuous_const.mul h1).sub
        (h1.mul (((continuous_star.comp h2).mul continuous_const).mul h2))).add
        (continuous_const.mul h1))
  have hcov := union_AB_BC_eq_univ hcover
  rw [orderedNorm, duhamel_difference_eq B C hJ β P t hs u]
  refine orderedProductNorm_integral_activeHam_le hcov hJ hβ P hs hcont hint fun a ha ↦ ?_
  let K := activeHam hJ P a
  have hF : F K a = ∑ Z, piecePropagator β P t a * if Z ⊆ B ∪ C then
      differenceOp B C β P a (matComm u (K.term Z)) else matComm u (K.term Z) * U a := by
    simp only [F, LocalTermFamily.hamOf, matComm, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, differenceOp_sum, Matrix.mul_add, mul_ite, Finset.sum_ite]
  rw [hF]
  exact (orderedProductNorm_sum_le hcov _ _).trans (hpoint a ha)

end ManyBody
