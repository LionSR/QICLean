/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.ProfileCost
public import QICLean.ManyBody.Dynamics.OrderedLocality.ProfileFlow

/-!
# Ordered Duhamel comparison from a common interaction profile

The nonlinear schedule supremum occurs just once, in front of a linear
majorant over sites. The coefficient budget of a term is used directly,
so a product interaction need pay no local Hilbert-space dimension factor.
-/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [SupportRange Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {W : Finset Ω → ℝ} {r : ℕ} {J β : ℝ} {A B C : Finset Ω}

local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem profile_term_le {t s g : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : ScheduleBound (FollowsProfile (X := X) (r := r) (J := J) W) A B C β t g)
    (hd : Disjoint A (B ∪ C)) {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y)
    (ih : ∀ (Q : List (LocalStep X r J)), FollowsProfile W Q →
      ∀ y ∈ B ∪ C, ∀ w ∈ supportedOperators X {y},
      w ∈ Matrix.unitaryGroup (Config X) ℂ →
      orderedNorm A B C (piecePropagator β Q t s * differenceOp B C β Q s w) ≤ g * f y)
    {P : List (LocalStep X r J)} (hP : FollowsProfile W P)
    {K : LocalTermFamily X r J} (hK : K.HasProfile W) {x : Ω} (hx : x ∈ B ∪ C)
    {u : Op} (hu : u ∈ supportedOperators X {x}) (hu' : u ∈ Matrix.unitaryGroup (Config X) ℂ)
    (Z : Finset Ω) :
    orderedNorm A B C (piecePropagator β P t s * if Z ⊆ B ∪ C then
        differenceOp B C β P s (matComm u (K.term Z))
      else matComm u (K.term Z) * pieceEvolution (fun _ ↦ True) β P s) ≤
      if x ∈ Z then 2 * g * (W Z *
        ((if (∃ y ∈ Z, y ∈ A) ∧ (∃ z ∈ Z, z ∉ A) then 1 else 0) + ∑ y ∈ Z, f y))
      else 0 := by
  by_cases hxZ : x ∈ Z
  swap
  · have hzero : matComm u (K.term Z) = 0 :=
      sub_eq_zero.mpr (commute_of_mem_supportedOperators_of_disjoint hu (K.mem Z)
        (Finset.disjoint_singleton_left.mpr hxZ))
    simp [hxZ, hzero, differenceOp, pieceHeisenberg, orderedNorm]
  rw [ite_eq_left hxZ]
  have hM := (hK Z).commutator hxZ hu hu'
  have hg := h.nonneg
  have hw := (hK Z).nonneg
  by_cases hZ : Z ⊆ B ∪ C
  · rw [ite_eq_left hZ]
    refine (h.difference_le hP hs hst hM hZ (c := fun y ↦ g * f y)
      (fun y ↦ mul_nonneg hg (hf y)) (fun Q hQ y hy ↦ ih Q hQ y (hZ hy))).trans ?_
    rw [← Finset.mul_sum]
    calc _ = 2 * g * (W Z * ∑ y ∈ Z, f y) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by split <;> norm_num)
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hZ
  have hzA : z ∈ A := by
    have hall : z ∈ A ∪ (B ∪ C) := by rw [← Finset.union_assoc, h.cover]; simp
    exact (Finset.mem_union.mp hall).resolve_right hz'
  have hcross : (∃ y ∈ Z, y ∈ A) ∧ (∃ z ∈ Z, z ∉ A) :=
    ⟨⟨z, hz, hzA⟩, ⟨x, hxZ, Finset.disjoint_right.mp hd hx⟩⟩
  rw [ite_eq_right hZ, ite_eq_left hcross]
  refine (h.insert_le hP hs hst hM).trans ?_
  calc _ = 2 * g * (W Z * 1) := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ hf y)

/-- A site-wise Duhamel estimate for any number of iterations and any
cost-admissible schedule. -/
theorem FollowsProfile.onsite_le (hw : ∀ Z, 0 ≤ W Z)
    (hcover : A ∪ B ∪ C = Finset.univ) (hd : Disjoint A (B ∪ C))
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (n : ℕ) {P : List (LocalStep X r J)}
    (hP : FollowsProfile W P) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {x : Ω} (hx : x ∈ B ∪ C) {u : Op} (hu : u ∈ supportedOperators X {x})
    (hu' : u ∈ Matrix.unitaryGroup (Config X) ℂ) :
    orderedNorm A B C (piecePropagator β P t s * differenceOp B C β P s u) ≤
      profileSup W X A B C r J β t * profileFlow W A β n s x := by
  have h := ScheduleBound.profile (X := X) W hcover r J β t
  induction n generalizing P s x u with
  | zero => exact h.onsite_base hP hs hst hx hu hu'
  | succ n ih =>
    let g := profileSup W X A B C r J β t
    let f (a : ℝ) := profileStep W A (profileFlow W A β n a) x
    have hf : Continuous f := continuous_profileStep_flow W A β n x
    calc _ ≤ β * ∫ a in (0 : ℝ)..s, 2 * g * f a := by
            refine orderedNorm_duhamel_le hcover hJ hβ P hs u
              ((hf.intervalIntegrable _ _).const_mul _) fun a ha ↦ ?_
            refine (Finset.sum_le_sum fun Z _ ↦
              profile_term_le ha.1 (ha.2.trans hst) h hd (profileFlow_nonneg hw A hβ n ha.1)
                (fun Q hQ y hy w ↦ ih hQ ha.1 (ha.2.trans hst) hy)
                hP (hP.active hw hJ a) hx hu hu' Z).trans_eq ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            rfl
      _ = _ := by
        rw [profileFlow, intervalIntegral.integral_const_mul]
        dsimp only [f, g]
        ring

variable {p : Ω → ℕ} {m : ℕ} {L b E t : ℝ}

private theorem right_sum_le (hw : ∀ Z, 0 ≤ W Z)
    (hcover : A ∪ B ∪ C = Finset.univ) (hd : Disjoint A (B ∪ C))
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (n : ℕ) {P : List (LocalStep X r J)}
    (hP : FollowsProfile W P) {K : LocalTermFamily X r J} (hK : K.HasProfile W) (ht : 0 ≤ t) :
    let F := Finset.univ.filter (fun Z : Finset Ω ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B)
    orderedNorm A B C (differenceOp B C β P t (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B))) ≤
      profileSup W X A B C r J β t * ∑ Z ∈ F, W Z * ∑ y ∈ Z, profileFlow W A β n t y := by
  intro F
  let g := profileSup W X A B C r J β t
  have h := ScheduleBound.profile (X := X) W hcover r J β t
  have hprop : piecePropagator β P t t = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P t)
  rw [LocalTermFamily.hamOf, differenceOp_sum, Finset.mul_sum]
  refine (orderedProductNorm_sum_le (union_AB_BC_eq_univ hcover) _ _).trans
    (Finset.sum_le_sum fun Z hZ ↦ ?_)
  have hsub := (Finset.mem_filter.mp hZ).2.1
  have hi := h.difference_le hP ht le_rfl (hK Z) hsub
    (c := fun y ↦ g * profileFlow W A β n t y)
    (fun y ↦ mul_nonneg h.nonneg (profileFlow_nonneg hw A hβ n ht y))
    (fun Q hQ y hy u hu hu' ↦ hQ.onsite_le hw hcover hd hJ hβ n ht le_rfl (hsub hy) hu hu')
  rw [hprop, Matrix.one_mul, ← Finset.mul_sum, mul_left_comm] at hi
  exact hi

/-- **Volume-free estimate at the far end.** The cost of all terms
meeting `C` is summed at once. This avoids paying for the growth of
spheres at the distance separating the two regions. -/
theorem ProfileBound.difference_right_le (hB : ProfileBound W A C p m L b)
    (hcover : A ∪ B ∪ C = Finset.univ) (hd : Disjoint A (B ∪ C))
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hE : 1 ≤ E) {P : List (LocalStep X r J)}
    (hP : FollowsProfile W P) {K : LocalTermFamily X r J} (hK : K.HasProfile W) (ht : 0 ≤ t) :
    let v := 2 * β * E * L
    β * orderedNorm A B C (differenceOp B C β P t (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B))) ≤
      (b / 2 * (E ^ m)⁻¹ * v * (Real.exp (v * t) - 1)) * profileSup W X A B C r J β t := by
  intro v
  let F := Finset.univ.filter (fun Z : Finset Ω ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B)
  have hF (Z : Finset Ω) (hZ : Z ∈ F) : ∃ x ∈ Z, x ∈ C := by
    obtain ⟨hz, h'⟩ := (Finset.mem_filter.mp hZ).2
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp h'
    exact ⟨x, hx, (Finset.mem_union.mp (hz hx)).resolve_left hn⟩
  have hE0 := lt_of_lt_of_le zero_lt_one hE
  have hL := hB.site_nonneg
  let g := profileSup W X A B C r J β t
  have hg : 0 ≤ g := profileSup_nonneg W hcover r J β t
  let c := β * g * ((E ^ m)⁻¹ * (E * L))
  let d := 2 * ∑ x, E ^ p x
  have htend : Tendsto (fun n : ℕ ↦ c *
      (b * (Real.exp (v * t) - 1) + d * ((v * t) ^ n / n.factorial)))
      atTop (𝓝 (c * (b * (Real.exp (v * t) - 1)))) := by
    have h0 := (Real.summable_pow_div_factorial (v * t)).tendsto_atTop_zero.const_mul d
    simpa using (tendsto_const_nhds.add h0).const_mul c
  have hrhs : b / 2 * (E ^ m)⁻¹ * v * (Real.exp (v * t) - 1) * g =
      c * (b * (Real.exp (v * t) - 1)) := by unfold c v; ring
  rw [hrhs]
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hi := hB.sum_right_le hE (profileFlow_nonneg hB.nonneg A hβ n ht) hF
  have hstep := hi.trans (mul_le_mul_of_nonneg_left (hB.sum_flow_le hE hβ n ht)
    (mul_nonneg hE0.le hL))
  have hright := (le_inv_mul_iff₀ (pow_pos hE0 m)).mpr hstep
  refine (mul_le_mul_of_nonneg_left
    (right_sum_le hB.nonneg hcover hd hJ hβ n hP hK ht) hβ).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hright hg) hβ).trans_eq
    (by dsimp only [c, d, v]; ring)

end ManyBody
