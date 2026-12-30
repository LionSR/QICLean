/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.ProfileDuhamel
public import QICLean.ManyBody.Dynamics.OrderedLocality.OnsiteField
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Calculus.IntegralGronwall
import QICLean.ManyBody.Dynamics.OrderedLocality.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dimension-free ordered locality for a fixed interaction profile

A uniform split-norm estimate depends on the cost at the cut. The
short-time estimate retains the full exponential remainder, with a
free weight `E ≥ 1` per step. Both estimates apply to piecewise
schedules and, in particular, to the evolution at any signed time
of a fixed Hamiltonian.
-/

@[expose] public section

open Matrix MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [SupportRange Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {W : Finset Ω → ℝ} {r : ℕ} {J β : ℝ} {A B C : Finset Ω}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {p : Ω → ℕ} {m : ℕ} {L b E t : ℝ}

omit [SupportRange Ω] in
/-- The actual cost at a cut is at most half the budget that counts
each incident site, since a crossing needs at least two sites. -/
theorem ProfileBound.sum_crossing_le (hB : ProfileBound W A C p m L b) :
    ∑ Z : Finset Ω with (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A), W Z ≤ b * L / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun Z hZ ↦ ?_) hB.cut
  obtain ⟨⟨x, hx, ha⟩, ⟨y, hy, hc⟩⟩ := (Finset.mem_filter.mp hZ).2
  have hxy : x ≠ y := by rintro rfl; contradiction
  have hcard : 2 ≤ Z.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (hB.nonneg _)

theorem ProfileBound.splitNorm_crossing_le (hB : ProfileBound W A C p m L b)
    {K : LocalTermFamily X r J} (hK : K.HasProfile W) :
    splitNorm A (K.hamOf (fun Z ↦ (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A))) ≤ b * L / 2 :=
  (orderedProductNorm_sum_le (Finset.union_compl A) _ _).trans
    ((Finset.sum_le_sum fun Z _ ↦ (hK Z).orderedProductNorm_le (Finset.union_compl A)).trans
      hB.sum_crossing_le)

variable [∀ x, Nonempty (X x)]

/-- Linear-in-time estimate, valid even without separation. -/
theorem ProfileBound.log_evolution_le_linear (hB : ProfileBound W A C p m L b)
    (hcover : A ∪ B ∪ C = Finset.univ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    {P : List (LocalStep X r J)} (hP : FollowsProfile W P) (ht : 0 ≤ t) :
    Real.log (orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t)) ≤
      b / 2 * (β * L) * t := by
  have hb := hB.cut_nonneg
  have hL := hB.site_nonneg
  exact (log_orderedNorm_pieceEvolution_le_of_crossing hcover hJ hβ P ht
    (by positivity : 0 ≤ b * L / 2)
    (fun s ↦ hB.splitNorm_crossing_le (hP.active hB.nonneg hJ s))).trans_eq (by ring)

private theorem integral_exp_remainder (v t : ℝ) :
    ∫ s in (0 : ℝ)..t, v * (Real.exp (v * s) - 1) = Real.exp (v * t) - 1 - v * t := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ Real.exp (v * u) - v * u)
      (v * (Real.exp (v * s) - 1)) s := by
    have hi := (hasDerivAt_id' s).const_mul v
    simpa [Pi.sub_def, mul_sub, mul_comm] using hi.exp.sub hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero]
  ring

/-- **Weighted locality with exact exponential remainder.** The free
parameter `E` trades propagation speed for a factor `E⁻ᵐ`. -/
theorem ProfileBound.log_profileSup_le (hB : ProfileBound W A C p m L b)
    (hcover : A ∪ B ∪ C = Finset.univ) (hd : Disjoint A (B ∪ C))
    (hsep : ∀ Z : Finset Ω, SupportRange.allowed r Z → Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hE : 1 ≤ E) (ht : 0 ≤ t) :
    let v := 2 * β * E * L
    Real.log (profileSup W X A B C r J β t) ≤
      b / 2 * (E ^ m)⁻¹ * (Real.exp (v * t) - 1 - v * t) := by
  intro v
  have hcov := union_AB_BC_eq_univ hcover
  have hAC : Disjoint A C := hd.mono_right Finset.subset_union_right
  have hL := hB.site_nonneg
  have hb := hB.cut_nonneg
  have hE0 := zero_le_one.trans hE
  have hv : 0 ≤ v := by unfold v; positivity
  let G := profileSup W X A B C r J β
  let φ (u : ℝ) := b / 2 * (E ^ m)⁻¹ * v * (Real.exp (v * u) - 1)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hφ0 (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 0 ≤ φ s :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv hs.1)))
  have hG : IntervalIntegrable G volume 0 t := by
    have hm : MonotoneOn G (Set.uIcc 0 t) :=
      (monotoneOn_profileSup W hcover r J β).mono
        (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
    exact hm.intervalIntegrable
  have hineq : ∀ s ∈ Set.Icc 0 t, G s ≤ 1 + ∫ u in (0 : ℝ)..s, φ u * G u := by
    intro s hs
    refine csSup_le ⟨orderedNorm A B C 1, [], FollowsProfile.nil, rfl⟩ ?_
    rintro y ⟨P, hP, rfl⟩
    have hfact := orderedNorm_pieceEvolution_sub_one_le_of_split hcover hAC hsep hJ hβ P hs.1
    let F (u : ℝ) := orderedNorm A B C
      (differenceOp B C β P u ((activeHam hJ P u).hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B)))
    have hf : IntervalIntegrable F volume 0 s := by
      refine intervalIntegrable_activeHam_comp hJ P hs.1
        (fun K u ↦ orderedNorm A B C
          (differenceOp B C β P u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B)))) fun K ↦ ?_
      have h1 := continuous_pieceEvolution (fun _ ↦ True) β P
      have h2 := continuous_pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
      have hD : Continuous (fun u ↦
          differenceOp B C β P u (K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ Z ⊆ B))) :=
        (continuous_const.mul h1).sub
          (h1.mul (((continuous_star.comp h2).mul continuous_const).mul h2))
      exact ((continuous_orderedProductNorm hcov).comp hD).continuousOn
    have hint : IntervalIntegrable (fun u ↦ φ u * G u) volume 0 s :=
      (hG.mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc.mpr (Or.inl ⟨hs.1, hs.2⟩)))).continuousOn_mul hφ.continuousOn
    refine hfact.trans (add_le_add le_rfl ?_)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs.1 (hf.const_mul β) hint fun u hu ↦
      hB.difference_right_le hcover hd hJ hβ hE hP (hP.active hB.nonneg hJ u) hu.1
  have hg := le_exp_integral_of_le_one_add_integral ht hφ.continuousOn hφ0 hG hineq
  have hpos : 0 < G t := zero_lt_one.trans_le (one_le_profileSup W hcover r J β t)
  refine ((Real.log_le_iff_le_exp hpos).mpr hg).trans_eq ?_
  unfold φ
  rw [intervalIntegral.integral_const_mul, mul_assoc _ v,
    ← intervalIntegral.integral_const_mul, integral_exp_remainder]

/-- **Arbitrary field strength.** A sum of one-site fields may be
added without changing the cost profile, the cut budget or the rate. -/
theorem ProfileBound.log_exp_add_field_le (hB : ProfileBound W A C p m L b)
    (hcover : A ∪ B ∪ C = Finset.univ) (hd : Disjoint A (B ∪ C))
    (hsep : ∀ Z : Finset Ω, SupportRange.allowed r Z → Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hE : 1 ≤ E) {K : LocalTermFamily X r J}
    (hK : K.HasProfile W) {F : Op} (hF : IsOnsiteField F) (t : ℝ) :
    let v := 2 * β * E * L
    Real.log (orderedNorm A B C
      (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • (F + K.totalHam)))) ≤
      min (b / 2 * (β * L) * |t|) (b / 2 * (E ^ m)⁻¹ *
        (Real.exp (v * |t|) - 1 - v * |t|)) := by
  intro v
  rw [exp_neg_I_mul_eq_hermitianUnitaryPath]
  have hpos (M : Op) (hu : M ∈ Matrix.unitaryGroup (Config X) ℂ) :
      0 < orderedNorm A B C M := by
    refine lt_of_lt_of_le ?_ (norm_le_orderedProductNorm (union_AB_BC_eq_univ hcover) M)
    rw [CStarRing.norm_of_mem_unitary hu]
    exact one_pos
  have hh : (F + K.totalHam).IsHermitian := hF.isHermitian.add (K.isHermitian_hamOf _)
  refine (Real.log_le_iff_le_exp (hpos _ (SpectralFilter.hermitianUnitaryPath_mem_unitary
    hh _))).mpr (hF.orderedNorm_le_of_profile hK hcover β t fun P hP ↦ ?_)
  have hU := hpos _ (pieceEvolution_mem_unitaryGroup (fun _ ↦ True) β P |t|)
  refine (Real.log_le_iff_le_exp hU).mp
    (le_min (hB.log_evolution_le_linear hcover hJ hβ hP (abs_nonneg _)) ?_)
  exact (Real.log_le_log hU (hP.le_sup hcover β _)).trans
    (hB.log_profileSup_le hcover hd hsep hJ hβ hE (abs_nonneg _))

/-- **Ordered locality at all signed times.** Neither the size of the
ambient system nor the dimension of its local Hilbert spaces occurs
outside the chosen cost profile. -/
theorem ProfileBound.log_exp_le (hB : ProfileBound W A C p m L b)
    (hcover : A ∪ B ∪ C = Finset.univ) (hd : Disjoint A (B ∪ C))
    (hsep : ∀ Z : Finset Ω, SupportRange.allowed r Z → Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hE : 1 ≤ E) {K : LocalTermFamily X r J}
    (hK : K.HasProfile W) (t : ℝ) :
    let v := 2 * β * E * L
    Real.log (orderedNorm A B C
      (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • K.totalHam))) ≤
      min (b / 2 * (β * L) * |t|) (b / 2 * (E ^ m)⁻¹ *
        (Real.exp (v * |t|) - 1 - v * |t|)) := by
  simpa only [zero_add] using
    hB.log_exp_add_field_le hcover hd hsep hJ hβ hE hK IsOnsiteField.zero t

end ManyBody
