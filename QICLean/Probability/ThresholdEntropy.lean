/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.ThresholdCovariance
public import QICLean.Entropy.Conditional.BinaryEnsemble
import Mathlib.Tactic.Linarith

/-!
# Entropy of an ordered ensemble

Splitting recursively on binary lattice homomorphisms gives a chain rule without
having to assign conditional states to impossible prefixes. At each split a
monotone coupling pairs complete labels of the two conditional ensembles.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Real Finset Entropy

noncomputable section

namespace ProbabilityTheory

variable {α β ι : Type*} [Fintype α] [Fintype β]

/-- Mixture of the outer products of real vectors with classical weights. -/
def realEnsemble (p : α → ℝ) (u : α → β → ℝ) : Matrix β β ℂ :=
  ∑ x, p x • realOuter (u x)

variable {p : α → ℝ} {u : α → β → ℝ}

omit [Fintype β] in
theorem realEnsemble_posSemidef (hp : 0 ≤ p) (u : α → β → ℝ) :
    (realEnsemble p u).PosSemidef :=
  posSemidef_sum _ fun x _ ↦ (realOuter_posSemidef _).smul (hp x)

omit [Fintype β] in
private theorem realEnsemble_marginal [Fintype ι] {w : ι → ℝ} {x : ι → α}
    (h : ∀ f : α → ℝ, ∑ i, w i * f (x i) = ∑ z, p z * f z) (u : α → β → ℝ) :
    ∑ i, w i • realOuter (u (x i)) = realEnsemble p u := by
  apply Matrix.ext
  intro j k
  simpa [realEnsemble, Matrix.sum_apply, ← Complex.coe_smul] using
    congrArg Complex.ofReal (h (fun z ↦ u z j * u z k))

variable [DistribLattice α] {t : LatticeHom α Bool}

omit [Fintype β] in
private theorem realEnsemble_mix (ha : 0 < bitMass p t false) (hb : 0 < bitMass p t true)
    (u : α → β → ℝ) :
    bitMass p t false • realEnsemble (bitLaw p t false) u +
      bitMass p t true • realEnsemble (bitLaw p t true) u = realEnsemble p u := by
  unfold realEnsemble
  rw [Finset.smul_sum, Finset.smul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by
    rw [smul_smul, smul_smul, ← add_smul, bitLaw_mix ha hb]

variable [DecidableEq β] {r : α → ℝ}

/-- The binary split of a pure ensemble. The rank statistic only has to bound
the overlap deficit between comparable labels of positive mass. -/
theorem realEnsemble_split_le (hp : IsMTP2 p) (hp₁ : ∑ x, p x = 1)
    (ha : 0 < bitMass p t false) (hb : 0 < bitMass p t true)
    (hu : ∀ x, 0 < p x → ∑ j, u x j ^ 2 = 1)
    (hr : ∀ x y, 0 < p x → 0 < p y → x ≤ y → 1 - ∑ j, u x j * u y j ≤ r y - r x) :
    vonNeumannEntropy (realEnsemble p u) (realEnsemble_posSemidef hp.1 u).isHermitian ≤
      bitMass p t false * vonNeumannEntropy (realEnsemble (bitLaw p t false) u)
        (realEnsemble_posSemidef (hp.bitLaw t false).1 u).isHermitian +
      bitMass p t true * vonNeumannEntropy (realEnsemble (bitLaw p t true) u)
        (realEnsemble_posSemidef (hp.bitLaw t true).1 u).isHermitian +
      cappedBinaryEntropy (2 * bitCov p t r) := by
  obtain ⟨κ, _, w, x, y, hw, hw₁, hxy, hx, hy⟩ :=
    exists_monotone_coupling_of_holley (hp.bitLaw t false).1 (hp.bitLaw t true).1
      (bitLaw_sum ha) (bitLaw_sum hb) (hp.bitLaw_holley t (by decide : false ≤ true))
  have hpx (i : κ) := (bitLaw_pos_imp hp.1 (hxy i).1).1
  have hpy (i : κ) := (bitLaw_pos_imp hp.1 (hxy i).2.1).1
  have ht : ∑ i, w i * (1 - ∑ j, u (x i) j * u (y i) j) ≤
      (∑ z, bitLaw p t true z * r z) - ∑ z, bitLaw p t false z * r z := by
    rw [← hy, ← hx, ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hr _ _ (hpx i) (hpy i) (hxy i).2.2) (hw i)
  have H := binary_holevo_le_of_coupling ha.le hb.le (bitMass_add hp₁ t)
    (realEnsemble_posSemidef (hp.bitLaw t false).1 u)
    (realEnsemble_posSemidef (hp.bitLaw t true).1 u) w hw hw₁ (fun i ↦ u (x i))
    (fun i ↦ u (y i)) (fun i ↦ hu _ (hpx i)) (fun i ↦ hu _ (hpy i))
    (realEnsemble_marginal hx u) (realEnsemble_marginal hy u) ht
  rw [vonNeumannEntropy_congr (realEnsemble_mix ha hb u) _
    (realEnsemble_posSemidef hp.1 u).isHermitian] at H
  simpa only [bitCov_eq hp₁ ha hb, mul_assoc] using H

omit [DecidableEq β] [Fintype β] in
private theorem realEnsemble_const (hp : IsMTP2 p) (hp₁ : ∑ x, p x = 1)
    (h : ∀ x y, 0 < p x → 0 < p y → x = y) (u : α → β → ℝ) :
    ∃ x, 0 < p x ∧ realEnsemble p u = realOuter (u x) := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra! h
    linarith [sum_nonpos (s := univ) (f := p) (fun x _ ↦ h x)]
  refine ⟨x, hx, ?_⟩
  calc
    _ = ∑ y, p y • realOuter (u x) := by
      refine sum_congr rfl fun y _ ↦ ?_
      rcases (hp.1 y).eq_or_lt with he | hy
      · simp [← he]
      · rw [h y x hy hx]
    _ = _ := by rw [← sum_smul, hp₁, one_smul]

omit [Fintype β] [DecidableEq β] in
private theorem capped_bitCov_mix_le (hp : IsMTP2 p) (hp₁ : ∑ x, p x = 1)
    (ha : 0 < bitMass p t false) (hb : 0 < bitMass p t true)
    (s : LatticeHom α Bool) (hr : ∀ x y, 0 < p x → 0 < p y → x ≤ y → r x ≤ r y) :
    bitMass p t false * cappedBinaryEntropy (2 * bitCov (bitLaw p t false) s r) +
      bitMass p t true * cappedBinaryEntropy (2 * bitCov (bitLaw p t true) s r) ≤
        cappedBinaryEntropy (2 * bitCov p s r) := by
  have hn (b : Bool) (h : 0 < bitMass p t b) : 0 ≤ 2 * bitCov (bitLaw p t b) s r :=
    mul_nonneg (by norm_num) (bitCov_nonneg (hp.bitLaw t b) (bitLaw_sum h) s r
      fun x y hx hy ↦ hr _ _ (bitLaw_pos_imp hp.1 hx).1 (bitLaw_pos_imp hp.1 hy).1)
  have H := concaveOn_cappedBinaryEntropy.2 (hn false ha) (hn true hb) ha.le hb.le
    (bitMass_add hp₁ t)
  refine H.trans (cappedBinaryEntropy_mono (add_nonneg (mul_nonneg ha.le (hn false ha))
    (mul_nonneg hb.le (hn true hb))) ?_)
  simp only [smul_eq_mul]
  linarith [bitCov_mix_le hp hp₁ ha hb s r hr]


/-- Chain rule bound for a real ensemble on a finite distributive lattice.
Any finite set of binary lattice observations separating the positive support suffices. -/
theorem realEnsemble_entropy_le (hp : IsMTP2 p) (hp₁ : ∑ x, p x = 1)
    (hu : ∀ x, 0 < p x → ∑ j, u x j ^ 2 = 1)
    (hm : ∀ x y, 0 < p x → 0 < p y → x ≤ y → r x ≤ r y)
    (hr : ∀ x y, 0 < p x → 0 < p y → x ≤ y → 1 - ∑ j, u x j * u y j ≤ r y - r x)
    (T : ι → LatticeHom α Bool) (I : Finset ι)
    (hsep : ∀ x y, 0 < p x → 0 < p y → (∀ i ∈ I, T i x = T i y) → x = y) :
    vonNeumannEntropy (realEnsemble p u) (realEnsemble_posSemidef hp.1 u).isHermitian ≤
      ∑ i ∈ I, cappedBinaryEntropy (2 * bitCov p (T i) r) := by
  classical
  induction I using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨x, hx, he⟩ := realEnsemble_const hp hp₁
      (fun x y hx hy ↦ hsep x y hx hy (by simp)) u
    rw [vonNeumannEntropy_congr he _ (realOuter_posSemidef _).isHermitian,
      vonNeumannEntropy_realOuter, trace_realOuter, hu x hx]
    simp
  | @insert i I hi ih =>
    rw [sum_insert hi, add_comm]
    by_cases h : ∀ x y, 0 < p x → 0 < p y → T i x = T i y
    · have h' := ih hp hp₁ hu hm hr (by
        intro x y hx hy he
        apply hsep x y hx hy
        rw [forall_mem_insert]
        exact ⟨h x y hx hy, he⟩)
      have hc := bitCov_nonneg hp hp₁ (T i) r hm
      exact h'.trans (le_add_of_nonneg_right (by
        simpa using cappedBinaryEntropy_mono le_rfl (show 0 ≤ 2 * bitCov p (T i) r by positivity)))
    push Not at h
    obtain ⟨x, y, hx, hy, hxy⟩ := h
    have H (b : Bool) : 0 < bitMass p (T i) b := by
      have h₀ := bitMass_pos_of_pos hp.1 (T i) hx
      have h₁ := bitMass_pos_of_pos hp.1 (T i) hy
      cases b <;> cases he : T i x <;> cases he' : T i y <;> grind
    have H' (b : Bool) := ih (hp.bitLaw (T i) b) (bitLaw_sum (H b))
      (fun z hz ↦ hu _ (bitLaw_pos_imp hp.1 hz).1)
      (fun z w hz hw ↦ hm _ _ (bitLaw_pos_imp hp.1 hz).1 (bitLaw_pos_imp hp.1 hw).1)
      (fun z w hz hw ↦ hr _ _ (bitLaw_pos_imp hp.1 hz).1 (bitLaw_pos_imp hp.1 hw).1)
      (by
        intro z w hz hw he
        obtain ⟨hz', hzb⟩ := bitLaw_pos_imp hp.1 hz
        obtain ⟨hw', hwb⟩ := bitLaw_pos_imp hp.1 hw
        apply hsep z w hz' hw'
        rw [forall_mem_insert]
        exact ⟨hzb.trans hwb.symm, he⟩)
    refine (realEnsemble_split_le hp hp₁ (H false) (H true) hu hr).trans
      (add_le_add ?_ le_rfl)
    refine (add_le_add (mul_le_mul_of_nonneg_left (H' false) (H false).le)
      (mul_le_mul_of_nonneg_left (H' true) (H true).le)).trans ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ ↦ capped_bitCov_mix_le hp hp₁ (H false) (H true) (T j) hm

end ProbabilityTheory
