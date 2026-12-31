/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.MTP2Jump
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Heat kernels on a finite product of integer lines

Each coordinate takes arbitrary integer values. It increases or
decreases by one at a constant rate, possibly different for each site
and direction. At each positive time the kernel is strictly positive
and log-supermodular jointly in its endpoints if all rates are positive
and the killing potential is nonnegative and submodular.

This proves the kernel inequality in the continuous-time argument of
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md)
for solutions of the coordinate equations. The generator here includes
the negative of the sum of all jump rates on its diagonal.
-/

@[expose] public section

open Set JumpEvolution

namespace ProbabilityTheory

variable {ι : Type*} [DecidableEq ι]

/-- Add one at a site for `true` and subtract one for `false`. -/
def heightStep (j : ι × Bool) : (ι → ℤ) ≃o (ι → ℤ) :=
  OrderIso.addRight (Pi.single j.1 (if j.2 then 1 else -1))

private theorem heightStep_sort (j : ι × Bool) (x y : ι → ℤ) :
    (heightStep j x ⊓ y = heightStep j (x ⊓ y) ∧ heightStep j x ⊔ y = x ⊔ y) ∨
    (heightStep j x ⊓ y = x ⊓ y ∧ heightStep j x ⊔ y = heightStep j (x ⊔ y)) := by
  obtain ⟨i, b⟩ := j
  have H : (x i ≤ y i ∧ heightStep (i, b) x i ≤ y i) ∨
      (y i ≤ x i ∧ y i ≤ heightStep (i, b) x i) := by
    cases b <;> simp [heightStep] <;> omega
  rcases H with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    constructor <;> ext k <;> by_cases he : k = i
    · simp [heightStep] at hr ⊢
      simp [he, min_eq_left hr, min_eq_left hl]
    · simp [heightStep, he]
    · simp [he, max_eq_right hr, max_eq_right hl]
    · simp [heightStep, he]
  · right
    constructor <;> ext k <;> by_cases he : k = i
    · simp [he, min_eq_right hr, min_eq_right hl]
    · simp [heightStep, he]
    · simp [heightStep] at hr ⊢
      simp [he, max_eq_left hr, max_eq_left hl]
    · simp [heightStep, he]

variable [Fintype ι]

/-- Coordinate equations, diagonal initial data and boundedness on
finite time intervals. In particular positivity and the lattice
inequality are not part of this definition. -/
structure IsHeightKernel (r : ι × Bool → ℝ) (V : (ι → ℤ) → ℝ)
    (K : ℝ → (ι → ℤ) × (ι → ℤ) → ℝ) : Prop where
  initial : ∀ x y, K 0 (x, y) = if x = y then 1 else 0
  bounded : ∀ T : ℝ, 0 ≤ T → ∃ B, ∀ t ∈ Icc 0 T, ∀ z, |K t z| ≤ B
  equation : ∀ t, 0 ≤ t → ∀ x y, HasDerivWithinAt (fun h ↦ K h (x, y))
    (generator Finset.univ (fun j ↦ heightStep j) r V (fun a ↦ K t (a, y)) x) (Ici 0) t

namespace IsHeightKernel

private noncomputable def size (x : ι → ℤ) : ℝ := ∑ i, |(x i : ℝ)|

omit [DecidableEq ι] in
private theorem size_nonneg (x : ι → ℤ) : 0 ≤ size x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem size_step (x : ι → ℤ) (j : ι × Bool) :
    size (heightStep j x) ≤ size x + 1 := by
  have H (i : ι) :
      |(heightStep j x i : ℝ)| ≤ |(x i : ℝ)| + if i = j.1 then 1 else 0 := by
    simp only [heightStep, OrderIso.addRight_apply, Pi.add_apply, Int.cast_add]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    by_cases h : i = j.1
    · cases j with | mk k b => cases b <;> simp_all
    · simp [h]
  simpa [size, Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ H i)

private noncomputable def weight (z : (ι → ℤ) × (ι → ℤ)) : ℝ :=
  1 + size z.1 + size z.2

omit [DecidableEq ι] in
private theorem weight_pos (z : (ι → ℤ) × (ι → ℤ)) : 0 < weight z :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (size_nonneg _)) (size_nonneg _)

omit [DecidableEq ι] in
private theorem weight_finite (b : ℝ) :
    {z : (ι → ℤ) × (ι → ℤ) | weight z < b}.Finite := by
  classical
  obtain ⟨m, hm⟩ := exists_int_gt b
  have H (x : ι → ℤ) (hx : size x < b) (i : ι) : -m ≤ x i ∧ x i ≤ m := by
    have hc : |(x i : ℝ)| ≤ size x :=
      Finset.single_le_sum (f := fun j ↦ |(x j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    exact abs_le.mp (Int.cast_le (R := ℝ) |>.mp (by
      rw [Int.cast_abs]; exact hc.trans (hx.trans hm).le))
  apply (finite_Icc ((fun _ ↦ -m), (fun _ ↦ -m)) ((fun _ ↦ m), (fun _ ↦ m))).subset
  rintro ⟨x, y⟩ h
  change 1 + size x + size y < b at h
  have hx := H x (by linarith [size_nonneg y])
  have hy := H y (by linarith [size_nonneg x])
  exact ⟨⟨fun i ↦ (hx i).1, fun i ↦ (hy i).1⟩, fun i ↦ (hx i).2, fun i ↦ (hy i).2⟩

private def step (j : ι × Bool) :=
  (heightStep j).prodCongr (OrderIso.refl (ι → ℤ))

private theorem weight_step (j : ι × Bool) (z : (ι → ℤ) × (ι → ℤ)) :
    weight (step j z) ≤ 2 * weight z := by
  change 1 + size (heightStep j z.1) + size z.2 ≤ 2 * (1 + size z.1 + size z.2)
  linarith [size_step z.1 j, size_nonneg z.1, size_nonneg z.2]

omit [Fintype ι] in
private theorem step_sort (j : ι × Bool) (x y : (ι → ℤ) × (ι → ℤ)) :
    (step j x ⊓ y = step j (x ⊓ y) ∧ step j x ⊔ y = x ⊔ y) ∨
    (step j x ⊓ y = x ⊓ y ∧ step j x ⊔ y = step j (x ⊔ y)) := by
  rcases heightStep_sort j x.1 y.1 with h | h
  · exact .inl ⟨Prod.ext h.1 rfl, Prod.ext h.2 rfl⟩
  · exact .inr ⟨Prod.ext h.1 rfl, Prod.ext h.2 rfl⟩

variable {r : ι × Bool → ℝ} {V : (ι → ℤ) → ℝ}
  {K : ℝ → (ι → ℤ) × (ι → ℤ) → ℝ}

private theorem initial_mtp2 (h : IsHeightKernel r V K) :
    IsMTP2 (K 0) ∧ ∀ z, K 0 z ≤ 1 := by
  have hn : 0 ≤ K 0 := by
    rintro ⟨x, y⟩
    rw [h.initial]
    split <;> simp
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ ⟨u, v⟩
    rw [h.initial, h.initial]
    split
    · subst y
      split
      · subst v
        simp [h.initial]
      · rw [mul_zero]
        exact mul_nonneg (hn _) (hn _)
    · rw [zero_mul]
      exact mul_nonneg (hn _) (hn _)
  · rintro ⟨x, y⟩
    rw [h.initial]
    split <;> simp

private theorem joint_equation (h : IsHeightKernel r V K) (t : ℝ) (ht : 0 ≤ t)
    (z : (ι → ℤ) × (ι → ℤ)) : HasDerivWithinAt (fun b ↦ K b z)
      (generator Finset.univ (fun j ↦ step j) r (fun x ↦ V x.1) (K t) z) (Ici 0) t :=
  h.equation t ht z.1 z.2

/-- Two bounded heat kernels with the same rates agree at all nonnegative
times. Neither submodularity nor strict positivity of the rates is needed. -/
theorem eq (h : IsHeightKernel r V K) {K' : ℝ → (ι → ℤ) × (ι → ℤ) → ℝ}
    (h' : IsHeightKernel r V K') (hr : ∀ j, 0 ≤ r j) (hV : ∀ x, 0 ≤ V x)
    {t : ℝ} (ht : 0 ≤ t) : K t = K' t := by
  obtain ⟨b, hb⟩ := h.bounded t ht
  obtain ⟨b', hb'⟩ := h'.bounded t ht
  refine eq_of_initial (fun j _ ↦ hr j) (fun z ↦ hV z.1) weight_pos weight_finite
    (by norm_num : (0 : ℝ) ≤ 2) (fun j _ ↦ weight_step j) ?_ h.joint_equation h'.joint_equation
    ht (B := b + b') ?_
  · ext ⟨x, y⟩
    rw [h.initial, h'.initial]
  · exact fun a ha z ↦ (abs_sub _ _).trans (add_le_add (hb _ ha z) (hb' _ ha z))

/-- The kernel lies in the unit interval and is log-supermodular jointly
in the two time slices. Arbitrarily high integer values are allowed. -/
theorem isMTP2 (h : IsHeightKernel r V K) (hr : ∀ j, 0 ≤ r j)
    (hV : ∀ x, 0 ≤ V x) (hsub : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y)
    {t : ℝ} (ht : 0 ≤ t) : IsMTP2 (K t) ∧ ∀ z, K t z ≤ 1 := by
  obtain ⟨b, hb⟩ := h.bounded t ht
  exact IsMTP2.of_generator (σ := step) (V := fun z ↦ V z.1)
    (fun j _ ↦ hr j) (fun z ↦ hV z.1) (fun z z' ↦ hsub z.1 z'.1)
    (fun j _ ↦ step_sort j) weight_pos weight_finite (by norm_num : (0 : ℝ) ≤ 2)
    (fun j _ ↦ weight_step j) h.initial_mtp2.1 h.initial_mtp2.2 h.joint_equation ht hb

omit [Fintype ι] in
private theorem connected [Finite ι] (P : (ι → ℤ) → Prop)
    (hs : ∀ j x, P (heightStep j x) → P x) {y : ι → ℤ} (hy : P y)
    (x : ι → ℤ) : P x := by
  suffices H : ∀ d : ι → ℤ, ∀ z, P (z + d) → P z by
    exact H (y - x) x (by simpa using hy)
  intro d
  refine Pi.single_induction (fun d : ι → ℤ ↦ ∀ z, P (z + d) → P z) d
    (by simp) ?_ ?_
  · intro f g hf hg z h
    exact hf z (hg _ (by simpa only [add_assoc] using h))
  · intro i n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro z h
      apply ih z
      apply hs (i, true)
      simpa only [heightStep, OrderIso.addRight_apply, ite_true, Pi.single_add, add_assoc] using h
    | pred k ih =>
      intro z h
      apply ih z
      apply hs (i, false)
      simpa only [heightStep, OrderIso.addRight_apply, Bool.false_eq_true, ite_false,
        sub_eq_add_neg, Pi.single_add, add_assoc] using h

/-- With both rates strictly positive at every site, all entries are
strictly positive at every positive time. -/
theorem pos (h : IsHeightKernel r V K) (hr : ∀ j, 0 < r j)
    (hV : ∀ x, 0 ≤ V x) (hsub : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y)
    {t : ℝ} (ht : 0 < t) (x y : ι → ℤ) : 0 < K t (x, y) := by
  have hn (a : ℝ) (ha : 0 ≤ a) : 0 ≤ K a :=
    (h.isMTP2 (fun j ↦ (hr j).le) hV hsub ha).1.1
  refine connected (fun z ↦ 0 < K t (z, y)) ?_ (y := y) ?_ x
  · intro j z hz
    exact pos_of_jump (x := (z, y)) (fun k _ ↦ (hr k).le) hn h.joint_equation ht
      (Finset.mem_univ j) (hr j) hz
  · exact pos_of_initial (x := (y, y)) (fun k _ ↦ (hr k).le) hn h.joint_equation
      (by simp [h.initial]) ht.le

end IsHeightKernel

end ProbabilityTheory
