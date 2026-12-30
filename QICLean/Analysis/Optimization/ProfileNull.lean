/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.ProfileStability

/-!
# Common null space of the two optimized profiles

An individual nonconstant support always gives a positive response.
A one-site perturbation gives exactly the same optimum in the
integral and fractional problems.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b : V → ℝ} {k : ℕ} {F : (V → ℝ) → ℝ} {f g : V → ℝ}

theorem IsPowerProfile.root_zero_iff (h : IsPowerProfile T b k F) (f : V → ℝ) :
    h.root f = 0 ↔ F f = 0 := by
  rw [← h.root_pow, pow_eq_zero_iff h.1.ne']

theorem IsPowerProfile.root_pos_iff (h : IsPowerProfile T b k F) (f : V → ℝ) :
    0 < h.root f ↔ 0 < F f := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right (apply_nonneg _ _),
    and_iff_right (h.nonneg _), ne_comm, ne_comm (a := (0 : ℝ)), not_iff_not, h.root_zero_iff]

theorem IsPowerProfile.zero_of_constant (h : IsPowerProfile T b k F)
    (hf : ∀ i, (T i).medianCost f = 0) : F f = 0 := by
  obtain ⟨_, _, he, _⟩ := h.2 f
  simp [he, powerSum, hf, zero_pow h.1.ne']

omit [DecidableEq V] [Fintype ι] in
theorem medianCost_pow_le_integralProfile [Finite ι] (T : ι → Finset V) (hk : 0 < k)
    (f : V → ℝ) (i : ι) : (T i).medianCost f ^ k ≤ integralProfile T k f := by
  classical
  rcases (T i).eq_empty_or_nonempty with he | hn
  · rw [(medianCost_eq_zero_iff _ _).mpr ⟨0, by simp [he]⟩, zero_pow hk.ne']
    exact matchingValue_nonneg _ _
  have hm : IsMatching T {i} := ⟨by simpa using hn, by simp⟩
  simpa only [sum_singleton, integralProfile] using hm.sum_le (fun j ↦ (T j).medianCost f ^ k)

omit [DecidableEq V] [Fintype ι] in
theorem integralProfile_zero_iff [Finite ι] (T : ι → Finset V) (hk : 0 < k) (f : V → ℝ) :
    integralProfile T k f = 0 ↔ ∀ i, (T i).medianCost f = 0 := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h i ↦ ?_, (integralProfile_optimal T hk).zero_of_constant⟩
  exact (pow_eq_zero_iff hk.ne').mp (le_antisymm
    ((medianCost_pow_le_integralProfile T hk f i).trans_eq h)
    (pow_nonneg (medianCost_nonneg _ _) _))

theorem fractionalProfile_zero_iff [Finite V] (T : ι → Finset V) (hk : 0 < k) (f : V → ℝ) :
    fractionalProfile T 1 k f = 0 ↔ integralProfile T k f = 0 := by
  have h := integralProfile_optimal T hk
  exact ⟨fun he ↦ le_antisymm ((h.le_fractional f).trans_eq he) (h.nonneg _),
    fun he ↦ (fractionalProfile_optimal (b := 1) T (fun _ ↦ zero_le_one) hk).zero_of_constant
      ((integralProfile_zero_iff T hk f).mp he)⟩

/-- A single active site attains unit value on both problems. -/
theorem profiles_spike [Finite V] {i : ι} {x y : V}
    (hx : x ∈ T i) (hy : y ∈ T i) (hne : x ≠ y) (hk : 0 < k) :
    let u (z : V) : ℝ := if z = x then 1 else 0
    integralProfile T k u = 1 ∧ fractionalProfile T 1 k u = 1 := by
  intro u
  let := Fintype.ofFinite V
  have hl : 1 ≤ integralProfile T k u := by
    have ha : 1 ≤ (T i).medianCost u := by
      simpa [u, hne.symm] using abs_sub_le_medianCost hx hy u
    exact (one_le_pow₀ ha).trans (medianCost_pow_le_integralProfile T hk u i)
  have hm := (integralProfile_optimal T hk).le_fractional u
  have hf := fractionalProfile_optimal (b := 1) T (fun _ ↦ zero_le_one) hk
  have hu : fractionalProfile T 1 k u ≤ 1 := by
    have h := hf.abs_sub_le_medianCost (fun j ↦ subset_univ (T j)) u 0
    rw [map_zero, sub_zero, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h
    have hh : univ.medianCost u ≤ 1 :=
      (medianCost_le _ _ 0).trans_eq (by simp [u, apply_ite (abs : ℝ → ℝ)])
    rw [← hf.root_pow]
    exact pow_le_one₀ (apply_nonneg _ _) (h.trans hh)
  exact ⟨(hm.trans hu).antisymm hl, hu.antisymm (hl.trans hm)⟩

end Incidence
