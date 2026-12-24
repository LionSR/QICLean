/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Gevrey.Jet

/-!
# Gevrey bounds for a Hamiltonian changed through one interpolated filter

Let `R(u) = (1 - u N)⁻¹` be the inverse of an operator interpolating linearly between `1` and
`Q = 1 - N`, and let `f` be a reparametrization of `[0, 1]` in the Gevrey class `1 + α` whose
derivatives vanish at the ends. Then `G(s) = C + R(f(s)) D R(f(s))` is in the same class, with
constants depending only on those of `f`, on `sup ‖R‖` and on `‖D‖`. This is the smoothness used
for the paths `G_n(f(s))` after Eq. (9) of Ge, Molnár and Cirac, arXiv:1508.00570v2, where one
filter changes at a time.

## Main results

* `Gevrey.exists_isJet_interpolated` — the estimate.
-/

@[expose] public section

open Set Finset
open scoped Nat ContDiff

namespace Gevrey

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {I : Set ℝ}

/-- A Leibniz sum of positive order vanishes where the positive orders of both factors do. -/
private theorem bilin_succ_eq {a b : ℕ → ℝ → A} {s : ℝ} (k : ℕ)
    (ha : ∀ l, a (l + 1) s = 0) :
    bilin (ContinuousLinearMap.mul ℝ A) a b (k + 1) s = a 0 s * b (k + 1) s := by
  simp only [bilin]
  rw [sum_range_succ', sum_eq_zero fun l _ ↦ by simp [ha l]]
  simp

/-- The derivatives of an inverse vanish where those of the original path do. -/
theorem inverse_deriv_eq_zero (hI : UniqueDiffOn ℝ I) {a r : ℕ → ℝ → A}
    (ha : IsJet I a) (hr : IsJet I r) (har : ∀ s ∈ I, a 0 s * r 0 s = 1) {s : ℝ} (hs : s ∈ I)
    (hra : r 0 s * a 0 s = 1) (ha0 : ∀ k, a (k + 1) s = 0) (k : ℕ) : r (k + 1) s = 0 := by
  have hone : IsJet I fun k (_ : ℝ) ↦ if k = 0 then (1 : A) else 0 := by
    intro k s _
    simpa using hasDerivWithinAt_const s I (if k = 0 then (1 : A) else 0)
  have h0 : bilin (ContinuousLinearMap.mul ℝ A) a r (k + 1) s = 0 := by
    simpa using (ha.bilin (ContinuousLinearMap.mul ℝ A) hr).unique hI hone
      (fun t ht ↦ by simpa using har t ht) (k + 1) hs
  rw [bilin_succ_eq k ha0] at h0
  rw [← one_mul (r (k + 1) s), ← hra, mul_assoc, h0, mul_zero]

/-- **Smoothness of a Hamiltonian changed through one filter.** If `R(u)` inverts `1 - u N` for
`u ∈ [0, 1]`, with `‖N‖ ≤ 1`, `‖R‖ ≤ ρ` and `1 ≤ ρ`, and `f` is a self-map of `[0, 1]` with the
Gevrey constants `K, c`, then `s ↦ C + R(f(s)) D R(f(s))` has the constants
`(4π²/3) ρ² ‖D‖` and `(4π²/3) ρ max(K, 1) c`. -/
theorem exists_isJet_interpolated [CompleteSpace A] {α : ℝ} (hα : 0 ≤ α)
    {f : ℕ → ℝ → ℝ} (hf : IsJet (Icc 0 1) f) (hf01 : ∀ s ∈ Icc (0 : ℝ) 1, f 0 s ∈ Icc (0 : ℝ) 1)
    {K c ρ : ℝ} (hc : 0 ≤ c) (hρ : 1 ≤ ρ)
    (hfb : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖f (k + 1) s‖ ≤ K * c ^ (k + 1) * weight α (k + 1))
    {N : A} (hN : ‖N‖ ≤ 1) {R : ℝ → A} (hR1 : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u • N) * R u = 1)
    (hR2 : ∀ u ∈ Icc (0 : ℝ) 1, R u * (1 - u • N) = 1) (hRρ : ∀ u ∈ Icc (0 : ℝ) 1, ‖R u‖ ≤ ρ)
    (C D : A) :
    ∃ g : ℕ → ℝ → A, IsJet (Icc 0 1) g ∧
      (∀ s, g 0 s = C + R (f 0 s) * D * R (f 0 s)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (∀ k, f (k + 1) s = 0) → ∀ k, g (k + 1) s = 0) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖g (k + 1) s‖ ≤
        (sumConst * (ρ * ‖D‖ * ρ)) * (ρ * max K 1 * c * sumConst) ^ (k + 1) *
          weight α (k + 1) := by
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  let a : ℕ → ℝ → A := fun k s ↦ if k = 0 then 1 - f 0 s • N else -(f k s • N)
  have ha : IsJet (Icc 0 1) a := by
    rintro (_ | k) s hs
    · simpa [a] using ((hf 0 s hs).smul_const N).const_sub (1 : A)
    · simpa [a] using ((hf (k + 1) s hs).smul_const N).fun_neg
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℕ → ℝ → A, IsJet (Icc 0 1) r ∧ r 0 = fun s ↦ R (f 0 s) :=
    ⟨fun k ↦ iteratedDerivWithin k (fun s ↦ R (f 0 s)) (Icc 0 1),
      isJet_iteratedDerivWithin hJ (contDiffOn_inverse (ha.contDiffOn hJ)
        (fun s hs ↦ by simpa [a] using hR1 _ (hf01 s hs))
        (fun s hs ↦ by simpa [a] using hR2 _ (hf01 s hs))), by simp⟩
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, a 0 s * r 0 s = 1 := fun s hs ↦ by
    simpa [a, hr0] using hR1 _ (hf01 s hs)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, r 0 s * a 0 s = 1 := fun s hs ↦ by
    simpa [a, hr0] using hR2 _ (hf01 s hs)
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hS := one_le_sumConst
  have hrb : Bound α (Icc 0 1) 0 ρ (ρ * max K 1 * c * sumConst) r := by
    refine bound_inverse hα hJ ha hr h1 h2 (by positivity) hc hρ0
      (fun s hs ↦ by rw [hr0]; exact hRρ _ (hf01 s hs)) (fun k s hs ↦ ?_) ?_
    · have hw := weight_pos α (k + 1)
      calc ‖a (k + 1) s‖ = ‖f (k + 1) s‖ * ‖N‖ := by simp [a, norm_smul]
        _ ≤ ‖f (k + 1) s‖ * 1 := by gcongr
        _ ≤ K * c ^ (k + 1) * weight α (k + 1) := by rw [mul_one]; exact hfb k s hs
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ ρ * max K 1 * sumConst := by gcongr; exact le_max_right _ _
  set d := ρ * max K 1 * c * sumConst
  have hd0 : 0 ≤ d := by positivity
  let L : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip D
  have hrD : IsJet (Icc 0 1) fun k s ↦ r k s * D := hr.clm L
  have hrDb : Bound α (Icc 0 1) 0 (ρ * ‖D‖) d fun k s ↦ r k s * D := fun k s hs ↦ by
    calc ‖r k s * D‖ ≤ ‖r k s‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ (ρ * d ^ k * weight α (k + 0)) * ‖D‖ := by gcongr; exact hrb k s hs
      _ = _ := by ring
  have hprod := hrD.bilin (ContinuousLinearMap.mul ℝ A) hr
  have hprodb := Bound.bilin hα (ContinuousLinearMap.mul ℝ A) norm_mul_apply_le (by positivity)
    hρ0 hd0 hd0 le_rfl le_rfl hrDb hrb
  have hCj : IsJet (Icc 0 1) fun k (_ : ℝ) ↦ if k = 0 then C else 0 := by
    intro k s _
    simpa using hasDerivWithinAt_const s (Icc 0 1) (if k = 0 then C else 0)
  refine ⟨_, hCj.add hprod, fun s ↦ ?_, fun s hs hs0 k ↦ ?_, fun k s hs ↦ ?_⟩
  · simp [bilin, hr0]
  · have hr' : ∀ k, r (k + 1) s = 0 := inverse_deriv_eq_zero hJ ha hr h1 hs (h2 s hs)
      fun k ↦ by simp [a, hs0 k]
    have h3 := bilin_succ_eq (a := fun k s ↦ r k s * D) (b := r) (s := s) k
      fun l ↦ by simp [hr' l]
    simp [h3, hr' k]
  · simpa using hprodb (k + 1) s hs

end Gevrey
