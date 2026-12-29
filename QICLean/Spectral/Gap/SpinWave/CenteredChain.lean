/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.CenteredEstimate
public import QICLean.Spectral.Gap.SpinWave.CyclicMoments
import Mathlib.Tactic.Linarith

/-!
# Centered windows on a cyclic chain

For a terminal interval of `k = b + 2l` bonds, with `b` equal to one or two, the
`i`th window starts at `l-i` and has `b+2i` bonds. Any two consecutive windows
are separated by one bond on each side, just enough for the commutation hypothesis.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real Finset

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Nested windows with common midpoint and innermost length `b`. -/
def centered (h : ZMod N → E →ₗ[ℂ] E) (b l : ℕ) : ℕ → E →ₗ[ℂ] E
  | 0 => 0
  | i + 1 => cyclicWindowSum h (b + 2 * i) ((l - i : ℕ) : ZMod N)

variable {h : ZMod N → E →ₗ[ℂ] E} {b l : ℕ}

omit [NeZero N] in
theorem centered_eq (h : ZMod N → E →ₗ[ℂ] E) (b l i : ℕ) :
    centered h b l (i + 1) = ∑ q ∈ Ico (l - i) (l - i + (b + 2 * i)), h q := by
  rw [centered, cyclicWindowSum_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [Nat.cast_add]

omit [NeZero N] in
private theorem centered_step (h : ZMod N → E →ₗ[ℂ] E) (b : ℕ) {i : ℕ} (hi : i < l) :
    centered h b l (i + 2) - centered h b l (i + 1) =
      h ((l - (i + 1) : ℕ) : ZMod N) +
      h (((l - (i + 1) : ℕ) : ZMod N) + ((b + 2 * i + 1 : ℕ) : ZMod N)) := by
  rw [centered_eq, centered_eq, sum_eq_sum_Ico_succ_bot (by omega),
    show l - (i + 1) + 1 = l - i by omega,
    show l - (i + 1) + (b + 2 * (i + 1)) = l - i + (b + 2 * i) + 1 by omega,
    sum_Ico_succ_top (by omega), ← Nat.cast_add,
    show l - (i + 1) + (b + 2 * i + 1) = l - i + (b + 2 * i) by omega]
  abel

private theorem Chain.nested (p : Chain h) (hN : b + 2 * l ≤ N) :
    NestedWindows (centered h b l) (∑ q, h q) l := by
  have hsum : (∑ q, h q) = ∑ q ∈ range N, h q := by
    rw [← cyclicWindowSum_full h 0, cyclicWindowSum_eq_sum_range]
    simp only [zero_add]
  have hsub (i : ℕ) (hi : i ≤ l) : Ico (l - i) (l - i + (b + 2 * i)) ⊆ range N := by
    intro q hq
    have := mem_Ico.mp hq
    exact mem_range.mpr (by omega)
  have hc (u v : ℕ) (hu : 2 ≤ v - u) (hv : v - u + 2 ≤ N) :
      Commute (h u) (h v) := by
    have hx := p.far (v - u) hu hv u
    rwa [← Nat.cast_add, Nat.add_sub_cancel' (by omega : u ≤ v)] at hx
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i j hij hj
    cases j with
    | zero => rw [show i = 0 by omega]
    | succ j =>
      rw [centered_eq]
      cases i with
      | zero => exact sum_nonneg (fun _ _ ↦ p.nonneg _)
      | succ i =>
        rw [centered_eq]
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ p.nonneg _)
        intro q hq
        simp only [mem_Ico] at hq ⊢
        omega
  · rw [centered_eq, hsum]
    exact sum_le_sum_of_subset_of_nonneg (hsub l le_rfl) (fun _ _ _ ↦ p.nonneg _)
  · intro i j hij hj
    cases i with
    | zero => exact Commute.zero_right _
    | succ i =>
      obtain _ | j := j
      · omega
      rw [centered_eq, centered_eq, hsum, ← sum_sdiff_eq_sub (hsub j (by omega))]
      refine Commute.sum_left _ _ _ fun u hu ↦ Commute.sum_right _ _ _ fun v hv ↦ ?_
      simp only [mem_sdiff, mem_range, mem_Ico] at hu hv
      rcases lt_or_ge u (l - j) with hu' | hu'
      · exact hc u v (by omega) (by omega)
      · exact (hc v u (by omega) (by omega)).symm

variable [FiniteDimensional ℂ E] {x : E} {e μ : ℝ} {F : ZMod N → ℝ}

theorem Moments.centeredEstimate (w : Moments h x e μ F)
    (hb : b = 1 ∨ b = 2) (hk : 2 ≤ b + 2 * l) (hN : 2 * (b + 2 * l) ≤ N) :
    CenteredEstimate (centered h b l) (∑ q, h q) l x (fun i ↦ ((b + 2 * i : ℕ) : ℝ)) e μ := by
  have hb' : 1 ≤ b := by omega
  refine ⟨w.nested (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rcases hb with rfl | rfl <;> norm_num
  · intro i
    rw [show b + 2 * (i + 1) = b + 2 * i + 2 by omega]
    push_cast
    rfl
  · intro i _
    exact w.window_mean _ _
  · intro i hi
    exact w.window_second _ (by omega) hk (by omega) hN
  · intro i hi
    let s := ((l - (i + 1) : ℕ) : ZMod N)
    let d := b + 2 * i + 1
    have hc := w.far d (by unfold d; omega) (by unfold d; omega) s
    refine ⟨h s, h (s + d), w.nonneg _, w.nonneg _, w.le_one _, w.le_one _, hc,
      centered_step h b hi, ?_⟩
    rw [w.pair_mul, centered, centered, show b + 2 * (i + 1) = b + 2 * i + 2 by omega]
    exact w.window_pair_second _ _ (by omega) (by omega) hN

/-- Test the local gap on a single positive-energy state with shift-invariant
one- and two-bond expectations. Only the window starting at zero needs a local gap. -/
theorem Moments.gap_le (w : Moments h x e μ F) (he : 0 < e) (hμ : 0 ≤ μ)
    {k : ℕ} (hk : 2 ≤ k) (hN : 2 * k ≤ N) {γ : ℝ}
    (gap : ∀ y, γ * (⟪cyclicWindowSum h k 0 y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k 0 y, cyclicWindowSum h k 0 y⟫_ℂ).re) :
    γ ≤ 1 - cos (π / (k + 1)) + 2 * μ ∧
    5 * (k + 1 : ℝ) * (k + 2 : ℝ) * γ ≤ 30 + 6 * (k - 1 : ℝ) * (k + 3 : ℝ) * μ ∧
    (k : ℝ) * γ ≤ 1 + (k - 1 : ℝ) * μ := by
  obtain ⟨b, l, hb, rfl⟩ : ∃ b l : ℕ, (b = 1 ∨ b = 2) ∧ k = b + 2 * l :=
    ⟨k - 2 * ((k - 1) / 2), (k - 1) / 2, by omega, by omega⟩
  apply (w.centeredEstimate hb hk hN).gap_le (by exact_mod_cast hk) he hμ w.eigen
  simpa only [centered, Nat.sub_self, Nat.cast_zero] using gap

end ProjectionGeometry.SpinWave
