/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.PhaseArc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From pairwise wrapped phases to a common center

Pairwise short differences can be lifted consistently below a third
of a turn. Above this threshold the unit disk still gives the same
quadratic estimate since `π/3 ≥ 1`. This prevents losses at the seam
of a periodic lattice.
-/

@[expose] public section

open Real

namespace Real

/-- A phase difference measured modulo a full turn. -/
def PhaseWithin (x y b : ℝ) : Prop := ∃ n : ℤ, |x - y - n * (2 * π)| ≤ b

namespace PhaseWithin

variable {x y z a b : ℝ}

theorem of_abs_sub_le (h : |x - y| ≤ b) : PhaseWithin x y b :=
  ⟨0, by simpa⟩

theorem mono (h : PhaseWithin x y a) (hab : a ≤ b) : PhaseWithin x y b :=
  h.imp fun _ hn ↦ hn.trans hab

theorem symm (h : PhaseWithin x y b) : PhaseWithin y x b := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [Int.cast_neg, show y - x - -↑n * (2 * π) = -(x - y - n * (2 * π))
    by ring, abs_neg]; exact hn⟩

theorem trans (h : PhaseWithin x y a) (h' : PhaseWithin y z b) : PhaseWithin x z (a + b) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n + m, ?_⟩
  rw [Int.cast_add, show x - z - ((n : ℝ) + m) * (2 * π) =
    (x - y - n * (2 * π)) + (y - z - m * (2 * π)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hn hm)

end PhaseWithin

/-- Pairwise angular diameter alone can force the whole unit disk once
three equally spaced points are possible. -/
noncomputable def wrappedRadius (b : ℝ) : ℝ :=
  if 3 * b < 2 * π then arcRadius b else 1

theorem wrappedRadius_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ wrappedRadius b := by
  unfold wrappedRadius
  split
  · exact arcRadius_nonneg hb
  exact zero_le_one

theorem wrappedRadius_le_one (b : ℝ) : wrappedRadius b ≤ 1 := by
  unfold wrappedRadius
  split
  · exact arcRadius_le_one _
  exact le_rfl

theorem wrappedRadius_le_half {b : ℝ} (hb : 0 ≤ b) : wrappedRadius b ≤ b / 2 := by
  unfold wrappedRadius
  split
  · exact arcRadius_le_half hb
  linarith [pi_gt_three]

private theorem small_turn {n : ℤ} {b : ℝ}
    (hn : |(n : ℝ) * (2 * π)| ≤ 3 * b) (hb : 3 * b < 2 * π) : n = 0 := by
  by_contra h
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hn
  exact (not_le_of_gt hb) ((le_mul_of_one_le_left (by positivity) h1).trans hn)

/-- A common lift on a support of wrapped diameter less than `2π/3`. -/
theorem exists_phase_lift {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    {b : ℝ} (hb : 3 * b < 2 * π)
    (h : ∀ i ∈ S, ∀ j ∈ S, PhaseWithin (x i) (x j) b) :
    ∃ n : ι → ℤ, ∀ i ∈ S, ∀ j ∈ S,
      |(x i - n i * (2 * π)) - (x j - n j * (2 * π))| ≤ b := by
  rcases S.eq_empty_or_nonempty with hS | ⟨k, hk⟩
  · exact ⟨fun _ ↦ 0, by simp [hS]⟩
  choose! n hn using fun i hi ↦ h i hi k hk
  refine ⟨n, fun i hi j hj ↦ ?_⟩
  obtain ⟨m, hm⟩ := h i hi j hj
  have he : m - n i + n j = 0 := by
    refine small_turn ?_ hb
    rw [Int.cast_add, Int.cast_sub]
    have h₁ := abs_le.mp (hn i hi)
    have h₂ := abs_le.mp (hn j hj)
    have h₃ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show m = n i - n j by omega, Int.cast_sub] at hm
  rwa [show x i - n i * (2 * π) - (x j - n j * (2 * π)) =
    x i - x j - (↑(n i) - ↑(n j)) * (2 * π) by ring]

end Real

/-- A disk covering the phases using only pairwise wrapped distances. -/
theorem Complex.exists_wrapped_center {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ i ∈ S, ∀ j ∈ S, PhaseWithin (x i) (x j) b) :
    ∃ c : ℂ, ∀ i ∈ S, ‖Complex.exp (x i * Complex.I) - c‖ ≤ wrappedRadius b := by
  unfold wrappedRadius
  split
  next h =>
    obtain ⟨n, hn⟩ := exists_phase_lift S x h hd
    obtain ⟨a, ha⟩ := Complex.exists_phase_center S _ hb hn
    refine ⟨a, fun i hi ↦ ?_⟩
    have he := ha i hi
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_int_mul_two_pi,
      Real.sin_sub_int_mul_two_pi, Complex.ofReal_cos, Complex.ofReal_sin,
      ← Complex.exp_mul_I] at he
    exact he
  exact ⟨0, fun _ _ ↦ by rw [sub_zero, Complex.norm_exp_ofReal_mul_I]⟩
