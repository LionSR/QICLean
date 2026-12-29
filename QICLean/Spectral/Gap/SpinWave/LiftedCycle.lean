/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.AlternatingHole
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Spectral exclusion at the critical window bound

Lifting the alternating cycle reduces its neighboring overlaps by a common
factor. This raises the local lower bound to the threshold, while the
middle of the spectrum remains empty on the scale of the square root of
the ratio between the global energy and the threshold. The construction
uses only rank-one projections and has an exact common zero vector.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave.LiftedCycle

open AlternatingCycle (edge edge_norm_sq parity)

variable {N k : ℕ} [NeZero N] {a t ξ : ℝ}

/-- Add one orthogonal coordinate per edge of the alternating cycle. -/
abbrev Space (N : ℕ) := FrameLift.Space (ZMod N) (MagneticCycle.Space N)

/-- Rank-one projection with the original overlap multiplied by `1-t`. -/
def bond (a t : ℝ) (i : ZMod N) : Space N →ₗ[ℂ] Space N :=
  FrameLift.line (FrameLift.vector (edge a) t i)

theorem bond_projection (a t : ℝ) (i : ZMod N) : (bond a t i).IsSymmetricProjection :=
  FrameLift.line_projection _

theorem chain (a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Chain (bond a t : ZMod N → Space N →ₗ[ℂ] Space N) := by
  refine Chain.of_projections _ (bond_projection a t) ?_
  intro d hd hdN i x
  have hne : i ≠ i + d := by
    simpa using cyclic_add_cast_ne i (by omega : 0 < N) (by omega : d < N) (by omega)
  refine FrameLift.line_commute (u := FrameLift.vector (edge a) t i)
    (v := FrameLift.vector (edge a) t (i + d)) ?_ x
  have h := MagneticCycle.inner_zero_of_edge_support (edge a) (fun i j h₁ h₂ ↦ by
    simp [edge, AlternatingCycle.scale, AlternatingCycle.diagonal_apply,
      MagneticCycle.edge_apply, h₁, h₂]) d hd hdN i
  rw [FrameLift.gram _ ht ht', ite_eq_right hne, h, mul_zero, add_zero]

private theorem adjacent (hn : 3 ≤ N) (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (i : ZMod N) :
    ‖⟪FrameLift.vector (edge a) t i, FrameLift.vector (edge a) t (i + 1)⟫_ℂ‖ =
      (1 - t) * (1 + a * parity (i + 1)) := by
  have hne : i ≠ i + 1 := by
    simpa using cyclic_add_cast_ne i (by omega : 0 < N) (by omega : 1 < N) (by omega)
  rw [FrameLift.gram _ ht ht', ite_eq_right hne, add_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'), AlternatingCycle.edge_overlap hn ha ha']

theorem window_gap (hk : 2 ≤ k) (ho : Odd k) (hn : k + 1 ≤ N) (hN : Even N)
    (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (s : ZMod N) (x : Space N) :
    let A := cyclicWindowSum (bond a t) k s
    (1 - (1 - t) * (1 - (1 - 2 * a ^ 2) * threshold k)) * (⟪A x, x⟫_ℂ).re ≤
      (⟪A x, A x⟫_ℂ).re :=
  AlternatingCycle.gap_of_alternating_overlaps (FrameLift.vector (edge a) t) (chain a ht ht')
    (FrameLift.vector_norm_sq (edge_norm_sq hN ha ha') ht ht') (sub_nonneg.mpr ht')
    (adjacent (by omega) ha ha' ht ht') hk ho hn hN ha ha' s x

private theorem sum_edge (a : ℝ) : (∑ i : ZMod N, edge a i) = 0 := by
  let f (i : ZMod N) := EuclideanSpace.single i (1 : ℂ)
  have h : ∑ i, f (i + 1) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  unfold edge MagneticCycle.edge
  rw [← map_sum, sum_sub_distrib, h, sub_self, map_zero]

/-- The lift parameter occurs as a positive eigenvalue, for every ring length. -/
theorem gap_mode (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (ht' : t ≤ 1) :
    Module.End.HasEigenvalue (∑ i : ZMod N, bond a t i) (t : ℂ) :=
  FrameLift.sum_mode (edge_norm_sq hN ha ha') (sum_edge _) ht ht'

/-- All positive energies are at least the lift parameter. -/
theorem gap_lower (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (hξ : Module.End.HasEigenvalue (∑ i : ZMod N, bond a t i) (ξ : ℂ)) (h0 : ξ ≠ 0) :
    t ≤ ξ := by
  rcases FrameLift.eigenvalue_transfer (edge_norm_sq hN ha ha') ht ht' hξ h0 with rfl | h
  · exact le_rfl
  have hp := nonneg_iff_isPositive.mp (sum_nonneg (s := univ)
    (fun (i : ZMod N) _ ↦ (AlternatingCycle.chain a).nonneg i))
  have h1 := eigenvalue_nonneg_of_nonneg h hp.re_inner_nonneg_right
  have h2 := (le_div_iff₀ (sub_pos.mpr ht')).mp
    (show 0 ≤ (ξ - t) / (1 - t) from h1)
  rw [zero_mul] at h2
  exact sub_nonneg.mp h2

theorem spectral_hole (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1)
    (ht : 0 ≤ t) (ht' : t < 1)
    (hξ : Module.End.HasEigenvalue (∑ i : ZMod N, bond a t i) (ξ : ℂ)) :
    (1 - t) * a ≤ |ξ - 1| := by
  have h1 := mul_le_of_le_one_right (sub_nonneg.mpr ht'.le) ha'.le
  by_cases h0 : ξ = 0
  · rw [h0, zero_sub, abs_neg, abs_one]
    linarith
  rcases FrameLift.eigenvalue_transfer (edge_norm_sq hN ha ha') ht ht' hξ h0 with rfl | h
  · exact h1.trans (by linarith only [neg_le_abs (ξ - 1)])
  have hb := AlternatingCycle.spectral_hole hN ha ha' h
  have ht1 := sub_pos.mpr ht'
  rw [show (ξ - t) / (1 - t) - 1 = (ξ - 1) / (1 - t) by field_simp; ring, abs_div,
    abs_of_pos ht1, le_div_iff₀ ht1, mul_comm] at hb
  exact hb

private theorem threshold_le_half (hk : 2 ≤ k) : threshold k ≤ 1 / 2 := by
  have h : 1 / 2 ≤ cos (π / (k + 1 : ℝ)) := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    exact div_le_div_of_nonneg_left pi_pos.le (by norm_num)
      (by exact_mod_cast (by omega : 3 ≤ k + 1))
  unfold threshold
  linarith

/-- **Sharpness at the critical window bound.** Even with no shortfall in
the local gap hypothesis, the distance to the cycle energy one can be of
order `√r` when the global gap is `r g / 2`. The example works on each
sufficiently long ring of length divisible by four, for every odd window. -/
theorem critical_obstruction (hk : 2 ≤ k) (ho : Odd k) (hn : 2 * k ≤ N) (h4 : 4 ∣ N)
    {r : ℝ} (hr : 0 < r) (hr' : 8 * r ≤ 1) :
    let a := √r / 3
    let t := r * threshold k / 2
    (∃ j : ℤ, 1 - cos (2 * π * j / N) = 1) ∧
      Chain (bond a t : ZMod N → Space N →ₗ[ℂ] Space N) ∧
      (∃ x : Space N, x ≠ 0 ∧ ∀ i : ZMod N, bond a t i x = 0) ∧
      (∀ s : ZMod N, ∀ x : Space N,
        threshold k * (⟪cyclicWindowSum (bond a t) k s x, x⟫_ℂ).re ≤
          (⟪cyclicWindowSum (bond a t) k s x, cyclicWindowSum (bond a t) k s x⟫_ℂ).re) ∧
      Module.End.HasEigenvalue (∑ i : ZMod N, bond a t i) (t : ℂ) ∧
      ∀ ξ : ℝ, Module.End.HasEigenvalue (∑ i : ZMod N, bond a t i) (ξ : ℂ) →
        (ξ ≠ 0 → t ≤ ξ) ∧ √r / 4 ≤ |ξ - 1| := by
  intro a t
  obtain ⟨m, hm⟩ := h4
  have hN : Even N := even_iff_two_dvd.mpr (by omega)
  have hg := threshold_pos hk
  have hg' := threshold_le_half hk
  have ha : 0 ≤ a := by unfold a; positivity
  have ha2 : a ^ 2 = r / 9 := by unfold a; rw [div_pow, Real.sq_sqrt hr.le]; norm_num
  have ha' : a < 1 := by nlinarith
  have ht : 0 < t := by unfold t; positivity
  have hq : t ≤ 1 / 4 := by
    unfold t
    linarith only [hr', mul_le_mul_of_nonneg_left hg' hr.le]
  have ht' : t < 1 := by linarith
  have p := chain (N := N) a ht.le ht'.le
  refine ⟨MagneticCycle.center_frequency (by omega) (by omega : 2 * (2 * m) = N)
    (even_two.mul_right _), p, FrameLift.common_ground (edge a) ht, ?_,
    gap_mode hN ha ha' ht ht'.le, fun ξ hξ ↦
      ⟨gap_lower hN ha ha' ht.le ht' hξ, le_trans ?_ (spectral_hole hN ha ha' ht.le ht' hξ)⟩⟩
  · intro s x
    have hbound : threshold k ≤ 1 - (1 - t) * (1 - (1 - 2 * a ^ 2) * threshold k) := by
      have h1 := mul_le_mul_of_nonneg_left hg' ht.le
      rw [ha2]
      unfold t at h1 ⊢
      linarith only [h1, mul_pos hr hg, sq_nonneg (r * threshold k)]
    have hp : 0 ≤ cyclicWindowSum (bond a t) k s := sum_nonneg fun _ _ ↦ p.nonneg _
    exact (mul_le_mul_of_nonneg_right hbound
      ((nonneg_iff_isPositive.mp hp).re_inner_nonneg_left x)).trans
        (window_gap hk ho (by omega) hN ha ha' ht.le ht'.le s x)
  unfold a
  linarith only [mul_le_mul_of_nonneg_right hq (sqrt_nonneg r)]

/-- Without alternation the same family bounds the possible slope at the
spin-wave threshold. For any window length every local gap is at least
`g + (1-g)t`, while the global gap is exactly `t`. -/
theorem slope_obstruction (hk : 2 ≤ k) (hn : 2 * k ≤ N) (hN : Even N)
    (ht : 0 < t) (ht' : t < 1) :
    Chain (bond 0 t : ZMod N → Space N →ₗ[ℂ] Space N) ∧
      (∃ x : Space N, x ≠ 0 ∧ ∀ i : ZMod N, bond 0 t i x = 0) ∧
      (∀ s : ZMod N, ∀ x : Space N,
        (threshold k + (1 - threshold k) * t) * (⟪cyclicWindowSum (bond 0 t) k s x, x⟫_ℂ).re ≤
          (⟪cyclicWindowSum (bond 0 t) k s x, cyclicWindowSum (bond 0 t) k s x⟫_ℂ).re) ∧
      Module.End.HasEigenvalue (∑ i : ZMod N, bond 0 t i) (t : ℂ) ∧
      ∀ ξ : ℝ, Module.End.HasEigenvalue (∑ i : ZMod N, bond 0 t i) (ξ : ℂ) → ξ ≠ 0 → t ≤ ξ := by
  have p := chain (N := N) 0 ht.le ht'.le
  refine ⟨p, FrameLift.common_ground (edge 0) ht, ?_, gap_mode hN le_rfl zero_lt_one ht ht'.le,
    fun _ hξ ↦ gap_lower hN le_rfl zero_lt_one ht.le ht' hξ⟩
  intro s x
  rw [show threshold k + (1 - threshold k) * t =
    1 - (1 - t) * cos (π / (k + 1 : ℝ)) by unfold threshold; ring]
  refine quadraticForm_cyclicWindowSum_of_weighted_overlap (bond 0 t) (bond_projection 0 t)
    (fun d hd hdN i y ↦ DFunLike.congr_fun (p.far d hd hdN i).eq y) hk (by omega) s
    (c := fun _ ↦ 1 - t) ?_ ?_ x
  · intro v
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (path_mode_le_cos _ (by omega : 1 ≤ k))
      (sub_nonneg.mpr ht'.le)
  intro i y
  have hnorm := FrameLift.vector_norm_sq (edge_norm_sq hN le_rfl zero_lt_one) ht.le ht'.le
  have h := MagneticCycle.line_overlap (hnorm (s + i)) (hnorm (s + i + 1)) y
  rw [adjacent (by omega) le_rfl zero_lt_one ht.le ht'.le, zero_mul, add_zero, mul_one] at h
  exact h

end ProjectionGeometry.SpinWave.LiftedCycle
