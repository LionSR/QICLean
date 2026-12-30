/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Endpoint
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Effective one-particle dynamics at the threshold

Write `w i = h i x` for the local excitations of a low-energy vector. The
endpoint identities at all translates force the full Hamiltonian to act
on these vectors as the discrete Laplacian divided by two, up to an error
controlled by the energy and the local gap deficit.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Finset ZModCyclicSums

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {ε μ : ℝ} {F : ZMod N → ℝ} {k : ℕ}

private theorem Moments.reflect (w : Moments h x 1 μ F) :
    Moments (fun i ↦ h (-i)) x 1 μ (fun d ↦ F (-d)) := by
  refine ⟨⟨fun _ ↦ w.positive _, fun _ ↦ w.bounded _, ?_⟩, ?_, fun _ ↦ w.mean _, ?_⟩
  · intro d hd hdN i
    have hc := (w.commute d hd hdN (-(i + d))).symm
    rwa [show -(i + (d : ZMod N)) + d = -i by abel] at hc
  · rw [show (∑ i, h (-i)) = ∑ i, h i from Equiv.sum_comp (Equiv.neg _) h]
    exact w.eigen
  · intro i d
    rw [neg_add, w.pair]

omit [NeZero N] in
private theorem reflected_window (h : ZMod N → E →ₗ[ℂ] E) (k : ℕ) (s : ZMod N) :
    cyclicWindowSum (fun i ↦ h (-i)) k s = cyclicWindowSum h k (-s - ↑(k - 1)) := by
  rw [IntervalGap.window_range, IntervalGap.window_range, ← sum_range_reflect
    (fun i : ℕ ↦ h (-s - ↑(k - 1) + i)) k]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ k - 1)]
  congr 1
  abel

/-- The commutator of a single bond with the Hamiltonian involves only its two neighbors. -/
theorem Chain.local_action (p : Chain h) (hN : 3 ≤ N) (i : ZMod N)
    (hx : (∑ j, h j) x = (μ : ℂ) • x) :
    (∑ j, h j) (h i x) = (μ : ℂ) • h i x +
      (h (i - 1) (h i x) - h i (h (i - 1) x)) +
      (h (i + 1) (h i x) - h i (h (i + 1) x)) := by
  have hne := left_ne_right hN i
  let f (j : ZMod N) := h j (h i x) - h i (h j x)
  have hsum : ∑ j, f j = ∑ j ∈ ({i - 1, i + 1} : Finset _), f j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact sub_eq_zero.mpr (DFunLike.congr_fun (p.commute_of_ne i j hj.1 hj.2).symm.eq x)
  rw [sum_pair hne] at hsum
  unfold f at hsum
  rw [sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, ← LinearMap.sum_apply, hx,
    map_smul] at hsum
  rw [sub_eq_iff_eq_add.mp hsum]
  abel

/-- On this family, each oriented bond product is determined up to a small error. -/
structure ApproximateMode (h : ZMod N → E →ₗ[ℂ] E) (x : E) (ε : ℝ) : Prop
    extends Dilute h x ε where
  neighbor : ∀ i j : ZMod N, j = i - 1 ∨ j = i + 1 →
    ‖h i (h j x) + (1 / 2 : ℂ) • h i x‖ ≤ 7 * ε / 2

/-- The Hamiltonian acts approximately by the discrete Laplacian on the bond vectors. -/
theorem ApproximateMode.laplacian (p : ApproximateMode h x ε) (hN : 3 ≤ N)
    (hμ : 0 ≤ μ) (hx : (∑ j, h j) x = (μ : ℂ) • x) (i : ZMod N) :
    ‖(∑ j, h j) (h i x) - (h i x - (1 / 2 : ℂ) • (h (i - 1) x + h (i + 1) x))‖ ≤
      μ + 14 * ε := by
  let d (i j : ZMod N) := h i (h j x) + (1 / 2 : ℂ) • h i x
  rw [Chain.local_action p.toIsChain hN i hx, show
    (μ : ℂ) • h i x + (h (i - 1) (h i x) - h i (h (i - 1) x)) +
        (h (i + 1) (h i x) - h i (h (i + 1) x)) -
        (h i x - (1 / 2 : ℂ) • (h (i - 1) x + h (i + 1) x)) =
      (μ : ℂ) • h i x + ((d (i - 1) i - d i (i - 1)) + (d (i + 1) i - d i (i + 1))) by
        unfold d; module]
  refine (norm_add_le _ _).trans ((add_le_add (show _ ≤ μ from ?_) ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)))).trans ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact mul_le_of_le_one_right hμ (p.norm_le _)
  · unfold d
    linarith only [p.neighbor (i - 1) i (.inr (sub_add_cancel _ _).symm),
      p.neighbor i (i - 1) (.inl rfl), p.neighbor (i + 1) i (.inl (add_sub_cancel_right _ _).symm),
      p.neighbor i (i + 1) (.inr rfl)]

/-- A nearly critical family with a low-energy vector and stationary
edge errors carries approximate spin-wave modes. -/
theorem Moments.approximateMode [FiniteDimensional ℂ E] (w : Moments h x 1 μ F)
    (hs : ∀ i d, ‖h i x + (2 : ℂ) • h i (h (i + d) x)‖ =
      ‖h 0 x + (2 : ℂ) • h 0 (h d x)‖)
    (hk : 2 ≤ k) (hN : 2 * k ≤ N) (hμ : 0 ≤ μ) {η : ℝ} (hη : μ ≤ η)
    (hε : 0 ≤ ε) (hsmall : 8 * η ≤ intervalGapThreshold k)
    (herr : 65536 * η ≤ intervalGapThreshold k * ε ^ 2)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re) :
    ApproximateMode h x ε := by
  obtain ⟨p, q, hq⟩ := w.endpoint hk hN hμ hη hε hsmall herr gap
  obtain ⟨_, r, hr⟩ := w.reflect.endpoint hk hN hμ hη hε hsmall herr (by
    intro s y
    rw [reflected_window]
    exact gap _ _)
  rw [hs q 1] at hq
  rw [neg_add, hs (-r) (-1)] at hr
  refine ⟨p, fun i j hj ↦ ?_⟩
  have he : ‖h i x + (2 : ℂ) • h i (h j x)‖ ≤ 7 * ε := by
    rcases hj with rfl | rfl
    · rwa [sub_eq_add_neg, hs i (-1)]
    rwa [hs i 1]
  rw [show h i (h j x) + (1 / 2 : ℂ) • h i x =
    (1 / 2 : ℂ) • (h i x + (2 : ℂ) • h i (h j x)) by module, norm_smul]
  norm_num
  linarith only [he]

end ProjectionGeometry.SpinWave
