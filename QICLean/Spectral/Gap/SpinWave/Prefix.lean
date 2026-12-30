/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Dilute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distant bonds seen from one end of a critical interval

The second-moment deficit controls the first spatial moment of the
non-neighbor correlations. This pays for the whole squared norm of any
distant prefix, including cross terms. It also controls the energy seen by a
bond excitation in a disjoint window.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
open LinearMap Finset

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε ρ ν : ℝ} {F : ZMod N → ℝ}
  {u m k : ℕ}

private theorem prefix_induction (v : ℕ → E) (f : ℕ → ℝ) (hu : 3 ≤ u)
    (hd : ∀ i ∈ Ico 2 u, ‖v i‖ ^ 2 ≤ f i)
    (hc : ∀ i j : ℕ, 2 ≤ i → i + 2 ≤ j → j < u → (⟪v i, v j⟫_ℂ).re ≤ f j) :
    ‖∑ i ∈ Ico 2 u, v i‖ ^ 2 + f (u - 1) ≤ ∑ i ∈ Ico 2 u, ((i : ℝ) - 1) * (2 * f i) := by
  induction u, hu using Nat.le_induction with
  | base =>
    have h := hd 2 (mem_Ico.mpr ⟨le_rfl, by decide⟩)
    rw [Nat.Ico_succ_singleton 2, sum_singleton, sum_singleton]
    norm_num
    linarith
  | succ u hu ih =>
    have h0 := ih (fun i hi ↦ hd i (Ico_subset_Ico_right (Nat.le_succ _) hi))
      (fun i j hi hj h ↦ hc i j hi hj (by omega))
    have h1 := hd u (mem_Ico.mpr ⟨by omega, Nat.lt_succ_self _⟩)
    have h2 := hd (u - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have h3 := sq_nonneg ‖v (u - 1) - v u‖
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex] at h3
    have h4 := sum_le_card_nsmul (Ico 2 (u - 1))
      (fun i ↦ (⟪v i, v u⟫_ℂ).re) (f u) (fun i hi ↦ by
        have := mem_Ico.mp hi
        exact hc i u (by omega) (by omega) (by omega))
    rw [nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega : 2 ≤ u - 1),
      Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one, Nat.cast_ofNat] at h4
    have h5 : (⟪∑ i ∈ Ico 2 u, v i, v u⟫_ℂ).re =
        ∑ i ∈ Ico 2 (u - 1), (⟪v i, v u⟫_ℂ).re + (⟪v (u - 1), v u⟫_ℂ).re := by
      rw [sum_inner, Complex.re_sum]
      exact (by
        have h := sum_Ico_succ_top (by omega : 2 ≤ u - 1) (fun i ↦ (⟪v i, v u⟫_ℂ).re)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h
        exact h)
    rw [sum_Ico_succ_top (by omega : 2 ≤ u), sum_Ico_succ_top (by omega : 2 ≤ u),
      norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, Nat.add_sub_cancel, h5]
    linarith only [h0, h1, h2, h3, h4, sq_nonneg ‖v u‖]

variable [FiniteDimensional ℂ E]

omit [NeZero N] in
/-- Energy contributed by a commuting bond on a one-bond excitation. -/
theorem Chain.pair_energy (p : Chain h) {i j : ZMod N} (hc : Commute (h i) (h j)) (x : E) :
    (⟪h j (h i x), h i x⟫_ℂ).re ≤ (⟪h i x, h j x⟫_ℂ).re := by
  have hp := mul_nonneg_of_commute (p.nonneg j) (p.nonneg i) hc.symm
  have hd := mul_le_left_of_commute hp (p.le_one i) (hc.symm.mul_left (Commute.refl (h i)))
  rw [← (nonneg_iff_isPositive.mp (p.nonneg j)).isSymmetric]
  rw [← (nonneg_iff_isPositive.mp (p.nonneg i)).isSymmetric, ← mul_apply_eq_comp, hc.eq]
  exact re_inner_apply_le_of_le hd x

/-- Any partial sum of the distant terms is small, with no factor depending
on the length of the interval. -/
theorem Moments.distant_prefix (w : Moments h x 1 μ F) (hm : 2 ≤ m) (hN : 2 * m ≤ N)
    (hu : 2 ≤ u) (hum : u ≤ m) (q : ZMod N) (hε : 0 ≤ ε)
    (hS : 1 + (m - 1 : ℝ) * μ - ‖cyclicWindowSum h m q x‖ ^ 2 ≤ ε ^ 2) :
    ‖∑ d ∈ Ico 2 u, h q (h (q + d) x)‖ ≤ ε := by
  rcases hu.eq_or_lt with rfl | hu'
  · simpa
  let y := h q x
  let v (d : ℕ) := h (q + d) y
  have he (d : ℕ) (hd : 2 ≤ d) (hd' : d < u) :
      (⟪v d, y⟫_ℂ).re ≤ F d := by
    rw [← w.pair q d]
    exact Chain.pair_energy w.toIsChain (w.commute d hd (by omega) q) x
  have hd (d : ℕ) (hd : d ∈ Ico 2 u) : ‖v d‖ ^ 2 ≤ F d :=
    (norm_sq_apply_le_re_inner_of_le_one (w.nonneg _) (w.le_one _) y).trans
      (he d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2)
  have hc (i j : ℕ) (hi : 2 ≤ i) (hij : i + 2 ≤ j) (hj : j < u) :
      (⟪v i, v j⟫_ℂ).re ≤ F j := by
    have hcomm := w.commute (j - i) (by omega) (by omega) (q + i)
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)] at hcomm
    refine le_trans ?_ (he j (by omega) hj)
    unfold v
    rw [← (nonneg_iff_isPositive.mp (w.nonneg (q + j))).isSymmetric]
    exact re_inner_apply_le_of_le
      (mul_le_left_of_commute (w.nonneg _) (w.le_one _) hcomm.symm) y
  have h1 := prefix_induction v (fun d ↦ F d) hu' hd hc
  have h2 := w.weighted_slack hm hN q
  rw [mul_one] at h2
  rw [sum_congr rfl (show ∀ d ∈ Ico 2 u, h q (h (q + d) x) = v d from fun d hd ↦
    DFunLike.congr_fun (w.commute d (mem_Ico.mp hd).1 (by have := mem_Ico.mp hd; omega) q).eq x)]
  refine le_of_sq_le_sq ((le_add_of_nonneg_right
    (w.pair_nonneg (by omega : 2 ≤ u - 1) (by omega))).trans
      (h1.trans (le_trans ?_ (h2.trans hS)))) hε
  refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hum) fun d hd _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hd
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d)))
    (mul_nonneg zero_le_two (w.pair_nonneg hlo (by omega)))

omit [NeZero N] in
private theorem outside_neighbors {d : ℕ} (hd : 2 ≤ d) (hdN : d + 2 ≤ N) (q : ZMod N) :
    q + d ∉ neighbors q := by
  simp only [neighbors, mem_insert, mem_singleton, not_or]
  have hv := ZMod.val_natCast_of_lt (by omega : d < N)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show (d : ZMod N) = 0 from add_left_cancel (h.trans (add_zero q).symm),
      ZMod.val_zero] at hv
    omega
  · have h1 := eq_sub_iff_add_eq.mp h
    rw [add_assoc, ← Nat.cast_succ] at h1
    have hv' := ZMod.val_natCast_of_lt (by omega : d + 1 < N)
    rw [show ((d + 1 : ℕ) : ZMod N) = 0 from add_left_cancel (h1.trans (add_zero q).symm),
      ZMod.val_zero] at hv'
    omega
  · have h1 : (d : ZMod N) = ((1 : ℕ) : ZMod N) := by
      rw [Nat.cast_one]
      exact add_left_cancel h
    rw [h1, ZMod.val_natCast_of_lt (by omega)] at hv
    omega

/-- The window starting two bonds after an excitation sees only the
correlation with non-neighbors. -/
theorem Dilute.distant_energy (p : Dilute h x ε) (hN : k + 3 ≤ N) (q : ZMod N) :
    (⟪cyclicWindowSum h k (q + 2) (h q x), h q x⟫_ℂ).re ≤ ε ^ 2 := by
  let a (d : ℕ) := q + 2 + d
  have ha : Set.InjOn a ↑(range k) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hv := congrArg ZMod.val (show (i : ZMod N) = j from add_left_cancel he)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have h2 := sum_le_univ_sum_of_nonneg (s := (range k).image a)
    (Chain.distant_nonneg p.toIsChain x q)
  rw [sum_image ha] at h2
  rw [IntervalGap.window_range, LinearMap.sum_apply, sum_inner, Complex.re_sum]
  refine le_trans (sum_le_sum fun d hd ↦ ?_) (h2.trans (p.distant_sum_le q))
  have hd' := mem_range.mp hd
  have hne : a d ∉ neighbors q := by
    simpa only [a, Nat.cast_add, Nat.cast_ofNat, add_assoc] using
      outside_neighbors (by omega : 2 ≤ 2 + d) (by omega : 2 + d + 2 ≤ N) q
  rw [distant, ite_eq_right hne]
  exact Chain.pair_energy p.toIsChain (Chain.distant_commute p.toIsChain hne) x

end ProjectionGeometry.SpinWave
