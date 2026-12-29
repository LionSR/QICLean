/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalGrowth
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Convexity of the second moment of a moving window

Write `F r` for the sum over all shifts of the squared norm of a length-`r` window
applied to a vector. Its second difference at `r` is twice the total correlation of
terms separated by `r`. Between lengths `1` and `N - 1` those second differences are
nonnegative. The endpoint at `N - 1` is known from the complementary single term.
The chord between the endpoints therefore gives a bound even for windows that occupy
more than half the ring.
-/

@[expose] public section

open LinearMap
open scoped InnerProductSpace ComplexOrder

namespace ProjectionGeometry.IntervalGap

private theorem le_chord {G : ℕ → ℝ} {a m n : ℕ} (hn : a ≤ n) (hm : n ≤ m)
    (hc : ∀ k, a ≤ k → k + 2 ≤ m → 2 * G (k + 1) ≤ G k + G (k + 2))
    (he : G m ≤ G a) : G n ≤ G a := by
  have hinc (k : ℕ) (hk : a ≤ k) (hk' : k + 1 ≤ m) (h : G a < G k) :
      G k < G (k + 1) := by
    induction k, hk using Nat.le_induction with
    | base => exact (lt_irrefl _ h).elim
    | succ k hk ih =>
      have h₁ : G k < G (k + 1) := by
        rcases le_or_gt (G k) (G a) with hle | hgt
        · exact hle.trans_lt h
        · exact ih (by omega) hgt
      linarith only [h₁, hc k hk hk']
  by_contra! h
  have hu (r : ℕ) (hr : n ≤ r) (hr' : r ≤ m) : G a < G r := by
    induction r, hr using Nat.le_induction with
    | base => exact h
    | succ r hr ih =>
      have hi := ih (by omega)
      exact hi.trans (hinc r (by omega) hr' hi)
  exact he.not_gt (hu m hm le_rfl)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ} [NeZero N]
  {h : ZMod N → E →ₗ[ℂ] E} {v : E} {lam : ℝ}

theorem norm_sum_sq (hv : (∑ i, h i) v = (lam : ℂ) • v) :
    ‖(∑ i, h i) v‖ ^ 2 = lam * form (∑ i, h i) v v := by
  calc
    _ = (⟪(∑ i, h i) v, (lam : ℂ) • v⟫_ℂ).re := by
      rw [← hv, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    _ = _ := by rw [inner_smul_right]; simp [form]

private theorem norm_sq_rectangle {x z : E} (hxz : 0 ≤ (⟪x, z⟫_ℂ).re) (y : E) :
    ‖x + y‖ ^ 2 + ‖y + z‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖x + y + z‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ) (x + y), norm_add_sq (𝕜 := ℂ) x, norm_add_sq (𝕜 := ℂ) y,
    inner_add_left, map_add, RCLike.re_to_complex, RCLike.re_to_complex,
    RCLike.re_to_complex]
  linarith only [hxz]

private theorem nonneg_pair [FiniteDimensional ℂ E] {p q : E →ₗ[ℂ] E}
    (hp : p.IsPositive) (hq : q.IsPositive) (hc : Commute p q) (v : E) :
    0 ≤ (⟪p v, q v⟫_ℂ).re := by
  let := FiniteDimensional.completeSpace ℂ E
  have hpc := (isPositive_toContinuousLinearMap_iff p).mpr hp
  have hqc := (isPositive_toContinuousLinearMap_iff q).mpr hq
  have hpq : Commute (toContinuousLinearMap p) (toContinuousLinearMap q) :=
    ContinuousLinearMap.ext (fun x ↦ LinearMap.congr_fun hc.eq x)
  have hm := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Commute.mul_nonneg hpc.nonneg hqc.nonneg hpq)
  rw [hp.isSymmetric]
  exact hm.re_inner_nonneg_right v

/-- Second moment of the length-`r` Hamiltonians in a fixed vector. -/
noncomputable def windowMoment (h : ZMod N → E →ₗ[ℂ] E) (v : E) (r : ℕ) : ℝ :=
  ∑ s, ‖cyclicWindowSum h r s v‖ ^ 2

theorem windowMoment_shift (h : ZMod N → E →ₗ[ℂ] E) (v : E) (r : ℕ) (d : ZMod N) :
    ∑ s, ‖cyclicWindowSum h r (s + d) v‖ ^ 2 = windowMoment h v r :=
  ZModCyclicSums.sum_comp_addRight (fun s ↦ ‖cyclicWindowSum h r s v‖ ^ 2) d

/-- Complementing a window changes its second moment by a known multiple of the
global second moment. -/
theorem windowMoment_complement (h : ZMod N → E →ₗ[ℂ] E) (v : E) {r : ℕ} (hr : r ≤ N) :
    windowMoment h v (N - r) =
      windowMoment h v r + ((N : ℝ) - 2 * r) * ‖(∑ i, h i) v‖ ^ 2 := by
  have he (s : ZMod N) : cyclicWindowSum h (N - r) (s + r) v =
      (∑ i, h i) v - cyclicWindowSum h r s v := by
    have ht := window_add h r (N - r) s
    rw [Nat.add_sub_of_le hr, window_full] at ht
    rw [ht, LinearMap.add_apply, add_sub_cancel_left]
  have hs : (∑ s, cyclicWindowSum h r s v) = r • (∑ i, h i) v := by
    simp only [cyclicWindowSum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    simp only [ZModCyclicSums.sum_comp_addRight (fun i ↦ h i v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
  rw [← windowMoment_shift h v (N - r) r, windowMoment]
  simp only [he, norm_sub_sq (𝕜 := ℂ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← map_sum, ← inner_sum, hs, inner_smul_right_eq_smul,
    map_nsmul, inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ, ZMod.card]
  simp only [nsmul_eq_mul]
  ring

namespace IsChain

variable (hc : IsChain h)
include hc

omit [NeZero N] in
theorem norm_sq_le_form (i : ZMod N) (v : E) : ‖h i v‖ ^ 2 ≤ form (h i) v v := by
  have ht := (hc.positive i).re_inner_nonneg_left (v - h i v)
  have hh := hc.bounded i (h i v)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, (hc.positive i).isSymmetric
    (h i v) v, map_sub, map_sub, map_sub, inner_self_eq_norm_sq] at ht
  simp only [RCLike.re_to_complex] at ht
  unfold form at hh ⊢
  linarith only [ht, hh]

variable [FiniteDimensional ℂ E]

/-- Convexity in the interval length, away from nearest neighbors. -/
theorem windowMoment_convex (v : E) {r : ℕ} (hr : 1 ≤ r) (hN : r + 3 ≤ N) :
    2 * windowMoment h v (r + 1) ≤ windowMoment h v r + windowMoment h v (r + 2) := by
  have he (s : ZMod N) : ‖cyclicWindowSum h (r + 1) s v‖ ^ 2 +
      ‖cyclicWindowSum h (r + 1) (s + 1) v‖ ^ 2 ≤
      ‖cyclicWindowSum h r (s + 1) v‖ ^ 2 + ‖cyclicWindowSum h (r + 2) s v‖ ^ 2 := by
    have hh := hc.commute (r + 1) (by omega) (by omega) s
    rw [Nat.cast_add, Nat.cast_one, add_comm (r : ZMod N), ← add_assoc] at hh
    have hleft : cyclicWindowSum h (r + 1) s = h s + cyclicWindowSum h r (s + 1) := by
      rw [Nat.add_comm, window_add, window_one, Nat.cast_one]
    rw [hleft, window_add h r 1, window_one, window_enlarge]
    simp only [LinearMap.add_apply]
    exact norm_sq_rectangle (nonneg_pair (hc.positive _) (hc.positive _) hh v) _
  have hh := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ he s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, windowMoment_shift, windowMoment_shift] at hh
  rw [two_mul]
  exact hh

/-- After subtracting a linear function of length, the second moment is symmetric
under complementation and convex away from the empty and full windows. -/
theorem windowMoment_compare (v : E) {k r : ℕ} (hk : 1 ≤ k) (hr : k ≤ r) (hN : k + r ≤ N) :
    windowMoment h v r - r * ‖(∑ i, h i) v‖ ^ 2 ≤
      windowMoment h v k - k * ‖(∑ i, h i) v‖ ^ 2 := by
  let G (j : ℕ) := windowMoment h v j - j * ‖(∑ i, h i) v‖ ^ 2
  have hlast : G (N - k) ≤ G k := by
    unfold G
    rw [windowMoment_complement h v (by omega : k ≤ N), Nat.cast_sub (by omega : k ≤ N)]
    linarith
  refine le_chord hr (by omega) ?_ hlast
  intro j hj hj'
  unfold G
  push_cast
  linarith only [hc.windowMoment_convex v (r := j) (by omega) (by omega)]

/-- The chord between lengths `1` and `N - 1` bounds every intermediate moment. -/
theorem windowMoment_le (v : E) {r : ℕ} (hr : 1 ≤ r) (hN : r < N) :
    windowMoment h v r ≤ form (∑ i, h i) v v + ((r : ℝ) - 1) * ‖(∑ i, h i) v‖ ^ 2 := by
  have h₁ : windowMoment h v 1 ≤ form (∑ i, h i) v v := by
    rw [← form_sum]
    simp only [windowMoment, window_one]
    exact Finset.sum_le_sum fun _ _ ↦ hc.norm_sq_le_form _ _
  have hbound := hc.windowMoment_compare v le_rfl hr (by omega)
  rw [Nat.cast_one] at hbound
  linarith only [hbound, h₁]

/-- The unweighted finite-size estimate, including windows longer than half the ring. -/
theorem unweighted_bound {m : ℕ} {γ : ℝ}
    (hv : (∑ i, h i) v = (lam : ℂ) • v) (he : 0 < form (∑ i, h i) v v)
    (hm : 1 ≤ m) (hm' : m < N) (hγ : 0 ≤ γ)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    m * γ ≤ 1 + (m - 1 : ℝ) * lam := by
  have hi (s : ZMod N) : γ * form (cyclicWindowSum h m s) v v ≤
      ‖cyclicWindowSum h m s v‖ ^ 2 := by
    have hw := hc.window_pos m s
    refine (hw.quadraticForm_sq_ge_of_forall_hasEigenvalue hγ
      (hw.forall_hasEigenvalue_iff_re_inner.mpr ?_) v).trans_eq
      (inner_self_eq_norm_sq (𝕜 := ℂ) _)
    exact fun x hx ↦ (hg s x hx).trans_eq (inner_re_symm (𝕜 := ℂ) _ _)
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hi s
  rw [← Finset.mul_sum, form_windows] at hlow
  have hup := hc.windowMoment_le v hm hm'
  rw [norm_sum_sq hv] at hup
  apply le_of_mul_le_mul_right _ he
  linarith only [hlow.trans hup]

end IsChain
end ProjectionGeometry.IntervalGap
