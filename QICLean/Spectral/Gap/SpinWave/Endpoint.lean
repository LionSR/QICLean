/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Prefix
public import QICLean.Spectral.Gap.SpinWave.Stability
public import QICLean.Spectral.Gap.SpinWave.CenteredChain
import QICLean.Spectral.Gap.PositiveComparisonGap
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# What two nearly critical intervals force at their common boundary

Take a good pair of centered intervals of lengths `m` and `m-2`. Multiplying
their projection increments by the leftmost bond of the longer interval
leaves coefficients `m` and `2m-2` on that bond and its inward neighbor.
The entire smaller interior is controlled at once by a translated window
gap. The resulting error is independent of the length.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap Finset Real

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {h : ZMod N → E →ₗ[ℂ] E} {x : E} {ε μ η : ℝ} {F : ZMod N → ℝ}
  {k b l m u : ℕ}

private theorem Dilute.interior (p : Dilute h x ε) (hk : 2 ≤ k) (hN : k + 3 ≤ N)
    (hu : u ≤ k) (q : ZMod N) (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k (q + 2) y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k (q + 2) y, cyclicWindowSum h k (q + 2) y⟫_ℂ).re) :
    ‖h q (excited (cyclicWindowSum h u (q + 2)) x)‖ ≤ (k + 1 : ℝ) * ε := by
  let A := cyclicWindowSum h u (q + 2)
  let B := cyclicWindowSum h k (q + 2)
  have ha : 0 ≤ A := sum_nonneg fun _ _ ↦ p.nonneg _
  have hab : A ≤ B := by
    unfold A B
    rw [IntervalGap.window_range, IntervalGap.window_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hu) (fun _ _ _ ↦ p.nonneg _)
  have hc : Commute (h q) A := by
    unfold A
    rw [IntervalGap.window_range]
    refine Commute.sum_right _ _ _ fun i hi ↦ ?_
    have := mem_range.mp hi
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc] using
      p.commute (2 + i) (by omega) (by omega) q
  have hp := commute_excited_of_commute (nonneg_iff_isPositive.mp (p.nonneg _)).isSymmetric hc
  rw [show h q (excited A x) = excited A (h q x) from DFunLike.congr_fun hp.eq x]
  refine (excited_norm_mono ha hab _).trans ?_
  have hb := nonneg_iff_isPositive.mp (ha.trans hab)
  have hz := hb.forall_hasEigenvalue_iff_re_inner.mp
    (hb.forall_hasEigenvalue_of_quadraticForm_sq_ge gap) _
      (excited_mem (ha.trans hab) le_rfl (h q x))
  rw [← hb.isSymmetric, excited_mul, hb.isSymmetric, excited_mul, ← hb.isSymmetric] at hz
  have h1 : (intervalGapThreshold k - η) * ‖excited B (h q x)‖ ^ 2 ≤ ε ^ 2 :=
    hz.trans (p.distant_energy hN q)
  have hn : (3 : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
  have hg : 1 ≤ (k + 1 : ℝ) ^ 2 * (intervalGapThreshold k - η) := by
    let t := π / (2 * ((k : ℝ) + 1))
    have ht : ((k : ℝ) + 1) * t = π / 2 := by unfold t; field_simp
    have h := sin_half_step_lower hn ht
    have h2 : intervalGapThreshold k = 2 * sin t ^ 2 := threshold_eq ht
    rw [h2] at hsmall ⊢
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h 2,
      mul_le_mul_of_nonneg_left hsmall (sq_nonneg ((k : ℝ) + 1))]
  have hε := p.error_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg ‖excited B (h q x)‖),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg ((k : ℝ) + 1))]

private theorem Moments.ends (w : Moments h x 1 μ F) (p : Dilute h x ε)
    (hm : 2 ≤ m) (hN : 2 * m ≤ N) (q : ZMod N)
    (hS : 1 + (m - 1 : ℝ) * μ - ‖cyclicWindowSum h m q x‖ ^ 2 ≤ ε ^ 2) :
    ‖h q (cyclicWindowSum h m q x) - (h q x + h q (h (q + 1) x))‖ ≤ 2 * ε ∧
    (3 ≤ m → ‖h q (cyclicWindowSum h (m - 2) (q + 1) x) - h q (h (q + 1) x)‖ ≤ ε) := by
  let v (d : ℕ) := h q (h (q + d) x)
  have hv (u : ℕ) (hu : 2 ≤ u) (hum : u ≤ m) : ‖∑ i ∈ Ico 2 u, v i‖ ≤ ε :=
    w.distant_prefix hm hN hu hum q p.error_nonneg hS
  constructor
  · have he : h q (cyclicWindowSum h m q x) = ∑ i ∈ range m, v i := by
      rw [IntervalGap.window_range, LinearMap.sum_apply, map_sum]
    rw [he, ← sum_range_add_sum_Ico v hm, sum_range_succ, sum_range_one]
    have h0 : v 0 = h q (h q x) := by simp [v]
    have h1 : v 1 = h q (h (q + 1) x) := by simp [v]
    rw [h0, h1, show h q (h q x) + h q (h (q + 1) x) + (∑ i ∈ Ico 2 m, v i) -
        (h q x + h q (h (q + 1) x)) = (h q (h q x) - h q x) + ∑ i ∈ Ico 2 m, v i by abel]
    exact (norm_add_le _ _).trans ((add_le_add (p.defect _) (hv m hm le_rfl)).trans_eq
      (two_mul _).symm)
  intro hm'
  have he : h q (cyclicWindowSum h (m - 2) (q + 1) x) = ∑ i ∈ Ico 1 (m - 1), v i := by
    rw [IntervalGap.window_range, LinearMap.sum_apply, map_sum, sum_Ico_eq_sum_range,
      show m - 1 - 1 = m - 2 by omega]
    simp only [v, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [he, sum_eq_sum_Ico_succ_bot (by omega), show v 1 = h q (h (q + 1) x) by simp [v],
    add_sub_cancel_left]
  exact hv _ (by omega) (by omega)

omit [FiniteDimensional ℂ E] in
private theorem combine_ends (a b U V W : E) (hm : 2 ≤ m) (hs : a = U + V + W)
    (hu : ‖U - (m : ℂ) • (a + b)‖ ≤ 3 * m * ε)
    (hv : ‖V - (m - 2 : ℂ) • b‖ ≤ 2 * (m - 2 : ℝ) * ε)
    (hw : ‖W‖ ≤ (2 * m - 3 : ℝ) * ε) :
    ‖a + (2 : ℂ) • b‖ ≤ 7 * ε := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h : (U - (m : ℂ) • (a + b)) + (V - (m - 2 : ℂ) • b) + W =
      -((↑((m : ℝ) - 1) : ℂ) • (a + (2 : ℂ) • b)) := by
    rw [hs, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
    module
  have hn := (norm_add_le _ W).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hu hv)) hw)
  rw [h, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hn
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) - 1 by linarith)
  linarith only [hn]

private theorem Dilute.transfer (p : Dilute h x ε) (q : ZMod N) {v z y : E} {c : ℝ}
    (hv : ‖v - (m : ℂ) • z‖ ≤ (m : ℝ) * ε) (hz : ‖h q z - y‖ ≤ c) :
    ‖h q v - (m : ℂ) • y‖ ≤ (m : ℝ) * (ε + c) := by
  have h1 := (norm_apply_le_of_le_one (p.nonneg q) (p.le_one q) _).trans hv
  rw [map_sub, map_smul] at h1
  have ht := dist_triangle (h q v) ((m : ℂ) • h q z) ((m : ℂ) • y)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_natCast] at ht
  rw [mul_add]
  exact ht.trans (add_le_add h1 (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)))

/-- Two adjacent good lengths suffice to recover an approximate nearest-neighbor
identity at some bond. The error depends only on the relative deficit. -/
theorem Moments.endpoint (w : Moments h x 1 μ F) (hk : 2 ≤ k)
    (hN : 2 * k ≤ N) (hμ : 0 ≤ μ) (hη : μ ≤ η) (hε : 0 ≤ ε)
    (hsmall : 8 * η ≤ intervalGapThreshold k) (herr : 65536 * η ≤ intervalGapThreshold k * ε ^ 2)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re) :
    Dilute h x ε ∧ ∃ q, ‖h q x + (2 : ℂ) • h q (h (q + 1) x)‖ ≤ 7 * ε := by
  obtain ⟨b, l, hb, hkl⟩ : ∃ b l : ℕ, (b = 1 ∨ b = 2) ∧ k = b + 2 * l :=
    ⟨k - 2 * ((k - 1) / 2), (k - 1) / 2, by omega, by omega⟩
  let A := centered h b l
  let r (j : ℕ) := ((b + 2 * j : ℕ) : ℝ)
  have pc : CenteredEstimate A (∑ j, h j) l x r 1 μ :=
    w.centeredEstimate hb (by omega) (by omega)
  have hsum := pc.surplus_bound hk (by rw [hkl]) hμ w.eigen hη hsmall herr (by
    simpa only [hkl, A, centered, Nat.sub_self, Nat.cast_zero] using gap 0)
  have hp (j : ℕ) (hj : j ≤ l) : 0 ≤ CenteredEstimate.surplus A x r 1 μ j :=
    (sub_nonneg.mpr (pc.second j hj)).trans (pc.surplus_le_of_square w.eigen j hj)
  obtain ⟨i, hi, hbig, hY⟩ := CenteredEstimate.good_pair hb hk hkl hp hsum
  let m := b + 2 * i
  let q := ((l - i : ℕ) : ZMod N)
  have hm : 2 ≤ m := by unfold m; omega
  have hNm : 2 * m ≤ N := by unfold m; omega
  have hS : 1 + (m - 1 : ℝ) * μ - ‖cyclicWindowSum h m q x‖ ^ 2 ≤ ε ^ 2 := by
    simpa only [mul_one, r, m, q, A, centered] using (pc.surplus_le_of_square w.eigen i hi).trans
      (hY i le_rfl (by omega))
  have p := w.dilute hm hNm hε hS
  obtain ⟨houter, hnext⟩ := w.ends p hm hNm q hS
  have hs (j : ℕ) (hj : j ≤ i) (hij : i ≤ j + 1) :
      ‖shell A x j - ((b + 2 * j : ℕ) : ℂ) • A (j + 1) x‖ ≤ ((b + 2 * j : ℕ) : ℝ) * ε := by
    simpa only [r, Complex.ofReal_natCast] using pc.shell_error w.eigen hε j
      (hj.trans hi) (hY j hj hij)
  let P (j : ℕ) := h q (excited (A j) x)
  refine ⟨p, q, combine_ends (m := m) _ _ (h q (shell A x i)) (P i - P (i - 1))
    (P (i - 1)) hm ?_ ?_ ?_ ?_⟩
  · have hA : h q ≤ A (i + 1) := by
      unfold A
      rw [centered_eq]
      refine single_le_sum (f := fun j : ℕ ↦ h j) (fun _ _ ↦ p.nonneg _) ?_
      exact mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [add_assoc, sub_add_cancel, shell, map_sub]
    unfold P
    rw [sub_add_cancel]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply mem_ker.mp
    apply (nonneg_iff_isPositive.mp (p.nonneg q)).ker_le_of_le hA
    rw [mem_ker, map_sub, excited_mul, sub_self]
  · exact (p.transfer q (hs i le_rfl (by omega)) houter).trans_eq (by unfold m; ring)
  · cases i with
    | zero =>
      have h2 : m = 2 := by unfold m; omega
      norm_num [h2]
    | succ j =>
      have h3 : 3 ≤ m := by unfold m; omega
      have h1 := hnext h3
      rw [show cyclicWindowSum h (m - 2) (q + 1) = A (j + 1) by
        unfold A
        rw [centered, show m - 2 = b + 2 * j by unfold m; omega]
        unfold q
        rw [← Nat.cast_succ, show (l - (j + 1)).succ = l - j by omega]] at h1
      have ht := p.transfer q (hs j (by omega) le_rfl) h1
      rw [shell, map_sub] at ht
      change ‖P (j + 1) - P j - _‖ ≤ _ at ht
      have hm2 : m = (b + 2 * j) + 2 := by unfold m; omega
      rw [show (m : ℂ) - 2 = ((b + 2 * j : ℕ) : ℂ) by rw [hm2, Nat.cast_add, Nat.cast_ofNat,
        add_sub_cancel_right], show (m : ℝ) - 2 = ((b + 2 * j : ℕ) : ℝ) by
          rw [hm2, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right], Nat.add_sub_cancel]
      exact ht.trans_eq (by ring)
  · by_cases hi' : i ≤ 1
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [P, show i - 1 = 0 by omega, pc.excited_zero, map_zero, norm_zero]
      exact mul_nonneg (by linarith) hε
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
    · have h1 := p.interior hk (by omega) (by omega : b + 2 * j ≤ k) q hsmall (gap _)
      rw [show q + 2 = ((l - j : ℕ) : ZMod N) by
        unfold q
        rw [← Nat.cast_ofNat (R := ZMod N) (n := 2), ← Nat.cast_add,
          show (l - (j + 1 + 1)) + 2 = l - j by omega]] at h1
      have hlen : (k : ℝ) + 1 ≤ 2 * m - 3 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (by unfold m; omega : k + 1 + 3 ≤ 2 * m)
      exact h1.trans (mul_le_mul_of_nonneg_right hlen hε)

end ProjectionGeometry.SpinWave
