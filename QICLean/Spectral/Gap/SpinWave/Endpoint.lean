/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.Dilute
public import QICLean.Spectral.Gap.SpinWave.Stability
public import QICLean.Spectral.Gap.SpinWave.CenteredChain
import QICLean.Spectral.Gap.PositiveComparisonGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# What a nearly critical window forces at its endpoints

Sum the approximations to the projection increments. The resulting coefficient
of the first bond is `k`, since it appears only in the largest window. Its
neighbor has coefficient `k + (k-2)`. Multiplication by the first bond kills
the remaining contributions up to the double-occupation error. This forces
`h₀ h₁ x ≈ -h₀ x / 2` and the reflected relation at the other end.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap Finset

namespace ProjectionGeometry.SpinWave

private def endTerms {E : Type*} [Zero E] [Add E] (l i : ℕ) (v w : E) : E :=
  (if i = l then v else 0) + (if l ≤ i + 1 then w else 0)

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {ε μ : ℝ} {k K b l q r : ℕ}

/-- Either endpoint of a window, paired with its inward neighbor. -/
private def IsEnd (k q r : ℕ) : Prop :=
  (q = 0 ∧ r = 1) ∨ (q + 1 = k ∧ r + 2 = k)

omit [NeZero N] in
private theorem Dilute.end_approximation (p : Dilute h x K ε)
    (hb : b = 1 ∨ b = 2) (hk : 2 ≤ k) (hK : k ≤ K) (hkl : b + 2 * l = k) (he : IsEnd k q r)
    (i : ℕ) (hi : i ≤ l) :
    ‖h q (centered h b l (i + 1) x) - endTerms l i (h q x) (h q (h r x))‖ ≤ k * ε := by
  let S := Ico (l - i) (l - i + (b + 2 * i))
  have hq : q ∈ S ↔ i = l := by
    unfold IsEnd at he
    simp only [S, mem_Ico]
    omega
  have hr : r ∈ S ↔ l ≤ i + 1 := by
    unfold IsEnd at he
    simp only [S, mem_Ico]
    omega
  let u (j : ℕ) := (if j = q then h q x else 0) + (if j = r then h q (h r x) else 0)
  have hu : ∑ j ∈ S, u j = endTerms l i (h q x) (h q (h r x)) := by
    simp only [u, endTerms, sum_add_distrib, sum_ite_eq', hq, hr]
  have happ (j : ℕ) (hj : j ∈ S) : ‖h q (h j x) - u j‖ ≤ ε := by
    unfold IsEnd at he
    simp only [S, mem_Ico] at hj
    by_cases hjq : j = q
    · subst j
      simp only [u, ite_true, ite_eq_right (show q ≠ r by omega), add_zero]
      exact p.defect _
    by_cases hjr : j = r
    · subst j
      simpa only [u, ite_eq_right hjq, ite_true, zero_add, sub_self, norm_zero] using p.error_nonneg
    simp only [u, ite_eq_right hjq, ite_eq_right hjr, add_zero, sub_zero]
    exact p.separated _ _ (by omega) (by omega) (by omega)
  rw [centered_eq, LinearMap.sum_apply, map_sum, ← hu, ← sum_sub_distrib]
  refine (norm_sum_le_of_le S (n := fun _ ↦ ε) happ).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) p.error_nonneg
  simp only [S, Nat.card_Ico]
  omega

private theorem sum_endTerms (hb : b = 1 ∨ b = 2) (hk : 2 ≤ k)
    (hkl : b + 2 * l = k) (v w : E) :
    ∑ i ∈ Finset.range (l + 1), (((b + 2 * i : ℕ) : ℂ)) • endTerms l i v w =
      (k : ℂ) • v + (2 * k - 2 : ℂ) • w := by
  rw [sum_range_succ, hkl]
  cases l with
  | zero =>
    have h : k = 2 := by omega
    simp [h, endTerms]
    module
  | succ l =>
    rw [sum_range_succ]
    have hz : ∀ i ∈ range l, (((b + 2 * i : ℕ) : ℂ)) • endTerms (l + 1) i v w = 0 := by
      intro i hi
      have hi' := mem_range.mp hi
      simp [endTerms, show i ≠ l + 1 by omega, show ¬l + 1 ≤ i + 1 by omega]
    rw [sum_eq_zero hz, zero_add, ← hkl]
    simp only [endTerms, ite_true, Nat.le_add_right, Nat.le_refl, Nat.left_eq_add, Nat.one_ne_zero,
      ite_false, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    module

variable [FiniteDimensional ℂ E] {F : ZMod N → ℝ}

private theorem end_control (w : CenteredEstimate (centered h b l) (∑ j, h j) l x
    (fun i ↦ ((b + 2 * i : ℕ) : ℝ)) 1 μ)
    (p : Dilute h x K ε) (hb : b = 1 ∨ b = 2) (hk : 2 ≤ k) (hK : k ≤ K)
    (hkl : b + 2 * l = k) (he : IsEnd k q r)
    (hx : (∑ j, h j) x = (μ : ℂ) • x)
    (hY : ∀ i ≤ l, CenteredEstimate.surplus (centered h b l) x
      (fun i ↦ ((b + 2 * i : ℕ) : ℝ)) 1 μ i ≤ ε ^ 2) :
    ‖h q x + (2 : ℂ) • h q (h r x)‖ ≤ (k : ℝ) ^ 2 * (k + 1) * ε := by
  let A := centered h b l
  let u (i : ℕ) := endTerms l i (h q x) (h q (h r x))
  have hε := p.error_nonneg
  have hA : h q ≤ A (l + 1) := by
    unfold A
    rw [centered_eq]
    refine single_le_sum (f := fun j : ℕ ↦ h j) (fun _ _ ↦ p.nonneg _) ?_
    unfold IsEnd at he
    rw [mem_Ico]
    omega
  have hP : h q (excited (A (l + 1)) x) = h q x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply mem_ker.mp
    apply (nonneg_iff_isPositive.mp (p.nonneg q)).ker_le_of_le hA
    rw [mem_ker, map_sub, excited_mul, sub_self]
  have hS (i : ℕ) (hi : i ∈ Finset.range (l + 1)) :
      ‖h q (shell A x i) - ((b + 2 * i : ℕ) : ℂ) • u i‖ ≤ k * (k + 1 : ℝ) * ε := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have h1 := (norm_apply_le_of_le_one (p.nonneg q) (p.le_one q) _).trans
      (w.shell_error hx hε i hi' (hY i hi'))
    rw [map_sub, map_smul, Complex.ofReal_natCast] at h1
    have h2 := p.end_approximation hb hk hK hkl he i hi'
    have hm : (((b + 2 * i : ℕ) : ℝ)) ≤ k := by exact_mod_cast (show b + 2 * i ≤ k by omega)
    let c := ((b + 2 * i : ℕ) : ℂ)
    have ht := dist_triangle (h q (shell A x i)) (c • h q (A (i + 1) x)) (c • u i)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      show ‖c‖ = ((b + 2 * i : ℕ) : ℝ) by exact Complex.norm_natCast _] at ht
    refine ht.trans ((add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hm hε,
        mul_le_mul_of_nonneg_right hm (show 0 ≤ (k : ℝ) * ε by positivity)]
  have hsum := norm_sum_le_of_le (Finset.range (l + 1)) (n := fun _ ↦ k * (k + 1 : ℝ) * ε) hS
  rw [sum_sub_distrib, ← map_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have htel : ∑ i ∈ Finset.range (l + 1), shell A x i = excited (A (l + 1)) x := by
    unfold shell
    rw [sum_range_sub (fun i ↦ excited (A i) x), show excited (A 0) x = 0 from w.excited_zero x,
      sub_zero]
  unfold u at hsum
  rw [htel, hP, sum_endTerms hb hk hkl,
    show h q x - ((k : ℂ) • h q x + (2 * k - 2 : ℂ) • h q (h r x)) =
        -((↑((k : ℝ) - 1) : ℂ) • (h q x + (2 : ℂ) • h q (h r x))) by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      module,
    norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hsum
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_of_nonneg (by linarith)] at hsum
  have hcnt : ((l + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
  have hn := mul_le_mul_of_nonneg_right hcnt (show 0 ≤ (k : ℝ) * (k + 1) * ε by positivity)
  refine (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ (k : ℝ) - 1 by linarith)).trans ?_
  exact hsum.trans (hn.trans_eq (by ring))

/-- The endpoint relations, and suppression of separated pairs out to distance
`K - 1`. The window gap is only required at the chosen origin. -/
theorem Moments.endpoint (w : Moments h x 1 μ F) (hk : 2 ≤ k) (hK : k ≤ K)
    (hN : 2 * K ≤ N) (hμ : 0 ≤ μ) {η : ℝ} (hη : μ ≤ η) (hε : 0 ≤ ε)
    (hsmall : 8 * η ≤ threshold k)
    (herr : 6 * k * (k + 1 : ℝ) ^ 4 * η ≤ threshold k ^ 2 * ε ^ 2)
    (gap : ∀ y, (threshold k - η) * (⟪cyclicWindowSum h k 0 y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k 0 y, cyclicWindowSum h k 0 y⟫_ℂ).re) :
    Dilute h x K ε ∧ ∀ q r : ℕ, (q = 0 ∧ r = 1) ∨ (q + 1 = k ∧ r + 2 = k) →
      ‖h q x + (2 : ℂ) • h q (h r x)‖ ≤ (k : ℝ) ^ 2 * (k + 1) * ε := by
  obtain ⟨b, l, hb, rfl⟩ : ∃ b l : ℕ, (b = 1 ∨ b = 2) ∧ k = b + 2 * l :=
    ⟨k - 2 * ((k - 1) / 2), (k - 1) / 2, by omega, by omega⟩
  have pc := w.centeredEstimate hb hk (by omega : 2 * (b + 2 * l) ≤ N)
  have hY := pc.surplus_bound hk rfl hμ w.eigen hη hsmall herr (by
    simpa only [centered, Nat.sub_self, Nat.cast_zero] using gap)
  have hp : Dilute h x K ε := by
    refine w.dilute hk hK hN hε ?_
    have hu := (pc.surplus_le_of_square w.eigen l le_rfl).trans (hY l le_rfl)
    simpa only [centered, Nat.sub_self, Nat.cast_zero, mul_one] using hu
  exact ⟨hp, fun _ _ he ↦ end_control pc hp hb hk hK rfl he w.eigen hY⟩

end ProjectionGeometry.SpinWave
