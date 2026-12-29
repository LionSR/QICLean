/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.Dynamics
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# A finite spin-wave packet

The plane wave on `L + 2` bonds has only two endpoint errors. In its interior,
each bond sees the plane wave times the dispersion `ν = 1 - Re z`. This gives a
lower bound on its energy without assuming independence of the local vectors.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Finset

namespace ProjectionGeometry.SpinWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ ν : ℝ} {z : ℂ} {L : ℕ}

/-- An unnormalized plane wave on `m` consecutive bonds. -/
def packet (v : ℕ → E) (z : ℂ) (m : ℕ) : E :=
  ∑ j ∈ range m, z ^ j • v (j + 1)

private theorem dispersion (hz : ‖z‖ = 1) (hν : 1 - z.re = ν) :
    (ν : ℂ) = 1 - (z + z⁻¹) / 2 := by
  rw [← hν, Complex.inv_eq_conj hz, Complex.add_conj]
  push_cast
  ring

private theorem packet_error (v : ℕ → E) (H : E →ₗ[ℂ] E) (m : ℕ)
    (hz : ‖z‖ = 1) (hν : 1 - z.re = ν)
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hr : ∀ i, ‖H (v (i + 1)) - (v (i + 1) - (1 / 2 : ℂ) • (v i + v (i + 2)))‖ ≤ ρ) :
    ‖H (packet v z m) - (ν : ℂ) • packet v z m‖ ≤ m * ρ + 2 := by
  let r (i : ℕ) := H (v (i + 1)) - (v (i + 1) - (1 / 2 : ℂ) • (v i + v (i + 2)))
  let f (i : ℕ) := z ^ i • (v i - z⁻¹ • v (i + 1))
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hf (i : ℕ) : ‖f i‖ ≤ 2 := by
    rw [show f i = _ from rfl, norm_smul, norm_pow, hz, one_pow, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_inv, hz, inv_one, one_mul]
    linarith only [hv i, hv (i + 1)]
  have he (i : ℕ) : H (z ^ i • v (i + 1)) - (ν : ℂ) • (z ^ i • v (i + 1)) =
      z ^ i • r i + (1 / 2 : ℂ) • (f (i + 1) - f i) := by
    have hi : v (i + 1 + 1) = v (i + 2) := rfl
    unfold f r
    rw [map_smul, dispersion hz hν, hi, pow_succ, mul_smul, smul_sub z,
      smul_inv_smul₀ hz0]
    module
  have hsum : ‖∑ i ∈ range m, z ^ i • r i‖ ≤ m * ρ := by
    have h (i : ℕ) (_hi : i ∈ range m) : ‖z ^ i • r i‖ ≤ ρ := by
      rw [norm_smul, norm_pow, hz, one_pow, one_mul]
      exact hr i
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      norm_sum_le_of_le (range m) (n := fun _ ↦ ρ) h
  rw [packet, map_sum, smul_sum, ← sum_sub_distrib, sum_congr rfl (fun i _ ↦ he i),
    sum_add_distrib, ← smul_sum, sum_range_sub]
  refine (norm_add_le _ _).trans (add_le_add hsum ?_)
  rw [norm_smul]
  norm_num
  linarith only [norm_sub_le (f m) (f 0), hf m, hf 0]

variable {N : ℕ} [NeZero N] {h : ZMod N → E →ₗ[ℂ] E} {x : E} {K : ℕ}

/-- The coefficient with which a bond acts on one plane-wave summand. -/
private def action (i j : ℕ) : ℂ :=
  (if j = i + 1 then 1 else 0) - (if j = i then 1 / 2 else 0) -
    (if j = i + 2 then 1 / 2 else 0)

private theorem action_sum (hz : ‖z‖ = 1) (hν : 1 - z.re = ν) {i : ℕ} (hi : i < L) :
    ∑ j ∈ range (L + 2), z ^ j * action i j = ν * z ^ (i + 1) := by
  simp only [action, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_range,
    ite_eq_left (show i + 1 < L + 2 by omega), ite_eq_left (show i < L + 2 by omega),
    ite_eq_left (show i + 2 < L + 2 by omega)]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [dispersion hz hν, pow_succ, pow_add]
  field_simp
  ring

namespace ApproximateMode

variable (p : ApproximateMode h x K ρ)

include p

private theorem action_error (hK : L + 3 ≤ K) {i j : ℕ} (hi : i < L) (hj : j < L + 2) :
    ‖h ↑(i + 2) (h ↑(j + 1) x) - action i j • h ↑(i + 2) x‖ ≤ ρ := by
  unfold action
  by_cases h1 : j = i + 1
  · subst j
    simp only [ite_true, ite_eq_right (show i + 1 ≠ i by omega),
      ite_eq_right (show i + 1 ≠ i + 2 by omega), sub_zero, one_smul]
    exact p.defect _
  by_cases h0 : j = i
  · subst j
    simp only [ite_eq_right h1, ite_true, ite_eq_right (show i ≠ i + 2 by omega),
      zero_sub, sub_zero, neg_smul, sub_neg_eq_add]
    exact p.neighbor _ _ (.inl (by push_cast; ring))
  by_cases h2 : j = i + 2
  · subst j
    simp only [ite_eq_right h1, ite_eq_right h0, ite_true, sub_zero, zero_sub, neg_smul,
      sub_neg_eq_add]
    exact p.neighbor _ _ (.inr (by push_cast; ring))
  simp only [ite_eq_right h1, ite_eq_right h0, ite_eq_right h2, sub_zero, zero_smul]
  exact p.separated _ _ (by omega) (by omega) (by omega)


private theorem interior (hK : L + 3 ≤ K) (hz : ‖z‖ = 1) (hν : 1 - z.re = ν)
    (hν0 : 0 ≤ ν) (hρ : ρ ≤ 1 / 2) (hL : ((L : ℝ) + 2) * ρ ≤ ν / 4)
    {i : ℕ} (hi : i < L) :
    ν / 4 ≤ ‖h ↑(i + 2) (packet (fun j ↦ h j x) z (L + 2))‖ := by
  let y := h ↑(i + 2) (packet (fun j ↦ h j x) z (L + 2))
  let w := h ↑(i + 2) x
  have hy : ‖y - (ν * z ^ (i + 1) : ℂ) • w‖ ≤ ν / 4 := by
    unfold y packet
    rw [map_sum, ← action_sum hz hν hi, Finset.sum_smul, ← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ ↦ ρ) (fun j hj ↦ ?_)).trans ?_
    · rw [map_smul, mul_smul, ← smul_sub, norm_smul, norm_pow, hz, one_pow, one_mul]
      exact p.action_error hK hi (mem_range.mp hj)
    · simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] using hL
  have hw : 1 / 2 ≤ ‖w‖ := by
    have h1 := p.norm_lower ↑(i + 2)
    have h2 := p.error_nonneg
    unfold w
    nlinarith [norm_nonneg (h ↑(i + 2) x)]
  have hb := norm_le_norm_add_norm_sub y ((ν * z ^ (i + 1) : ℂ) • w)
  rw [norm_smul, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hν0] at hb
  change ν / 4 ≤ ‖y‖
  linarith only [hb, hy, mul_le_mul_of_nonneg_left hw hν0]

/-- A packet at any energy `ν = 1 - Re z` has residual at most `2 + (L+2)ρ`
and energy at least `L (ν/4)²` when the action error is small enough. -/
theorem packet_bounds [FiniteDimensional ℂ E] (hK : L + 3 ≤ K) (hN : K ≤ N)
    (hz : ‖z‖ = 1) (hν : 1 - z.re = ν) (hν0 : 0 ≤ ν) (hρ : ρ ≤ 1 / 2)
    (hL : ((L : ℝ) + 2) * ρ ≤ ν / 4) :
    let y := packet (fun j ↦ h j x) z (L + 2)
    ‖(∑ j, h j) y - (ν : ℂ) • y‖ ≤ ((L : ℝ) + 2) * ρ + 2 ∧
      L * (ν / 4) ^ 2 ≤ (⟪(∑ j, h j) y, y⟫_ℂ).re := by
  intro y
  constructor
  · have hd (i : ℕ) :
        ‖(∑ j, h j) (h ↑(i + 1) x) -
          (h ↑(i + 1) x - (1 / 2 : ℂ) • (h i x + h ↑(i + 2) x))‖ ≤ ρ := by
      simpa only [show i + 2 = i + 1 + 1 from rfl, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] using p.laplacian ↑(i + 1)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      packet_error (fun i ↦ h i x) (∑ j, h j) (L + 2) hz hν (fun i ↦ p.norm_le i) hd
  have hb : (∑ i ∈ Ico 2 (L + 2), h i) ≤ ∑ i, h i := by
    rw [← cyclicWindowSum_full h 0, cyclicWindowSum_eq_sum_range]
    simp only [zero_add]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ p.nonneg _)
    intro i hi
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (LinearMap.re_inner_apply_le_of_le hb y)
  rw [LinearMap.sum_apply, sum_inner, Complex.re_sum, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [show L * (ν / 4) ^ 2 = ∑ _i ∈ range L, (ν / 4) ^ 2 by simp]
  refine sum_le_sum fun i hi ↦ ?_
  rw [add_comm 2 i]
  exact (pow_le_pow_left₀ (by positivity) (p.interior hK hz hν hν0 hρ hL (mem_range.mp hi))
    2).trans (LinearMap.norm_sq_apply_le_re_inner_of_le_one (p.nonneg _) (p.le_one _) y)

end ApproximateMode
end ProjectionGeometry.SpinWave
