/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.CyclicCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Blocking finite-range interactions

Partition a ring of `J * r` bonds into `J` blocks of `r` consecutive terms. If the
original positive contractions commute beyond distance `r`, the *averages* on blocks
are again positive contractions and commute beyond distance one. Only windows
starting at block boundaries need to be checked. For a fixed interaction range the
threshold is inverse quadratic in the window length.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ComplexOrder
open Real Finset LinearMap

namespace ProjectionGeometry

variable {J r : ℕ} [NeZero J]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem aligned_add (a : ZMod J) (d : ℕ) :
    ((a + d).val * r : ZMod (J * r)) = a.val * r + d * r := by
  have h (n : ℕ) : ((n % J : ℕ) : ZMod (J * r)) * r = (n : ZMod (J * r)) * r := by
    have h' := congrArg (fun i : ℕ ↦ ((i * r : ℕ) : ZMod (J * r))) (Nat.mod_add_div' n J)
    rw [add_mul, mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_mul _ (J * r),
      ZMod.natCast_self, mul_zero, add_zero, Nat.cast_mul] at h'
    exact h'
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_add, ZMod.val_natCast, h,
    Nat.cast_add, add_mul, ZMod.val_natCast, h]

/-- Summing consecutive block sums gives the original window of `k * r` terms,
including windows that wrap around the end of the ring. -/
theorem cyclicWindowSum_blocks (h : ZMod (J * r) → E →ₗ[ℂ] E) (k : ℕ) (s : ZMod J) :
    cyclicWindowSum (fun a : ZMod J ↦ cyclicWindowSum h r (a.val * r)) k s =
      cyclicWindowSum h (k * r) (s.val * r) := by
  simp only [cyclicWindowSum_eq_sum_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih]
    simp only [aligned_add, Nat.cast_add, Nat.cast_mul, add_assoc]

private theorem blocks_commute {h : ZMod (J * r) → E →ₗ[ℂ] E}
    (far : ∀ d : ℕ, r < d → d + r < J * r → ∀ i, Commute (h i) (h (i + d)))
    (d : ℕ) (hd : 2 ≤ d) (hJ : d + 2 ≤ J) (s : ZMod J) :
    Commute (cyclicWindowSum h r (s.val * r)) (cyclicWindowSum h r ((s + d).val * r)) := by
  rw [aligned_add, cyclicWindowSum_eq_sum_range, cyclicWindowSum_eq_sum_range]
  refine Commute.sum_left _ _ _ fun i hi ↦ Commute.sum_right _ _ _ fun j hj ↦ ?_
  have hu := Nat.mul_le_mul_right r hd
  have hv := Nat.mul_le_mul_right r hJ
  rw [add_mul] at hv
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have h' : (s.val * r + d * r + j : ZMod (J * r)) = s.val * r + i + ↑(d * r + j - i) := by
    rw [add_assoc, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega), Nat.cast_add,
      Nat.cast_mul]
  rw [h']
  exact far _ (by omega) (by omega) _

variable [NeZero r]

private theorem scale_gap (A : E →ₗ[ℂ] E) (γ : ℝ) (v : E) :
    (γ / r * (⟪((↑((r : ℝ)⁻¹) : ℂ) • A) v, v⟫_ℂ).re ≤
      (⟪((↑((r : ℝ)⁻¹) : ℂ) • A) v, ((↑((r : ℝ)⁻¹) : ℂ) • A) v⟫_ℂ).re) ↔
      γ * (⟪A v, v⟫_ℂ).re ≤ (⟪A v, A v⟫_ℂ).re := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  field_simp

/-- **Finite-range spin-wave criterion.** The terms may fail to commute up to distance
`r`. Testing just the aligned windows of length `k * r` suffices to certify a global
gap whenever their gap exceeds `r * (1 - cos (π / (k + 1)))`. -/
theorem quadraticForm_sum_contractions_of_cyclic_blocks [FiniteDimensional ℂ E] {k : ℕ}
    (h : ZMod (J * r) → E →ₗ[ℂ] E) (hpos : ∀ i, 0 ≤ h i) (hle : ∀ i, h i ≤ 1)
    (hJ : 2 * k ≤ J) (hk : 2 ≤ k)
    (far : ∀ d : ℕ, r < d → d + r < J * r → ∀ i, Commute (h i) (h (i + d)))
    {γ : ℝ} (gap : ∀ (s : ZMod J) v,
      let A := cyclicWindowSum h (k * r) (s.val * r)
      γ * (⟪A v, v⟫_ℂ).re ≤ (⟪A v, A v⟫_ℂ).re) (v : E) :
    ((γ - r * (1 - cos (π / (k + 1)))) / 2) * (⟪(∑ i, h i) v, v⟫_ℂ).re ≤
      (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  let c := (↑((r : ℝ)⁻¹) : ℂ)
  let b (a : ZMod J) := c • cyclicWindowSum h r (a.val * r)
  have hc : 0 ≤ c := by unfold c; positivity
  have bp (a : ZMod J) : 0 ≤ b a :=
    smul_nonneg hc (sum_nonneg fun i _ ↦ hpos _)
  have bl (a : ZMod J) : b a ≤ 1 := by
    refine (smul_le_smul_of_nonneg_left (sum_le_card_nsmul _ _ (1 : E →ₗ[ℂ] E)
      (fun _ _ ↦ hle _)) hc).trans ?_
    rw [card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [c, NeZero.ne r]
  have bf (d : ℕ) (hd : 2 ≤ d) (hdJ : d + 2 ≤ J) (s : ZMod J) :
      Commute (b s) (b (s + d)) :=
    ((blocks_commute far d hd hdJ s).smul_left c).smul_right c
  have bw (n : ℕ) (s : ZMod J) :
      cyclicWindowSum b n s = c • cyclicWindowSum h (n * r) (s.val * r) := by
    rw [← cyclicWindowSum_blocks]
    simp only [cyclicWindowSum, b, smul_sum]
  have bg (s : ZMod J) (x : E) : γ / r * (⟪cyclicWindowSum b k s x, x⟫_ℂ).re ≤
      (⟪cyclicWindowSum b k s x, cyclicWindowSum b k s x⟫_ℂ).re := by
    rw [bw]
    exact (scale_gap (r := r) _ _ _).mpr (gap s x)
  have hu := quadraticForm_sum_contractions_of_cyclic_spin_wave b bp bl hJ hk bf bg v
  rw [← cyclicWindowSum_full b 0, bw, cyclicWindowSum_full] at hu
  refine (scale_gap (r := r) _ _ _).mp ?_
  rw [show (γ - r * (1 - cos (π / (k + 1)))) / 2 / r =
      (γ / r - (1 - cos (π / (k + 1)))) / 2 by field_simp]
  exact hu

end ProjectionGeometry
