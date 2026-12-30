/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Dilute
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Tactic.Linarith

/-!
# The Gram matrix of bond excitations

Real Fourier modes of the cycle Laplacian lift to vectors on the spin chain.
The Gram form of these vectors is close to that of the Laplacian. The error
is a row sum of distant correlations, with no factor of the chain length.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap Finset

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε ρ ν : ℝ} {F : ZMod N → ℝ}

open ZModCyclicSums

/-- A row bound for a real quadratic sum. The two directed costs need not agree. -/
theorem quadratic_sum_le_of_pair {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (K q : ι → ι → ℝ) {B : ℝ}
    (hp : ∀ i j, 2 * (a i * a j * K i j) ≤ a i ^ 2 * q i j + a j ^ 2 * q j i)
    (hq : ∀ i, ∑ j, q i j ≤ B) :
    ∑ i, ∑ j, a i * a j * K i j ≤ B * ∑ i, a i ^ 2 := by
  have hb : ∑ i, ∑ j, a i ^ 2 * q i j ≤ B * ∑ i, a i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hq i) (sq_nonneg _)
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hp i j
  simp only [← mul_sum, sum_add_distrib] at h
  rw [sum_comm (f := fun i j ↦ a j ^ 2 * q j i)] at h
  simp only [← mul_sum] at hb h
  linarith

/-- A real linear combination of excitations. -/
def wave {ι : Type*} [Fintype ι] (a : ι → ℝ) (v : ι → E) : E :=
  ∑ i, (a i : ℂ) • v i

theorem wave_norm_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) (v : ι → E) :
    ‖wave a v‖ ^ 2 = ∑ i, ∑ j, a i * a j * (⟪v i, v j⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, wave, sum_inner]
  simp only [inner_sum, Complex.re_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, mul_assoc, mul_left_comm]

/-- Real eigenmode of the cycle Laplacian divided by two. -/
structure CycleMode (a : ZMod N → ℝ) (ν : ℝ) : Prop where
  pos : 0 < ∑ i, a i ^ 2
  equation : ∀ i, a (i - 1) + a (i + 1) = 2 * (1 - ν) * a i

variable {a : ZMod N → ℝ}

/-- Both orientations together count each edge twice. -/
theorem CycleMode.difference_sq (p : CycleMode a ν) :
    (∑ i, (a (i + 1) - a i) ^ 2) + (∑ i, (a (i - 1) - a i) ^ 2) =
      4 * ν * ∑ i, a i ^ 2 := by
  have h := sum_congr (s₁ := univ) rfl fun i _ ↦ show
      (a (i + 1) - a i) ^ 2 + (a (i - 1) - a i) ^ 2 =
        a (i + 1) ^ 2 + a (i - 1) ^ 2 + (4 * ν - 2) * a i ^ 2 by
          linarith only [congrArg (fun b ↦ b * a i) (p.equation i)]
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_comp_addRight (fun i ↦ a i ^ 2) (1 : ZMod N),
    show ∑ i, a (i - 1) ^ 2 = ∑ i, a i ^ 2 by
      simpa only [sub_eq_add_neg] using sum_comp_addRight (fun i ↦ a i ^ 2) (-1 : ZMod N)] at h
  linarith

/-- A small distant row controls either sign of the quadratic form. -/
private theorem Dilute.distant_bound [FiniteDimensional ℂ E] (p : Dilute h x ρ)
    (a : ZMod N → ℝ) :
    |∑ i, ∑ j, a i * a j * distant h x i j| ≤ ρ ^ 2 * ∑ i, a i ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _).trans ?_)
  have ha := quadratic_sum_le_of_pair (fun i ↦ |a i|) (distant h x) (distant h x)
    (fun i j ↦ by
      rw [distant_symm h x j i]
      linarith only [mul_nonneg (sq_nonneg (|a i| - |a j|))
        (Chain.distant_nonneg p.toIsChain x i j)])
    p.distant_sum_le
  simpa only [abs_mul, abs_of_nonneg (Chain.distant_nonneg p.toIsChain x _ _), sq_abs] using ha

/-- The intensity of a real mode differs from its free spin-wave value by a
quadratic error, uniformly down to zero frequency. -/
theorem Moments.wave_mass [FiniteDimensional ℂ E] (w : Moments h x 1 μ F)
    (p : Dilute h x ρ) (hN : 3 ≤ N) (hμ : 0 ≤ μ)
    (m : CycleMode a ν) (hν : ν ∈ Set.Icc (0 : ℝ) 2) :
    |‖wave a (fun i ↦ h i x)‖ ^ 2 - ν * ∑ i, a i ^ 2| ≤
      (4 * ρ ^ 2 + μ) * ∑ i, a i ^ 2 := by
  have h0 : 1 - ρ ^ 2 ≤ F 0 := by
    have hz := p.norm_lower 0
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex] at hz
    simpa only [← w.pair 0 0, add_zero] using hz
  have ht : 0 ≤ μ - F 0 - 2 * F 1 ∧ μ - F 0 - 2 * F 1 ≤ ρ ^ 2 := by
    rw [← w.distant_sum hN 0]
    exact ⟨sum_nonneg fun j _ ↦ Chain.distant_nonneg p.toIsChain x 0 j, p.distant_sum_le 0⟩
  have h1 : |ν * (F 0 - 1)| ≤ 2 * ρ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hν.1]
    exact mul_le_mul hν.2 (abs_le.mpr (by constructor <;> linarith [w.diagonal_le]))
      (abs_nonneg _) zero_le_two
  have h2 : |(1 - ν) * (F 0 + 2 * F 1)| ≤ ρ ^ 2 + μ := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
    · exact abs_le.mpr ⟨by linarith [hν.2], by linarith [hν.1]⟩
    · exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg ρ]⟩
  have hc : |F 0 + 2 * (1 - ν) * F 1 - ν| ≤ 3 * ρ ^ 2 + μ := by
    rw [show F 0 + 2 * (1 - ν) * F 1 - ν =
      ν * (F 0 - 1) + (1 - ν) * (F 0 + 2 * F 1) by ring]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have he (i : ZMod N) :
      ∑ j, a i * a j * (⟪h i x, h j x⟫_ℂ).re =
        (F 0 + 2 * (1 - ν) * F 1) * a i ^ 2 + ∑ j, a i * a j * distant h x i j := by
    simp only [mul_assoc, ← mul_sum]
    rw [w.split_pair hN a i, m.equation]
    ring
  rw [wave_norm_sq]
  simp only [he, sum_add_distrib, ← mul_sum]
  rw [add_sub_right_comm, ← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos m.pos]
  linarith only [p.distant_bound a, mul_le_mul_of_nonneg_right hc m.pos.le]

end ProjectionGeometry.SpinWave
