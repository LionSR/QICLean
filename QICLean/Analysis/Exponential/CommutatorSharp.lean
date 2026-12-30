/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.UnitaryCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp commutator errors on a single qubit

Use two Hermitian reflections. Below total variance one, take
opposite transverse components in one real plane. Above it,
choose the phase of the second component to make the two axes
orthogonal, giving anticommuting unitaries and error two.
-/

public section

open Complex
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Matrix

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

variable {x y a b u r : ℝ} {z : ℂ}

private noncomputable def axisMatrix (a : ℝ) (z : ℂ) : Q :=
  !![(a : ℂ), conj z; z, -(a : ℂ)]

private theorem axis_adjoint (a : ℝ) (z : ℂ) : (axisMatrix a z)ᴴ = axisMatrix a z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisMatrix]

private theorem axis_sq (h : a ^ 2 + z.re ^ 2 + z.im ^ 2 = 1) :
    axisMatrix a z * axisMatrix a z = 1 := by
  have hn : (a : ℂ) ^ 2 + (normSq z : ℂ) = 1 := by
    rw [normSq_apply, ← ofReal_pow, ← ofReal_add]
    exact_mod_cast (by linarith : a ^ 2 + (z.re * z.re + z.im * z.im) = 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisMatrix,
      ← normSq_eq_conj_mul_self, Complex.mul_conj] <;> ring_nf <;> linear_combination hn

private theorem axis_unitary (h : a ^ 2 + z.re ^ 2 + z.im ^ 2 = 1) :
    axisMatrix a z ∈ unitaryGroup (Fin 2) ℂ :=
  mem_unitaryGroup_iff'.mpr (by rw [star_eq_conjTranspose, axis_adjoint, axis_sq h])

private theorem axis_anticommutator (h : a * b + u * z.re = r) :
    axisMatrix a u * axisMatrix b z + axisMatrix b z * axisMatrix a u =
      ((2 : ℂ) * r) • (1 : Q) := by
  have h1 : (2 : ℂ) * r = 2 * (a : ℂ) * b + u * (z + conj z) := by
    rw [← h, Complex.add_conj]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisMatrix, h1] <;> ring

private theorem axes_defect (ha : a ^ 2 + u ^ 2 = 1) (hb : b ^ 2 + z.re ^ 2 + z.im ^ 2 = 1)
    (hc : a * b + u * z.re = r) (hd : r = 0 ∨ z.im = 0) :
    (axisMatrix a u * axisMatrix b z * axisMatrix a u * axisMatrix b z) 0 0 =
      ((2 * r ^ 2 - 1 : ℝ) : ℂ) := by
  let A := axisMatrix a u
  let B := axisMatrix b z
  have hA : A * A = 1 := axis_sq (by simpa using ha)
  have hB : B * B = 1 := axis_sq hb
  have h1 : A * B = ((2 : ℂ) * r) • (1 : Q) - B * A :=
    eq_sub_of_add_eq (axis_anticommutator hc)
  have h2 : A * B * A * B = ((2 : ℂ) * r) • (A * B) - 1 := by
    rw [h1, sub_mul, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_assoc B A A,
      hA, mul_one, hB, ← h1]
  change (A * B * A * B) 0 0 = _
  rw [h2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
  rcases hd with hd | hd
  · simp [hd]
  have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hd]
  have h3 : (A * B) 0 0 = (r : ℂ) := by
    simp [A, B, axisMatrix, ← hc, ← hz]
  rw [h3]
  push_cast
  ring

private noncomputable def pole : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (Pi.single (0 : Fin 2) 1)

private theorem pole_norm : ‖pole‖ = 1 := (PiLp.norm_single _ _ _ _).trans norm_one

private theorem pole_inner (A : Q) : ⟪pole, T A pole⟫_ℂ = A 0 0 := by
  rw [pole, toEuclideanCLM_toLp, mulVec_single_one]
  simp [PiLp.inner_apply, RCLike.inner_apply]

private theorem transverse (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    ∃ z : ℂ, z.re ^ 2 + z.im ^ 2 = y ∧
      a * b + u * z.re = max 0 (a * b - u * √y) ∧
      (max 0 (a * b - u * √y) = 0 ∨ z.im = 0) := by
  rcases le_or_gt (u * √y) (a * b) with h | h
  · refine ⟨-(√y : ℂ), ?_, ?_, .inr (by simp)⟩
    · simp [Real.sq_sqrt hy]
    · rw [max_eq_right (sub_nonneg.mpr h)]
      simp [sub_eq_add_neg]
  have hu' : 0 < u := pos_of_mul_pos_left ((mul_nonneg ha hb).trans_lt h) (Real.sqrt_nonneg _)
  let s := a * b / u
  have hs : s < √y := (div_lt_iff₀ hu').mpr (by rwa [mul_comm _ u])
  have hs₀ : 0 ≤ s := by unfold s; positivity
  have ht : 0 ≤ y - s ^ 2 := sub_nonneg.mpr ((pow_le_pow_left₀ hs₀ hs.le 2).trans_eq
    (Real.sq_sqrt hy))
  rw [max_eq_left (sub_nonpos.mpr h.le)]
  refine ⟨⟨-s, √(y - s ^ 2)⟩, ?_, ?_, .inl rfl⟩
  · dsimp
    rw [neg_sq, Real.sq_sqrt ht]
    ring
  · dsimp [s]
    rw [mul_neg, mul_div_cancel₀ _ hu'.ne', add_neg_cancel]

/-- Every point of the variance envelope is attained by two
Hermitian unitaries on a single qubit. -/
theorem exists_unitaryCommutatorBound (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Ω : EuclideanSpace ℂ (Fin 2)) (U W : Q), ‖Ω‖ = 1 ∧
      U ∈ unitaryGroup (Fin 2) ℂ ∧ W ∈ unitaryGroup (Fin 2) ℂ ∧
      U.IsHermitian ∧ W.IsHermitian ∧ vectorVariance Ω U = x ∧ vectorVariance Ω W = y ∧
      ‖⟪Ω, T (Uᴴ * W * U * Wᴴ) Ω⟫_ℂ - 1‖ = unitaryCommutatorBound x y := by
  let a := √(1 - x)
  let b := √(1 - y)
  let u := √x
  have ha : a ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx.2)
  have hb : b ^ 2 = 1 - y := Real.sq_sqrt (sub_nonneg.mpr hy.2)
  have hu : u ^ 2 = x := Real.sq_sqrt hx.1
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨z, hz, hc, hd⟩ := transverse (u := u) ha₀ hb₀ hy.1
  have h1 : a ^ 2 + u ^ 2 = 1 := by rw [ha, hu, sub_add_cancel]
  have h2 : b ^ 2 + z.re ^ 2 + z.im ^ 2 = 1 := by rw [add_assoc, hz, hb, sub_add_cancel]
  have hU : axisMatrix a u ∈ unitaryGroup (Fin 2) ℂ := axis_unitary (by simpa using h1)
  have hW := axis_unitary h2
  refine ⟨pole, axisMatrix a u, axisMatrix b z, pole_norm, hU, hW, axis_adjoint _ _,
    axis_adjoint _ _, ?_, ?_, ?_⟩
  · rw [vectorVariance_eq_of_mem_unitaryGroup pole_norm hU, pole_inner]
    change 1 - ‖(a : ℂ)‖ ^ 2 = x
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg ha₀, ha, sub_sub_cancel]
  · rw [vectorVariance_eq_of_mem_unitaryGroup pole_norm hW, pole_inner]
    change 1 - ‖(b : ℂ)‖ ^ 2 = y
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hb₀, hb, sub_sub_cancel]
  let t := max 0 (a * b - u * √y)
  have ht : t ≤ 1 := by
    have ha' : a ≤ 1 := by nlinarith [hx.1]
    have hb' : b ≤ 1 := by nlinarith [hy.1]
    exact max_le zero_le_one ((sub_le_self _ (by positivity)).trans
      ((mul_le_of_le_one_left hb₀ ha').trans hb'))
  have ht₀ : 0 ≤ t := le_max_left _ _
  rw [axis_adjoint, axis_adjoint, pole_inner, axes_defect h1 h2 hc hd, ← ofReal_one,
    ← ofReal_sub, norm_real, Real.norm_eq_abs]
  change |2 * t ^ 2 - 1 - 1| = 2 * (1 - t ^ 2)
  rw [abs_of_nonpos (by nlinarith : 2 * t ^ 2 - 1 - 1 ≤ 0)]
  ring

/-- The envelope at equal variances attains the bound for
their sum. -/
theorem unitaryCommutatorBound_self (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitaryCommutatorBound x x = 2 * (1 - (max 0 (1 - 2 * x)) ^ 2) := by
  rw [unitaryCommutatorBound, Real.mul_self_sqrt hx.1, Real.mul_self_sqrt (sub_nonneg.mpr hx.2),
    sub_sub, two_mul x]

/-- No coefficient below four works uniformly, even for a pair
of Hermitian qubit unitaries with equal, arbitrarily small variances. -/
theorem exists_groupCommutator_gt_mul {C ε : ℝ} (hC : C < 4) (hε : 0 < ε) :
    ∃ (Ω : EuclideanSpace ℂ (Fin 2)) (U W : Q), ‖Ω‖ = 1 ∧
      U ∈ unitaryGroup (Fin 2) ℂ ∧ W ∈ unitaryGroup (Fin 2) ℂ ∧
      U.IsHermitian ∧ W.IsHermitian ∧ vectorVariance Ω U = vectorVariance Ω W ∧
      vectorVariance Ω U < ε ∧ C * (vectorVariance Ω U + vectorVariance Ω W) <
        ‖⟪Ω, T (Uᴴ * W * U * Wᴴ) Ω⟫_ℂ - 1‖ := by
  let x := min (ε / 2) (min (1 / 2) ((4 - C) / 8))
  have h0 : 0 < x := by
    unfold x
    exact lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have h1 : x ≤ ε / 2 := min_le_left _ _
  have h2 : x ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : x ≤ (4 - C) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
  obtain ⟨Ω, U, W, hΩ, hU, hW, hu, hw, hxU, hxW, he⟩ := exists_unitaryCommutatorBound hx hx
  refine ⟨Ω, U, W, hΩ, hU, hW, hu, hw, hxU.trans hxW.symm, hxU.trans_lt (by linarith), ?_⟩
  rw [he, hxU, hxW, unitaryCommutatorBound_self hx, max_eq_right (by linarith : 0 ≤ 1 - 2 * x)]
  nlinarith [mul_pos h0 (by linarith : 0 < 4 - 4 * x - C)]

end Matrix
