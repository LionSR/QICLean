/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.Grothendieck.RowColumn
import QICLean.Analysis.Norm.Grothendieck.FourthMoment
import QICLean.Analysis.Norm.Grothendieck.PolarStrip
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Noncommutative Grothendieck inequality for complex matrices

A bilinear form on two matrix algebras bounded by the product of the
operator norms has diagonal sum bounded by twice the product of the
row-column norms. The proof uses finite phase averaging and the
three-lines theorem. The latter turns any uniform bound `K` into
`√(2 K)`. Taking the infimum yields the dimension-free constant `2`.

See G. Pisier, *Grothendieck's theorem for noncommutative C*-algebras*,
and A. Naor, O. Regev, T. Vidick, *Efficient rounding for the
noncommutative Grothendieck inequality*.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

open Complex.HadamardThreeLines

universe u

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ}

private theorem midpoint {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (h₀ : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ a)
    (h₁ : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ b) :
    ‖f (1 / 2)‖ ≤ √(a * b) := by
  have hz : (1 / 2 : ℂ) ∈ verticalClosedStrip 0 1 := by constructor <;> norm_num
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hf.diffContOnCl hB h₀ h₁
  rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  norm_num at h ⊢
  exact h

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
private theorem differentiable_form [Finite n] [Finite m]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ)
    {f : ℂ → Matrix n n ℂ} {g : ℂ → Matrix m m ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ fun z ↦ T (f z) (g z) := by
  classical
  let := Fintype.ofFinite n
  let := Fintype.ofFinite m
  let L : Matrix n n ℂ →L[ℂ] Matrix m m ℂ →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap
  exact (L.differentiable.comp hf).clm_apply hg

private def valid.{w} (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ) : Set ℝ :=
  {K | 0 ≤ K ∧ ∀ (ι : Type w) [Fintype ι] (X : ι → Matrix n n ℂ)
    (Y : ι → Matrix m m ℂ) (c : ℝ), RowColumn X c → RowColumn Y c →
      ‖∑ i, T (X i) (Y i)‖ ≤ c * K}

private theorem crude (hT : ∀ X Y, ‖T X Y‖ ≤ ‖X‖ * ‖Y‖) :
    (Fintype.card n : ℝ) + Fintype.card m ∈ valid.{_, _, u} T := by
  refine ⟨by positivity, ?_⟩
  intro ι _ X Y c hX hY
  refine (norm_sum_le _ _).trans ?_
  rw [mul_add]
  refine le_trans ?_ (add_le_add hX.sum_norm_sq_le hY.sum_norm_sq_le)
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ ↦ (hT _ _).trans ?_
  nlinarith [sq_nonneg (‖X i‖ - ‖Y i‖)]

private theorem valid_inf (hT : ∀ X Y, ‖T X Y‖ ≤ ‖X‖ * ‖Y‖) :
    sInf (valid.{_, _, u} T) ∈ valid.{_, _, u} T := by
  have hne : (valid.{_, _, u} T).Nonempty := ⟨_, crude hT⟩
  refine ⟨le_csInf hne fun K hK ↦ hK.1, ?_⟩
  intro ι _ X Y c hX hY
  rcases hX.nonneg.eq_or_lt with hc | hc
  · subst c
    simpa using (crude hT).2 ι X Y 0 hX hY
  rw [mul_comm, ← div_le_iff₀ hc]
  exact le_csInf hne fun K hK ↦ (div_le_iff₀ hc).mpr
    ((hK.2 ι X Y c hX hY).trans_eq (mul_comm _ _))

private theorem interpolate {K : ℝ} (hT : ∀ X Y, ‖T X Y‖ ≤ ‖X‖ * ‖Y‖)
    (hK : K ∈ valid.{_, _, u} T) {Ω : Type u} [Fintype Ω]
    {X : Ω → Matrix n n ℂ} {Y : Ω → Matrix m m ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hx : (∑ ω, ((X ω)ᴴ * X ω) ^ 2) ≤ d • (1 : Matrix n n ℂ))
    (hx' : (∑ ω, (X ω * (X ω)ᴴ) ^ 2) ≤ d • (1 : Matrix n n ℂ))
    (hy : (∑ ω, ((Y ω)ᴴ * Y ω) ^ 2) ≤ d • (1 : Matrix m m ℂ))
    (hy' : (∑ ω, (Y ω * (Y ω)ᴴ) ^ 2) ≤ d • (1 : Matrix m m ℂ)) :
    ‖∑ ω, T (X ω) (Y ω)‖ ≤ √((Fintype.card Ω : ℝ) * (d * K)) := by
  choose f M hf using fun ω ↦ exists_polar_strip (X ω)
  choose g N hg using fun ω ↦ exists_polar_strip (Y ω)
  let F := fun z ↦ ∑ ω, T (f ω z) (g ω z)
  have hc : F (1 / 2) = ∑ ω, T (X ω) (Y ω) := by
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [(hf ω).2.1, (hg ω).2.1]
  rw [← hc]
  refine midpoint ?_ ?_ (Nat.cast_nonneg _) ?_ ?_
  · exact Differentiable.fun_sum fun ω _ ↦ differentiable_form T (hf ω).1 (hg ω).1
  · refine ⟨∑ ω, M ω * N ω, ?_⟩
    rintro _ ⟨z, ⟨hz₀, hz₁⟩, rfl⟩
    refine (norm_sum_le _ _).trans (sum_le_sum fun ω _ ↦ (hT _ _).trans ?_)
    have hm := (hf ω).2.2.1 z hz₀ hz₁
    exact mul_le_mul hm ((hg ω).2.2.1 z hz₀ hz₁) (norm_nonneg _) ((norm_nonneg _).trans hm)
  · intro z hz
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : Ω, (1 : ℝ)) ?_ (by simp))
    exact sum_le_sum fun ω _ ↦ (hT _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ((hg ω).2.2.2.1 z hz)).trans
        ((hf ω).2.2.2.1 z hz))
  · intro z hz
    refine hK.2 Ω (fun ω ↦ f ω z) (fun ω ↦ g ω z) d ⟨hd, ?_, ?_⟩ ⟨hd, ?_, ?_⟩
    · simp_rw [fun ω ↦ ((hf ω).2.2.2.2 z hz).1]
      exact hx
    · simp_rw [fun ω ↦ ((hf ω).2.2.2.2 z hz).2]
      exact hx'
    · simp_rw [fun ω ↦ ((hg ω).2.2.2.2 z hz).1]
      exact hy
    · simp_rw [fun ω ↦ ((hg ω).2.2.2.2 z hz).2]
      exact hy'

private theorem improve {K : ℝ} (hT : ∀ X Y, ‖T X Y‖ ≤ ‖X‖ * ‖Y‖)
    (hK : K ∈ valid.{_, _, u} T) : √(2 * K) ∈ valid.{_, _, u} T := by
  classical
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro ι _ X Y c hX hY
  let N : ℝ := Fintype.card (ι → Fin 4)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hz := phaseMoments (ι := ι)
  have h := interpolate hT hK (d := N * (2 * c ^ 2)) (by positivity)
    (hz.star.fourth_mul_le hX) (hz.star.fourth_mul_adjoint_le hX)
    (hz.fourth_mul_le hY) (hz.fourth_mul_adjoint_le hY)
  rw [hz.bilinear, norm_mul, Complex.norm_natCast] at h
  have he : N * (N * (2 * c ^ 2) * K) = (N * c) ^ 2 * (2 * K) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hN.le hX.nonneg),
    mul_assoc] at h
  exact le_of_mul_le_mul_left h hN

/-- **Finite-dimensional noncommutative Grothendieck inequality.**
For a bilinear form bounded by one on pairs of contractions, the
diagonal sum over two families with row and column sums of squares
at most `c I` is bounded by `2 c`. No dimension enters the estimate. -/
theorem bilinear_le {ι : Type u} [Fintype ι] (hT : ∀ X Y, ‖T X Y‖ ≤ ‖X‖ * ‖Y‖)
    {X : ι → Matrix n n ℂ} {Y : ι → Matrix m m ℂ} {c : ℝ}
    (hX : RowColumn X c) (hY : RowColumn Y c) :
    ‖∑ i, T (X i) (Y i)‖ ≤ 2 * c := by
  let K := sInf (valid.{_, _, u} T)
  have hK : K ∈ valid.{_, _, u} T := valid_inf hT
  have hle : K ≤ √(2 * K) := csInf_le (show BddBelow (valid.{_, _, u} T) from
    ⟨0, fun _ h ↦ h.1⟩) (improve hT hK)
  have hsq := pow_le_pow_left₀ hK.1 hle 2
  rw [Real.sq_sqrt (mul_nonneg zero_le_two hK.1)] at hsq
  have hk2 : K ≤ 2 := by nlinarith
  rw [mul_comm]
  exact (hK.2 ι X Y c hX hY).trans (mul_le_mul_of_nonneg_left hk2 hX.nonneg)

/-- Scaled form, including the case of a vanishing bilinear form. -/
theorem bilinear_le_mul {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 ≤ ε)
    (hT : ∀ X Y, ‖T X Y‖ ≤ ε * ‖X‖ * ‖Y‖)
    {X : ι → Matrix n n ℂ} {Y : ι → Matrix m m ℂ} {c : ℝ}
    (hX : RowColumn X c) (hY : RowColumn Y c) :
    ‖∑ i, T (X i) (Y i)‖ ≤ 2 * c * ε := by
  rcases hε.eq_or_lt with rfl | hε
  · have h (i : ι) : T (X i) (Y i) = 0 := by simpa using hT (X i) (Y i)
    simp [h]
  have ht : ∀ X Y, ‖(((ε : ℂ)⁻¹ • T) X) Y‖ ≤ ‖X‖ * ‖Y‖ := by
    intro X Y
    simp only [LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε, ← mul_assoc]
    exact hT X Y
  have he := bilinear_le ht hX hY
  simp only [LinearMap.smul_apply, ← Finset.smul_sum, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε] at he
  rw [mul_comm _ ε]
  exact he

end Matrix.Grothendieck
