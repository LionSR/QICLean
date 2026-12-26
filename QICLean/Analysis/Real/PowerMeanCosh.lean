/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Power means of a random variable of mean one

A random variable with values in \([m,M]\), \(m>0\), and mean one has
\(\mathbb E\,X^s\ge1/\cosh(\tfrac14\log(M/m))\) for every \(s\in[0,1]\). The proof bounds the
concave function \(x\mapsto x^s\) from below by its chord and uses one inequality for hyperbolic
functions. This is the commuting case of the bound conjectured by Reeb, Kastoryano and Wolf,
arXiv:1102.5170, in the remark after Proposition 20.
-/

@[expose] public section

/-- For \(a,b\ge0\) and real \(t\),
\(2\sinh((a+b)/4)\le e^{ta}\sinh(b/2)+e^{-tb}\sinh(a/2)\). -/
theorem Real.two_mul_sinh_quarter_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    2 * sinh ((a + b) / 4) ≤ sinh (b / 2) * exp (t * a) + sinh (a / 2) * exp (-(t * b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hh
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  set κ := (a ^ 2 + b ^ 2) / (a + b)
  have hκ : (a + b) * κ = a ^ 2 + b ^ 2 := mul_div_cancel₀ _ hh.ne'
  have hκ' : (a + b) / 2 ≤ κ := by
    rw [le_div_iff₀ hh]
    nlinarith [sq_nonneg (a - b)]
  have key (u : ℝ) : (a + b) * exp (κ * u) ≤
      b * exp (b * u) * exp (t * a) + a * exp (a * u) * exp (-(t * b)) := by
    have h₁ := add_one_le_exp (b * u + t * a - κ * u)
    have h₂ := add_one_le_exp (a * u + -(t * b) - κ * u)
    have e₁ : exp (b * u) * exp (t * a) = exp (κ * u) * exp (b * u + t * a - κ * u) := by
      rw [← exp_add, ← exp_add]; ring_nf
    have e₂ : exp (a * u) * exp (-(t * b)) =
        exp (κ * u) * exp (a * u + -(t * b) - κ * u) := by
      rw [← exp_add, ← exp_add]; ring_nf
    rw [mul_assoc, mul_assoc, e₁, e₂]
    have h := add_le_add (mul_le_mul_of_nonneg_left h₁ hb) (mul_le_mul_of_nonneg_left h₂ ha)
    have hs : b * (b * u + t * a - κ * u + 1) + a * (a * u + -(t * b) - κ * u + 1) = a + b := by
      linear_combination -u * hκ
    rw [hs] at h
    nlinarith [mul_le_mul_of_nonneg_left h (exp_pos (κ * u)).le]
  let G : ℝ → ℝ := fun u ↦ sinh (b * u) * exp (t * a) + sinh (a * u) * exp (-(t * b)) -
    2 * sinh ((a + b) / 2 * u)
  have hG (u : ℝ) : HasDerivAt G (b * cosh (b * u) * exp (t * a) +
      a * cosh (a * u) * exp (-(t * b)) - (a + b) * cosh ((a + b) / 2 * u)) u := by
    have h (c : ℝ) : HasDerivAt (fun u ↦ sinh (c * u)) (cosh (c * u) * c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).sinh
    refine ((((h b).mul_const _).add ((h a).mul_const _)).sub
      ((h ((a + b) / 2)).const_mul 2)).congr_deriv ?_
    ring
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun u ↦ (hG u).differentiableAt) fun u ↦ by
    rw [(hG u).deriv]
    have hc : cosh ((a + b) / 2 * u) ≤ cosh (κ * u) := by
      rw [cosh_le_cosh, abs_mul, abs_mul, abs_of_pos (half_pos hh),
        abs_of_pos ((half_pos hh).trans_le hκ')]
      exact mul_le_mul_of_nonneg_right hκ' (abs_nonneg u)
    have h₁ := key u
    have h₂ := key (-u)
    have hc' := mul_le_mul_of_nonneg_left hc hh.le
    simp only [cosh_eq, mul_neg] at hc' h₁ h₂ ⊢
    nlinarith
  have h := hmono (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simp only [G, mul_zero, sinh_zero, zero_mul, add_zero, sub_zero] at h
  rw [show b * (1 / 2) = b / 2 by ring, show a * (1 / 2) = a / 2 by ring,
    show (a + b) / 2 * (1 / 2) = (a + b) / 4 by ring] at h
  linarith

/-- A probability distribution on \([m,M]\) of mean one has
\(\sum_iq_ix_i^s\ge1/\cosh(\tfrac14\log(M/m))\) for every \(s\in[0,1]\). -/
theorem Real.one_le_cosh_mul_sum_mul_rpow {ι : Type*} [Fintype ι] {q x : ι → ℝ} {m M s : ℝ}
    (hm : 0 < m) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hx : ∀ i, x i ∈ Set.Icc m M)
    (hqx : ∑ i, q i * x i = 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ cosh (log (M / m) / 4) * ∑ i, q i * x i ^ s := by
  have hm1 : m ≤ 1 := by
    rw [← hqx, ← mul_one m, ← hq1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hq i, (hx i).1]
  have hM1 : 1 ≤ M := by
    rw [← hqx, ← mul_one M, ← hq1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hq i, (hx i).2]
  have hM : 0 < M := zero_lt_one.trans_le hM1
  rcases (hm1.trans hM1).eq_or_lt with heq | hlt
  · have hx1 i : x i = 1 := by
      have := hx i
      rw [← heq] at this hM1
      linarith [this.1, this.2]
    simp [← heq, hx1, hq1, hm.ne']
  have hchord i : (M - x i) * m ^ s + (x i - m) * M ^ s ≤ (M - m) * x i ^ s := by
    have hd : 0 < M - m := sub_pos.2 hlt
    have h := (Real.concaveOn_rpow hs.1 hs.2).2 (Set.mem_Ici.2 hm.le) (Set.mem_Ici.2 hM.le)
      (div_nonneg (sub_nonneg.2 (hx i).2) hd.le) (div_nonneg (sub_nonneg.2 (hx i).1) hd.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    have e : (M - x i) / (M - m) * m + (x i - m) / (M - m) * M = x i := by field_simp; ring
    rw [e] at h
    calc _ = (M - m) * ((M - x i) / (M - m) * m ^ s + (x i - m) / (M - m) * M ^ s) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hd.le
  have hsum : (M - 1) * m ^ s + (1 - m) * M ^ s ≤ (M - m) * ∑ i, q i * x i ^ s := by
    calc _ = ∑ i, q i * ((M - x i) * m ^ s + (x i - m) * M ^ s) := by
          have e i : q i * ((M - x i) * m ^ s + (x i - m) * M ^ s) =
              q i * (M * m ^ s - m * M ^ s) + q i * x i * (M ^ s - m ^ s) := by ring
          simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, hqx]
          ring
      _ ≤ ∑ i, q i * ((M - m) * x i ^ s) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hchord i) (hq i)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  set a := log M
  set b := -log m
  have ha : 0 ≤ a := log_nonneg hM1
  have hb : 0 ≤ b := neg_nonneg.2 (log_nonpos hm.le hm1)
  have eM : M = exp a := (exp_log hM).symm
  have em : m = exp (-b) := by rw [neg_neg, exp_log hm]
  have hlog : log (M / m) = a + b := by rw [log_div hM.ne' hm.ne', sub_eq_add_neg]
  have hkey := two_mul_sinh_quarter_add_le ha hb (s - 1 / 2)
  have hD : 0 < exp ((a - b) / 2) := exp_pos _
  have e₁ : M - m = 4 * exp ((a - b) / 2) * sinh ((a + b) / 4) * cosh ((a + b) / 4) := by
    have h : sinh ((a + b) / 2) = 2 * sinh ((a + b) / 4) * cosh ((a + b) / 4) := by
      rw [← sinh_two_mul]; ring_nf
    have : M - m = 2 * exp ((a - b) / 2) * sinh ((a + b) / 2) := by
      rw [eM, em, sinh_eq]
      have h₁ : exp a = exp ((a - b) / 2) * exp ((a + b) / 2) := by rw [← exp_add]; ring_nf
      have h₂ : exp (-b) = exp ((a - b) / 2) * exp (-((a + b) / 2)) := by
        rw [← exp_add]; ring_nf
      rw [h₁, h₂]; ring
    rw [this, h]; ring
  have e₂ : (M - 1) * m ^ s + (1 - m) * M ^ s = 2 * exp ((a - b) / 2) *
      (sinh (b / 2) * exp ((s - 1 / 2) * a) + sinh (a / 2) * exp (-((s - 1 / 2) * b))) := by
    rw [eM, em, ← exp_mul, ← exp_mul, sinh_eq, sinh_eq]
    simp only [sub_mul, mul_add, mul_sub, div_mul_eq_mul_div, mul_div_assoc', one_mul,
      ← exp_add, mul_assoc]
    ring_nf
  rw [e₁, e₂] at hsum
  have hsinh : 0 < sinh ((a + b) / 4) := by
    rw [sinh_pos_iff, ← hlog]
    exact div_pos (log_pos ((one_lt_div hm).2 hlt)) four_pos
  rw [hlog]
  have h := (mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 * exp ((a - b) / 2))).trans hsum
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * exp ((a - b) / 2) * sinh ((a + b) / 4))
  linarith
