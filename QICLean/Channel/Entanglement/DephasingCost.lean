/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.CoherenceNumber
public import QICLean.Channel.Entanglement.BipartiteCopies
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exact cost of dephased coherence and maximally correlated pairs

A power d^r bounds the coherence number or Schmidt number of
an inhomogeneous product exactly when it bounds the product
of the one-letter row sums. The overhead is strictly below
one d-dimensional letter, independent of the block length.
In particular this closes the regularized cost gap in the
qubit bounds of Yue and Chitambar, arXiv:1808.10516, Eq. (19).
-/

@[expose] public section

noncomputable section

namespace Matrix.Dephasing

open Finset Filter QuantumInfo
open scoped Matrix ComplexOrder Topology

variable {n d r k : ℕ} {p : ℝ} {a : Fin n → ℝ}

/-- Lexicographic order is unnecessary. Both parties identify
their word spaces with the same register of size d^n. -/
def words (d n : ℕ) : Fin (d ^ n) ≃ (Fin n → Fin d) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).symm

/-- The normalized, inhomogeneous product of dephased letters. -/
def state (d : ℕ) (a : Fin n → ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  of fun x y ↦ ((((d : ℝ) ^ n)⁻¹ * product d a x y : ℝ) : ℂ)

/-- Maximally correlated dephased pairs, numbered in common
local bases. -/
def pairs (d : ℕ) (a : Fin n → ℝ) :
    Matrix (Fin (d ^ n) × Fin (d ^ n)) (Fin (d ^ n) × Fin (d ^ n)) ℂ :=
  let e := (words d n).prodCongr (words d n)
  (correlated (state d a)).submatrix e e

/-- A single normalized dephased pair in the ordinary letter basis. -/
def pair (d : ℕ) (p : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  correlated (of fun x y ↦ (((d : ℝ)⁻¹ * letter d p x y : ℝ) : ℂ))

/-- For equal parameters these are the usual bipartite tensor
powers with all copies collected at each party. -/
theorem copies (d n : ℕ) (p : ℝ) :
    correlated (state d (fun _ : Fin n ↦ p)) = bipartiteCopies n (pair d p) := by
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [bipartiteCopies_apply]
  simp only [pair, correlated, state, product, of_apply, Fintype.prod_ite_zero,
    forall_and, ← funext_iff, ← Complex.ofReal_prod, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, inv_pow]

theorem budget_ge_one (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ budget d a :=
  one_le_prod₀ (fun i _ ↦ weight_ge_one hd (ha i).1)

theorem state_trace (hd : 1 < d) (a : Fin n → ℝ) : (state d a).trace = 1 := by
  have h : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [trace, diag_apply, state, product, letter, of_apply, ite_true, prod_const_one,
    mul_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    mul_inv_cancel₀ (pow_ne_zero _ h)]

theorem pairs_trace (hd : 1 < d) (a : Fin n → ℝ) : (pairs d a).trace = 1 := by
  let e := (words d n).prodCongr (words d n)
  exact (e.sum_comp (fun x ↦ correlated (state d a) x x)).trans
    ((trace_correlated _).trans (state_trace hd a))

theorem state_sum (hd : 1 < d) (a : Fin n → ℝ) :
    (∑ x, ∑ y, state d a x y).re = budget d a := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [Complex.re_sum, state, of_apply, Complex.ofReal_re, ← Finset.mul_sum,
    row_sum, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ h)]

theorem coherence_lower (hd : 1 < d) (h : HasCoherenceNumberLE k (state d a)) :
    budget d a ≤ k := by
  simpa only [state_sum hd, state_trace hd, Complex.one_re, mul_one] using h.sum_le

/-- Exact finite budget test for coherence. -/
theorem coherence_iff (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    HasCoherenceNumberLE (d ^ r) (state d a) ↔ budget d a ≤ (d : ℝ) ^ r := by
  constructor
  · intro h
    simpa only [Nat.cast_pow] using coherence_lower hd h
  intro h
  exact ((cliques_iff hd ha r).mpr h).coherence (by positivity)

/-- Exact finite budget test for entanglement. -/
theorem schmidt_iff (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    HasSchmidtNumberLE (d ^ r) (pairs d a) ↔ budget d a ≤ (d : ℝ) ^ r :=
  (correlated_iff (words d n) _ _).trans (coherence_iff hd ha r)

theorem schmidt_lower (hd : 1 < d) (h : HasSchmidtNumberLE k (pairs d a)) :
    budget d a ≤ k :=
  coherence_lower hd ((correlated_iff (words d n) _ _).mp h)

theorem pairs_posSemidef (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    (pairs d a).PosSemidef := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (budget d a)
    (show 1 < (d : ℝ) by exact_mod_cast hd)
  exact ((schmidt_iff hd ha r).mpr hr.le).posSemidef


/-- Passing to the next integral power introduces a factor
strictly smaller than d, uniformly in the product length. -/
theorem cost_bounds {S : Set ℕ} {T : ℝ} (hd : 1 < d) (ht : 1 ≤ T)
    (hl : ∀ k ∈ S, T ≤ (k : ℝ))
    (hu : ∀ r : ℕ, T ≤ (d : ℝ) ^ r → d ^ r ∈ S) :
    T ≤ ((sInf S : ℕ) : ℝ) ∧ ((sInf S : ℕ) : ℝ) < d * T := by
  classical
  have dd : 1 < (d : ℝ) := by exact_mod_cast hd
  have he : ∃ r : ℕ, T ≤ (d : ℝ) ^ r := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt T dd
    exact ⟨r, hr.le⟩
  let r := Nat.find he
  have hr := hu r (Nat.find_spec he)
  refine ⟨hl _ (Nat.sInf_mem ⟨_, hr⟩), (Nat.cast_le.mpr (Nat.sInf_le hr)).trans_lt ?_⟩
  rw [Nat.cast_pow]
  cases h : r with
  | zero =>
    rw [pow_zero]
    exact dd.trans_le (le_mul_of_one_le_right (by positivity) ht)
  | succ m =>
    have hm := Nat.find_min he (show m < r by omega)
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left (lt_of_not_ge hm) (by positivity)

/-- The finite-block gap for arbitrary integer dimensions is
less than a single d-dimensional unit. -/
theorem schmidt_bounds (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    let K := sInf {k | HasSchmidtNumberLE k (pairs d a)}
    budget d a ≤ (K : ℝ) ∧ (K : ℝ) < d * budget d a :=
  cost_bounds (S := {k | HasSchmidtNumberLE k (pairs d a)}) hd (budget_ge_one hd ha)
    (fun _ h ↦ schmidt_lower hd h)
    (fun r ↦ (schmidt_iff hd ha r).mpr)

/-- A multiplicative overhead independent of n disappears after taking
logarithms per copy. -/
theorem rate_of_bounds {K : ℕ → ℕ} {w : ℝ} (hd : 1 < d) (hw : 0 < w)
    (h : ∀ n, w ^ n ≤ (K n : ℝ) ∧ (K n : ℝ) < d * w ^ n) :
    Tendsto (fun n ↦ Real.logb 2 (K n) / n) atTop (𝓝 (Real.logb 2 w)) := by
  have dd : 1 < (d : ℝ) := by exact_mod_cast hd
  have hzero : Tendsto (fun n : ℕ ↦ Real.logb 2 d / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup := hzero.add (tendsto_const_nhds (x := Real.logb 2 w))
  rw [zero_add] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (pow_pos hw n) (h n).1
    rw [Real.logb_pow] at hh
    exact (le_div_iff₀' (by positivity : 0 < (n : ℝ))).mpr hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    ((pow_pos hw n).trans_le (h n).1) (h n).2.le
  rw [Real.logb_mul (by positivity) (pow_ne_zero _ hw.ne'), Real.logb_pow] at hh
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (n : ℝ))).trans_eq ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

/-- The regularized zero-error entanglement cost of dephased
pairs, in bits. -/
theorem schmidt_rate (hd : 1 < d) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.logb 2
      (sInf {k | HasSchmidtNumberLE k (pairs d (fun _ : Fin n ↦ p))} : ℕ) / n)
      atTop (𝓝 (Real.logb 2 (weight d p))) := by
  refine rate_of_bounds
    (K := fun n ↦ sInf {k | HasSchmidtNumberLE k (pairs d (fun _ : Fin n ↦ p))})
    hd (zero_lt_one.trans_le (weight_ge_one hd hp.1)) fun n ↦ ?_
  simpa only [budget, prod_const, card_univ, Fintype.card_fin] using
    schmidt_bounds hd (a := fun _ : Fin n ↦ p) (fun _ ↦ hp)

/-- The regularized zero-error coherence cost of dephased
letters, in bits. -/
theorem coherence_rate (hd : 1 < d) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.logb 2
      (sInf {k | HasCoherenceNumberLE k (state d (fun _ : Fin n ↦ p))} : ℕ) / n)
      atTop (𝓝 (Real.logb 2 (weight d p))) := by
  simpa only [pairs, correlated_iff] using schmidt_rate hd hp

end Matrix.Dephasing
