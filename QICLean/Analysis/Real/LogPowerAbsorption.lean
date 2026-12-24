/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Positivity

/-!
# Uniform absorption of logarithmic constants

A fixed logarithmic expression is eventually smaller than every positive
multiple of a positive power. This is the scalar step needed when a
constant must be chosen before all gaps, chain lengths and accuracies in
ALVV, arXiv:1602.08828v2, Theorem `t:ais`, lines 1010–1024, and the
algorithmic parameter selection, lines 1797–1805.
-/

@[expose] public section

open Filter

namespace Real

/-- A logarithmic expression is bounded by a prescribed positive multiple
of any positive power at a sufficiently large point, beyond every given
threshold. This follows from the Mathlib logarithm-versus-power limit and
supports the uniform constants in ALVV, arXiv:1602.08828v2,
Theorem `t:ais`, lines 1010–1024, and lines 1797–1805. -/
theorem exists_log_rpow_absorption (a b c M p : ℝ)
    (hb : 0 ≤ b) (hc : 0 < c) (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ M ≤ A ∧ a + b * log (A + 1) ≤ c * A ^ p := by
  have hlog : log =o[atTop] (fun x : ℝ ↦ x ^ p) := isLittleO_log_rpow_atTop hp
  have hconst : (fun _ : ℝ ↦ a + b * log 2) =o[atTop] (fun x : ℝ ↦ x ^ p) := by
    simpa only [Function.comp_def, id_eq] using
      (Asymptotics.isLittleO_const_id_atTop (a + b * log 2)).comp_tendsto
        (tendsto_rpow_atTop hp)
  have hsmall : (fun x : ℝ ↦ a + b * log 2 + b * log x) =o[atTop]
      (fun x : ℝ ↦ x ^ p) := hconst.add (hlog.const_mul_left b)
  obtain ⟨A, hA, hbound⟩ :=
    ((eventually_ge_atTop (max 1 M)).and (hsmall.def hc)).exists
  have hA1 : 1 ≤ A := (le_max_left 1 M).trans hA
  have hAM : M ≤ A := (le_max_right 1 M).trans hA
  have hlogA : log (A + 1) ≤ log 2 + log A := by
    calc
      log (A + 1) ≤ log (2 * A) := log_le_log (by linarith) (by linarith)
      _ = log 2 + log A := log_mul (by norm_num) (by linarith)
  refine ⟨A, hA1, hAM, ?_⟩
  calc
    a + b * log (A + 1) ≤ a + b * (log 2 + log A) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlogA hb) a
    _ = a + b * log 2 + b * log A := by ring
    _ ≤ ‖a + b * log 2 + b * log A‖ := le_abs_self _
    _ ≤ c * ‖A ^ p‖ := hbound
    _ = c * A ^ p := by rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by linarith) _)]

/-- A sufficiently large common constant absorbs the cube of its own
logarithmic expression, uniformly before any subsequent physical data.
This is a scalar auxiliary for the parameter choice in ALVV,
arXiv:1602.08828v2, lines 1797–1805. -/
theorem exists_log_cube_absorption_constant (a b K M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 < K) :
    ∃ A : ℝ, 1 ≤ A ∧ M ≤ A ∧ K * (a + b * log (A + 1)) ^ 3 ≤ A := by
  let c := (1 / K) ^ (1 / 3 : ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨A, hA, hM, hbound⟩ :=
    exists_log_rpow_absorption a b c M (1 / 3) hb hc (by norm_num)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hbase : 0 ≤ a + b * log (A + 1) := by
    have hlog : 0 ≤ log (A + 1) := log_nonneg (by linarith)
    positivity
  have hcubeA : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
    simpa only [Nat.cast_ofNat, one_div] using rpow_inv_natCast_pow hA0 (by decide : 3 ≠ 0)
  have hcubeC : c ^ 3 = 1 / K := by
    dsimp only [c]
    simpa only [Nat.cast_ofNat, one_div] using
      rpow_inv_natCast_pow (by positivity : 0 ≤ 1 / K) (by decide : 3 ≠ 0)
  have hpow := pow_le_pow_left₀ hbase hbound 3
  rw [mul_pow, hcubeA, hcubeC] at hpow
  refine ⟨A, hA, hM, ?_⟩
  have h := mul_le_mul_of_nonneg_left hpow hK.le
  have heq : K * (1 / K * A) = A := by field_simp [hK.ne']
  exact h.trans_eq heq


/-- A positive-slope linear function of `N` cannot eventually be bounded above by a
polylogarithmic expression `C * (1 + log (N + 1)) ^ p`. -/
theorem not_eventually_linear_sub_le_polylog {a b C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (p : ℕ) :
    ¬ ∀ᶠ N : ℕ in atTop, a * (N : ℝ) - b ≤ C * (1 + log ((N : ℝ) + 1)) ^ p := by
  intro hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let K : ℝ := (C + 1) / a
  have hK : 0 < K := by positivity
  let r : ℝ := 1 / ((p + 1 : ℕ) : ℝ)
  obtain ⟨A, hA1, hAM, hbound⟩ := exists_log_rpow_absorption 2 1 ((1 / (2 * K)) ^ r)
    (max (N₀ : ℝ) (max 4 (2 * (|b| + 1) / a))) r zero_le_one (by positivity) (by positivity)
  let N : ℕ := Nat.ceil A
  have hNA : A ≤ (N : ℝ) := Nat.le_ceil A
  have hNN₀ : N₀ ≤ N := by exact_mod_cast (le_max_left _ _).trans (hAM.trans hNA)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hAM.trans hNA)
  have hNb : 2 * (|b| + 1) / a ≤ A :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hAM
  have hNA1 : (N : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hstep : 1 + log ((N : ℝ) + 1) ≤ 2 + 1 * log (A + 1) := by
    have hlog := log_le_log (by linarith) (show (N : ℝ) + 1 ≤ 2 * (A + 1) by linarith)
    rw [log_mul (by norm_num) (by linarith)] at hlog; linarith
  have hlogN : 0 ≤ log ((N : ℝ) + 1) := log_nonneg (by linarith)
  have hpow := pow_le_pow_left₀ (by linarith) (hstep.trans hbound) (p + 1)
  rw [mul_pow, show ((1 / (2 * K)) ^ r) ^ (p + 1) = 1 / (2 * K) by
      simpa [r, one_div] using rpow_inv_natCast_pow (by positivity : 0 ≤ 1 / (2 * K))
        (Nat.succ_ne_zero p),
    show (A ^ r) ^ (p + 1) = A by
      simpa [r, one_div] using rpow_inv_natCast_pow (by linarith : 0 ≤ A)
        (Nat.succ_ne_zero p)] at hpow
  have h1 : a * (N : ℝ) - b ≤ C * (1 + log ((N : ℝ) + 1)) ^ p := hN₀ N hNN₀
  have h2 : C * (1 + log ((N : ℝ) + 1)) ^ p ≤ (a * K) * (1 / (2 * K) * A) := by
    have hCK : C ≤ a * K := by dsimp only [K]; field_simp [ha.ne']; linarith
    exact (mul_le_mul_of_nonneg_right hCK (pow_nonneg (by linarith) p)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ p))
        (by positivity)).trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  have h3 : (a * K) * (1 / (2 * K) * A) = a * A / 2 := by field_simp [hK.ne']
  have h4 : 2 * (|b| + 1) ≤ A * a := (div_le_iff₀ ha).mp hNb
  have hb_le : b ≤ |b| := le_abs_self b
  nlinarith only [ha, hNA, h1, h2, h3, h4, hb_le]

end Real

section LogarithmicEnvelope

/-!
# Uniform logarithmic bounds for sequences

An asymptotic bound by `log (k + 1)` gives a uniform bound by a nonnegative
multiple of `log (k + 2)`. The positive shift includes every initial index,
without imposing a vanishing condition at zero.
-/

open Filter

namespace Asymptotics

/-- If a real sequence is `O(log (k + 1))` at infinity, its absolute value is
bounded at every natural index by `C * log (k + 2)` for some nonnegative `C`.
The finite initial segment is absorbed into the constant, including a possibly
nonzero value at zero. -/
theorem IsBigO.exists_nonneg_abs_le_mul_log_add_two {f : ℕ → ℝ}
    (hf : f =O[atTop] fun k => Real.log ((k : ℝ) + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |f k| ≤ C * Real.log ((k : ℝ) + 2) := by
  have hlog (k : ℕ) : 0 < Real.log ((k : ℝ) + 2) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.log_pos (by linarith)
  have hf' : f =O[atTop] fun k => Real.log ((k : ℝ) + 2) := by
    refine hf.trans_le fun k => ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ (k : ℝ) + 1)),
      abs_of_pos (hlog k)]
    exact Real.log_le_log (by linarith) (by linarith)
  obtain ⟨C, hC, hbound⟩ := bound_of_isBigO_nat_atTop hf'
  refine ⟨C, hC.le, fun k => ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_pos (hlog k)] using hbound (hlog k).ne'

end Asymptotics

end LogarithmicEnvelope
