/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QICLean.Init.Irreducible

/-!
# Nonnegative functions of polynomial growth

A real function on `[1, ∞)` has polynomial growth if it is nonnegative and at most `C ℓ^k`. These
functions are closed under sums, products, nonnegative real powers and rounding up. With
`ℓ = 1 + log(N/ε)` they are the quantities `polylog(N/ε)` of complexity estimates.

## Main results

* `HasPolynomialGrowth.add`, `HasPolynomialGrowth.mul`, `HasPolynomialGrowth.rpow`,
  `HasPolynomialGrowth.natCeil` — closure properties.
* `HasPolynomialGrowth.exists_order` — an order `P(ℓ)` of polynomial growth at which the error
  `a(ℓ) (2 + P (P + 1)) 2^{-P}` is at most `e^{-ℓ}`.
-/

@[expose] public section

open scoped Nat

/-- A nonnegative function on `[1, ∞)` bounded by `C ℓ^k`. -/
def HasPolynomialGrowth (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ ℓ, 1 ≤ ℓ → 0 ≤ f ℓ ∧ f ℓ ≤ C * ℓ ^ k

namespace HasPolynomialGrowth

variable {f g : ℝ → ℝ}

theorem nonneg (hf : HasPolynomialGrowth f) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : 0 ≤ f ℓ :=
  let ⟨_, _, h⟩ := hf
  (h ℓ hℓ).1

/-- The constant of the bound can be taken positive. -/
theorem exists_pos (hf : HasPolynomialGrowth f) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ℓ, 1 ≤ ℓ → f ℓ ≤ C * ℓ ^ k := by
  obtain ⟨C, k, h⟩ := hf
  refine ⟨max C 1, k, by positivity, fun ℓ hℓ ↦ (h ℓ hℓ).2.trans ?_⟩
  gcongr
  exact le_max_left _ _

theorem mono (hg : HasPolynomialGrowth g) (h0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ f ℓ)
    (h : ∀ ℓ, 1 ≤ ℓ → f ℓ ≤ g ℓ) : HasPolynomialGrowth f :=
  let ⟨C, k, hC⟩ := hg
  ⟨C, k, fun ℓ hℓ ↦ ⟨h0 ℓ hℓ, (h ℓ hℓ).trans (hC ℓ hℓ).2⟩⟩

theorem const {c : ℝ} (hc : 0 ≤ c) : HasPolynomialGrowth fun _ ↦ c :=
  ⟨c, 0, fun ℓ _ ↦ ⟨hc, by simp⟩⟩

theorem id : HasPolynomialGrowth fun ℓ ↦ ℓ :=
  ⟨1, 1, fun ℓ hℓ ↦ ⟨by linarith, by simp⟩⟩

theorem add (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth fun ℓ ↦ f ℓ + g ℓ := by
  obtain ⟨C, k, hC, h⟩ := hf.exists_pos
  obtain ⟨C', k', hC', h'⟩ := hg.exists_pos
  refine ⟨C + C', max k k', fun ℓ hℓ ↦ ⟨add_nonneg (hf.nonneg hℓ) (hg.nonneg hℓ), ?_⟩⟩
  have h1 : ℓ ^ k ≤ ℓ ^ max k k' := pow_le_pow_right₀ hℓ (le_max_left _ _)
  have h2 : ℓ ^ k' ≤ ℓ ^ max k k' := pow_le_pow_right₀ hℓ (le_max_right _ _)
  rw [add_mul]
  exact add_le_add ((h ℓ hℓ).trans (by gcongr)) ((h' ℓ hℓ).trans (by gcongr))

theorem mul (hf : HasPolynomialGrowth f) (hg : HasPolynomialGrowth g) :
    HasPolynomialGrowth fun ℓ ↦ f ℓ * g ℓ := by
  obtain ⟨C, k, hC, h⟩ := hf.exists_pos
  obtain ⟨C', k', hC', h'⟩ := hg.exists_pos
  refine ⟨C * C', k + k', fun ℓ hℓ ↦ ⟨mul_nonneg (hf.nonneg hℓ) (hg.nonneg hℓ), ?_⟩⟩
  calc f ℓ * g ℓ ≤ (C * ℓ ^ k) * (C' * ℓ ^ k') :=
        mul_le_mul (h ℓ hℓ) (h' ℓ hℓ) (hg.nonneg hℓ) (by positivity)
    _ = _ := by ring

theorem pow (hf : HasPolynomialGrowth f) : (n : ℕ) → HasPolynomialGrowth fun ℓ ↦ f ℓ ^ n
  | 0 => by simpa using const zero_le_one
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

theorem rpow (hf : HasPolynomialGrowth f) {a : ℝ} (ha : 0 ≤ a) :
    HasPolynomialGrowth fun ℓ ↦ f ℓ ^ a := by
  obtain ⟨C, k, hC, h⟩ := hf.exists_pos
  refine ⟨C ^ a, ⌈k * a⌉₊, fun ℓ hℓ ↦ ⟨Real.rpow_nonneg (hf.nonneg hℓ) _, ?_⟩⟩
  have hℓ0 : 0 ≤ ℓ := by linarith
  calc f ℓ ^ a ≤ (C * ℓ ^ k) ^ a := Real.rpow_le_rpow (hf.nonneg hℓ) (h ℓ hℓ) ha
    _ = C ^ a * ℓ ^ (k * a) := by
        rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hℓ0]
    _ ≤ C ^ a * ℓ ^ ((⌈k * a⌉₊ : ℕ) : ℝ) := by gcongr; exacts [Nat.le_ceil _]
    _ = _ := by rw [Real.rpow_natCast]

theorem natCeil (hf : HasPolynomialGrowth f) : HasPolynomialGrowth fun ℓ ↦ (⌈f ℓ⌉₊ : ℝ) :=
  (hf.add (const zero_le_one)).mono (fun _ _ ↦ Nat.cast_nonneg _)
    fun _ hℓ ↦ (Nat.ceil_lt_add_one (hf.nonneg hℓ)).le

/-- **The order of the approximation.** For `a(ℓ)` of polynomial growth there is an order `P(ℓ)` of
polynomial growth with `a (2 + P (P + 1)) 2^{-P} ≤ e^{-ℓ}`. -/
theorem exists_order (hf : HasPolynomialGrowth f) : ∃ P : ℝ → ℕ,
    HasPolynomialGrowth (fun ℓ ↦ (P ℓ : ℝ)) ∧ ∀ ℓ, 1 ≤ ℓ → 1 ≤ P ℓ ∧
      f ℓ * (2 + P ℓ * (P ℓ + 1)) * (1 / 2) ^ P ℓ ≤ Real.exp (-ℓ) := by
  obtain ⟨C, k, hC, h⟩ := hf.exists_pos
  set A := max 1 (C * k ! * 128)
  have hA : 0 ≤ Real.log A := Real.log_nonneg (le_max_left _ _)
  refine ⟨fun ℓ ↦ ⌈4 * (2 * ℓ + Real.log A)⌉₊,
    ((const (by norm_num : (0 : ℝ) ≤ 4)).mul (((const zero_le_two).mul id).add
      (const hA))).natCeil, fun ℓ hℓ ↦ ⟨Nat.one_le_ceil_iff.mpr (by linarith), ?_⟩⟩
  set P := ⌈4 * (2 * ℓ + Real.log A)⌉₊
  have hP : 4 * (2 * ℓ + Real.log A) ≤ P := Nat.le_ceil _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hℓ0 : 0 ≤ ℓ := by linarith
  have h1 : f ℓ ≤ C * k ! * Real.exp ℓ := by
    have h2 := Real.pow_div_factorial_le_exp ℓ hℓ0 k
    rw [div_le_iff₀ (by positivity)] at h2
    calc f ℓ ≤ C * ℓ ^ k := h ℓ hℓ
      _ ≤ C * (Real.exp ℓ * k !) := by gcongr
      _ = _ := by ring
  have h3 : (2 + P * (P + 1) : ℝ) ≤ 128 * Real.exp (P / 4) := by
    have h4 := Real.pow_div_factorial_le_exp ((P + 1) / 4 : ℝ) (by positivity) 2
    have h5 : Real.exp ((P + 1) / 4 : ℝ) ≤ 2 * Real.exp (P / 4) := by
      rw [add_div, Real.exp_add, mul_comm]
      gcongr
      have h6 : Real.exp (1 / 4) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      rwa [Real.exp_log two_pos] at h6
    have h6 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num
    rw [h6] at h4
    nlinarith
  have h7 : ((1 : ℝ) / 2) ^ P ≤ Real.exp (-(P / 2)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    rw [one_div, Real.log_inv]
    nlinarith [Real.log_two_gt_d9]
  have hf0 := hf.nonneg hℓ
  calc f ℓ * (2 + P * (P + 1)) * (1 / 2) ^ P
      ≤ (C * k ! * Real.exp ℓ) * (128 * Real.exp (P / 4)) * Real.exp (-(P / 2)) := by gcongr
    _ = (C * k ! * 128) * Real.exp (ℓ + P / 4 + -(P / 2)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (Real.log A) * Real.exp (ℓ + P / 4 + -(P / 2)) := by
        rw [Real.exp_log (lt_max_of_lt_left one_pos)]
        gcongr
        exact le_max_right _ _
    _ ≤ Real.exp (-ℓ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)

end HasPolynomialGrowth
