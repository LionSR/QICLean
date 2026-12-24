/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import QICLean.Init.EmptyIndex

/-!
# The function of the Falk–Bruch inequality

The function `Φ(s) = √s coth(1/√s)` on `[0, ∞)`. The partial fraction expansion of the cotangent
gives `Φ(s) = s + ∑_{n ≥ 1} 2s / (1 + n²π²s)`, from which one reads off that `Φ` is concave and
that `Φ(s) - s` is increasing.

## Main results

* `Real.falkBruchFun_eq_tsum`: the expansion.
* `Real.concaveOn_falkBruchFun`, `Real.falkBruchFun_add_le`.
* `Real.sqrt_le_falkBruchFun`, `Real.falkBruchFun_le`: `√s ≤ Φ(s) ≤ √s + s`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, equation `bounds Phi`.
-/

@[expose] public section

namespace Real

/-- The function `Φ(s) = √s coth(1/√s)`. -/
noncomputable def falkBruchFun (s : ℝ) : ℝ :=
  √s * (cosh (1 / √s) / sinh (1 / √s))

/-- The partial fraction expansion `coth u - 1/u = ∑_{n ≥ 1} 2u / (u² + n²π²)`. -/
theorem hasSum_coth_sub_inv {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ 2 * u / (u ^ 2 + (n + 1) ^ 2 * π ^ 2)) (cosh u / sinh u - 1 / u) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  set x : ℂ := Complex.I * u / π with hx
  have hxim : x.im = u / π := by
    rw [hx, mul_div_assoc, ← Complex.ofReal_div]; simp
  have hxZ : x ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    rw [hxim, Complex.intCast_im] at this
    exact (div_pos hu pi_pos).ne this
  have hs := (summable_cotTerm hxZ).hasSum
  have hrep : ∑' n, cotTerm x n = π * Complex.cot (π * x) - 1 / x := (cot_series_rep' hxZ).symm
  rw [hrep] at hs
  have hsinh : (sinh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sinh_pos_iff.mpr hu).ne'
  have hval : (π : ℂ) * Complex.cot (π * x) - 1 / x =
      -Complex.I * π * ((cosh u / sinh u - 1 / u : ℝ) : ℂ) := by
    have h1 : (π : ℂ) * x = u * Complex.I := by rw [hx]; field_simp
    rw [h1, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I, hx]
    push_cast at hsinh ⊢
    have hI := Complex.I_ne_zero
    field_simp
    linear_combination (Complex.cosh u * u - Complex.sinh u) * Complex.I_sq
  have hterm : ∀ n : ℕ, cotTerm x n =
      -Complex.I * π * ((2 * u / (u ^ 2 + (n + 1) ^ 2 * π ^ 2) : ℝ) : ℂ) := fun n ↦ by
    have hd : ((u : ℂ) ^ 2 + (n + 1) ^ 2 * π ^ 2) ≠ 0 := by
      have : (0 : ℝ) < u ^ 2 + (n + 1) ^ 2 * π ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hprod : (x + (n + 1)) * (x - (n + 1)) = -(u ^ 2 + (n + 1) ^ 2 * π ^ 2) / π ^ 2 := by
      rw [hx]; field_simp; linear_combination (u : ℂ) ^ 2 * Complex.I_sq
    rw [cotTerm_identity hxZ, hprod, hx]
    push_cast
    field_simp
  rw [hval, funext hterm] at hs
  have hne : -Complex.I * (π : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hpi
  exact Complex.hasSum_ofReal.mp ((hasSum_mul_left_iff hne).mp hs)

private theorem hasSum_falkBruchFun {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n : ℕ ↦ 2 * s / (1 + (n + 1) ^ 2 * π ^ 2 * s)) (falkBruchFun s - s) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [falkBruchFun, hasSum_zero]
  have hu : 0 < 1 / √s := by positivity
  have hss : √s ^ 2 = s := sq_sqrt hs.le
  have h := (hasSum_coth_sub_inv hu).mul_left (√s)
  convert h using 1
  · funext n
    have : √s ≠ 0 := (sqrt_pos.mpr hs).ne'
    have hd : (0 : ℝ) < 1 + (n + 1) ^ 2 * π ^ 2 * √s ^ 2 := by positivity
    nth_rewrite 1 2 [← hss]
    field_simp
  · rw [mul_sub, falkBruchFun, one_div_one_div, ← sq, hss]

/-- `Φ(s) = s + ∑_{n ≥ 1} 2s / (1 + n²π²s)` for `s ≥ 0`. -/
theorem falkBruchFun_eq_tsum {s : ℝ} (hs : 0 ≤ s) :
    falkBruchFun s = s + ∑' n : ℕ, 2 * s / (1 + (n + 1) ^ 2 * π ^ 2 * s) := by
  rw [(hasSum_falkBruchFun hs).tsum_eq]; ring

/-- `Φ` is concave on `[0, ∞)`. -/
theorem concaveOn_falkBruchFun : ConcaveOn ℝ (Set.Ici 0) falkBruchFun := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx : 0 ≤ x := hx
  have hy : 0 ≤ y := hy
  have hz : 0 ≤ a * x + b * y := by positivity
  simp only [smul_eq_mul]
  have hle := hasSum_le (fun n : ℕ ↦ ?_) (((hasSum_falkBruchFun hx).mul_left a).add
    ((hasSum_falkBruchFun hy).mul_left b)) (hasSum_falkBruchFun hz)
  · linarith
  · set κ : ℝ := (n + 1) ^ 2 * π ^ 2
    have hκ : 0 ≤ κ := by positivity
    have h1 : 0 < 1 + κ * x := by positivity
    have h2 : 0 < 1 + κ * y := by positivity
    have h3 : 0 < 1 + κ * (a * x + b * y) := by positivity
    rw [← sub_nonneg]
    have hb' : b = 1 - a := by linarith
    have : 2 * (a * x + b * y) / (1 + κ * (a * x + b * y)) -
        (a * (2 * x / (1 + κ * x)) + b * (2 * y / (1 + κ * y))) =
        2 * κ * (a * b) * (x - y) ^ 2 /
          ((1 + κ * x) * (1 + κ * y) * (1 + κ * (a * x + b * y))) := by
      field_simp
      subst hb'
      ring
    rw [this]
    positivity

/-- `Φ(s) - s` is increasing: `Φ(s) + t ≤ Φ(s + t)` for `s, t ≥ 0`. -/
theorem falkBruchFun_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    falkBruchFun s + t ≤ falkBruchFun (s + t) := by
  have hle := hasSum_le (fun n : ℕ ↦ ?_) (hasSum_falkBruchFun hs)
    (hasSum_falkBruchFun (add_nonneg hs ht))
  · linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ ((n : ℝ) + 1) ^ 2 * π ^ 2 by positivity]

/-- `√s ≤ Φ(s)` (arXiv:2204.12896, equation `bounds Phi`). -/
theorem sqrt_le_falkBruchFun (s : ℝ) : √s ≤ falkBruchFun s := by
  rcases (sqrt_nonneg s).eq_or_lt with h | h
  · simp [falkBruchFun, ← h]
  have hs : 0 < sinh (1 / √s) := sinh_pos_iff.mpr (by positivity)
  refine le_mul_of_one_le_right h.le ((one_le_div hs).mpr (sinh_lt_cosh _).le)

/-- `Φ(s) ≤ √s + s` (arXiv:2204.12896, equation `bounds Phi`). -/
theorem falkBruchFun_le {s : ℝ} (hs : 0 ≤ s) : falkBruchFun s ≤ √s + s := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [falkBruchFun]
  have hu : 0 < 1 / √s := by positivity
  have hsh : 0 < sinh (1 / √s) := sinh_pos_iff.mpr hu
  -- `cosh u - sinh u = e^{-u} ≤ 1 ≤ sinh u / u`
  have h1 : cosh (1 / √s) - sinh (1 / √s) ≤ 1 := by
    rw [cosh_sub_sinh]; exact exp_le_one_iff.mpr (by linarith)
  have h2 : 1 / √s ≤ sinh (1 / √s) := self_le_sinh_iff.mpr hu.le
  have h3 : cosh (1 / √s) / sinh (1 / √s) ≤ 1 + √s := by
    rw [div_le_iff₀ hsh]
    have : 1 ≤ √s * sinh (1 / √s) := by
      calc (1 : ℝ) = √s * (1 / √s) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  calc falkBruchFun s ≤ √s * (1 + √s) := by unfold falkBruchFun; gcongr
    _ = √s + s := by rw [mul_add, mul_one, mul_self_sqrt hs]

end Real
