/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Positivity

/-!
# Natural rank budgets from logarithmic estimates

The two elementary rounding proofs are moved unchanged from
`TNLean/MPS/AreaLaw/PhysicalDGGlobalApproximation.lean`. They convert a
logarithmic natural-number estimate to one integer exponential budget and
bound the logarithm of that rounded exponential. No physical or spectral
hypothesis is involved. They support the passage from fixed cuts to global
MPS approximation in ALVV, arXiv:1602.08828v2, lines 1080–1086 and 1096–1105.

Also includes the merged declarations for: The logarithmic bound obtained from a Bell overlap.
-/

@[expose] public section

section LogRankRoundingSection

namespace Nat

/-- An integer rank below a logarithmic budget is bounded by the ground-space
factor times a single rounded exponential. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem 4.9, global approximation at source line 1086. -/
theorem le_mul_ceil_exp_of_log_le {s r : ℕ} (hr : 1 ≤ r) (E : ℝ)
    (hlog : Real.log (s : ℝ) ≤ Real.log (r : ℝ) + E) :
    s ≤ r * ⌈Real.exp E⌉₊ := by
  by_cases hs : s = 0
  · simp only [hs, Nat.zero_le]
  · have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hspos, Real.exp_add, Real.exp_log hrpos] at hexp
    have hbound : (s : ℝ) ≤ ((r * ⌈Real.exp E⌉₊ : ℕ) : ℝ) := by
      calc
        (s : ℝ) ≤ (r : ℝ) * Real.exp E := hexp
        _ ≤ (r : ℝ) * (⌈Real.exp E⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) hrpos.le
        _ = _ := by rw [Nat.cast_mul]
    exact_mod_cast hbound

end Nat

namespace Real

/-- Rounding a nonnegative exponential costs at most one in its logarithm.
Auxiliary to the integer bond bound in ALVV, arXiv:1602.08828v2,
Theorem 4.9, source line 1086. -/
theorem log_ceil_exp_le_add_one (E : ℝ) (hE : 0 ≤ E) :
    1 ≤ ⌈Real.exp E⌉₊ ∧ Real.log (⌈Real.exp E⌉₊ : ℝ) ≤ E + 1 := by
  have hexp : 1 ≤ Real.exp E := Real.one_le_exp hE
  have hB : 1 ≤ ⌈Real.exp E⌉₊ := by exact_mod_cast hexp.trans (Nat.le_ceil _)
  have hBpos : (0 : ℝ) < (⌈Real.exp E⌉₊ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hB)
  have hupper : (⌈Real.exp E⌉₊ : ℝ) ≤ 2 * Real.exp E := by
    have hceil := (Nat.ceil_lt_add_one (Real.exp_nonneg E)).le
    linarith only [hceil, hexp]
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  refine ⟨hB, ?_⟩
  calc
    Real.log (⌈Real.exp E⌉₊ : ℝ) ≤ Real.log (2 * Real.exp E) :=
      Real.log_le_log hBpos hupper
    _ = Real.log 2 + E := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero E), Real.log_exp]
    _ ≤ E + 1 := by linarith only [hlog2]

end Real

end LogRankRoundingSection

section BellOverlapLogBoundSection

section BellOverlapLogBound

open Filter
open scoped Topology

noncomputable section

namespace Real

/-- The logarithmic error in the upper comparison, uniform in the inverse-power
exponent and the weighted mean tree. Source: area-law manuscript,
`07-comparators.tex`, lines 332–381 and 659–667. -/
def bellOverlapRemainder (d : ℕ) (c : ℝ) (K k : ℕ) : ℝ :=
  (Real.log 4 + ((d : ℝ) ^ 2 + c * (K : ℝ)) * Real.log ((k : ℝ) + 2)) / (k : ℝ)

/-- The squared Bell overlap and the inverse-power coefficient give the rough
upper logarithmic estimate. Positivity of the squared norm is derived from
the overlap inequality. This scalar result does not choose a prevector or
an auxiliary label. Source: area-law manuscript, `07-comparators.tex`,
lines 153–163 and 332–381, `comparator:rough-upper`. -/
theorem neg_log_div_le_of_bell_overlap_bound (d K k : ℕ) (hd : 0 < d) (hk : 1 ≤ k)
    (z c t B s r : ℝ) (hz : 0 < z) (hc : 0 ≤ c) (hs : 2 * s ∈ Set.Icc (0 : ℝ) 1)
    (hbound : (z / (d : ℝ) ^ 2) ^ k /
        (4 * (((k + 1 : ℕ) : ℝ) ^ (d ^ 2))) ≤
      ((((k : ℝ) + 2) ^ (c * (K : ℝ)) *
        Real.exp (4 * t * (K : ℝ) * (k : ℝ) * B)) ^ (2 * s)) * r) :
    0 < r ∧ -Real.log r / (k : ℝ) ≤
      2 * Real.log (d : ℝ) - Real.log z + 8 * s * t * (K : ℝ) * B +
        bellOverlapRemainder d c K k := by
  have hleft : 0 < (z / (d : ℝ) ^ 2) ^ k /
      (4 * (((k + 1 : ℕ) : ℝ) ^ (d ^ 2))) := by positivity
  have hcoef : 0 < (((k : ℝ) + 2) ^ (c * (K : ℝ)) *
      Real.exp (4 * t * (K : ℝ) * (k : ℝ) * B)) ^ (2 * s) := by positivity
  have hr : 0 < r := pos_of_mul_pos_right (hleft.trans_le hbound) hcoef.le
  have hlog := Real.log_le_log hleft hbound
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
    Real.log_rpow, Real.log_exp, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hlog
  have hdim := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2))
    (sq_nonneg (d : ℝ))
  have hpoly := mul_le_mul_of_nonneg_right hs.2
    (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg K))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k : ℝ) + 2)))
  refine ⟨hr, (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk))).2 ?_⟩
  rw [bellOverlapRemainder, add_mul,
    div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)))]
  linarith only [hlog, hdim, hpoly]

/-- For fixed dimensions and polynomial degree, the logarithmic overlap error
vanishes as the replica count tends to infinity. No sign condition on the fixed
coefficient is required for this limit. Source: area-law manuscript,
`07-comparators.tex`, lines 332–381 and 659–667, `comparator:rough-upper`. -/
theorem tendsto_bellOverlapRemainder (d : ℕ) (c : ℝ) (K : ℕ) :
    Tendsto (bellOverlapRemainder d c K) atTop (𝓝 0) := by
  have hshift : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hshift
  simp only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] at hlog
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  change Tendsto (fun k : ℕ ↦ bellOverlapRemainder d c K k) atTop (𝓝 0)
  have hconst : Tendsto (fun k : ℕ ↦ Real.log 4 / (k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.log 4)
  simpa only [bellOverlapRemainder, add_div, mul_div_assoc, mul_zero, add_zero] using
    hconst.add (hlog.const_mul ((d : ℝ) ^ 2 + c * (K : ℝ)))

end Real

end

end BellOverlapLogBound

section SharpBellOverlapLogBound

/-!
## The logarithmic rate from a sharp selected-sector bound

The exact pin coefficient, the supplied sector mass and the terminal-weighted
sharp exponential estimate give the negative-logarithmic physical rate. The
error is bounded by the existing Bell overlap remainder, uniformly for inverse
exponents in the indicated compact interval. Its already proved limit applies
with dimensions and the band count fixed before the replica limit.

This is a scalar implication. The physical application must derive its finite
norm estimate and mass bound for the same selected state and label sequence.

Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 383--418,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

namespace Real

private theorem sharp_bell_log_error_le (d G k : ℕ) (C s : ℝ)
    (hC : 0 ≤ C) (hs : 2 * s ∈ Set.Icc (0 : ℝ) 1) :
    (1 + 2 * s * G) * (Real.log 2 + (d : ℝ) ^ 2 * Real.log ((k : ℝ) + 1)) +
        2 * s * G * C * Real.log ((k : ℝ) + 2) ≤
      Real.log 4 + ((d : ℝ) ^ 2 + (C + (d : ℝ) ^ 2 + 1) * G) *
        Real.log ((k : ℝ) + 2) := by
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogk : 0 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [hk])
  have hshift : Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith only [hk])
  have htwo : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_left hk)
  have hp : 0 ≤ 1 + 2 * s * G :=
    add_nonneg zero_le_one (mul_nonneg hs.1 hG)
  have hps : 1 + 2 * s * G ≤ 1 + (G : ℝ) := by
    simpa only [one_mul] using
      _root_.add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right hs.2 hG)
  have hfirst := mul_le_mul_of_nonneg_left
    (_root_.add_le_add (le_refl (Real.log 2))
      (mul_le_mul_of_nonneg_left hshift (sq_nonneg (d : ℝ)))) hp
  have hsecond := mul_le_mul_of_nonneg_right hps
    (add_nonneg hlog2 (mul_nonneg (sq_nonneg (d : ℝ)) hlogk))
  have hthird := mul_le_mul_of_nonneg_right hs.2
    (mul_nonneg (mul_nonneg hG hC) hlogk)
  have hfourth := mul_le_mul_of_nonneg_left htwo hG
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog4]
  linarith only [hfirst, hsecond, hthird, hfourth, hlog2]

/-- The sharp sector estimate gives the physical negative-log rate with the
original entropy sum and exact selected-mass costs. Positivity of the squared
norm is derived, and the error is an instance of the already vanishing Bell
overlap remainder. Source: area-law manuscript, `07-comparators.tex`,
`comparator:sharp-upper`, lines 383--418. -/
theorem neg_log_div_le_of_sharp_bell_bound (d G k : ℕ) (hd : 0 < d) (hk : 1 ≤ k)
    (z C K a S s q r : ℝ) (hz : 0 < z) (hC : 0 ≤ C)
    (hs : 2 * s ∈ Set.Icc (0 : ℝ) 1)
    (hmass : 1 / (2 * (((k + 1 : ℕ) : ℝ) ^ (d ^ 2))) ≤ q)
    (hbound : (z / (d : ℝ) ^ 2) ^ k * q ^ (1 + 2 * s * G) *
        Real.exp (-2 * s * ((k : ℝ) * a * S +
          (G : ℝ) * (12 * K * k * a ^ 2 - k * Real.log z +
            C * Real.log ((k : ℝ) + 2)))) ≤ r) :
    0 < r ∧ -Real.log r / (k : ℝ) ≤
      2 * Real.log (d : ℝ) - Real.log z + 2 * s * a * S +
        24 * s * G * K * a ^ 2 - 2 * s * G * Real.log z +
          bellOverlapRemainder d (C + (d : ℝ) ^ 2 + 1) G k := by
  have hmasspos : 0 < 1 / (2 * (((k + 1 : ℕ) : ℝ) ^ (d ^ 2))) := by
    positivity
  have hq : 0 < q := hmasspos.trans_le hmass
  have hleft : 0 < (z / (d : ℝ) ^ 2) ^ k * q ^ (1 + 2 * s * G) *
      Real.exp (-2 * s * ((k : ℝ) * a * S +
        (G : ℝ) * (12 * K * k * a ^ 2 - k * Real.log z +
          C * Real.log ((k : ℝ) + 2)))) := by
    positivity
  have hr : 0 < r := hleft.trans_le hbound
  have hlog := Real.log_le_log hleft hbound
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow,
    Real.log_rpow, Real.log_exp, Nat.cast_ofNat] at hlog
  have hmasslog := Real.log_le_log hmasspos hmass
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
    Real.log_one, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hmasslog
  have hqlog : -Real.log q ≤ Real.log 2 +
      (d : ℝ) ^ 2 * Real.log ((k : ℝ) + 1) := by
    linarith only [hmasslog]
  have hcost := mul_le_mul_of_nonneg_left hqlog
    (add_nonneg zero_le_one (mul_nonneg hs.1 (Nat.cast_nonneg G)))
  have herr := sharp_bell_log_error_le d G k C s hC hs
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  refine ⟨hr, (div_le_iff₀ hkpos).2 ?_⟩
  rw [bellOverlapRemainder, add_mul, div_mul_cancel₀ _ hkpos.ne']
  linarith only [hlog, hcost, herr]

end Real

end SharpBellOverlapLogBound

end BellOverlapLogBoundSection
