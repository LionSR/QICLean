/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Analysis.Real.StretchedExponential
import QICLean.Analysis.Real.StretchedExponentialSummability
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.Order.Algebra

/-!
# Functions of rapid decay

Closure properties of the functions of a radius that decrease faster than every power: sums,
multiples, products with polynomials, square roots, changes of the radius by a bounded factor, and
nonincreasing majorants of the function and of its tail sums.

## Main results

* `ManyBody.HasRapidDecay.add`, `ManyBody.HasRapidDecay.const_mul`,
  `ManyBody.HasRapidDecay.pow_mul`, `ManyBody.HasRapidDecay.sqrt`.
* `ManyBody.HasRapidDecay.comp_of_le` — the radius `r` replaced by `φ r` with `r ≤ 2 φ r + 1`.
* `ManyBody.HasStretchedRate.add`, `ManyBody.HasStretchedRate.const_mul`,
  `ManyBody.HasStretchedRate.sqrt`, `ManyBody.HasStretchedRate.pow_mul`,
  `ManyBody.HasStretchedRate.comp_of_le` — the same operations on stretched-exponential rates.
* `ManyBody.HasRapidDecay.tendsto_zero` — rapid decay implies convergence to zero.
* `ManyBody.HasRapidDecay.exists_antitone_majorant` — a nonincreasing majorant.
* `ManyBody.HasRapidDecay.exists_antitone_tail` — a nonincreasing majorant of the tail sums.
* `ManyBody.HasStretchedDecay.hasRapidDecay` — stretched-exponential decay is rapid.
* `ManyBody.exists_hasRapidDecay_envelope` — bounds by all powers are one bound of rapid decay.
-/

@[expose] public section

namespace ManyBody

namespace HasStretchedRate

variable {f g : ℕ → ℝ} {α : ℝ}

theorem add (hf : HasStretchedRate f α) (hg : HasStretchedRate g α) :
    HasStretchedRate (fun r ↦ f r + g r) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  obtain ⟨D, d, hD, hd, h'⟩ := hg
  refine ⟨C + D, min c d, by positivity, lt_min hc hd, fun r ↦ (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  have hr : 0 ≤ (r : ℝ) ^ α := by positivity
  refine add_le_add ((h r).trans ?_) ((h' r).trans ?_)
  · gcongr; exact min_le_left _ _
  · gcongr; exact min_le_right _ _

theorem const_mul (hf : HasStretchedRate f α) (a : ℝ) :
    HasStretchedRate (fun r ↦ a * f r) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  refine ⟨|a| * C, c, by positivity, hc, fun r ↦ ?_⟩
  beta_reduce
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r) (abs_nonneg a)

theorem sqrt (hf : HasStretchedRate f α) : HasStretchedRate (fun r ↦ √(f r)) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  refine ⟨√C, c / 2, by positivity, by positivity, fun r ↦ ?_⟩
  beta_reduce
  rw [abs_of_nonneg (Real.sqrt_nonneg _), show -(c / 2 * (r : ℝ) ^ α) = -(c * (r : ℝ) ^ α) / 2 by
    ring, Real.exp_half, ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (h r))

/-- A stretched exponential decays at every rate with a smaller exponent. -/
theorem of_le_exponent {β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hf : HasStretchedRate f α) :
    HasStretchedRate f β := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  refine ⟨C, c, hC, hc, fun r ↦ (h r).trans ?_⟩
  have h1 : (r : ℝ) ^ β ≤ (r : ℝ) ^ α := by
    obtain rfl | hr := Nat.eq_zero_or_pos r
    · simp [Real.zero_rpow hβ.ne', Real.zero_rpow (hβ.trans_le hβα).ne']
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hβα
  gcongr

/-- A stretched-exponential rate is rapid decay. -/
theorem hasRapidDecay (hα : 0 < α) (hf : HasStretchedRate f α) : HasRapidDecay f := fun q ↦ by
  obtain ⟨C, c, -, hc, h⟩ := hf
  obtain ⟨M, -, hM⟩ := Real.exists_one_add_pow_mul_exp_neg_rpow_le hc hα q
  refine ⟨|C| * M, fun r ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  calc |f r| * ((r : ℝ) + 1) ^ q
      ≤ |C| * Real.exp (-(c * (r : ℝ) ^ α)) * ((r : ℝ) + 1) ^ q := by
        gcongr
        exact (h r).trans (by gcongr; exact le_abs_self C)
    _ = |C| * (((r : ℝ) + 1) ^ q * Real.exp (-(c * (r : ℝ) ^ α))) := by ring
    _ ≤ |C| * M := mul_le_mul_of_nonneg_left (hM r (Nat.cast_nonneg r)) (abs_nonneg C)

/-- The rate is preserved under multiplication by a power of the radius. -/
theorem pow_mul (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedRate f α) (k : ℕ) :
    HasStretchedRate (fun r ↦ ((r : ℝ) + 1) ^ k * f r) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  obtain ⟨M, hM, hMk⟩ := Real.exists_pow_mul_exp_neg_rpow_le (half_pos hc) hα hα1 k
  refine ⟨C * M, c / 2, by positivity, by positivity, fun r ↦ ?_⟩
  beta_reduce
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((r : ℝ) + 1) ^ k)]
  calc _ ≤ ((r : ℝ) + 1) ^ k * (C * Real.exp (-(c * (r : ℝ) ^ α))) := by gcongr; exact h r
    _ = C * (((r : ℝ) + 1) ^ k * Real.exp (-(c / 2 * (r : ℝ) ^ α))) *
        Real.exp (-(c / 2 * (r : ℝ) ^ α)) := by
      rw [show -(c * (r : ℝ) ^ α) = -(c / 2 * (r : ℝ) ^ α) + -(c / 2 * (r : ℝ) ^ α) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by gcongr; exact hMk r

/-- The rate is preserved, with another constant, when the radius `r` is replaced by `φ r` with
`r ≤ 2 φ r + 1`. -/
theorem comp_of_le (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedRate f α) {φ : ℕ → ℕ}
    (hφ : ∀ r, r ≤ 2 * φ r + 1) : HasStretchedRate (fun r ↦ f (φ r)) α := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  refine ⟨C * Real.exp (c / 2), c / 2, by positivity, by positivity, fun r ↦ (h (φ r)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h1 : (r : ℝ) ^ α ≤ 2 * (φ r : ℝ) ^ α + 1 := by
    calc (r : ℝ) ^ α ≤ (2 * (φ r : ℝ) + 1) ^ α := by gcongr; exact_mod_cast hφ r
      _ ≤ (2 * (φ r : ℝ)) ^ α + 1 ^ α :=
        Real.rpow_add_le_add_rpow (by positivity) zero_le_one hα.le hα1
      _ = 2 ^ α * (φ r : ℝ) ^ α + 1 := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.one_rpow]
      _ ≤ _ := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1
  nlinarith

/-- A bound `C e^{-c q^α}` on `f (q + r)` that is summable in `r`. -/
theorem exists_shift_bound (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedRate f α) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ q r : ℕ, |f (q + r)| ≤
      C * Real.exp (-(c * (q : ℝ) ^ α)) * (1 / ((r : ℝ) + 1) ^ 2) := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  obtain ⟨M, hM, hMk⟩ := Real.exists_pow_mul_exp_neg_rpow_le (half_pos hc) hα hα1 2
  refine ⟨C * M, c / 2, by positivity, by positivity, fun q r ↦ (h (q + r)).trans ?_⟩
  have h1 : (q : ℝ) ^ α ≤ ((q + r : ℕ) : ℝ) ^ α := by gcongr; omega
  have h2 : (r : ℝ) ^ α ≤ ((q + r : ℕ) : ℝ) ^ α := by gcongr; omega
  have h3 : Real.exp (-(c / 2 * (r : ℝ) ^ α)) ≤ M * (1 / ((r : ℝ) + 1) ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]; exact hMk r
  calc C * Real.exp (-(c * ((q + r : ℕ) : ℝ) ^ α))
      ≤ C * (Real.exp (-(c / 2 * (q : ℝ) ^ α)) * Real.exp (-(c / 2 * (r : ℝ) ^ α))) := by
        rw [← Real.exp_add]; gcongr; nlinarith
    _ ≤ C * (Real.exp (-(c / 2 * (q : ℝ) ^ α)) * (M * (1 / ((r : ℝ) + 1) ^ 2))) := by gcongr
    _ = _ := by ring

end HasStretchedRate
namespace HasRapidDecay

variable {f g : ℕ → ℝ}

/-- The constant in the definition can be taken nonnegative. -/
theorem exists_nonneg_bound (hf : HasRapidDecay f) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, |f r| ≤ C / ((r : ℝ) + 1) ^ q := by
  obtain ⟨C, hC⟩ := hf q
  exact ⟨C, by simpa using (abs_nonneg _).trans (hC 0), hC⟩

/-- A function dominated by one of rapid decay has rapid decay. -/
theorem mono (hg : HasRapidDecay g) (h : ∀ r, |f r| ≤ |g r|) : HasRapidDecay f := fun q ↦
  (hg q).imp fun _ hC r ↦ (h r).trans (hC r)

theorem add (hf : HasRapidDecay f) (hg : HasRapidDecay g) :
    HasRapidDecay fun r ↦ f r + g r := fun q ↦ by
  obtain ⟨C, hC⟩ := hf q
  obtain ⟨D, hD⟩ := hg q
  exact ⟨C + D, fun r ↦ (abs_add_le _ _).trans (by rw [add_div]; exact add_le_add (hC r) (hD r))⟩

theorem const_mul (hf : HasRapidDecay f) (a : ℝ) : HasRapidDecay fun r ↦ a * f r := fun q ↦ by
  obtain ⟨C, hC⟩ := hf q
  refine ⟨|a| * C, fun r ↦ ?_⟩
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC r) (abs_nonneg a)

/-- Rapid decay is preserved under multiplication by a power of the radius. -/
theorem pow_mul (hf : HasRapidDecay f) (k : ℕ) :
    HasRapidDecay fun r ↦ ((r : ℝ) + 1) ^ k * f r := fun q ↦ by
  obtain ⟨C, hC⟩ := hf (q + k)
  refine ⟨C, fun r ↦ ?_⟩
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (pow_pos hr k), le_div_iff₀ (pow_pos hr q)]
  have h1 := (le_div_iff₀ (pow_pos hr (q + k))).mp (hC r)
  calc ((r : ℝ) + 1) ^ k * |f r| * ((r : ℝ) + 1) ^ q = |f r| * ((r : ℝ) + 1) ^ (q + k) := by ring
    _ ≤ C := h1

/-- The square root of a function of rapid decay has rapid decay. -/
theorem sqrt (hf : HasRapidDecay f) : HasRapidDecay fun r ↦ √(f r) := fun q ↦ by
  obtain ⟨C, hC⟩ := hf (2 * q)
  refine ⟨√C, fun r ↦ ?_⟩
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (pow_pos hr q).le, ← Real.sqrt_div' _
    (sq_nonneg _), ← _root_.pow_mul, mul_comm q 2]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC r))

/-- Rapid decay is preserved when the radius `r` is replaced by `φ r` with `r ≤ 2 φ r + 1`. -/
theorem comp_of_le (hf : HasRapidDecay f) {φ : ℕ → ℕ} (hφ : ∀ r, r ≤ 2 * φ r + 1) :
    HasRapidDecay fun r ↦ f (φ r) := fun q ↦ by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound q
  refine ⟨C * 2 ^ q, fun r ↦ (hC (φ r)).trans ?_⟩
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h1 : (r : ℝ) + 1 ≤ 2 * ((φ r : ℝ) + 1) := by
    have : (r : ℝ) ≤ 2 * φ r + 1 := by exact_mod_cast hφ r
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  gcongr

/-- A function of rapid decay tends to zero. -/
theorem tendsto_zero (hf : HasRapidDecay f) : Filter.Tendsto f Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hf 1
  refine squeeze_zero_norm (a := fun r : ℕ ↦ C * (1 / ((r : ℝ) + 1))) (fun r ↦ ?_) ?_
  · simpa [div_eq_mul_inv] using hC r
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C

/-- **A nonincreasing majorant** of a function of rapid decay, again of rapid decay. Its value at
`0` can be taken at least `1`. It keeps every stretched-exponential rate. -/
theorem exists_antitone_majorant (hf : HasRapidDecay f) :
    ∃ F : ℕ → ℝ, HasRapidDecay F ∧ Antitone F ∧ (∀ r, 0 ≤ F r) ∧ 1 ≤ F 0 ∧
      (∀ r, |f r| ≤ F r) ∧ ∀ α, 0 < α → HasStretchedRate f α → HasStretchedRate F α := by
  obtain ⟨B, -, hB⟩ := hf.exists_nonneg_bound 0
  simp only [pow_zero, div_one] at hB
  set h : ℕ → ℝ := fun r ↦ max |f r| (if r = 0 then 1 else 0)
  have hh0 (r : ℕ) : 0 ≤ h r := (abs_nonneg _).trans (le_max_left _ _)
  have hbdd (l : ℕ) : BddAbove (Set.range fun m ↦ h (l + m)) := by
    refine ⟨max B 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact max_le_max (hB _) (by split_ifs <;> norm_num)
  refine ⟨fun l ↦ ⨆ m, h (l + m), fun q ↦ ?_, fun a b hab ↦ ciSup_le fun m ↦ ?_, fun r ↦ ?_, ?_,
    fun r ↦ ?_, fun α hα ⟨C, c, hC, hc, h⟩ ↦ ⟨max C 1, c, by positivity, hc, fun r ↦ ?_⟩⟩
  · obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound q
    refine ⟨max C 1, fun r ↦ ?_⟩
    rw [abs_of_nonneg (Real.iSup_nonneg fun m ↦ hh0 _)]
    refine ciSup_le fun m ↦ max_le ((hC _).trans ?_) ?_
    · gcongr
      · exact le_max_left _ _
      · linarith
    · split_ifs with h0
      · obtain rfl : r = 0 := by omega
        simp
      · positivity
  · have h1 := le_ciSup (hbdd a) (b - a + m)
    simpa only [show a + (b - a + m) = b + m by omega] using h1
  · exact Real.iSup_nonneg fun m ↦ hh0 _
  · exact (le_max_right _ _).trans (by simpa [h] using le_ciSup (hbdd 0) 0)
  · exact (le_max_left _ _).trans (le_ciSup (hbdd r) 0)
  · beta_reduce
    rw [abs_of_nonneg (Real.iSup_nonneg fun m ↦ hh0 _)]
    refine ciSup_le fun m ↦ max_le ((‹HasStretchedDecay _ C c α› _).trans ?_) ?_
    · gcongr
      · exact le_max_left _ _
      · omega
    · split_ifs with h0
      · obtain rfl : r = 0 := by omega
        simp [Real.zero_rpow hα.ne']
      · positivity

/-- **Tail sums.** The tail sums of a nonnegative function of rapid decay have a nonincreasing
majorant of rapid decay. It keeps every stretched-exponential rate with an exponent at most one. -/
theorem exists_antitone_tail (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ F : ℕ → ℝ, HasRapidDecay F ∧ Antitone F ∧ (∀ r, 0 ≤ F r) ∧
      (∀ q N, ∑ r ∈ Finset.Ico q N, f r ≤ F q) ∧
      ∀ α, 0 < α → α ≤ 1 → HasStretchedRate f α → HasStretchedRate F α := by
  have hS : Summable fun r : ℕ ↦ 1 / ((r : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hbound (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q r : ℕ,
      f (q + r) ≤ C / ((q : ℝ) + 1) ^ p * (1 / ((r : ℝ) + 1) ^ 2) := by
    obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound (p + 2)
    refine ⟨C, hC0, fun q r ↦ (le_abs_self _).trans ((hC _).trans ?_)⟩
    rw [div_mul_div_comm, mul_one, pow_add]
    push_cast
    gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) r]
  have hsum (q : ℕ) : Summable fun r ↦ f (q + r) := by
    obtain ⟨C, -, hC⟩ := hbound 0
    exact Summable.of_nonneg_of_le (fun _ ↦ hf0 _) (hC q) (hS.mul_left _)
  refine ⟨fun q ↦ ∑' r, f (q + r), fun p ↦ ?_, antitone_nat_of_succ_le fun q ↦ ?_,
    fun q ↦ tsum_nonneg fun _ ↦ hf0 _, fun q N ↦ ?_, fun α hα hα1 h ↦ ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hbound p
    refine ⟨C * ∑' r : ℕ, 1 / ((r : ℝ) + 1) ^ 2, fun q ↦ ?_⟩
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ hf0 _), mul_div_right_comm, ← tsum_mul_left]
    exact (hsum q).tsum_le_tsum (hC q) (hS.mul_left _)
  · rw [(hsum q).tsum_eq_zero_add]
    simpa only [add_zero, add_assoc, add_comm 1] using le_add_of_nonneg_left (hf0 q)
  · rw [Finset.sum_Ico_eq_sum_range]
    exact (hsum q).sum_le_tsum _ fun _ _ ↦ hf0 _
  · obtain ⟨C, c, hC, hc, hb⟩ := h.exists_shift_bound hα hα1
    refine ⟨C * ∑' r : ℕ, 1 / ((r : ℝ) + 1) ^ 2, c,
      mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity), hc, fun q ↦ ?_⟩
    beta_reduce
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ hf0 _), mul_right_comm, ← tsum_mul_left]
    exact (hsum q).tsum_le_tsum (fun r ↦ (le_abs_self _).trans (hb q r)) (hS.mul_left _)

end HasRapidDecay

/-- A nonnegative function of stretched-exponential decay has a stretched-exponential rate. -/
theorem HasStretchedDecay.hasStretchedRate {f : ℕ → ℝ} {C c α : ℝ} (hf : HasStretchedDecay f C c α)
    (hc : 0 < c) (hf0 : ∀ r, 0 ≤ f r) : HasStretchedRate f α := by
  refine ⟨|C|, c, abs_nonneg C, hc, fun r ↦ ?_⟩
  beta_reduce
  rw [abs_of_nonneg (hf0 r)]
  exact (hf r).trans (by gcongr; exact le_abs_self C)

/-- A nonnegative function of stretched-exponential decay has rapid decay. -/
theorem HasStretchedDecay.hasRapidDecay {f : ℕ → ℝ} {C c α : ℝ} (hf : HasStretchedDecay f C c α)
    (hc : 0 < c) (hα : 0 < α) (hf0 : ∀ r, 0 ≤ f r) : HasRapidDecay f :=
  (hf.hasStretchedRate hc hf0).hasRapidDecay hα

/-- A function that vanishes from some point on decays rapidly. -/
theorem hasRapidDecay_ite (N : ℕ) : HasRapidDecay fun L ↦ if L < N then (1 : ℝ) else 0 := by
  refine fun q ↦ ⟨((N : ℝ) + 1) ^ q, fun r ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  beta_reduce
  split_ifs with h
  · rw [abs_one, one_mul]
    gcongr
  · rw [abs_zero, zero_mul]
    positivity

/-- Rapid decay in `r / 2` is rapid decay in `r`. -/
theorem HasRapidDecay.half {f : ℕ → ℝ} (hf : HasRapidDecay f) :
    HasRapidDecay fun r ↦ f (r / 2) :=
  hf.comp_of_le fun r ↦ by omega

/-- Rescaling the argument by a power of two keeps the rapid decay. -/
theorem HasRapidDecay.div_two_pow {f : ℕ → ℝ} (hf : HasRapidDecay f) (n : ℕ) :
    HasRapidDecay fun L ↦ f (L / 2 ^ n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using ih.half

/-- Rapid decay in the integer square root of `r` is rapid decay in `r`. -/
theorem HasRapidDecay.comp_sqrt {f : ℕ → ℝ} (hf : HasRapidDecay f) :
    HasRapidDecay fun r ↦ f r.sqrt := fun q ↦ by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound (2 * q)
  refine ⟨C, fun r ↦ (hC r.sqrt).trans ?_⟩
  rw [_root_.pow_mul]
  gcongr
  rw [sq]
  exact_mod_cast r.lt_succ_sqrt

/-- **One bound for all powers.** Numbers that at the radius `r` are at most `a C q / (r + 1)^q` for
every `q` are at most `a F r` for one nonnegative function `F` of rapid decay. -/
theorem exists_hasRapidDecay_envelope (C : ℕ → ℝ) :
    ∃ F : ℕ → ℝ, HasRapidDecay F ∧ (∀ r, 0 ≤ F r) ∧ ∀ (r : ℕ) (a x : ℝ), 0 ≤ a →
      (∀ q, x ≤ a * (C q / ((r : ℝ) + 1) ^ q)) → x ≤ a * F r := by
  have hb (r : ℕ) : BddBelow (Set.range fun q ↦ |C q| / ((r : ℝ) + 1) ^ q) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; positivity⟩
  have h0 (r : ℕ) : 0 ≤ ⨅ q, |C q| / ((r : ℝ) + 1) ^ q := Real.iInf_nonneg fun q ↦ by positivity
  refine ⟨fun r ↦ ⨅ q, |C q| / ((r : ℝ) + 1) ^ q, fun q ↦ ⟨|C q|, fun r ↦ ?_⟩, h0,
    fun r a x ha hx ↦ ?_⟩
  · rw [abs_of_nonneg (h0 r)]
    exact ciInf_le (hb r) q
  · rw [Real.mul_iInf_of_nonneg ha]
    exact le_ciInf fun q ↦ (hx q).trans (by gcongr; exact le_abs_self _)

/-- The absolute value of a function of rapid decay decays rapidly. -/
theorem HasRapidDecay.abs {f : ℕ → ℝ} (hf : HasRapidDecay f) :
    HasRapidDecay fun r ↦ |f r| :=
  hf.mono fun _ ↦ (abs_abs _).le

/-- A stretched exponential decays rapidly. -/
theorem hasRapidDecay_exp_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    HasRapidDecay fun r : ℕ ↦ Real.exp (-(c * (r : ℝ) ^ α)) :=
  HasStretchedDecay.hasRapidDecay (C := 1) (c := c) (α := α) (fun r ↦ by rw [one_mul]) hc hα
    fun _ ↦ (Real.exp_pos _).le

/-- Exponential decay is rapid. -/
theorem hasRapidDecay_exp {c : ℝ} (hc : 0 < c) :
    HasRapidDecay fun r ↦ Real.exp (-(c * r)) :=
  HasStretchedDecay.hasRapidDecay (C := 1) (c := c) (α := 1) (fun r ↦ by simp) hc one_pos
    fun _ ↦ (Real.exp_pos _).le

end ManyBody
