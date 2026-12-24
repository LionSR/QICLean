/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Analysis.Real.StretchedExponentialSummability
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
* `ManyBody.HasRapidDecay.tendsto_zero` — rapid decay implies convergence to zero.
* `ManyBody.HasRapidDecay.exists_antitone_majorant` — a nonincreasing majorant.
* `ManyBody.HasRapidDecay.exists_antitone_tail` — a nonincreasing majorant of the tail sums.
* `ManyBody.HasStretchedDecay.hasRapidDecay` — stretched-exponential decay is rapid.
-/

@[expose] public section

namespace ManyBody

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
`0` can be taken at least `1`. -/
theorem exists_antitone_majorant (hf : HasRapidDecay f) :
    ∃ F : ℕ → ℝ, HasRapidDecay F ∧ Antitone F ∧ (∀ r, 0 ≤ F r) ∧ 1 ≤ F 0 ∧ ∀ r, |f r| ≤ F r := by
  obtain ⟨B, -, hB⟩ := hf.exists_nonneg_bound 0
  simp only [pow_zero, div_one] at hB
  set h : ℕ → ℝ := fun r ↦ max |f r| (if r = 0 then 1 else 0)
  have hh0 (r : ℕ) : 0 ≤ h r := (abs_nonneg _).trans (le_max_left _ _)
  have hbdd (l : ℕ) : BddAbove (Set.range fun m ↦ h (l + m)) := by
    refine ⟨max B 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact max_le_max (hB _) (by split_ifs <;> norm_num)
  refine ⟨fun l ↦ ⨆ m, h (l + m), fun q ↦ ?_, fun a b hab ↦ ciSup_le fun m ↦ ?_, fun r ↦ ?_, ?_,
    fun r ↦ ?_⟩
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

/-- **Tail sums.** The tail sums of a nonnegative function of rapid decay have a nonincreasing
majorant of rapid decay. -/
theorem exists_antitone_tail (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ F : ℕ → ℝ, HasRapidDecay F ∧ Antitone F ∧ (∀ r, 0 ≤ F r) ∧
      ∀ q N, ∑ r ∈ Finset.Ico q N, f r ≤ F q := by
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
    fun q ↦ tsum_nonneg fun _ ↦ hf0 _, fun q N ↦ ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hbound p
    refine ⟨C * ∑' r : ℕ, 1 / ((r : ℝ) + 1) ^ 2, fun q ↦ ?_⟩
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ hf0 _), mul_div_right_comm, ← tsum_mul_left]
    exact (hsum q).tsum_le_tsum (hC q) (hS.mul_left _)
  · rw [(hsum q).tsum_eq_zero_add]
    simpa only [add_zero, add_assoc, add_comm 1] using le_add_of_nonneg_left (hf0 q)
  · rw [Finset.sum_Ico_eq_sum_range]
    exact (hsum q).sum_le_tsum _ fun _ _ ↦ hf0 _

end HasRapidDecay

/-- A nonnegative function of stretched-exponential decay has rapid decay. -/
theorem HasStretchedDecay.hasRapidDecay {f : ℕ → ℝ} {C c α : ℝ} (hf : HasStretchedDecay f C c α)
    (hc : 0 < c) (hα : 0 < α) (hf0 : ∀ r, 0 ≤ f r) : HasRapidDecay f := fun q ↦ by
  obtain ⟨M, -, hM⟩ := Real.exists_one_add_pow_mul_exp_neg_rpow_le hc hα q
  refine ⟨|C| * M, fun r ↦ ?_⟩
  rw [abs_of_nonneg (hf0 r), le_div_iff₀ (by positivity)]
  calc f r * ((r : ℝ) + 1) ^ q
      ≤ |C| * Real.exp (-(c * (r : ℝ) ^ α)) * ((r : ℝ) + 1) ^ q := by
        gcongr
        exact (hf r).trans (by gcongr; exact le_abs_self C)
    _ = |C| * (((r : ℝ) + 1) ^ q * Real.exp (-(c * (r : ℝ) ^ α))) := by ring
    _ ≤ |C| * M := mul_le_mul_of_nonneg_left (hM r (Nat.cast_nonneg r)) (abs_nonneg C)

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
