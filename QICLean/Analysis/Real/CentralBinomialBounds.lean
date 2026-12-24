/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import QICLean.Init.EmptyIndex

/-!
# Central binomial and trinomial probabilities

The numbers `qᵢ = C(2i, i)/4ⁱ` are the Taylor coefficients of `(1 - t)^{-1/2}`, and
`rᵢ = 9^{-i} ∑_b C(i, b)² C(2b, b)` is the sum of the squares of the trinomial probabilities
`i!/(a! b! c! 3ⁱ)`. We prove an upper bound of `(1 - t)^{-1/2}` by a Taylor polynomial and an
explicit remainder, the bounds `qᵢ² ≤ 1/(3i+1)` and `rᵢ ≤ 6/(7i+6)`, and deduce rational upper
bounds, uniform in `M`, for `∑_{i<M} qᵢ² rᵢ` and `∑_{i<M} qᵢ qᵢ₊₁ rᵢ₊₁`, and for the sums
`∑_{i<M} qᵢ³`, `∑_{i<M} qᵢ qᵢ₊₁²` and `∑_{i<M} qᵢ sᵢ` of dimension two, where `sᵢ` bounds the
moments of odd order.

## Main results

* `Real.one_div_sqrt_one_sub_le`, `Real.one_div_sqrt_one_sub_le'`
* `Real.centralProb_sq_le`, `Real.trinomialProb_le`
* `Real.sum_centralProb_sq_mul_le`, `Real.sum_centralProb_mul_succ_le`
* `Real.sum_centralProb_cube_le`, `Real.sum_centralProb_mul_succ_sq_le`,
  `Real.sum_centralProb_mul_oddMomentBound_le`
-/

@[expose] public section

namespace Real

/-- The probability `C(2i, i)/4ⁱ`. -/
noncomputable def centralProb (i : ℕ) : ℝ := (i.centralBinom : ℝ) / 4 ^ i

theorem centralProb_pos (i : ℕ) : 0 < centralProb i :=
  div_pos (Nat.cast_pos.mpr i.centralBinom_pos) (by positivity)

theorem centralProb_zero : centralProb 0 = 1 := by simp [centralProb]

theorem centralProb_succ (i : ℕ) :
    ((i : ℝ) + 1) * centralProb (i + 1) = ((i : ℝ) + 1 / 2) * centralProb i := by
  have h : ((i : ℝ) + 1) * (i + 1).centralBinom = 2 * (2 * i + 1) * i.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  rw [centralProb, centralProb, ← mul_div_assoc, h, pow_succ]
  field_simp
  ring

theorem centralProb_succ_le (i : ℕ) : centralProb (i + 1) ≤ centralProb i := by
  have h := centralProb_succ i
  have := centralProb_pos i
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hi
  rw [h]; nlinarith

theorem centralProb_le_one (i : ℕ) : centralProb i ≤ 1 :=
  (antitone_nat_of_succ_le centralProb_succ_le i.zero_le).trans_eq centralProb_zero

/-- `qᵢ² ≤ 1/(3i+1)`. -/
theorem centralProb_sq_le (i : ℕ) : centralProb i ^ 2 ≤ 1 / (3 * i + 1) := by
  induction i with
  | zero => simp [centralProb_zero]
  | succ i ih =>
    have h := centralProb_succ i
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [le_div_iff₀ (by positivity)] at ih ⊢
    have h2 : ((i : ℝ) + 1) ^ 2 * centralProb (i + 1) ^ 2 =
        ((i : ℝ) + 1 / 2) ^ 2 * centralProb i ^ 2 := by rw [← mul_pow, h, mul_pow]
    have hq := sq_nonneg (centralProb i)
    have hpos : 0 < ((i : ℝ) + 1) ^ 2 * (3 * i + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    push_cast
    calc ((i : ℝ) + 1) ^ 2 * (3 * i + 1) * (centralProb (i + 1) ^ 2 * (3 * (i + 1) + 1))
        = ((i : ℝ) + 1 / 2) ^ 2 * (3 * i + 4) * (centralProb i ^ 2 * (3 * i + 1)) := by
          linear_combination (3 * (i : ℝ) + 1) * (3 * i + 4) * h2
      _ ≤ ((i : ℝ) + 1 / 2) ^ 2 * (3 * i + 4) * 1 := by gcongr
      _ ≤ ((i : ℝ) + 1) ^ 2 * (3 * i + 1) * 1 := by nlinarith

private theorem hasDerivAt_sqrt_mul_sum (M : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t ↦ √(1 - t) * ∑ i ∈ Finset.range M, centralProb i * t ^ i)
      (-(M * centralProb M * t ^ (M - 1) / √(1 - t))) t := by
  have h1 : 0 < 1 - t := by linarith
  have hs : 0 < √(1 - t) := sqrt_pos.mpr h1
  have hsq : √(1 - t) ^ 2 = 1 - t := sq_sqrt h1.le
  induction M with
  | zero => simpa using hasDerivAt_const t (0 : ℝ)
  | succ M ih =>
    have hd : HasDerivAt (fun t ↦ √(1 - t)) (-1 / (2 * √(1 - t))) t :=
      ((hasDerivAt_id t).const_sub 1).sqrt h1.ne'
    have h := ih.add (hd.mul ((hasDerivAt_pow M t).const_mul (centralProb M)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    · have hq := centralProb_succ M
      have hM : (M : ℝ) * t ^ M = M * t ^ (M - 1) * t := by
        rcases M with _ | M
        · simp
        · rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
      rw [Nat.add_sub_cancel]
      push_cast
      rw [hq]
      field_simp
      rw [hsq]
      linear_combination 2 * centralProb M * hM
    · simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_range_succ, mul_add]

/-- `(1 - t)^{-1/2} ≤ ∑_{i<M} qᵢ tⁱ + q_M t^M/(1 - t)` for `0 ≤ t < 1`. -/
theorem one_div_sqrt_one_sub_le (M : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    1 / √(1 - t) ≤
      ∑ i ∈ Finset.range M, centralProb i * t ^ i + centralProb M * t ^ M / (1 - t) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h : 0 < 1 - t := by linarith
    have hs : √(1 - t) ≤ 1 := sqrt_le_one.mpr (by linarith)
    rw [Finset.sum_range_zero, zero_add, centralProb_zero, pow_zero, one_mul]
    refine one_div_le_one_div_of_le h ?_
    nlinarith [sq_sqrt h.le, sqrt_nonneg (1 - t)]
  let g : ℝ → ℝ := fun t ↦ √(1 - t) * ∑ i ∈ Finset.range M, centralProb i * t ^ i +
    centralProb M * (t ^ M / √(1 - t))
  have hd : ∀ x < 1, HasDerivAt g (centralProb M * x ^ M / (2 * (1 - x) * √(1 - x))) x := by
    intro x hx
    have h1 : 0 < 1 - x := by linarith
    have hs : 0 < √(1 - x) := sqrt_pos.mpr h1
    have hsq : √(1 - x) ^ 2 = 1 - x := sq_sqrt h1.le
    have hd : HasDerivAt (fun t ↦ √(1 - t)) (-1 / (2 * √(1 - x))) x :=
      ((hasDerivAt_id x).const_sub 1).sqrt h1.ne'
    have h := (hasDerivAt_sqrt_mul_sum M hx).add
      (((hasDerivAt_pow M x).div hd hs.ne').const_mul (centralProb M))
    refine h.congr_deriv ?_
    generalize √(1 - x) = s at hs hsq ⊢
    rw [← hsq]
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx ↦ (hd x hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx' := interior_subset hx
    rw [(hd x hx'.2).deriv]
    have h1 : 0 < 1 - x := by linarith [hx'.2]
    have := centralProb_pos M
    have := hx'.1
    positivity
  have hle := hmono ⟨le_rfl, one_pos⟩ ⟨h0, h1⟩ h0
  have hg0 : g 0 = 1 := by
    have : ∑ i ∈ Finset.range M, centralProb i * (0 : ℝ) ^ i = 1 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hM) fun i _ hi ↦ by
        rw [zero_pow hi, mul_zero], pow_zero, mul_one, centralProb_zero]
    simp only [g, this, zero_pow hM.ne', sub_zero, sqrt_one, zero_div, mul_zero, add_zero, mul_one]
  rw [hg0] at hle
  have h : 0 < 1 - t := by linarith
  have hs : 0 < √(1 - t) := sqrt_pos.mpr h
  have hsq : √(1 - t) ^ 2 = 1 - t := sq_sqrt h.le
  rw [div_le_iff₀ hs]
  refine hle.trans (le_of_eq ?_)
  have h2 : centralProb M * t ^ M / (1 - t) * √(1 - t) = centralProb M * (t ^ M / √(1 - t)) := by
    nth_rewrite 1 [← hsq]
    field_simp
  rw [add_mul, h2, mul_comm (∑ i ∈ Finset.range M, _)]

/-- A Taylor polynomial with a remainder that is integrable in dimension two:
`(1 - t)^{-1/2} ≤ ∑_{i<M} qᵢ tⁱ + √q_M (1 - t)^{-3/4}` for `0 ≤ t < 1`. -/
theorem one_div_sqrt_one_sub_le' (M : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    1 / √(1 - t) ≤ ∑ i ∈ Finset.range M, centralProb i * t ^ i +
      √(centralProb M) * (1 - t) ^ (-(3 / 4) : ℝ) := by
  have h2 : 0 < 1 - t := by linarith
  have hq := centralProb_pos M
  have hS : 0 ≤ ∑ i ∈ Finset.range M, centralProb i * t ^ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (centralProb_pos i).le (pow_nonneg h0 i)
  have hb := one_div_sqrt_one_sub_le M h0 h1
  have hb' : centralProb M * t ^ M / (1 - t) ≤ centralProb M / (1 - t) := by
    gcongr; exact mul_le_of_le_one_right hq.le (pow_le_one₀ h0 h1.le)
  set x := 1 / √(1 - t) with hx
  have hx0 : 0 < x := by positivity
  set a := x - ∑ i ∈ Finset.range M, centralProb i * t ^ i with ha
  suffices a ≤ √(centralProb M) * (1 - t) ^ (-(3 / 4) : ℝ) by linarith
  rcases le_or_gt a 0 with h | h
  · exact h.trans (by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  have e1 : ((1 - t) ^ (-(3 / 4) : ℝ)) ^ 2 = x * (1 / (1 - t)) := by
    rw [hx, sqrt_eq_rpow, one_div (_ ^ _), one_div (1 - t), ← rpow_neg h2.le,
      ← rpow_neg_one (1 - t),
      ← rpow_add h2, ← rpow_natCast, ← rpow_mul h2.le]
    norm_num
  rw [mul_pow, sq_sqrt hq.le, e1, sq]
  calc a * a ≤ x * (centralProb M / (1 - t)) :=
        mul_le_mul (by linarith) (by linarith) h.le hx0.le
    _ = _ := by ring

/-- `qᵢ → 0`. -/
theorem tendsto_centralProb : Filter.Tendsto centralProb Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun i : ℕ ↦ √(1 / ((i : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.sqrt
  refine squeeze_zero (fun i ↦ (centralProb_pos i).le) (fun i ↦ le_sqrt_of_sq_le ?_) h1
  refine (centralProb_sq_le i).trans ?_
  gcongr
  linarith [i.cast_nonneg (α := ℝ)]

/-! ### Trinomial probabilities -/

/-- The sum `9^{-i} ∑_b C(i, b)² C(2b, b)` of the squares of the trinomial probabilities. -/
noncomputable def trinomialProb (i : ℕ) : ℝ :=
  (∑ b ∈ Finset.range (i + 1), (i.choose b : ℝ) ^ 2 * b.centralBinom) / 9 ^ i

theorem trinomialProb_nonneg (i : ℕ) : 0 ≤ trinomialProb i := by
  rw [trinomialProb]; positivity

private def TriBound (φ : ℝ) (i : ℕ) : Prop :=
  ∀ a b c : ℕ, a + b + c = i →
    (i.factorial : ℝ) ≤ φ * 3 ^ i * (a.factorial * b.factorial * c.factorial)

private theorem TriBound.succ {φ φ' : ℝ} {i : ℕ} (h : TriBound φ i)
    (hφ : ∀ k : ℕ, i + 1 ≤ 3 * k → ((i : ℝ) + 1) * φ ≤ φ' * (3 * k)) : TriBound φ' (i + 1) := by
  -- the step removes one element from a largest part
  have key : ∀ a b c : ℕ, a + b + c = i + 1 → i + 1 ≤ 3 * a →
      ((i + 1).factorial : ℝ) ≤ φ' * 3 ^ (i + 1) * (a.factorial * b.factorial * c.factorial) := by
    intro a b c habc ha
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h1 := h a b c (by omega)
    have h2 := hφ (a + 1) ha
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast at h2 ⊢
    calc ((i : ℝ) + 1) * i.factorial
        ≤ (i + 1) * (φ * 3 ^ i * (a.factorial * b.factorial * c.factorial)) := by gcongr
      _ = (i + 1) * φ * (3 ^ i * (a.factorial * b.factorial * c.factorial)) := by ring
      _ ≤ φ' * (3 * (a + 1)) * (3 ^ i * (a.factorial * b.factorial * c.factorial)) := by gcongr
      _ = _ := by ring
  intro a b c habc
  rcases (by omega : i + 1 ≤ 3 * a ∨ i + 1 ≤ 3 * b ∨ i + 1 ≤ 3 * c) with h' | h' | h'
  · exact key a b c habc h'
  · convert key b a c (by omega) h' using 2; ring
  · convert key c a b (by omega) h' using 2; ring

private theorem triBound (m : ℕ) : TriBound (2 / (7 * m + 2)) (3 * m) ∧
    TriBound (2 * (3 * m + 1) / ((7 * m + 2) * (3 * m + 3))) (3 * m + 1) ∧
    TriBound (2 * (3 * m + 1) * (3 * m + 2) / ((7 * m + 2) * (3 * m + 3) ^ 2)) (3 * m + 2) := by
  have h12 : ∀ m : ℕ, TriBound (2 / (7 * m + 2)) (3 * m) →
      TriBound (2 * (3 * m + 1) / ((7 * m + 2) * (3 * m + 3))) (3 * m + 1) ∧
      TriBound (2 * (3 * m + 1) * (3 * m + 2) / ((7 * m + 2) * (3 * m + 3) ^ 2)) (3 * m + 2) := by
    intro m h
    have h1 : TriBound (2 * (3 * m + 1) / ((7 * m + 2) * (3 * m + 3))) (3 * m + 1) := by
      refine h.succ fun k hk ↦ ?_
      have hk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
      push_cast
      calc (3 * (m : ℝ) + 1) * (2 / (7 * m + 2))
          = 2 * (3 * m + 1) / ((7 * m + 2) * (3 * m + 3)) * (3 * (m + 1)) := by field_simp
        _ ≤ _ := by gcongr
    refine ⟨h1, h1.succ fun k hk ↦ ?_⟩
    have hk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
    push_cast
    calc (3 * (m : ℝ) + 1 + 1) * (2 * (3 * m + 1) / ((7 * m + 2) * (3 * m + 3)))
        = 2 * (3 * m + 1) * (3 * m + 2) / ((7 * m + 2) * (3 * m + 3) ^ 2) * (3 * (m + 1)) := by
          field_simp; ring
      _ ≤ _ := by gcongr
  have h0 : ∀ m : ℕ, TriBound (2 / (7 * m + 2)) (3 * m) := by
    intro m
    induction m with
    | zero =>
      intro a b c h
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      simp
    | succ m ih =>
      refine (h12 m ih).2.succ fun k hk ↦ ?_
      have hk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
      push_cast
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      calc (3 * (m : ℝ) + 2 + 1) * (2 * (3 * m + 1) * (3 * m + 2) /
            ((7 * m + 2) * (3 * m + 3) ^ 2))
          = 2 * (3 * m + 1) * (3 * m + 2) / ((7 * m + 2) * (3 * m + 3)) := by field_simp; ring
        _ ≤ 2 / (7 * (m + 1) + 2) * (3 * (m + 1)) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hm hm]
        _ ≤ _ := by gcongr
  exact ⟨h0 m, h12 m (h0 m)⟩

private theorem triBound' (i : ℕ) : TriBound (6 / (7 * i + 6)) i := by
  have mono : ∀ {φ φ' : ℝ} {i : ℕ}, TriBound φ i → φ ≤ φ' → TriBound φ' i := fun h hφ a b c hi ↦
    (h a b c hi).trans (by gcongr)
  obtain ⟨m, h | h | h⟩ : ∃ m, i = 3 * m ∨ i = 3 * m + 1 ∨ i = 3 * m + 2 := ⟨i / 3, by omega⟩
  all_goals
    subst h
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    obtain ⟨h1, h2, h3⟩ := triBound m
  · refine mono h1 ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine mono h2 ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hm hm]
  · refine mono h3 ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]

/-- `rᵢ ≤ 6/(7i+6)`. -/
theorem trinomialProb_le (i : ℕ) : trinomialProb i ≤ 6 / (7 * i + 6) := by
  set φ : ℝ := 6 / (7 * i + 6) with hφ
  have hφ0 : 0 ≤ φ := by positivity
  have hT : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (a + 1),
      (i.choose a : ℝ) * a.choose b ≤ φ * 3 ^ i := by
    intro a ha b hb
    have ha' : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
    have hb' : b ≤ a := by simpa [Nat.lt_succ_iff] using hb
    have h := triBound' i (i - a) b (a - b) (by omega)
    have h1 : (i.choose a : ℝ) * a.factorial * (i - a).factorial = i.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
    have h2 : (a.choose b : ℝ) * b.factorial * (a - b).factorial = a.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb'
    have hpos : (0 : ℝ) < (i - a).factorial * b.factorial * (a - b).factorial := by positivity
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) hpos
    rw [← h1, ← h2]; ring
  have hsum : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) ^ 2 * a.centralBinom ≤
      φ * 3 ^ i * 3 ^ i := by
    have h3 : (3 : ℝ) ^ i = ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (a + 1),
        (i.choose a : ℝ) * a.choose b := by
      have h2 : ∀ a : ℕ, ∑ b ∈ Finset.range (a + 1), (a.choose b : ℝ) = 2 ^ a := fun a ↦ by
        exact_mod_cast Nat.sum_range_choose a
      simp only [← Finset.mul_sum, h2]
      rw [show (3 : ℝ) = 2 + 1 by norm_num, add_pow]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [one_pow, mul_one, mul_comm]
    nth_rewrite 2 [h3]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hc : (a.centralBinom : ℝ) = ∑ b ∈ Finset.range (a + 1), (a.choose b : ℝ) ^ 2 := by
      rw [Nat.centralBinom, ← Nat.sum_range_choose_sq]; push_cast; rfl
    rw [hc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [← mul_pow, sq]
    exact mul_le_mul_of_nonneg_right (hT a ha b hb) (by positivity)
  rw [trinomialProb, div_le_iff₀ (by positivity)]
  refine hsum.trans (le_of_eq ?_)
  rw [mul_assoc, ← mul_pow]; norm_num

/-! ### Explicit upper bounds -/

/-- A telescoping bound: `∑_{i<M} fᵢ ≤ ∑_{i<m} fᵢ + 2/(7m)` if `fᵢ ≤ (2/7)/(i(i+1))`. -/
private theorem sum_range_le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {m : ℕ} (hm : 0 < m)
    (h : ∀ i, m ≤ i → f i ≤ 2 / 7 / (i * (i + 1))) (M : ℕ) :
    ∑ i ∈ Finset.range M, f i ≤ ∑ i ∈ Finset.range m, f i + 2 / 7 / m := by
  have key : ∀ k, ∑ i ∈ Finset.range (m + k), f i ≤
      ∑ i ∈ Finset.range m, f i + 2 / 7 / m - 2 / 7 / (m + k : ℕ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ]
      have h1 := h (m + k) (by omega)
      have hpos : (0 : ℝ) < (m + k : ℕ) := by exact_mod_cast (by omega : 0 < m + k)
      have h2 : (2 : ℝ) / 7 / ((m + k : ℕ) * ((m + k : ℕ) + 1)) =
          2 / 7 / (m + k : ℕ) - 2 / 7 / (m + k + 1 : ℕ) := by
        rw [Nat.cast_add_one (m + k)]
        field_simp; ring
      linarith
  have hsub : ∑ i ∈ Finset.range M, f i ≤ ∑ i ∈ Finset.range (m + M), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ hf i
  have : (0 : ℝ) ≤ 2 / 7 / (m + M : ℕ) := by positivity
  linarith [key M]

private theorem centralProb_sq_mul_le {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    centralProb i ^ 2 * trinomialProb j ≤ 2 / 7 / (i * (i + 1)) := by
  have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hj : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  calc _ ≤ 1 / (3 * (i : ℝ) + 1) * (6 / (7 * j + 6)) :=
        mul_le_mul (centralProb_sq_le i) (trinomialProb_le j) (trinomialProb_nonneg j)
          (by positivity)
    _ ≤ 1 / (3 * (i : ℝ) + 1) * (6 / (7 * i + 6)) := by gcongr
    _ ≤ _ := by
      rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- `∑_{i<M} qᵢ² rᵢ ≤ 1.1694`, for every `M`. -/
theorem sum_centralProb_sq_mul_le (M : ℕ) :
    ∑ i ∈ Finset.range M, centralProb i ^ 2 * trinomialProb i ≤ 11694 / 10000 := by
  refine (sum_range_le (fun i ↦ mul_nonneg (sq_nonneg _) (trinomialProb_nonneg i))
    (m := 12) (by norm_num) (fun i hi ↦ centralProb_sq_mul_le (by omega) le_rfl) M).trans ?_
  have h : (∑ i ∈ Finset.range 12, ((i.centralBinom : ℚ) / 4 ^ i) ^ 2 *
      ((∑ b ∈ Finset.range (i + 1), (i.choose b : ℚ) ^ 2 * b.centralBinom) / 9 ^ i)) +
        2 / 7 / 12 ≤ 11694 / 10000 := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

/-- `∑_{i<M} qᵢ qᵢ₊₁ rᵢ₊₁ ≤ 0.2672`, for every `M`. -/
theorem sum_centralProb_mul_succ_le (M : ℕ) :
    ∑ i ∈ Finset.range M, centralProb i * (centralProb (i + 1) * trinomialProb (i + 1)) ≤
      2672 / 10000 := by
  refine (sum_range_le (m := 12) (fun i ↦ mul_nonneg (centralProb_pos i).le
    (mul_nonneg (centralProb_pos _).le (trinomialProb_nonneg _))) (by norm_num)
    (fun i hi ↦ ?_) M).trans ?_
  · refine le_trans ?_ (centralProb_sq_mul_le (i := i) (j := i + 1) (by omega) (by omega))
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (centralProb_succ_le i)
      (centralProb_pos i).le) (trinomialProb_nonneg _)
  · have h : (∑ i ∈ Finset.range 12, ((i.centralBinom : ℚ) / 4 ^ i) *
        (((i + 1).centralBinom : ℚ) / 4 ^ (i + 1) *
        ((∑ b ∈ Finset.range (i + 1 + 1), ((i + 1).choose b : ℚ) ^ 2 * b.centralBinom) /
          9 ^ (i + 1)))) + 2 / 7 / 12 ≤ 2672 / 10000 := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'

/-- `(i + 1/2) qᵢ²` is decreasing. -/
private theorem centralProb_sq_mul_le_of_le {m i : ℕ} (h : m ≤ i) :
    centralProb i ^ 2 * (i + 1 / 2) ≤ centralProb m ^ 2 * (m + 1 / 2) := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    refine le_trans ?_ ih
    have h3 := centralProb_succ i
    have h5 : centralProb (i + 1) = (i + 1 / 2) * centralProb i / (i + 1) := by
      rw [eq_div_iff (by positivity), mul_comm]; exact h3
    rw [h5, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast
    have hc : 0 ≤ centralProb i ^ 2 * ((i : ℝ) + 1 / 2) := by positivity
    nlinarith

/-- `∑_{i<M} fᵢ ≤ ∑_{i<m} fᵢ + 2(m+1) q_m³` if `0 ≤ fᵢ ≤ qᵢ³`: for `i ≥ m`, `qᵢ³` is at most
`(m + 1/2) q_m² qᵢ/(i + 1/2)`, and `qᵢ/(2(i+1)) = qᵢ - qᵢ₊₁`. -/
private theorem sum_range_le_of_le_cube {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ centralProb i ^ 3) (m M : ℕ) :
    ∑ i ∈ Finset.range M, f i ≤
      ∑ i ∈ Finset.range m, f i + 2 * (m + 1) * centralProb m ^ 3 := by
  have key : ∀ k, ∑ i ∈ Finset.range (m + k), f i ≤ ∑ i ∈ Finset.range m, f i +
      2 * (m + 1) * centralProb m ^ 2 * (centralProb m - centralProb (m + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ]
      have h1 := h (m + k)
      have hq := centralProb_pos (m + k)
      have hqm := centralProb_pos m
      have h2 := centralProb_sq_mul_le_of_le (Nat.le_add_right m k)
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have h5 : centralProb (m + k + 1) =
          ((m + k : ℕ) + 1 / 2) * centralProb (m + k) / ((m + k : ℕ) + 1) := by
        rw [eq_div_iff (by positivity), mul_comm]; exact centralProb_succ (m + k)
      have h4 : centralProb (m + k) ^ 3 ≤ 2 * (m + 1) * centralProb m ^ 2 *
          (centralProb (m + k) - centralProb (m + k + 1)) := by
        rw [h5]
        push_cast at h2 ⊢
        have h6 : centralProb (m + k) ^ 2 ≤
            (m + 1) * centralProb m ^ 2 / ((m : ℝ) + k + 1) := by
          rw [le_div_iff₀ (by positivity)]
          have h7 : centralProb (m + k) ^ 2 ≤ centralProb m ^ 2 := by
            refine le_of_mul_le_mul_right (h2.trans ?_) (by positivity : (0 : ℝ) < m + k + 1 / 2)
            gcongr
            linarith
          linarith
        calc _ = centralProb (m + k) ^ 2 * centralProb (m + k) := by ring
          _ ≤ (m + 1) * centralProb m ^ 2 / ((m : ℝ) + k + 1) * centralProb (m + k) := by gcongr
          _ = _ := by field_simp; ring
      linarith
  have hsub : ∑ i ∈ Finset.range M, f i ≤ ∑ i ∈ Finset.range (m + M), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ hf i
  have : 0 ≤ 2 * ((m : ℝ) + 1) * centralProb m ^ 2 * centralProb (m + M) := by
    have := centralProb_pos (m + M)
    positivity
  linarith [key M]

/-- `∑_{i<M} qᵢ³ ≤ 1.3933`, uniformly in `M`. -/
theorem sum_centralProb_cube_le (M : ℕ) :
    ∑ i ∈ Finset.range M, centralProb i ^ 3 ≤ 13933 / 10000 := by
  refine (sum_range_le_of_le_cube (fun i ↦ pow_nonneg (centralProb_pos i).le 3)
    (fun i ↦ le_rfl) 200 M).trans ?_
  have h : (∑ i ∈ Finset.range 200, ((i.centralBinom : ℚ) / 4 ^ i) ^ 3 : ℚ) +
      2 * (200 + 1) * (((200 : ℕ).centralBinom : ℚ) / 4 ^ 200) ^ 3 ≤ 13933 / 10000 := by
    decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

/-- `∑_{i<M} qᵢ qᵢ₊₁² ≤ 0.55126`, uniformly in `M`. -/
theorem sum_centralProb_mul_succ_sq_le (M : ℕ) :
    ∑ i ∈ Finset.range M, centralProb i * centralProb (i + 1) ^ 2 ≤ 55126 / 100000 := by
  refine (sum_range_le_of_le_cube
    (fun i ↦ mul_nonneg (centralProb_pos i).le (sq_nonneg _)) (fun i ↦ ?_) 200 M).trans ?_
  · rw [show centralProb i ^ 3 = centralProb i * centralProb i ^ 2 by ring]
    have := centralProb_pos (i + 1)
    have := centralProb_pos i
    gcongr
    exact centralProb_succ_le i
  have h : (∑ i ∈ Finset.range 200, ((i.centralBinom : ℚ) / 4 ^ i) *
      (((i + 1).centralBinom : ℚ) / 4 ^ (i + 1)) ^ 2 : ℚ) +
      2 * (200 + 1) * (((200 : ℕ).centralBinom : ℚ) / 4 ^ 200) ^ 3 ≤ 55126 / 100000 := by
    decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

/-- Bounds for the averages of `|cos a cos b|^{2i+1}`: the exact value `(2/(π(2i+1)qᵢ))²` for
`i < 4`, and `qᵢ qᵢ₊₁` for larger `i`. -/
noncomputable def oddMomentBound (i : ℕ) : ℝ :=
  if i < 4 then (2 / (π * ((2 * i + 1) * centralProb i))) ^ 2
  else centralProb i * centralProb (i + 1)

/-- `∑_{i<M} qᵢ sᵢ ≤ 0.7428` for the bounds `sᵢ` of the odd moments, uniformly in `M`. -/
theorem sum_centralProb_mul_oddMomentBound_le (M : ℕ) :
    ∑ i ∈ Finset.range M, centralProb i * oddMomentBound i ≤ 7428 / 10000 := by
  have hnonneg : ∀ i, 0 ≤ centralProb i * oddMomentBound i := fun i ↦ by
    have := centralProb_pos i
    have := centralProb_pos (i + 1)
    unfold oddMomentBound
    split_ifs <;> positivity
  have hπ : (4 / π ^ 2 : ℝ) ≤ 4 / (3141592 / 1000000) ^ 2 := by
    have := pi_gt_d6
    gcongr
    linarith
  let f : ℕ → ℝ := fun i ↦ centralProb i ^ 2 * centralProb (i + 1)
  have hf : ∀ i, 0 ≤ f i := fun i ↦ by
    have := centralProb_pos (i + 1); positivity
  have htail := sum_range_le_of_le_cube hf (fun i ↦ by
    have := centralProb_succ_le i
    simp only [f]
    rw [pow_succ (centralProb i) 2]
    gcongr) 200 (4 + M)
  rw [Finset.sum_range_add, show (200 : ℕ) = 4 + 196 by rfl, Finset.sum_range_add,
    add_assoc, add_le_add_iff_left] at htail
  have hsplit : ∑ i ∈ Finset.range M, centralProb i * oddMomentBound i ≤
      ∑ i ∈ Finset.range 4, centralProb i * oddMomentBound i +
        ∑ i ∈ Finset.range M, f (4 + i) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left M 4))
      fun i _ _ ↦ hnonneg i).trans (le_of_eq ?_)
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [oddMomentBound, ite_eq_right (by omega)]
    ring
  have hhead : ∑ i ∈ Finset.range 4, centralProb i * oddMomentBound i ≤
      4 / (3141592 / 1000000) ^ 2 *
        ∑ i ∈ Finset.range 4, 1 / ((2 * (i : ℝ) + 1) ^ 2 * centralProb i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hq := centralProb_pos i
    have := pi_pos
    rw [oddMomentBound, ite_eq_left (Finset.mem_range.mp hi)]
    calc _ = 4 / π ^ 2 * (1 / ((2 * (i : ℝ) + 1) ^ 2 * centralProb i)) := by field_simp; ring
      _ ≤ _ := by gcongr
  refine (hsplit.trans (add_le_add hhead htail)).trans ?_
  have h : (4 / (3141592 / 1000000) ^ 2 * ∑ i ∈ Finset.range 4,
      1 / ((2 * (i : ℚ) + 1) ^ 2 * ((i.centralBinom : ℚ) / 4 ^ i)) : ℚ) +
      (∑ i ∈ Finset.range 196, ((4 + i).centralBinom / 4 ^ (4 + i) : ℚ) ^ 2 *
        ((4 + i + 1).centralBinom / 4 ^ (4 + i + 1) : ℚ) +
      2 * (((4 + 196 : ℕ) : ℚ) + 1) * ((4 + 196).centralBinom / 4 ^ (4 + 196) : ℚ) ^ 3) ≤
        7428 / 10000 := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  simp only [f, centralProb]
  push_cast
  exact h'

end Real
