/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Product formulas with separate growth rates

If `‖exp(s z Aᵢ)‖ ≤ exp(s gᵢ)` on `0 ≤ s ≤ 1`, both product formula errors have
one growth factor `exp(∑ gᵢ)`. The rates may have either sign. In any unital
Banach algebra with `‖1‖ = 1` one can always take `gᵢ = ‖z‖ ‖Aᵢ‖`.

First use the uniform-bound Lie estimate at arbitrarily small steps to show
that sums of generators of contractions also generate contractions. Then
subtract `gᵢ` times the identity from each `z Aᵢ`. This leaves the commutators
unchanged and scales the exact and approximate evolutions by the same scalar.
Thus the contractive estimates apply with their full constants.
-/

@[expose] public section

open NormedSpace Set

namespace ProductFormula

variable {𝔸 κ : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  (A : κ → 𝔸) (l : List κ)

section Contractive

variable [NormOneClass 𝔸]

private theorem norm_step_le_one {w : ℂ}
    (h : ∀ i ∈ l, ‖exp (w • A i)‖ ≤ 1) : ‖step A l w‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [step_cons]
    exact (norm_mul_le _ _).trans ((mul_le_mul
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))) (h i List.mem_cons_self)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

variable [CompleteSpace 𝔸]

/-- If the individual exponentials are contractive up to time one, so is
the exponential of the sum. No commutation hypothesis is required. -/
theorem norm_exp_gen_le_one (h : ∀ i ∈ l, ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • A i)‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖exp (r • gen A l)‖ ≤ 1 := by
  have hN := normSum_nonneg A l
  have hC := commSum_nonneg A l
  let B := Real.exp (((l.length : ℝ) + 3) * normSum A l)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (B * commSum A l / ε)
  have hn0 : 0 < n := by
    have h0 : 0 ≤ B := (Real.exp_pos _).le
    exact Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hs : r / n ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hnR.le,
    (div_le_one hnR).mpr (hr.2.trans hn1)⟩
  have hstep : ‖step A l ((r : ℂ) / n)‖ ≤ 1 := by
    refine norm_step_le_one A l fun i hi ↦ ?_
    simpa only [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_natCast] using h i hi _ hs
  have hlie : ‖lie A l (r : ℂ) n‖ ≤ 1 :=
    (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hstep n).trans_eq (one_pow n))
  have hM := expBound_exp_normSum A l ((r : ℂ) / n)
  have he := norm_lie_sub_exp_le A hn0 hM (Real.one_le_exp (by positivity))
  rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr.1] at he
  have hB : Real.exp (r / n * normSum A l) ^ (l.length * n + 3) ≤ B := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    calc
      _ = ((l.length : ℝ) + 3 / n) * r * normSum A l := by field_simp
      _ ≤ ((l.length : ℝ) + 3) * 1 * normSum A l := by
        have hr0 := hr.1
        gcongr
        · exact div_le_self (by norm_num) hn1
        · exact hr.2
      _ = _ := by rw [mul_one]
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  rw [← Complex.coe_smul]
  refine (norm_le_norm_sub_add _ (lie A l (r : ℂ) n)).trans ?_
  rw [norm_sub_rev, add_comm]
  refine add_le_add hlie (he.trans ?_)
  have hr0 := hr.1
  calc
    _ ≤ B / n * 1 ^ 2 * commSum A l := by
      gcongr
      · linarith
      · exact hr.2
    _ = B * commSum A l / n := by ring
    _ ≤ ε := (div_le_iff₀ hnR).mpr (by rw [mul_comm ε]; exact ((div_lt_iff₀ hε).mp hn).le)

/-- It suffices to impose contractivity on the individual factors, including
for repeated indices and empty sublists. -/
theorem expBound_one_of_forall (h : ∀ i ∈ l, ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • A i)‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ExpBound A l (r : ℂ) 1 := by
  intro l' hl' s hs
  rw [Complex.coe_smul, smul_smul]
  exact norm_exp_gen_le_one A l' (fun i hi ↦ h i (hl'.subset hi))
    ⟨mul_nonneg hs.1 hr.1, (mul_le_of_le_one_left hr.1 hs.2).trans hr.2⟩

end Contractive


section Shift

variable (g : κ → ℝ) (z : ℂ)

private noncomputable def shifted (i : κ) : 𝔸 :=
  algebraMap ℂ 𝔸 (-(g i : ℂ)) + z • A i

private theorem gen_shifted :
    gen (shifted A g z) l = algebraMap ℂ 𝔸 (-((l.map g).sum : ℂ)) + z • gen A l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [gen_cons, gen_cons, ih, List.map_cons, List.sum_cons, Complex.ofReal_add, neg_add,
      map_add, smul_add, shifted]
    abel

private theorem comm_add_scalar (a b : ℂ) (x y : 𝔸) :
    (algebraMap ℂ 𝔸 a + x) * (algebraMap ℂ 𝔸 b + y) -
      (algebraMap ℂ 𝔸 b + y) * (algebraMap ℂ 𝔸 a + x) = x * y - y * x := by
  simp only [add_mul, mul_add, ← map_mul, mul_comm a b,
    Algebra.commutes a y, Algebra.commutes b x]
  abel

private theorem commSum_shifted :
    commSum (shifted A g z) l = ‖z‖ ^ 2 * commSum A l := by
  rw [← commSum_smul]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [commSum_cons, commSum_cons, ih]
    simp only [shifted, comm_add_scalar]

private theorem nestedCommSum_shifted :
    nestedCommSum (shifted A g z) l = ‖z‖ ^ 3 * nestedCommSum A l := by
  rw [← nestedCommSum_smul]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [nestedCommSum_cons, nestedCommSum_cons, ih, gen_shifted, gen_smul, shifted]
    have h (a : ℂ) (x y : 𝔸) :
        x * (algebraMap ℂ 𝔸 a + y) - (algebraMap ℂ 𝔸 a + y) * x = x * y - y * x := by
      simpa only [map_zero, zero_add] using comm_add_scalar 0 a x y
    simp only [strangDefect, comm_add_scalar]
    simp only [h]

variable [CompleteSpace 𝔸]

private theorem exp_shifted (w : ℂ) (a : ℝ) (x : 𝔸) :
    exp (w • (algebraMap ℂ 𝔸 (-(a : ℂ)) + z • x)) =
      Complex.exp (w * -(a : ℂ)) • exp ((w * z) • x) := by
  rw [smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
    ← Algebra.algebraMap_eq_smul_one, exp_algebraMap_add]

private theorem step_shifted (w : ℂ) :
    step (shifted A g z) l w =
      Complex.exp (w * -((l.map g).sum : ℂ)) • step A l (w * z) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [step_cons, step_cons, ih, shifted, exp_shifted, smul_mul_smul_comm,
      ← Complex.exp_add, List.map_cons, List.sum_cons, Complex.ofReal_add]
    congr 2
    ring

private theorem symmStep_shifted (w : ℂ) :
    symmStep (shifted A g z) l w =
      Complex.exp (w * -((l.map g).sum : ℂ)) • symmStep A l (w * z) := by
  rw [symmStep, symmStep, step_shifted, step_shifted, List.map_reverse, List.sum_reverse,
    smul_mul_smul_comm, ← Complex.exp_add, div_mul_eq_mul_div w 2 z]
  congr 2
  ring

omit [CompleteSpace 𝔸] in
private theorem shift_pow {n : ℕ} (hn : 0 < n) (a : ℝ) (x : 𝔸) :
    (Complex.exp (1 / (n : ℂ) * -(a : ℂ)) • x) ^ n =
      Complex.exp (-(a : ℂ)) • x ^ n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [smul_pow, ← Complex.exp_natCast_mul]
  congr 2
  field_simp

omit [CompleteSpace 𝔸] in
private theorem norm_shift_sub (a : ℝ) (x y : 𝔸) :
    ‖Complex.exp (-(a : ℂ)) • x - Complex.exp (-(a : ℂ)) • y‖ =
      ‖x - y‖ / Real.exp a := by
  rw [← smul_sub, norm_smul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    Real.exp_neg, div_eq_inv_mul]

private theorem lie_error_shifted {n : ℕ} (hn : 0 < n) :
    ‖lie (shifted A g z) l 1 n - exp ((1 : ℂ) • gen (shifted A g z) l)‖ =
      ‖lie A l z n - exp (z • gen A l)‖ / Real.exp (l.map g).sum := by
  rw [lie, lie, step_shifted, shift_pow hn, gen_shifted, one_smul, exp_algebraMap_add,
    div_mul_eq_mul_div, one_mul, norm_shift_sub]

private theorem strang_error_shifted {n : ℕ} (hn : 0 < n) :
    ‖strang (shifted A g z) l 1 n - exp ((1 : ℂ) • gen (shifted A g z) l)‖ =
      ‖strang A l z n - exp (z • gen A l)‖ / Real.exp (l.map g).sum := by
  rw [strang, strang, symmStep_shifted, shift_pow hn, gen_shifted, one_smul, exp_algebraMap_add,
    div_mul_eq_mul_div, one_mul, norm_shift_sub]

end Shift

section Growth

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] (g : κ → ℝ) (z : ℂ)
  (hg : ∀ i ∈ l, ∀ s ∈ Icc (0 : ℝ) 1, ‖exp (s • z • A i)‖ ≤ Real.exp (s * g i))

include hg in
private theorem expBound_shifted {n : ℕ} (hn : 0 < n) :
    ExpBound (shifted A g z) l (1 / n) 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (1 : ℂ) / n = ((1 / n : ℝ) : ℂ) by push_cast; rfl]
  refine expBound_one_of_forall _ _ ?_ ⟨by positivity, div_le_self zero_le_one hn1⟩
  intro i hi s hs
  rw [shifted, ← Complex.coe_smul, exp_shifted, norm_smul, Complex.norm_exp,
    ← smul_smul, Complex.coe_smul, mul_neg, ← Complex.ofReal_mul, Complex.neg_re,
    Complex.ofReal_re, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact hg i hi s hs

include hg in
/-- **Lie error with individual growth rates.** The growth factor is the exponential
of the sum of the rates and does not depend on the step count. -/
theorem norm_lie_sub_exp_le_of_growth {n : ℕ} (hn : 0 < n) :
    ‖lie A l z n - exp (z • gen A l)‖ ≤
      Real.exp (l.map g).sum / (2 * n) * ‖z‖ ^ 2 * commSum A l := by
  have h := norm_lie_sub_exp_le _ hn (expBound_shifted A l g z hg hn) le_rfl
  rw [lie_error_shifted A l g z hn, commSum_shifted, norm_one, one_pow, one_pow,
    div_le_iff₀ (Real.exp_pos _)] at h
  exact h.trans_eq (by ring)

include hg in
/-- **Strang error with individual growth rates and nested commutators.** The growth
factor is the same as in the Lie estimate, including for negative growth rates. -/
theorem norm_strang_sub_exp_le_of_growth {n : ℕ} (hn : 0 < n) :
    ‖strang A l z n - exp (z • gen A l)‖ ≤
      Real.exp (l.map g).sum / (24 * n ^ 2) * ‖z‖ ^ 3 * nestedCommSum A l := by
  have h := norm_strang_sub_exp_le_nested _ hn (expBound_shifted A l g z hg hn) le_rfl
  rw [strang_error_shifted A l g z hn, nestedCommSum_shifted, norm_one, one_pow, one_pow,
    div_le_iff₀ (Real.exp_pos _)] at h
  exact h.trans_eq (by ring)

private theorem growth_norm (i : κ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖exp (s • z • A i)‖ ≤ Real.exp (s * (‖z‖ * ‖A i‖)) := by
  simpa only [norm_smul, Real.norm_of_nonneg hs.1] using
    norm_exp_le_real_exp_norm (s • z • A i)

/-- General first-order error with one factor `exp(‖z‖ ∑ᵢ ‖Aᵢ‖)`. -/
theorem norm_lie_sub_exp_le_exp_normSum {n : ℕ} (hn : 0 < n) :
    ‖lie A l z n - exp (z • gen A l)‖ ≤
      Real.exp (‖z‖ * normSum A l) / (2 * n) * ‖z‖ ^ 2 * commSum A l := by
  rw [normSum, ← List.sum_map_mul_left]
  exact norm_lie_sub_exp_le_of_growth A l _ z (fun i _ ↦ growth_norm A z i) hn

/-- General second-order error with one factor `exp(‖z‖ ∑ᵢ ‖Aᵢ‖)`. -/
theorem norm_strang_sub_exp_le_exp_normSum {n : ℕ} (hn : 0 < n) :
    ‖strang A l z n - exp (z • gen A l)‖ ≤
      Real.exp (‖z‖ * normSum A l) / (24 * n ^ 2) * ‖z‖ ^ 3 * nestedCommSum A l := by
  rw [normSum, ← List.sum_map_mul_left]
  exact norm_strang_sub_exp_le_of_growth A l _ z (fun i _ ↦ growth_norm A z i) hn

end Growth

end ProductFormula
