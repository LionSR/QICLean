/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A power against a decaying exponential

Elementary bounds that absorb polynomial prefactors into exponential decay, as in the proof of
Lemma 1 of Hastings' area law (arXiv:0705.2024v4, `law16.tex`, appendix, lines 766–907).

## Main results

* `Real.pow_mul_exp_neg_le`: `l^p e^{-δl} ≤ (p/(eδ))^p` for `δ > 0` and `l ≥ 0`.
* `Real.pow_mul_exp_neg_add_le`: `l^p e^{-(r + δ) l} ≤ (p/(eδ))^p e^{-r l}`.

`Real.add_one_pow_mul_exp_neg_le` and `Real.sum_add_one_pow_mul_exp_neg_le` bound
`(x + 1)^k e^{-γx}` and its sums over the naturals by `Real.shellSumConst`.

`Real.one_le_or_rpow_div_rpow_le` and `Real.exists_cutoff_rpow` compare errors in powers of
`a^{1 + ε} / b` with powers of `b`.

A square-root prefactor cannot be absorbed into a constant at a given exponential rate, but it
can at every slower rate: with `δ = 1/(6ξ) − 1/ξ' > 0`, `sup_{l ≥ 0} √l e^{-δl} = (2eδ)^{-1/2}`,
attained at `l = 1/(2δ)`. This turns the final bound `O(√(l/ξ) ξ² e^{-l/6ξ})` of the proof of
Lemma 1 of Hastings' area law (lines 903–907) into `C₁ e^{-l/ξ'}` for every `ξ' > 6ξ`.

A geometric family of tail bounds `τ k ≤ c e^{-2m/ξ}` for `k ≥ k₀ D^{2m}` gives one polynomial
bound in `k / k₀`: this is the step from eq. `constraint` to eq. `est` in Section 2 of the same
paper (lines 540–552), where `τ k` is the mass of the squared Schmidt coefficients of a ground
state beyond the `k` largest ones.

* `Real.sqrt_mul_exp_neg_le`: `√l e^{-δl} ≤ 1/√(2eδ)` for `δ > 0` and `l ≥ 0`.
* `Real.add_mul_sqrt_mul_exp_le_of_lt`: `(a + b√l) e^{-l/(6ξ)} ≤ (a + b/√(2eδ)) e^{-l/ξ'}`.
* `Real.schmidtTail_le_rpow_of_geometric`: `τ k ≤ c e^{2/ξ} (k/k₀)^{-1/(ξ log D)}`.

Moved from TNLean, `TNLean/MPS/Tensor/InjectivityCutoff.lean` at commit `021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open Real
open scoped Nat

namespace Real

/-- **A power against an exponential.** For `δ > 0`, a natural number `p` and `l ≥ 0`,
`l^p e^{-δl} ≤ (p/(eδ))^p`, attained at `l = p/δ`. This absorbs a polynomial prefactor into a
slightly slower exponential decay. -/
theorem pow_mul_exp_neg_le {δ l : ℝ} (hδ : 0 < δ) (hl : 0 ≤ l) (p : ℕ) :
    l ^ p * exp (-(δ * l)) ≤ ((p : ℝ) / (exp 1 * δ)) ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, one_mul, exp_le_one_iff, Left.neg_nonpos_iff]
    positivity
  set x := δ * l / p with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hl' : l = (p / δ) * x := by rw [hxdef]; field_simp
  have hexp : exp (-(δ * l)) = exp (-x) ^ p := by
    rw [← exp_natCast_mul]; congr 1; rw [hxdef]; field_simp
  have hkey : (x * exp (-x)) ^ p ≤ exp (-1) ^ p :=
    pow_le_pow_left₀ (by positivity) (Real.mul_exp_neg_le_exp_neg_one x) p
  calc l ^ p * exp (-(δ * l)) = (p / δ) ^ p * (x * exp (-x)) ^ p := by
        rw [hexp, hl', mul_pow, mul_pow]; ring
    _ ≤ (p / δ) ^ p * exp (-1) ^ p := mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = ((p : ℝ) / (exp 1 * δ)) ^ p := by
        rw [← mul_pow, exp_neg]; congr 1; field_simp

/-- **Absorbing a polynomial prefactor.** For `δ > 0`, a natural number `p` and `l ≥ 0`,
`l^p e^{-(r + δ) l} ≤ (p/(eδ))^p e^{-r l}`. -/
theorem pow_mul_exp_neg_add_le {r δ l : ℝ} (hδ : 0 < δ) (hl : 0 ≤ l) (p : ℕ) :
    l ^ p * exp (-((r + δ) * l)) ≤ ((p : ℝ) / (exp 1 * δ)) ^ p * exp (-(r * l)) := by
  have hsplit : exp (-((r + δ) * l)) = exp (-(δ * l)) * exp (-(r * l)) := by
    rw [← exp_add]; ring_nf
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le hδ hl p) (exp_pos _).le

end Real

namespace Real

open scoped Nat

/-- **A power against an exponential at rate `γ`.** For `γ > 0` and `x ≥ 0`,
`(x + 1)^k e^{-γ x} ≤ k! (2/γ)^k e^{γ/2} e^{-(γ/2) x}`. -/
theorem add_one_pow_mul_exp_neg_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) ^ k * Real.exp (-(γ * x)) ≤
      k ! * (2 / γ) ^ k * Real.exp (γ / 2) * Real.exp (-(γ / 2 * x)) := by
  have hfac : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (x := γ * (x + 1) / 2) (by positivity) k
  rw [div_le_iff₀ hfac] at h
  have hpow : (x + 1) ^ k = (2 / γ) ^ k * (γ * (x + 1) / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc (x + 1) ^ k * Real.exp (-(γ * x))
      = (2 / γ) ^ k * (γ * (x + 1) / 2) ^ k * Real.exp (-(γ * x)) := by rw [hpow]
    _ ≤ (2 / γ) ^ k * (Real.exp (γ * (x + 1) / 2) * k !) * Real.exp (-(γ * x)) := by
        gcongr
    _ = k ! * (2 / γ) ^ k * Real.exp (γ / 2) * Real.exp (-(γ / 2 * x)) := by
        rw [show γ * (x + 1) / 2 = γ / 2 + γ / 2 * x by ring, Real.exp_add]
        have : Real.exp (γ / 2 * x) * Real.exp (-(γ * x)) = Real.exp (-(γ / 2 * x)) := by
          rw [← Real.exp_add]; ring_nf
        calc (2 / γ) ^ k * (Real.exp (γ / 2) * Real.exp (γ / 2 * x) * k !) *
              Real.exp (-(γ * x))
            = k ! * (2 / γ) ^ k * Real.exp (γ / 2) *
                (Real.exp (γ / 2 * x) * Real.exp (-(γ * x))) := by ring
          _ = _ := by rw [this]

/-- The constant `S_{γ,k} = k! (2/γ)^k e^{γ/2} / (1 - e^{-γ/2})` bounding
`∑_{d ≥ 0} (d + 1)^k e^{-γ d}`. -/
noncomputable def shellSumConst (γ : ℝ) (k : ℕ) : ℝ :=
  k ! * (2 / γ) ^ k * Real.exp (γ / 2) / (1 - Real.exp (-(γ / 2)))

theorem shellSumConst_nonneg {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 ≤ shellSumConst γ k := by
  have h1 : Real.exp (-(γ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold shellSumConst
  positivity

/-- **Shell sum at rate `γ`.** For every finite set `τ` of natural numbers,
`∑_{d ∈ τ} (d + 1)^k e^{-γ d} ≤ S_{γ,k}`. -/
theorem sum_add_one_pow_mul_exp_neg_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (τ : Finset ℕ) :
    ∑ d ∈ τ, ((d : ℝ) + 1) ^ k * Real.exp (-(γ * d)) ≤ shellSumConst γ k := by
  set r := Real.exp (-(γ / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set M : ℝ := k ! * (2 / γ) ^ k * Real.exp (γ / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hterm (d : ℕ) : ((d : ℝ) + 1) ^ k * Real.exp (-(γ * d)) ≤ M * r ^ d := by
    have hrd : r ^ d = Real.exp (-(γ / 2 * d)) := by
      rw [hr, ← Real.exp_natCast_mul]; ring_nf
    rw [hrd]
    exact add_one_pow_mul_exp_neg_le hγ k (Nat.cast_nonneg d)
  obtain ⟨m, hm⟩ : ∃ m, τ ⊆ Finset.range m :=
    ⟨τ.sup id + 1, fun d hd => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd))⟩
  calc _ ≤ ∑ d ∈ τ, M * r ^ d := Finset.sum_le_sum fun d _ => hterm d
    _ ≤ ∑ d ∈ Finset.range m, M * r ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hm fun d _ _ => by positivity
    _ = M * ∑ d ∈ Finset.range m, r ^ d := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (1 / (1 - r)) := by
        gcongr
        have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hr0 hr1
        rw [pow_zero] at h
        rw [Finset.range_eq_Ico]
        exact h
    _ = shellSumConst γ k := by rw [shellSumConst, hM, hr]; ring

/-- An error `a^B / b^Q` with `B ≤ (1 + ε) Q` is at most `(a^{1+ε} / b)^P` for `P ≤ Q`, unless the
latter is at least `1`. -/
theorem one_le_or_rpow_div_rpow_le {a b ε P Q B : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hB : B ≤ (1 + ε) * Q) :
    1 ≤ (a ^ (1 + ε) / b) ^ P ∨ a ^ B / b ^ Q ≤ (a ^ (1 + ε) / b) ^ P := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hx : 0 < a ^ (1 + ε) / b := by positivity
  rcases le_total 1 (a ^ (1 + ε) / b) with h | h
  · exact Or.inl (one_le_rpow h hP)
  · refine Or.inr (le_trans ?_ (rpow_le_rpow_of_exponent_ge hx h hPQ))
    rw [div_rpow (by positivity) hb.le, ← rpow_mul ha0.le]
    gcongr

/-- A cutoff `R + 1 ≈ (l + 1)^{1 - η}` for errors in powers of `(R + 1)^{1 + η} / (l + 1)` and of
`1 / (R + 1)`. -/
theorem exists_cutoff_rpow {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ η P C : ℝ, 0 < η ∧ 0 ≤ P ∧ 0 < C ∧ ∀ l : ℕ, ∃ R : ℕ,
      (((R : ℝ) + 1) ^ (1 + η) / ((l : ℝ) + 1)) ^ P ≤ C / ((l : ℝ) + 1) ^ Q ∧
      1 / ((R : ℝ) + 1) ^ (Q + 1 / 2) ≤ 1 / ((l : ℝ) + 1) ^ Q := by
  set η := 1 / (2 * Q + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hηQ : (1 - η) * (Q + 1 / 2) = Q := by rw [hη]; field_simp; ring
  refine ⟨η, Q / η ^ 2, (2 ^ (1 + η)) ^ (Q / η ^ 2), hη0, by positivity, by positivity,
    fun l ↦ ⟨⌊((l : ℝ) + 1) ^ (1 - η)⌋₊, ?_, ?_⟩⟩
  all_goals
    have hy : (1 : ℝ) ≤ (l : ℝ) + 1 := by simp
    have hy0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    set y := (l : ℝ) + 1
    have h1 : 1 ≤ y ^ (1 - η) := one_le_rpow hy (by linarith)
  · have h2 : (⌊y ^ (1 - η)⌋₊ : ℝ) + 1 ≤ 2 * y ^ (1 - η) := by
      linarith [Nat.floor_le (a := y ^ (1 - η)) (by positivity)]
    have h3 : (2 * y ^ (1 - η)) ^ (1 + η) / y = 2 ^ (1 + η) * y ^ (-η ^ 2) := by
      rw [mul_rpow zero_le_two (by positivity), ← rpow_mul hy0.le, mul_div_assoc,
        ← rpow_sub_one hy0.ne']
      ring_nf
    calc _ ≤ ((2 * y ^ (1 - η)) ^ (1 + η) / y) ^ (Q / η ^ 2) := by gcongr
      _ = _ := by
        rw [h3, mul_rpow (by positivity) (by positivity), ← rpow_mul hy0.le,
          show -η ^ 2 * (Q / η ^ 2) = -Q by field_simp, rpow_neg hy0.le, ← div_eq_mul_inv]
  · gcongr 1 / ?_
    calc y ^ Q = (y ^ (1 - η)) ^ (Q + 1 / 2) := by rw [← rpow_mul hy0.le, hηQ]
      _ ≤ _ := by gcongr; exact (Nat.lt_floor_add_one _).le

end Real

section TranslationSpacing

/-! Exponential decay after rounding a spacing `N / q`: decay at half that spacing is decay in
`N` at rate `γ/(2q)`, up to a size-independent prefactor. Hastings' finite-orbit argument takes
`q = 2(m+1)`, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1644–1654. -/

/-- Rounding the spacing `N / q` loses at most one half after division by two.
Hastings, arXiv:cond-mat/0508554v3, lines 1644–1654. -/
theorem translation_half_natDiv_lower_bound (N : ℕ) {q : ℕ} (hq : 0 < q) :
    (N : ℝ) / (2 * q) ≤ ((N / q : ℕ) : ℝ) / 2 + 1 / 2 := by
  have hmod := Nat.mod_lt N hq
  have hrepr := Nat.mod_add_div N q
  have hnat : N ≤ q * (N / q + 1) := by nlinarith
  have hreal : (N : ℝ) ≤ (q : ℝ) * (((N / q : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_iff₀ (show (0 : ℝ) < 2 * q by positivity)).mpr
  linarith

/-- Exponential decay at half the integer spacing gives decay in system size.
Hastings, arXiv:cond-mat/0508554v3, lines 1644–1654. -/
theorem exp_neg_half_translation_natDiv_le (N : ℕ) {q : ℕ} (hq : 0 < q) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (-(γ * (((N / q : ℕ) : ℝ) / 2))) ≤
      Real.exp (γ / 2) * Real.exp (-((γ / (2 * q)) * N)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := mul_le_mul_of_nonneg_left (translation_half_natDiv_lower_bound N hq) hγ
  have hs' : (γ / (2 * q)) * N ≤ γ * (((N / q : ℕ) : ℝ) / 2) + γ / 2 := by
    calc _ = γ * ((N : ℝ) / (2 * q)) := by ring
      _ ≤ γ * (((N / q : ℕ) : ℝ) / 2 + 1 / 2) := hs
      _ = _ := by ring
  linarith

/-- Fixed support offsets are absorbed into a size-independent prefactor.
Hastings, arXiv:cond-mat/0508554v3, lines 1644–1654. -/
theorem translation_exp_floor_decay_le (N : ℕ) {q : ℕ} (hq : 0 < q) {γ : ℝ} (hγ : 0 ≤ γ)
    (ρ : ℝ) :
    Real.exp (-(γ * (((N / q : ℕ) : ℝ) / 2 - 2 * ρ - 1))) ≤
      Real.exp (γ * (2 * ρ + 2)) * Real.exp (-((γ / (2 * q)) * N)) := by
  have he := exp_neg_half_translation_natDiv_le N hq hγ
  calc Real.exp (-(γ * (((N / q : ℕ) : ℝ) / 2 - 2 * ρ - 1)))
      = Real.exp (γ * (2 * ρ + 1)) * Real.exp (-(γ * (((N / q : ℕ) : ℝ) / 2))) := by
            rw [← Real.exp_add]
            congr 1
            ring
    _ ≤ Real.exp (γ * (2 * ρ + 1)) * (Real.exp (γ / 2) * Real.exp (-((γ / (2 * q)) * N))) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.exp (γ * (2 * ρ + 1) + γ / 2) * Real.exp (-((γ / (2 * q)) * N)) := by
      rw [Real.exp_add]; ring
    _ ≤ Real.exp (γ * (2 * ρ + 2)) * Real.exp (-((γ / (2 * q)) * N)) := by
          gcongr
          linarith

/-- The finite-orbit coefficient absorbs a unit coefficient for positive orbit dimension.
Hastings, arXiv:cond-mat/0508554v3, lines 1644–1654. -/
theorem one_le_two_pow_sub_one (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (2 : ℝ) ^ m - 1 := by
  have hp : 1 ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  have heq : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [heq]
  linarith

/-- Near sizes, including zero spacing, are absorbed by the same explicit prefactor as the
far-distance estimate, with coefficient `2^m-1`.
Hastings, arXiv:cond-mat/0508554v3, lines 1644–1654. -/
theorem translation_finiteOrbit_decay_of_near_far (N : ℕ) {q : ℕ} (hq : 0 < q) (m : ℕ)
    (hm : 1 ≤ m) {γ ρ C z : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (htriv : z ≤ C)
    (hfar : 2 * ρ + 1 < ((N / q : ℕ) : ℝ) / 2 →
      z ≤ ((2 : ℝ) ^ m - 1) * C * Real.exp (-(γ * (((N / q : ℕ) : ℝ) / 2 - 2 * ρ - 1)))) :
    z ≤ ((2 : ℝ) ^ m - 1) * C * Real.exp (γ * (2 * ρ + 2)) *
      Real.exp (-((γ / (2 * q)) * N)) := by
  have hc := one_le_two_pow_sub_one m hm
  have hc0 : 0 ≤ ((2 : ℝ) ^ m - 1) * C := mul_nonneg (by linarith) hC
  by_cases hnear : ((N / q : ℕ) : ℝ) / 2 ≤ 2 * ρ + 1
  · have hratio : (N : ℝ) / (2 * q) ≤ 2 * ρ + 2 := by
      linarith [translation_half_natDiv_lower_bound N hq]
    have hscaled := mul_le_mul_of_nonneg_left hratio hγ.le
    have heq : γ * ((N : ℝ) / (2 * q)) = (γ / (2 * q)) * N := by ring
    rw [heq] at hscaled
    have he : 1 ≤ Real.exp (γ * (2 * ρ + 2)) * Real.exp (-((γ / (2 * q)) * N)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      linarith
    calc z ≤ C := htriv
      _ ≤ ((2 : ℝ) ^ m - 1) * C := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hC
      _ ≤ (((2 : ℝ) ^ m - 1) * C) *
          (Real.exp (γ * (2 * ρ + 2)) * Real.exp (-((γ / (2 * q)) * N))) :=
        le_mul_of_one_le_right hc0 he
      _ = _ := by ring
  · have hh := hfar (lt_of_not_ge hnear)
    have he := translation_exp_floor_decay_le N hq hγ.le ρ
    exact hh.trans ((mul_le_mul_of_nonneg_left he hc0).trans_eq (by ring))

end TranslationSpacing

namespace Real

/-- **The square-root prefactor against an exponential.** For `δ > 0` and `l ≥ 0`,
`√l e^{-δl} ≤ 1/√(2eδ)`, attained at `l = 1/(2δ)`; this is `x e^{-x} ≤ e^{-1}` at
`x = 2δl`. Hastings, arXiv:0705.2024v4, lines 903–907. -/
theorem sqrt_mul_exp_neg_le {δ l : ℝ} (hδ : 0 < δ) (hl : 0 ≤ l) :
    √l * exp (-(δ * l)) ≤ 1 / √(2 * exp 1 * δ) := by
  have hpos : 0 < 2 * exp 1 * δ := by positivity
  have hkey : 2 * exp 1 * δ * (l * exp (-(2 * (δ * l)))) ≤ 1 := by
    -- `x e^{-x} ≤ e^{-1}` with `x = 2δl`, from `x ≤ e^{x - 1}`
    have h := add_one_le_exp (2 * (δ * l) - 1)
    have hx : 2 * (δ * l) ≤ exp (2 * (δ * l) - 1) := by linarith
    have he : exp (2 * (δ * l) - 1) = exp (2 * (δ * l)) * exp (-1) := by
      rw [← exp_add]; ring_nf
    have hmul : 2 * (δ * l) * exp (-(2 * (δ * l))) ≤ exp (-1) := by
      rw [he] at hx
      have h2 : 0 < exp (-(2 * (δ * l))) := exp_pos _
      calc 2 * (δ * l) * exp (-(2 * (δ * l)))
          ≤ exp (2 * (δ * l)) * exp (-1) * exp (-(2 * (δ * l))) :=
            mul_le_mul_of_nonneg_right hx h2.le
        _ = exp (-1) := by
            rw [mul_comm (exp (2 * (δ * l))), mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
              mul_one]
    have he1 : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc 2 * exp 1 * δ * (l * exp (-(2 * (δ * l))))
        = exp 1 * (2 * (δ * l) * exp (-(2 * (δ * l)))) := by ring
      _ ≤ exp 1 * exp (-1) := mul_le_mul_of_nonneg_left hmul (exp_pos 1).le
      _ = 1 := he1
  have hsq : (√l * exp (-(δ * l))) ^ 2 = l * exp (-(2 * (δ * l))) := by
    rw [mul_pow, sq_sqrt hl, ← exp_natCast_mul]; push_cast; ring_nf
  have hlhs : 0 ≤ √l * exp (-(δ * l)) := by positivity
  rw [le_div_iff₀ (sqrt_pos.mpr hpos)]
  have hprod : (√l * exp (-(δ * l)) * √(2 * exp 1 * δ)) ^ 2 ≤ 1 := by
    rw [mul_pow, hsq, sq_sqrt hpos.le]; linarith
  linarith [sqrt_nonneg (2 * exp 1 * δ), sq_nonneg (√l * exp (-(δ * l)) * √(2 * exp 1 * δ) - 1)]

/-- **Slack in the decay length.** For `ξ > 0`, `ξ' > 6ξ`, `a, b ≥ 0` and `l ≥ 0`, with
`δ = 1/(6ξ) − 1/ξ'`,
`(a + b√l) e^{-l/(6ξ)} ≤ (a + b/√(2eδ)) e^{-l/ξ'}`.
This turns the final bound `O(√(l/ξ) ξ² e^{-l/6ξ})` of the proof of Lemma 1 in Hastings,
arXiv:0705.2024v4, lines 903–907, into `C₁ e^{-l/ξ'}` for every `ξ' > 6ξ`. -/
theorem add_mul_sqrt_mul_exp_le_of_lt {ξ ξ' a b l : ℝ} (hξ : 0 < ξ) (hξ' : 6 * ξ < ξ')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    (a + b * √l) * exp (-(l / (6 * ξ))) ≤
      (a + b * (1 / √(2 * exp 1 * (1 / (6 * ξ) - 1 / ξ')))) * exp (-(l / ξ')) := by
  set δ := 1 / (6 * ξ) - 1 / ξ' with hδdef
  have hξ'0 : 0 < ξ' := by linarith
  have hδ : 0 < δ := by
    rw [hδdef, sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) hξ'
  have hsplit : exp (-(l / (6 * ξ))) = exp (-(l / ξ')) * exp (-(δ * l)) := by
    rw [← exp_add, hδdef]; congr 1; field_simp; ring
  have he : 0 < exp (-(l / ξ')) := exp_pos _
  have hd1 : exp (-(δ * l)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [hl, hδ])
  have hs := sqrt_mul_exp_neg_le hδ hl
  rw [hsplit]
  calc (a + b * √l) * (exp (-(l / ξ')) * exp (-(δ * l)))
      = (a * exp (-(δ * l)) + b * (√l * exp (-(δ * l)))) * exp (-(l / ξ')) := by ring
    _ ≤ (a + b * (1 / √(2 * exp 1 * δ))) * exp (-(l / ξ')) := by
        gcongr
        · exact mul_le_of_le_one_right ha hd1

/-- **Stage lemma: from eq. `constraint` to eq. `est`.** Let `D > 1`, `ξ > 0`, `c ≥ 0` and
`k₀ > 0`. If a tail function `τ` satisfies `τ k ≤ c e^{-2m/ξ}` whenever `k₀ D^{2m} ≤ k`,
then for every `k ≥ k₀`,
`τ k ≤ c e^{2/ξ} (k/k₀)^{-1/(ξ log D)}`.
Hastings, arXiv:0705.2024v4, Section 2, lines 540–552, eqs. `constraint` and `est`.

**Local fix (constant in eq. `est`):** the source bounds the tail by
`c exp(-⌊log_D(k'/k₀)⌋/ξ') ≤ c e^{1/ξ'} (k'/k₀)^{1/(ξ' ln D)}`. Eq. `constraint` holds
only at the even exponents `2m`, so an odd `⌊log_D(k'/k₀)⌋` loses one further factor
`e^{1/ξ'}`. The bound proved here therefore has constant `c e^{2/ξ'}`. The printed exponent
also lacks its minus sign. Documented in
`docs/paper-gaps/hastings07_schmidt_tail_constant.tex`. -/
theorem schmidtTail_le_rpow_of_geometric {D ξ c k₀ : ℝ} (hD : 1 < D) (hξ : 0 < ξ)
    (hc : 0 ≤ c) (hk₀ : 0 < k₀) (τ : ℕ → ℝ)
    (hτ : ∀ m k : ℕ, k₀ * D ^ (2 * m) ≤ k → τ k ≤ c * exp (-(2 * m) / ξ))
    {k : ℕ} (hk : k₀ ≤ k) :
    τ k ≤ c * exp (2 / ξ) * ((k : ℝ) / k₀) ^ (-1 / (ξ * log D)) := by
  have hlogD : 0 < log D := log_pos hD
  have hD0 : 0 < D := by linarith
  have hr : 1 ≤ (k : ℝ) / k₀ := (one_le_div hk₀).mpr hk
  have hr0 : 0 < (k : ℝ) / k₀ := by linarith
  -- `x = log_D (k / k₀)` and `n = ⌊x⌋`; eq. `constraint` is used at `m = ⌊n / 2⌋`.
  set x : ℝ := log ((k : ℝ) / k₀) / log D with hx
  have hx0 : 0 ≤ x := div_nonneg (log_nonneg hr) hlogD.le
  set n : ℕ := ⌊x⌋₊ with hn
  set m : ℕ := n / 2 with hm
  have hDx : D ^ x = (k : ℝ) / k₀ := by
    rw [hx, rpow_def_of_pos hD0, mul_div_cancel₀ _ hlogD.ne', exp_log hr0]
  have hpow : k₀ * D ^ (2 * m) ≤ k := by
    have h2m : ((2 * m : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Nat.mul_div_le n 2)) (Nat.floor_le hx0)
    have : D ^ (2 * m) ≤ (k : ℝ) / k₀ := by
      rw [← hDx, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hD.le h2m
    rwa [le_div_iff₀ hk₀, mul_comm] at this
  have hstep := hτ m k hpow
  -- `2m ≥ n - 1 > x - 2`.
  have hmx : x - 2 ≤ 2 * (m : ℝ) := by
    have h1 : (n : ℝ) ≤ 2 * m + 1 := by
      have : n ≤ 2 * m + 1 := by omega
      exact_mod_cast this
    have h2 : x < n + 1 := Nat.lt_floor_add_one x
    linarith
  have hrpow : ((k : ℝ) / k₀) ^ (-1 / (ξ * log D)) = exp (-x / ξ) := by
    rw [rpow_def_of_pos hr0, hx]
    congr 1
    field_simp
  calc τ k ≤ c * exp (-(2 * m) / ξ) := hstep
    _ ≤ c * exp (-(x - 2) / ξ) := by
        gcongr
    _ = c * exp (2 / ξ) * ((k : ℝ) / k₀) ^ (-1 / (ξ * log D)) := by
        rw [hrpow, mul_assoc, ← exp_add]
        congr 2
        ring

end Real

section

open scoped BigOperators

/-- The rate `e^{-γ q/ξ}` of arXiv:2307.01696 is the `q`-th power of `e^{-γ/ξ}`. -/
theorem Real.exp_neg_mul_div_eq_pow (γ ξ : ℝ) (q : ℕ) :
    Real.exp (-γ * q / ξ) = Real.exp (-γ / ξ) ^ q := by
  rw [← Real.exp_natCast_mul]; congr 1; ring

/-- If `C ≥ 1 + ∑ⱼ x^{-L_j}` with `x > 0`, `M ≥ 1`, and `C (M x^q) < 1`, then `x < 1` and
`L_j ≤ q` for every `j`. This is the step of the proof of arXiv:2307.01696, Supplemental
Material, Lemma 1', which reduces the error bound for block lengths below the injectivity lengths
`L_j` to the trivial bound `ε ≤ 1`. -/
theorem lt_one_and_forall_le_of_mul_mul_pow_lt_one {ι : Type*} [Fintype ι] {x C M : ℝ}
    (hx : 0 < x) {L : ι → ℕ} (hC : 1 + ∑ j, (x ^ L j)⁻¹ ≤ C) (hM : 1 ≤ M) {q : ℕ}
    (h : C * (M * x ^ q) < 1) : x < 1 ∧ ∀ j, L j ≤ q := by
  have hS : 0 ≤ ∑ j, (x ^ L j)⁻¹ := Finset.sum_nonneg fun j _ => by positivity
  have hu : 0 ≤ M * x ^ q := by positivity
  have hx1 : x < 1 := by
    by_contra hx1
    rw [not_lt] at hx1
    have : 1 ≤ M * x ^ q := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hx1)
    nlinarith
  refine ⟨hx1, fun j => ?_⟩
  by_contra hj
  rw [not_le] at hj
  have h1 : x ^ L j ≤ M * x ^ q :=
    (pow_le_pow_of_le_one hx.le hx1.le hj.le).trans (le_mul_of_one_le_left (by positivity) hM)
  have h2 : 1 ≤ (x ^ L j)⁻¹ * (M * x ^ q) := by
    rw [← inv_mul_cancel₀ (by positivity : x ^ L j ≠ 0)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (x ^ L j)⁻¹ ≤ ∑ j, (x ^ L j)⁻¹ :=
    Finset.single_le_sum (f := fun j => (x ^ L j)⁻¹) (fun j _ => by positivity)
      (Finset.mem_univ j)
  have h4 : (x ^ L j)⁻¹ * (M * x ^ q) ≤ C * (M * x ^ q) :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  linarith

/-- **The trivial range of the error bound.** Let `C ≥ 1 + ∑ⱼ x^{-L_j}` with `x > 0`, `M ≥ 1`,
and `ε ≤ 1`. To prove `ε ≤ C u e^{C u}` with `u = M x^q` it suffices to prove it when `x < 1`,
`L_j ≤ q` for every `j`, and `C u < 1`: otherwise `C u ≥ 1` and the bound follows from `ε ≤ 1`.
This is the reduction to injective blocked tensors in the proof of arXiv:2307.01696,
Supplemental Material, Lemma 1'. -/
theorem le_mul_mul_exp_of_forall_le {ι : Type*} [Fintype ι] {x C M ε : ℝ} (hx : 0 < x)
    {L : ι → ℕ} (hC : 1 + ∑ j, (x ^ L j)⁻¹ ≤ C) (hM : 1 ≤ M) {q : ℕ} (hε : ε ≤ 1)
    (h : x < 1 → (∀ j, L j ≤ q) → C * (M * x ^ q) < 1 →
      ε ≤ C * (M * x ^ q) * Real.exp (C * (M * x ^ q))) :
    ε ≤ C * (M * x ^ q) * Real.exp (C * (M * x ^ q)) := by
  have hS : 0 ≤ ∑ j, (x ^ L j)⁻¹ := Finset.sum_nonneg fun j _ => by positivity
  have hC0 : 0 ≤ C := by linarith
  have hu : 0 ≤ M * x ^ q := by positivity
  by_cases hbig : 1 ≤ C * (M * x ^ q)
  · exact hε.trans (hbig.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity))))
  rw [not_le] at hbig
  obtain ⟨hx1, hLq⟩ := lt_one_and_forall_le_of_mul_mul_pow_lt_one hx hC hM hbig
  exact h hx1 hLq hbig

/-- **From a logarithmic threshold to the error.** For `K, M, ε > 0`, if
`log K + log M - log ε ≤ x` then `K (M e^{-x}) ≤ ε`. This is the last step of the error bounds
of the log-depth preparation of arXiv:2307.01696 and of its paragraph "Connection to MERA",
where `x` is a multiple of the block length. -/
theorem mul_mul_exp_neg_le_of_log_le {K M ε x : ℝ} (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε)
    (h : Real.log K + Real.log M - Real.log ε ≤ x) : K * (M * Real.exp (-x)) ≤ ε := by
  calc K * (M * Real.exp (-x))
      = Real.exp (Real.log K + Real.log M - x) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hK, Real.exp_log hM, Real.exp_neg]
        ring
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

/-- A divided logarithmic threshold gives the exponential error bound used to choose
one normalization cutoff before the ring length. -/
theorem mul_exp_neg_mul_le_of_div_log_le {K r ε x : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hε : 0 < ε)
    (h : (Real.log K - Real.log ε) / r ≤ x) : K * Real.exp (-(r * x)) ≤ ε := by
  have ht : Real.log K + Real.log 1 - Real.log ε ≤ r * x := by
    simpa only [Real.log_one, add_zero, mul_comm] using (div_le_iff₀ hr).mp h
  simpa only [one_mul] using mul_mul_exp_neg_le_of_log_le hK zero_lt_one hε ht

/-- **From a block-length threshold to the error.** For `K, a, ε > 0`, `M, q ≥ 1` and
`b ≥ a max(log K, 0)`, if `a log(M q/ε) + b ≤ q` then `K (M e^{-q/a}) ≤ ε`. This is the last
step of the error bounds of arXiv:2307.01696 for a block length `q` of `M` blocks with
`q ≥ a log(N/ε) + b`, `N = M q`. -/
theorem mul_mul_exp_neg_div_le_of_le {K M q a b ε : ℝ} (hK : 0 < K) (hM : 1 ≤ M) (hq : 1 ≤ q)
    (ha : 0 < a) (hε : 0 < ε) (hb : a * max (Real.log K) 0 ≤ b)
    (h : a * Real.log (M * q / ε) + b ≤ q) : K * (M * Real.exp (-(q / a))) ≤ ε := by
  have hM0 : 0 < M := by linarith
  have hq0 : 0 < q := by linarith
  refine mul_mul_exp_neg_le_of_log_le hK hM0 hε ?_
  rw [Real.log_div (mul_pos hM0 hq0).ne' hε.ne', Real.log_mul hM0.ne' hq0.ne'] at h
  rw [le_div_iff₀ ha]
  have hlogq : 0 ≤ a * Real.log q := mul_nonneg ha.le (Real.log_nonneg hq)
  have hKm : a * Real.log K ≤ a * max (Real.log K) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le
  linarith

/-- A polynomial-exponential error `K N^k exp(-r q)` is at most `ε` at every
`N ≥ 1`, `0 < ε ≤ 1`, once `q ≥ a log(N/ε) + b`, with
`a ≥ max(k,1)/r` and `b ≥ max(log K,0)/r`.

This scalar estimate makes the sufficient block coefficient explicit in the conditional
inhomogeneous preparation theorem associated with arXiv:2307.01696. In particular `k = 1`
requires `a ≥ 1/r`; this is a sufficient block coefficient, not an optimal circuit depth. -/
theorem mul_pow_mul_exp_neg_le_of_le {K r N ε a b q : ℝ} {k : ℕ}
    (hK : 0 < K) (hr : 0 < r) (hN : 1 ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ha : max (k : ℝ) 1 / r ≤ a) (hb : max (Real.log K) 0 / r ≤ b)
    (hq : a * Real.log (N / ε) + b ≤ q) :
    K * (N ^ k * Real.exp (-(r * q))) ≤ ε := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  apply mul_mul_exp_neg_le_of_log_le hK (pow_pos hN0 k) hε
  rw [Real.log_pow]
  have hra : max (k : ℝ) 1 ≤ r * a := by
    simpa only [mul_comm] using (div_le_iff₀ hr).mp ha
  have hrb : Real.log K ≤ r * b :=
    (le_max_left _ _).trans (by simpa only [mul_comm] using (div_le_iff₀ hr).mp hb)
  have hlN := Real.log_nonneg hN
  have hlε := Real.log_nonpos hε.le hε1
  have hNmul := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hra) hlN
  have hεmul := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hra) (neg_nonneg.mpr hlε)
  have hrq := mul_le_mul_of_nonneg_left hq hr.le
  rw [Real.log_div hN0.ne' hε.ne'] at hrq
  linarith only [hrb, hNmul, hεmul, hrq]

end
