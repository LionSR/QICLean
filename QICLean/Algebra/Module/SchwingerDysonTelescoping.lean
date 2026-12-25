/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Schwinger–Dyson equations and the weight `e^{-S}`

Let `A` be a commutative algebra over a field `𝕜` of characteristic zero, `D` a derivation of
`A`, `S ∈ A`, and `ω` a linear functional on `A`. The *Schwinger–Dyson equations* for the
weight `e^{S}` say `ω (D g + g * D S) = 0`. For a measure `e^{S} dU` and a vector field `D` that
preserves `dU`, they follow from integration by parts.

Multiplying by `e^{-S}` removes the weight. The functional `ω' f = ∑ₖ (-1)^k / k! ω (f S^k)`
satisfies `ω' (D f) = 0`. This file proves the truncated form of this identity: one boundary
term remains, which is small when `ω` is bounded. It is the algebraic core of the convergence
proof for the lattice bootstrap on a finite lattice (`docs/conjectures/lattice_bootstrap.md`).

## Main results

* `SchwingerDyson.truncatedWeight`: `ω'_K f = ∑_{k ≤ K} (-1)^k / k! ω (f S^k)`.
* `SchwingerDyson.truncatedWeight_derivation`: if the Schwinger–Dyson equations hold for
  `g = S^k f`, `k ≤ K`, then `ω'_K (D f) = - (-1)^K / K! ω (S^K f D S)`.
* `SchwingerDyson.sum_truncatedWeight_mul_pow`: multiplying back by `e^{S}` recovers `ω`, up to
  the terms of total order above `K`.
-/

@[expose] public section

namespace SchwingerDyson

variable {𝕜 A : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]

/-- The functional `f ↦ ∑_{k ≤ K} (-1)^k / k! ω (f S^k)`, the truncation of `ω (f e^{-S})`. -/
def truncatedWeight (ω : A →ₗ[𝕜] 𝕜) (S : A) (K : ℕ) (f : A) : 𝕜 :=
  ∑ k ∈ Finset.range (K + 1), ((-1) ^ k / k.factorial : 𝕜) * ω (f * S ^ k)

omit [CharZero 𝕜] in
/-- One Schwinger–Dyson equation, for `g = S^k f`, solved for `ω (D f · S^k)`. -/
theorem apply_derivation_mul_pow (ω : A →ₗ[𝕜] 𝕜) (D : Derivation 𝕜 A A) (S f : A) (k : ℕ)
    (h : ω (D (S ^ (k + 1) * f) + S ^ (k + 1) * f * D S) = 0) :
    ω (D f * S ^ (k + 1)) =
      -((k : 𝕜) + 1) * ω (S ^ k * f * D S) - ω (S ^ (k + 1) * f * D S) := by
  have hD : D (S ^ (k + 1) * f) =
      D f * S ^ (k + 1) + ((k + 1 : ℕ) : 𝕜) • (S ^ k * f * D S) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul,
      ← Nat.cast_smul_eq_nsmul 𝕜, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hD, map_add, map_add, map_smul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

/-- **The weight `e^{-S}` turns Schwinger–Dyson equations into invariance**, up to one boundary
term: if `ω (D g + g D S) = 0` for `g = S^k f` with `k ≤ K`, then
`ω'_K (D f) = - (-1)^K / K! · ω (S^K f D S)`. -/
theorem truncatedWeight_derivation (ω : A →ₗ[𝕜] 𝕜) (D : Derivation 𝕜 A A) (S f : A) (K : ℕ)
    (hSD : ∀ k ≤ K, ω (D (S ^ k * f) + S ^ k * f * D S) = 0) :
    truncatedWeight ω S K (D f) = -((-1) ^ K / K.factorial : 𝕜) * ω (S ^ K * f * D S) := by
  induction K with
  | zero =>
    have h := hSD 0 le_rfl
    simp only [pow_zero, one_mul, map_add] at h
    simp only [truncatedWeight, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one, neg_mul]
    linear_combination h
  | succ K ih =>
    rw [truncatedWeight, Finset.sum_range_succ, ← truncatedWeight,
      ih fun k hk ↦ hSD k (Nat.le_succ_of_le hk),
      apply_derivation_mul_pow ω D S f K (hSD (K + 1) le_rfl), Nat.factorial_succ]
    have hK : (K.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have hK1 : ((K : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
    push_cast
    field_simp
    ring

/-- `∑_{j ≤ m} (-1)^j / (j! (m-j)!) = 0^m`, the binomial theorem for `(1 - 1)^m / m!`. -/
theorem sum_neg_one_pow_div_factorial (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
      ((-1) ^ j / j.factorial : 𝕜) * (1 / (m - j).factorial) = if m = 0 then 1 else 0 := by
  have hm : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h := (Commute.all (-1 : 𝕜) 1).add_pow m
  rw [neg_add_cancel] at h
  have key : ∑ j ∈ Finset.range (m + 1),
      ((-1) ^ j / j.factorial : 𝕜) * (1 / (m - j).factorial) = (0 : 𝕜) ^ m / m.factorial := by
    rw [h, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_choose 𝕜 hj', one_pow, mul_one]
    have h1 : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h2 : ((m - j).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [key]
  rcases m with _ | m
  · simp
  · simp

/-- **Inverting the weight.** Multiplying back by `e^{S}`, truncated at order `K`, recovers `ω`
up to the terms of total order above `K`:
`∑_{k ≤ K} ω'_K (f S^k) / k! = ω f + ∑_{j, k ≤ K, j + k > K} (-1)^j / (j! k!) ω (f S^{j+k})`. -/
theorem sum_truncatedWeight_mul_pow (ω : A →ₗ[𝕜] 𝕜) (S f : A) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 / k.factorial : 𝕜) * truncatedWeight ω S K (f * S ^ k) =
      ω f + ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p ↦ K < p.1 + p.2),
        ((-1) ^ p.1 / p.1.factorial : 𝕜) * (1 / p.2.factorial) * ω (f * S ^ (p.1 + p.2)) := by
  set c : ℕ × ℕ → 𝕜 := fun p ↦
    ((-1) ^ p.1 / p.1.factorial : 𝕜) * (1 / p.2.factorial) * ω (f * S ^ (p.1 + p.2)) with hc
  have hbox : ∑ k ∈ Finset.range (K + 1), (1 / k.factorial : 𝕜) * truncatedWeight ω S K (f * S ^ k)
      = ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), c p := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [truncatedWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hc, mul_assoc, ← pow_add, add_comm k j]
    ring
  rw [hbox, ← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ K < p.1 + p.2), add_comm]
  congr 1
  have hlow : ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
      (fun p ↦ ¬ K < p.1 + p.2), c p =
      ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (m + 1), c (j, m - j) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun q _ ↦ (q.2, q.1 - q.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_lt] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_lt]; omega
    · simp
    · simp only [Finset.mem_sigma, Finset.mem_range] at hq
      ext <;> simp; omega
    · simp
  rw [hlow]
  have hm (m : ℕ) (hm : m ∈ Finset.range (K + 1)) :
      ∑ j ∈ Finset.range (m + 1), c (j, m - j) = if m = 0 then ω f else 0 := by
    have h1 (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : c (j, m - j) =
        ((-1) ^ j / j.factorial : 𝕜) * (1 / (m - j).factorial) * ω (f * S ^ m) := by
      have : j + (m - j) = m := by have := Finset.mem_range.mp hj; omega
      simp only [hc, this]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_neg_one_pow_div_factorial]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hm, Finset.sum_ite_eq' (Finset.range (K + 1)) 0]
  simp

end SchwingerDyson
