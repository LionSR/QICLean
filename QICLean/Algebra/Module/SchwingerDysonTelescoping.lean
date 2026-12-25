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

end SchwingerDyson
