/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Module.SchwingerDysonTelescoping
public import Mathlib.Analysis.RCLike.Basic

/-!
# The rate in the Schwinger–Dyson telescoping

If the functional `ω` is bounded by a submultiplicative function `ν`, the boundary term in
`SchwingerDyson.truncatedWeight_derivation` is at most `ν S ^ K / K! · ν (f D S)`. This gives
the rate of convergence of the lattice bootstrap on a finite lattice
(`docs/conjectures/lattice_bootstrap.md`).
-/

@[expose] public section

namespace SchwingerDyson

variable {𝕜 A : Type*} [RCLike 𝕜] [CommRing A] [Algebra 𝕜 A]

theorem le_pow_mul_of_submultiplicative (ν : A → ℝ) (hν0 : ∀ a, 0 ≤ ν a)
    (hνmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (S g : A) (k : ℕ) :
    ν (S ^ k * g) ≤ ν S ^ k * ν g := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ν (S ^ (k + 1) * g) = ν (S * (S ^ k * g)) := by rw [pow_succ', mul_assoc]
      _ ≤ ν S * ν (S ^ k * g) := hνmul _ _
      _ ≤ ν S * (ν S ^ k * ν g) := mul_le_mul_of_nonneg_left ih (hν0 S)
      _ = ν S ^ (k + 1) * ν g := by ring

/-- **The rate.** If `‖ω a‖ ≤ ν a` for a nonnegative submultiplicative `ν`, and the
Schwinger–Dyson equations hold for `g = S^k f`, `k ≤ K`, then
`‖ω'_K (D f)‖ ≤ ν S ^ K / K! · ν (f D S)`. -/
theorem norm_truncatedWeight_derivation_le (ω : A →ₗ[𝕜] 𝕜) (D : Derivation 𝕜 A A) (S f : A)
    (K : ℕ) (ν : A → ℝ) (hω : ∀ a, ‖ω a‖ ≤ ν a) (hν0 : ∀ a, 0 ≤ ν a)
    (hνmul : ∀ a b, ν (a * b) ≤ ν a * ν b)
    (hSD : ∀ k ≤ K, ω (D (S ^ k * f) + S ^ k * f * D S) = 0) :
    ‖truncatedWeight ω S K (D f)‖ ≤ ν S ^ K / K.factorial * ν (f * D S) := by
  rw [truncatedWeight_derivation ω D S f K hSD, norm_mul, norm_neg, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, RCLike.norm_natCast, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hK : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  rw [div_le_div_iff_of_pos_right hK, one_mul, mul_assoc]
  calc ‖ω (S ^ K * (f * D S))‖ ≤ ν (S ^ K * (f * D S)) := hω _
    _ ≤ ν S ^ K * ν (f * D S) := le_pow_mul_of_submultiplicative ν hν0 hνmul S _ K

end SchwingerDyson
