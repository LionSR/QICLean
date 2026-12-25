/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import QICLean.Channel.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Quantum dynamical semigroups

## Main declarations

* `IsQuantumDynSemigroup`: a norm-continuous semigroup of quantum channels.
* `IsDynSemigroup.map_natCast_mul`: `T (n t) = (T t) ^ n`.
* `Complex.exp_ofReal_mul_I_pow_ne_one`: `exp (i x)` is not a root of unity when `|x|` is a
  positive rational number, because `π` is irrational.

These are the first ingredients of Wolf Proposition 7.5, proved in `MainTheorem.lean`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 7.1][Wolf2012Quantum]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder TNOperatorSpace
open Matrix

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A **quantum dynamical semigroup** (QDS) is a norm-continuous dynamical
semigroup where each `T_t` is a quantum channel (CPTP map) for `t ≥ 0`. -/
structure IsQuantumDynSemigroup (T : ℝ → Mat →ₗ[ℂ] Mat) : Prop where
  /-- The underlying semigroup structure. -/
  semigroup : IsContinuousDynSemigroup T
  /-- Each map is a channel for t ≥ 0. -/
  channel : ∀ t : ℝ, 0 ≤ t → IsChannel (T t)

/-- `T (n * t) = (T t) ^ n` for `t ≥ 0`. -/
theorem IsDynSemigroup.map_natCast_mul {T : ℝ → Mat →ₗ[ℂ] Mat} (hT : IsDynSemigroup T)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : T (n * t) = T t ^ n := by
  induction n with
  | zero => simpa using! hT.zero
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, hT.comp _ _ (by positivity) ht, ih]
    exact (pow_succ (T t) n).symm

/-- The maps of a dynamical semigroup commute. -/
theorem IsDynSemigroup.apply_comm {T : ℝ → Mat →ₗ[ℂ] Mat} (hT : IsDynSemigroup T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : Mat) : T s (T t X) = T t (T s X) := by
  rw [← LinearMap.comp_apply, ← hT.comp s t hs ht, add_comm, hT.comp t s ht hs,
    LinearMap.comp_apply]

/-- If `|x|` is a positive rational number, then `exp (i x)` is not a root of unity: a relation
`p x = 2 π k` with `p > 0` would make `π` rational. This is the arithmetic fact behind Wolf's
irrational-rescaling argument for Proposition 7.5. -/
theorem Complex.exp_ofReal_mul_I_pow_ne_one {x : ℝ} {q : ℚ} (hq : 0 < q) (hx : |x| = q)
    {p : ℕ} (hp : 0 < p) : Complex.exp (x * Complex.I) ^ p ≠ 1 := by
  intro h
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hre : (p : ℝ) * x = k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  have habs : (p : ℝ) * q = |(k : ℝ)| * (2 * Real.pi) := by
    rw [← hx, ← Nat.abs_cast p, ← abs_mul, hre, abs_mul, abs_of_pos Real.two_pi_pos]
  have hk0 : |(k : ℝ)| ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at habs
    exact (mul_pos (Nat.cast_pos.2 hp) (Rat.cast_pos.2 hq)).ne' habs
  refine irrational_pi ⟨p * q / (2 * |k|), ?_⟩
  push_cast
  rw [div_eq_iff (mul_ne_zero two_ne_zero hk0), habs]
  ring

end -- noncomputable section
