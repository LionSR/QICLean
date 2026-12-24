/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.Torus
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Fourier transform on the discrete torus

The wave vectors of the torus `(ℤ/ℓ)^d` are written `2πk/ℓ` with `k` in the torus itself. For an
even function `f` the Fourier transform `∑ₓ e^{-2πi k·x/ℓ} f(x)` is the cosine transform
`∑ₓ cos(2π k·x/ℓ) f(x)`. This file gives its inversion formula, and the value
`-ε(k)` of the discrete Laplacian on `cos(2π k·x/ℓ)` and `sin(2π k·x/ℓ)`, where
`ε(k) = ∑ₓ J(x) (1 - cos(2π k·x/ℓ))`.

## Main definitions

* `ManyBody.torusCos`, `ManyBody.torusSin`, `ManyBody.cosTransform`, `ManyBody.dispersion`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Section `sec IRB` and equation `def eps(k)`.
-/

@[expose] public section

namespace ManyBody

variable {d ℓ : ℕ} [NeZero ℓ]

/-- The phase `e^{2πi k·x/ℓ}`. -/
noncomputable def torusPhase (k x : Torus d ℓ) : ℂ := ZMod.stdAddChar (∑ i, k i * x i)

/-- `cos(2π k·x/ℓ)`. -/
noncomputable def torusCos (k x : Torus d ℓ) : ℝ := (torusPhase k x).re

/-- `sin(2π k·x/ℓ)`. -/
noncomputable def torusSin (k x : Torus d ℓ) : ℝ := (torusPhase k x).im

theorem torusPhase_add (k x y : Torus d ℓ) :
    torusPhase k (x + y) = torusPhase k x * torusPhase k y := by
  simp only [torusPhase, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem torusPhase_zero (k : Torus d ℓ) : torusPhase k 0 = 1 := by
  simp [torusPhase]

theorem torusPhase_comm (k x : Torus d ℓ) : torusPhase k x = torusPhase x k := by
  simp only [torusPhase, mul_comm]

theorem torusPhase_neg (k x : Torus d ℓ) :
    torusPhase k (-x) = (starRingEnd ℂ) (torusPhase k x) := by
  simp only [torusPhase, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ZMod.stdAddChar_apply]
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem torusCos_comm (k x : Torus d ℓ) : torusCos k x = torusCos x k := by
  rw [torusCos, torusPhase_comm, torusCos]

@[simp]
theorem torusCos_zero_right (k : Torus d ℓ) : torusCos k 0 = 1 := by
  rw [torusCos, torusPhase_zero, Complex.one_re]

@[simp]
theorem torusCos_zero_left (x : Torus d ℓ) : torusCos 0 x = 1 := by
  rw [torusCos_comm, torusCos_zero_right]

theorem torusCos_neg (k x : Torus d ℓ) : torusCos k (-x) = torusCos k x := by
  rw [torusCos, torusPhase_neg, Complex.conj_re, torusCos]

theorem torusSin_neg (k x : Torus d ℓ) : torusSin k (-x) = -torusSin k x := by
  rw [torusSin, torusPhase_neg, Complex.conj_im, torusSin]

theorem torusCos_sq_add_torusSin_sq (k x : Torus d ℓ) :
    torusCos k x ^ 2 + torusSin k x ^ 2 = 1 := by
  have h : ‖torusPhase k x‖ = 1 := by
    rw [torusPhase, ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  rw [torusCos, torusSin, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]

theorem torusCos_le_one (k x : Torus d ℓ) : torusCos k x ≤ 1 := by
  nlinarith [torusCos_sq_add_torusSin_sq k x, sq_nonneg (torusSin k x)]

theorem torusCos_add (k x y : Torus d ℓ) :
    torusCos k (x + y) = torusCos k x * torusCos k y - torusSin k x * torusSin k y := by
  simp only [torusCos, torusSin, torusPhase_add, Complex.mul_re]

theorem torusSin_add (k x y : Torus d ℓ) :
    torusSin k (x + y) = torusSin k x * torusCos k y + torusCos k x * torusSin k y := by
  simp only [torusCos, torusSin, torusPhase_add, Complex.mul_im]
  ring

theorem torusCos_sub (k x y : Torus d ℓ) :
    torusCos k (x - y) = torusCos k x * torusCos k y + torusSin k x * torusSin k y := by
  rw [sub_eq_add_neg, torusCos_add, torusCos_neg, torusSin_neg]; ring

theorem torusSin_sub (k x y : Torus d ℓ) :
    torusSin k (x - y) = torusSin k x * torusCos k y - torusCos k x * torusSin k y := by
  rw [sub_eq_add_neg, torusSin_add, torusCos_neg, torusSin_neg]; ring

/-- The cosine of a wave vector component. -/
theorem torusCos_single (k : Torus d ℓ) (j : Fin d) :
    torusCos k (Pi.single j 1) = Real.cos (2 * Real.pi * (k j).val / ℓ) := by
  have h : ∑ i, k i * (Pi.single j 1 : Torus d ℓ) i = ((((k j).val : ℕ) : ℤ) : ZMod ℓ) := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, mul_one]
    simp
  rw [torusCos, torusPhase, h, ZMod.stdAddChar_coe]
  have : 2 * (Real.pi : ℂ) * Complex.I * (((k j).val : ℕ) : ℤ) / ℓ =
      ((2 * Real.pi * (k j).val / ℓ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- Orthogonality of the phases. -/
theorem sum_torusPhase (x : Torus d ℓ) :
    ∑ k, torusPhase k x = if x = 0 then (ℓ : ℂ) ^ d else 0 := by
  have h : ∀ k : Torus d ℓ, torusPhase k x = ∏ i, ZMod.stdAddChar (k i * x i) := fun k ↦ by
    rw [torusPhase]
    exact map_prod (ZMod.stdAddChar (N := ℓ)).toMonoidHom (fun i ↦ Multiplicative.ofAdd (k i * x i))
      Finset.univ
  have h1 : ∀ i, ∑ a : ZMod ℓ, ZMod.stdAddChar (a * x i) = if x i = 0 then (ℓ : ℂ) else 0 :=
    fun i ↦ by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar ℓ), ZMod.card]
      split_ifs <;> simp
  simp only [h]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ)
    fun i a ↦ ZMod.stdAddChar (a * x i)]
  simp only [h1]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem sum_torusCos (x : Torus d ℓ) :
    ∑ k, torusCos k x = if x = 0 then (ℓ : ℝ) ^ d else 0 := by
  have h := congrArg Complex.re (sum_torusPhase x)
  rw [Complex.re_sum] at h
  rw [show ∑ k, torusCos k x = ∑ k, (torusPhase k x).re from rfl, h]
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  · rfl

/-- The cosine transform `∑ₓ cos(2π k·x/ℓ) f(x)`, the Fourier transform of an even function. -/
noncomputable def cosTransform (f : Torus d ℓ → ℝ) (k : Torus d ℓ) : ℝ :=
  ∑ x, torusCos k x * f x

/-- The inversion formula `ℓ^{-d} ∑ₖ cos(2π k·z/ℓ) f̂(k) = f(z)` for an even function `f`. -/
theorem sum_torusCos_mul_cosTransform {f : Torus d ℓ → ℝ} (hf : ∀ x, f (-x) = f x)
    (z : Torus d ℓ) : ∑ k, torusCos k z * cosTransform f k = (ℓ : ℝ) ^ d * f z := by
  have h1 : ∀ k x : Torus d ℓ, torusCos k z * torusCos k x =
      (torusCos k (x + z) + torusCos k (x - z)) / 2 := fun k x ↦ by
    rw [torusCos_add, torusCos_sub]; ring
  calc ∑ k, torusCos k z * cosTransform f k
      = ∑ x, (∑ k, torusCos k (x + z) + ∑ k, torusCos k (x - z)) / 2 * f x := by
        simp only [cosTransform, Finset.mul_sum, ← mul_assoc, h1]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = ((ℓ : ℝ) ^ d * f (-z) + (ℓ : ℝ) ^ d * f z) / 2 := by
        simp only [sum_torusCos, add_div, add_mul, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
          sub_eq_zero, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        ring
    _ = _ := by rw [hf]; ring

/-- The function `ε(k) = ∑ₓ J(x) (1 - cos(2π k·x/ℓ))` of a coupling `J`
(arXiv:2204.12896, equation `def eps(k)`). -/
noncomputable def dispersion (J : Torus d ℓ → ℝ) (k : Torus d ℓ) : ℝ :=
  ∑ z, J z * (1 - torusCos k z)

private theorem sum_mul_torusSin {J : Torus d ℓ → ℝ} (hJ : ∀ z, J (-z) = J z) (k : Torus d ℓ) :
    ∑ z, J z * torusSin k z = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (Torus d ℓ)) fun z ↦ J z * torusSin k z
  simp only [Equiv.neg_apply, hJ, torusSin_neg, mul_neg, Finset.sum_neg_distrib] at h
  linarith

private theorem discreteLaplacian_sum (J : Torus d ℓ → ℝ) (v : Torus d ℓ → ℝ) (x : Torus d ℓ) :
    ∑ y, J (x - y) * (v y - v x) = ∑ z, J z * (v (x - z) - v x) := by
  rw [← (Equiv.subLeft x).sum_comp]
  simp

/-- `cos(2π k·x/ℓ)` is an eigenvector of the discrete Laplacian with eigenvalue `-ε(k)`. -/
theorem sum_mul_torusCos_sub {J : Torus d ℓ → ℝ} (hJ : ∀ z, J (-z) = J z) (k x : Torus d ℓ) :
    ∑ y, J (x - y) * (torusCos k y - torusCos k x) = -dispersion J k * torusCos k x := by
  rw [discreteLaplacian_sum J (torusCos k)]
  have h : ∀ z, J z * (torusCos k (x - z) - torusCos k x) =
      -(J z * (1 - torusCos k z)) * torusCos k x + J z * torusSin k z * torusSin k x := fun z ↦ by
    rw [torusCos_sub]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mul_torusSin hJ,
    Finset.sum_neg_distrib, dispersion]
  ring

/-- `sin(2π k·x/ℓ)` is an eigenvector of the discrete Laplacian with eigenvalue `-ε(k)`. -/
theorem sum_mul_torusSin_sub {J : Torus d ℓ → ℝ} (hJ : ∀ z, J (-z) = J z) (k x : Torus d ℓ) :
    ∑ y, J (x - y) * (torusSin k y - torusSin k x) = -dispersion J k * torusSin k x := by
  rw [discreteLaplacian_sum J (torusSin k)]
  have h : ∀ z, J z * (torusSin k (x - z) - torusSin k x) =
      -(J z * (1 - torusCos k z)) * torusSin k x - J z * torusSin k z * torusCos k x := fun z ↦ by
    rw [torusSin_sub]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mul_torusSin hJ,
    Finset.sum_neg_distrib, dispersion]
  ring

end ManyBody
