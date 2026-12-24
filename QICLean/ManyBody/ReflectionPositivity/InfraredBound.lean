/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.SpinCorrelation
public import QICLean.ManyBody.ReflectionPositivity.TorusFourier
import QICLean.Analysis.Exponential.DuhamelDerivative
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Infrared bounds

Gaussian domination bounds the Fourier transform of the Duhamel two-point function by
`1/(2βε(k))`. With the Falk–Bruch inequality this gives a bound on the Fourier transform of the
usual two-point function.

The operators `Ŝₖ = ∑ₓ e^{-ikx} S³ₓ` of the source are split into their Hermitian parts
`C = ∑ₓ cos(kx) S³ₓ` and `D = ∑ₓ sin(kx) S³ₓ`.

## Main definitions

* `ManyBody.fieldOperator`: `∑ₓ vₓ S³ₓ`.
* `ManyBody.commutatorSymbol`: the function `e(k)` of the double commutator.

## Main results

* `ManyBody.duhamelForm_fieldOperator_le`: the second order of Gaussian domination.
* `ManyBody.cosTransform_duhamelCorrelation_le`: the infrared bound for the Duhamel function.
* `ManyBody.cosTransform_spinCorrelation_le`: the infrared bound for the usual correlation.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Lemmas `lem IRB Duhamel` and `lem IRB corr fct`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The operator `∑ₓ vₓ S³ₓ`. -/
noncomputable def fieldOperator (n : ℕ) (v : V → ℝ) :
    Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ :=
  ∑ x, (v x : ℂ) • spinOp n 2 x

theorem isHermitian_fieldOperator (n : ℕ) (v : V → ℝ) : (fieldOperator n v).IsHermitian := by
  rw [IsHermitian, fieldOperator, conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [conjTranspose_smul, (isHermitian_spinOp n 2 x).eq, Complex.star_def, Complex.conj_ofReal]

private theorem fieldOperator_smul (n : ℕ) (c : ℝ) (v : V → ℝ) :
    fieldOperator n (c • v) = c • fieldOperator n v := by
  rw [fieldOperator, fieldOperator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, Complex.coe_smul c]

private theorem spinHamiltonian_eq_sub (n : ℕ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) :
    spinHamiltonian n J h = spinHamiltonian n J 0 - fieldOperator n h := by
  rw [spinHamiltonian_eq, spinHamiltonian_eq, fieldOperator]
  simp

/-! ### The double commutator -/

/-- The commutator `X ↦ [X, ∑ₓ vₓ S³ₓ]` as a linear map. -/
private noncomputable def adField (n : ℕ) (v : V → ℝ) :
    Module.End ℂ (Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ) :=
  LinearMap.mulRight ℂ (fieldOperator n v) - LinearMap.mulLeft ℂ (fieldOperator n v)

private theorem adField_apply (n : ℕ) (v : V → ℝ)
    (X : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ) :
    adField n v X = X * fieldOperator n v - fieldOperator n v * X := rfl

private theorem adField_mul (n : ℕ) (v : V → ℝ)
    (X Y : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ) :
    adField n v (X * Y) = X * adField n v Y + adField n v X * Y := by
  simp only [adField_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private theorem adField_spinOp (n : ℕ) (v : V → ℝ) (i : Fin 3) (u : V) :
    adField n v (spinOp n i u) = (v u : ℂ) • onSite (X := fun _ ↦ Fin (n + 1)) u
      (spinMatrix n i * spinMatrix n 2 - spinMatrix n 2 * spinMatrix n i) := by
  rw [adField_apply, fieldOperator, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single u]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, map_sub, map_mul, map_mul]; rfl
  · intro x _ hx
    rw [Matrix.mul_smul, Matrix.smul_mul, (commute_spinOp n i 2 hx.symm).eq, sub_self]
  · exact fun h ↦ (h (Finset.mem_univ u)).elim

private theorem adField_zero (n : ℕ) (v : V → ℝ) (u : V) :
    adField n v (spinOp n 0 u) = (-Complex.I * v u) • spinOp n 1 u := by
  rw [adField_spinOp, ← neg_sub, spinMatrix_comm_two_zero, ← neg_smul, map_smul, smul_smul,
    mul_comm, spinOp]

private theorem adField_one (n : ℕ) (v : V → ℝ) (u : V) :
    adField n v (spinOp n 1 u) = (Complex.I * v u) • spinOp n 0 u := by
  rw [adField_spinOp, spinMatrix_comm_one_two, map_smul, smul_smul, mul_comm, spinOp]

private theorem adField_two (n : ℕ) (v : V → ℝ) (u : V) :
    adField n v (spinOp n 2 u) = 0 := by
  rw [adField_spinOp, sub_self, map_zero, smul_zero]

private theorem adField_adField_zero (n : ℕ) (v : V → ℝ) (x y : V) :
    adField n v (adField n v (spinOp n 0 x * spinOp n 0 y)) =
      ((v x ^ 2 + v y ^ 2 : ℝ) : ℂ) • (spinOp n 0 x * spinOp n 0 y) -
        ((2 * (v x * v y) : ℝ) : ℂ) • (spinOp n 1 x * spinOp n 1 y) := by
  simp only [adField_mul, adField_zero, map_add, Matrix.mul_smul, Matrix.smul_mul, map_smul,
    adField_one, smul_add, smul_smul]
  have hI := Complex.I_mul_I
  have e1 : -Complex.I * v y * (Complex.I * v y) = (v y : ℂ) ^ 2 := by
    linear_combination (-(v y : ℂ) ^ 2) * hI
  have e2 : -Complex.I * v y * (-Complex.I * v x) = -((v x : ℂ) * v y) := by
    linear_combination ((v y : ℂ) * v x) * hI
  have e3 : -Complex.I * v x * (-Complex.I * v y) = -((v x : ℂ) * v y) := by
    linear_combination ((v y : ℂ) * v x) * hI
  have e4 : -Complex.I * v x * (Complex.I * v x) = (v x : ℂ) ^ 2 := by
    linear_combination (-(v x : ℂ) ^ 2) * hI
  rw [e1, e2, e3, e4]
  push_cast
  module

private theorem adField_adField_one (n : ℕ) (v : V → ℝ) (x y : V) :
    adField n v (adField n v (spinOp n 1 x * spinOp n 1 y)) =
      ((v x ^ 2 + v y ^ 2 : ℝ) : ℂ) • (spinOp n 1 x * spinOp n 1 y) -
        ((2 * (v x * v y) : ℝ) : ℂ) • (spinOp n 0 x * spinOp n 0 y) := by
  simp only [adField_mul, adField_zero, map_add, Matrix.mul_smul, Matrix.smul_mul, map_smul,
    adField_one, smul_add, smul_smul]
  have hI := Complex.I_mul_I
  have e1 : Complex.I * v y * (-Complex.I * v y) = (v y : ℂ) ^ 2 := by
    linear_combination (-(v y : ℂ) ^ 2) * hI
  have e2 : Complex.I * v y * (Complex.I * v x) = -((v x : ℂ) * v y) := by
    linear_combination ((v y : ℂ) * v x) * hI
  have e3 : Complex.I * v x * (Complex.I * v y) = -((v x : ℂ) * v y) := by
    linear_combination ((v y : ℂ) * v x) * hI
  have e4 : Complex.I * v x * (-Complex.I * v x) = (v x : ℂ) ^ 2 := by
    linear_combination (-(v x : ℂ) ^ 2) * hI
  rw [e1, e2, e3, e4]
  push_cast
  module

/-- The double commutator `[C, [H, C]]` of the spin Hamiltonian with `C = ∑ₓ vₓ S³ₓ`. -/
theorem doubleCommutator_fieldOperator (n : ℕ) (J : Fin 3 → V → V → ℝ) (v : V → ℝ) :
    doubleCommutator (spinHamiltonian n J 0) (fieldOperator n v) =
      ∑ x, ∑ y, (((J 0 x y * (v x ^ 2 + v y ^ 2) - J 1 x y * (2 * (v x * v y)) : ℝ) : ℂ) •
          (spinOp n 0 x * spinOp n 0 y) +
        ((J 1 x y * (v x ^ 2 + v y ^ 2) - J 0 x y * (2 * (v x * v y)) : ℝ) : ℂ) •
          (spinOp n 1 x * spinOp n 1 y)) := by
  have h1 : doubleCommutator (spinHamiltonian n J 0) (fieldOperator n v) =
      -adField n v (adField n v (spinHamiltonian n J 0)) := by
    rw [doubleCommutator, (isHermitian_fieldOperator n v).eq, adField_apply _ _ (adField _ _ _),
      adField_apply, neg_sub]
  have h2 : ∀ x y, adField n v (adField n v (spinOp n 2 x * spinOp n 2 y)) = 0 := fun x y ↦ by
    simp only [adField_mul, adField_two, Matrix.mul_zero, Matrix.zero_mul, add_zero, map_zero]
  rw [h1, spinHamiltonian_eq, Fin.sum_univ_three]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, sub_zero,
    map_neg, map_add, map_sum, map_smul, neg_neg, h2, smul_zero, add_zero, adField_adField_zero,
    adField_adField_one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  push_cast
  module

/-! ### The second order of Gaussian domination -/

private theorem integral_eq_duhamelForm (n : ℕ)
    (H B : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ) (hB : B.IsHermitian) (c : ℝ) :
    ∫ s in (0 : ℝ)..1, ((c • B) * (NormedSpace.exp (s • -H) *
      (c • B) * NormedSpace.exp ((1 - s) • -H))).trace.re = c ^ 2 * (duhamelForm H B B).re := by
  have hc : Continuous fun s : ℝ ↦
      (NormedSpace.exp (-(1 - s) • H) * Bᴴ * NormedSpace.exp (-s • H) * B).trace :=
    continuous_duhamelForm_integrand H B B
  have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 1)
  simp only [Complex.reCLM_apply] at hre
  rw [duhamelForm, ← hre, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [hB.eq, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_smul, Complex.smul_re,
    smul_eq_mul, smul_neg, neg_smul]
  rw [← sq, trace_mul_comm B, Matrix.mul_assoc, Matrix.mul_assoc _ _ B,
    trace_mul_comm (_ * B)]

end General

section TorusModel

variable {d m : ℕ} [NeZero m]

/-- **The second order of Gaussian domination.** If `Δv = -ε v` with `ε > 0`, then
`(S(v), S(v)) ≤ (∑ₓ vₓ²) / (2βε)` for the operator `S(v) = ∑ₓ vₓ S³ₓ`
(arXiv:2204.12896, equation `GD lowest order`). -/
theorem duhamelForm_fieldOperator_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {J : Fin 3 → Torus d (2 * m) → ℝ} (h0 : IsReflectionPositiveCoupling (J 0))
    (h1 : IsReflectionPositiveCoupling fun z ↦ -J 1 z) (h2 : IsReflectionPositiveCoupling (J 2))
    (hsymm : ∀ i z, J i (-z) = J i z) {v : Torus d (2 * m) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hv : discreteLaplacian (fun x y ↦ J 2 (x - y)) v = -ε • v) :
    (duhamelForm (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n v)
      (fieldOperator n v)).re ≤
      (∑ x, v x ^ 2) / (2 * β * ε) * partitionFunction n β (fun i x y ↦ J i (x - y)) 0 := by
  set K : Fin 3 → Torus d (2 * m) → Torus d (2 * m) → ℝ := fun i x y ↦ J i (x - y)
  set H := β • spinHamiltonian n K 0 with hH
  have hZ : partitionFunction n β K 0 = (NormedSpace.exp (-H)).trace.re := by
    rw [partitionFunction, neg_smul]
  have hbound : ∀ t : ℝ, (NormedSpace.exp (-H + t • ((-(β * ε)) • fieldOperator n v))).trace.re ≤
      (NormedSpace.exp (-H)).trace.re * Real.exp (β * ε * (∑ x, v x ^ 2) / 4 * t ^ 2) := by
    intro t
    have hΔ : discreteLaplacian (K 2) (t • v) = (-(t * ε)) • v := by
      funext x
      have := congrFun hv x
      simp only [discreteLaplacian, Pi.smul_apply, smul_eq_mul] at this ⊢
      calc _ = t * ∑ y, K 2 x y * (v y - v x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = _ := by rw [this]; ring
    have hg := dominatedPartition_le n hβ.le h0 h1 h2 hsymm (t • v)
    change dominatedPartition n β K (t • v) ≤ partitionFunction n β K 0 at hg
    have hsum : β / 4 * ∑ x, (t • v) x * ((-(t * ε)) • v) x =
        -(β * ε * (∑ x, v x ^ 2) / 4 * t ^ 2) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hexp : -β • spinHamiltonian n K ((-(t * ε)) • v) =
        -H + t • ((-(β * ε)) • fieldOperator n v) := by
      rw [spinHamiltonian_eq_sub, fieldOperator_smul, hH]
      module
    rw [dominatedPartition, hΔ, hsum, partitionFunction, hexp, hZ, Real.exp_neg] at hg
    exact ((inv_mul_le_iff₀ (Real.exp_pos _)).mp hg).trans_eq (mul_comm _ _)
  have h := integral_trace_le_of_trace_exp_le (-H) _ _ hbound
  rw [integral_eq_duhamelForm n H _ (isHermitian_fieldOperator n v), ← hZ] at h
  have hpos : 0 < (β * ε) ^ 2 := by positivity
  rw [← mul_le_mul_iff_right₀ hpos]
  refine (le_of_eq (by rw [neg_sq])).trans (h.trans (le_of_eq ?_))
  field_simp
  ring

/-- The two fields `cos(kx)` and `sin(kx)` together give a function of the difference of the
sites. -/
private theorem sum_cos_sin_eq {ℓ : ℕ} [NeZero ℓ] (k : Torus d ℓ) (f : Torus d ℓ → Torus d ℓ → ℝ)
    (g : Torus d ℓ → ℝ) (hf : ∀ x y, f x y = g (y - x)) :
    ∑ x, ∑ y, torusCos k x * torusCos k y * f x y +
      ∑ x, ∑ y, torusSin k x * torusSin k y * f x y = (ℓ : ℝ) ^ d * cosTransform g k := by
  have h : ∀ x, ∑ y, torusCos k (y - x) * g (y - x) = cosTransform g k := fun x ↦
    (Equiv.subRight x).sum_comp fun z ↦ torusCos k z * g z
  rw [← Finset.sum_add_distrib]
  calc _ = ∑ x : Torus d ℓ, ∑ y, torusCos k (y - x) * g (y - x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hf, torusCos_sub]; ring
    _ = _ := by
        simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
          ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]

private theorem duhamelForm_cos_add_sin {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (β : ℝ)
    {J : Fin 3 → Torus d ℓ → ℝ} (hsymm : ∀ i z, J i (-z) = J i z) (k : Torus d ℓ) :
    (duhamelForm (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n (torusCos k))
      (fieldOperator n (torusCos k))).re +
    (duhamelForm (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n (torusSin k))
      (fieldOperator n (torusSin k))).re =
    (ℓ : ℝ) ^ d * (partitionFunction n β (fun i x y ↦ J i (x - y)) 0 *
      cosTransform (duhamelCorrelation n β (fun i x y ↦ J i (x - y)) 0 0) k) := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  simp only [fieldOperator, duhamelForm_sum_smul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [sum_cos_sin_eq k _ (fun z ↦ partitionFunction n β (fun i x y ↦ J i (x - y)) 0 *
    duhamelCorrelation n β (fun i x y ↦ J i (x - y)) 0 0 z) fun x y ↦ by
      rw [← partitionFunction_mul_duhamelCorrelation n β hs, duhamelCorrelation_eq_zero_left]]
  simp only [cosTransform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private theorem duhamelForm_cos_add_sin_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {J : Fin 3 → Torus d (2 * m) → ℝ} (h0 : IsReflectionPositiveCoupling (J 0))
    (h1 : IsReflectionPositiveCoupling fun z ↦ -J 1 z) (h2 : IsReflectionPositiveCoupling (J 2))
    (hsymm : ∀ i z, J i (-z) = J i z) {k : Torus d (2 * m)} (hk : 0 < dispersion (J 2) k) :
    (duhamelForm (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n (torusCos k))
      (fieldOperator n (torusCos k))).re +
    (duhamelForm (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n (torusSin k))
      (fieldOperator n (torusSin k))).re ≤
    ((2 * m : ℕ) : ℝ) ^ d / (2 * β * dispersion (J 2) k) *
      partitionFunction n β (fun i x y ↦ J i (x - y)) 0 := by
  have hc := duhamelForm_fieldOperator_le n hβ h0 h1 h2 hsymm hk (v := torusCos k)
    (funext fun x ↦ sum_mul_torusCos_sub (hsymm 2) k x)
  have hs := duhamelForm_fieldOperator_le n hβ h0 h1 h2 hsymm hk (v := torusSin k)
    (funext fun x ↦ sum_mul_torusSin_sub (hsymm 2) k x)
  have hone : ∑ x : Torus d (2 * m), torusCos k x ^ 2 + ∑ x : Torus d (2 * m), torusSin k x ^ 2 =
      ((2 * m : ℕ) : ℝ) ^ d := by
    rw [← Finset.sum_add_distrib]
    simp only [torusCos_sq_add_torusSin_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_pow, mul_one]
  refine (add_le_add hc hs).trans (le_of_eq ?_)
  rw [← add_mul, ← add_div, hone]

/-- **The infrared bound for the Duhamel two-point function** (arXiv:2204.12896, Lemma
`lem IRB Duhamel`, for reflection positive couplings). On the torus of even side length `2m`, let
the couplings `J¹, -J², J³` be reflection positive. Then `η̂(k) ≤ 1/(2βε(k))` for every wave
vector `k` with `ε(k) > 0`.

**Corrected (false-source, long-range couplings):** the source's positive definite couplings are
replaced by reflection positive ones; see `docs/paper-gaps/bu22_long_range_couplings.tex`. -/
theorem cosTransform_duhamelCorrelation_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {J : Fin 3 → Torus d (2 * m) → ℝ} (h0 : IsReflectionPositiveCoupling (J 0))
    (h1 : IsReflectionPositiveCoupling fun z ↦ -J 1 z) (h2 : IsReflectionPositiveCoupling (J 2))
    (hsymm : ∀ i z, J i (-z) = J i z) {k : Torus d (2 * m)} (hk : 0 < dispersion (J 2) k) :
    cosTransform (duhamelCorrelation n β (fun i x y ↦ J i (x - y)) 0 0) k ≤
      1 / (2 * β * dispersion (J 2) k) := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have h := duhamelForm_cos_add_sin_le n hβ h0 h1 h2 hsymm hk
  rw [duhamelForm_cos_add_sin n β hsymm] at h
  have hZ := partitionFunction_pos n β hs 0
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  rw [← mul_le_mul_iff_right₀ (mul_pos hL hZ)]
  calc _ = _ := by rw [mul_assoc]
    _ ≤ _ := h
    _ = _ := by ring

/-- The function `e(k)` of the double commutator (arXiv:2204.12896, equation `def e(k)`):
`e(k) = ½ ∑ₓ ((J¹(x) - J²(x) cos kx) ⟨S¹₀S¹ₓ⟩ + (J²(x) - J¹(x) cos kx) ⟨S²₀S²ₓ⟩)`. -/
noncomputable def commutatorSymbol {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ)
    (k : Torus d ℓ) : ℝ :=
  1 / 2 * ∑ z, ((J 0 z - J 1 z * torusCos k z) *
      spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 0 0 z +
    (J 1 z - J 0 z * torusCos k z) * spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 1 0 z)

private theorem re_trace_doubleCommutator_fieldOperator {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (β : ℝ)
    {J : Fin 3 → Torus d ℓ → ℝ} (hsymm : ∀ i z, J i (-z) = J i z) (v : Torus d ℓ → ℝ) :
    (doubleCommutator (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n v) *
      NormedSpace.exp (-(β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0))).trace.re =
    β * (partitionFunction n β (fun i x y ↦ J i (x - y)) 0 * ∑ x, ∑ y,
      ((J 0 (y - x) * (v x ^ 2 + v y ^ 2) - J 1 (y - x) * (2 * (v x * v y))) *
        spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 0 0 (y - x) +
      (J 1 (y - x) * (v x ^ 2 + v y ^ 2) - J 0 (y - x) * (2 * (v x * v y))) *
        spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 1 0 (y - x))) := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have hG : ∀ i x y, spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i 0 (y - x) =
      spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i x y := fun i x y ↦ by
    rw [← spinCorrelation_eq_zero_left, spinCorrelation_comm]
  have h1 : doubleCommutator (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0)
      (fieldOperator n v) =
      β • doubleCommutator (spinHamiltonian n (fun i x y ↦ J i (x - y)) 0) (fieldOperator n v) := by
    simp only [doubleCommutator, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  rw [h1, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul,
    doubleCommutator_fieldOperator]
  simp only [Matrix.sum_mul, Matrix.add_mul, Matrix.smul_mul, trace_sum, trace_add, trace_smul,
    Complex.re_sum, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, Finset.mul_sum, hG,
    ← partitionFunction_mul_spinCorrelation n β hs]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hs 0 x y, hs 1 x y]
  ring

private theorem doubleCommutator_cos_add_sin {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (β : ℝ)
    {J : Fin 3 → Torus d ℓ → ℝ} (hsymm : ∀ i z, J i (-z) = J i z) (k : Torus d ℓ) :
    (doubleCommutator (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0)
        (fieldOperator n (torusCos k)) *
      NormedSpace.exp (-(β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0))).trace.re +
    (doubleCommutator (β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0)
        (fieldOperator n (torusSin k)) *
      NormedSpace.exp (-(β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0))).trace.re =
    4 * β * (ℓ : ℝ) ^ d * partitionFunction n β (fun i x y ↦ J i (x - y)) 0 *
      commutatorSymbol n β J k := by
  rw [re_trace_doubleCommutator_fieldOperator n β hsymm,
    re_trace_doubleCommutator_fieldOperator n β hsymm, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib]
  set G : Fin 3 → Torus d ℓ → ℝ := fun i ↦ spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i 0
  have h : ∀ x : Torus d ℓ, ∑ y, 2 * ((J 0 (y - x) - J 1 (y - x) * torusCos k (y - x)) *
      G 0 (y - x) + (J 1 (y - x) - J 0 (y - x) * torusCos k (y - x)) * G 1 (y - x)) =
      4 * commutatorSymbol n β J k := fun x ↦ by
    have := (Equiv.subRight x).sum_comp fun z ↦ 2 * ((J 0 z - J 1 z * torusCos k z) * G 0 z +
      (J 1 z - J 0 z * torusCos k z) * G 1 z)
    simp only [Equiv.subRight_apply] at this
    rw [this, ← Finset.mul_sum, commutatorSymbol]
    ring
  have h' : ∑ x : Torus d ℓ, 4 * commutatorSymbol n β J k =
      (ℓ : ℝ) ^ d * (4 * commutatorSymbol n β J k) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
  rw [show ∀ a b c e : ℝ, 4 * a * b * c * e = a * (c * (b * (4 * e))) from fun _ _ _ _ ↦ by ring,
    ← h']
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← h x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [torusCos_sub]
  linear_combination ((J 0 (y - x) * G 0 (y - x) + J 1 (y - x) * G 1 (y - x))) *
    (torusCos_sq_add_torusSin_sq k x + torusCos_sq_add_torusSin_sq k y)

/-- `e(k) ≥ 0`, since `e(k)` is the expectation of a double commutator (arXiv:2204.12896, proof
of Lemma `lem IRB corr fct`). -/
theorem commutatorSymbol_nonneg {ℓ : ℕ} [NeZero ℓ] (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {J : Fin 3 → Torus d ℓ → ℝ} (hsymm : ∀ i z, J i (-z) = J i z) (k : Torus d ℓ) :
    0 ≤ commutatorSymbol n β J k := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have hH := (isHermitian_spinHamiltonian n hs 0).smul (IsSelfAdjoint.all β)
  have h := add_nonneg (hH.re_trace_doubleCommutator_nonneg (fieldOperator n (torusCos k)))
    (hH.re_trace_doubleCommutator_nonneg (fieldOperator n (torusSin k)))
  rw [doubleCommutator_cos_add_sin n β hsymm] at h
  have hZ := partitionFunction_pos n β hs 0
  have hL : (0 : ℝ) < (ℓ : ℝ) ^ d := by have := NeZero.pos ℓ; positivity
  exact nonneg_of_mul_nonneg_right h (by positivity)

private theorem re_trace_sq_cos_add_sin {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (β : ℝ)
    {J : Fin 3 → Torus d ℓ → ℝ} (hsymm : ∀ i z, J i (-z) = J i z) (k : Torus d ℓ) :
    (fieldOperator n (torusCos k) * fieldOperator n (torusCos k) *
      NormedSpace.exp (-(β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0))).trace.re +
    (fieldOperator n (torusSin k) * fieldOperator n (torusSin k) *
      NormedSpace.exp (-(β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0))).trace.re =
    (ℓ : ℝ) ^ d * (partitionFunction n β (fun i x y ↦ J i (x - y)) 0 *
      cosTransform (spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0) k) := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have hv : ∀ v : Torus d ℓ → ℝ, (fieldOperator n v * fieldOperator n v *
      NormedSpace.exp (-(β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0))).trace.re =
      ∑ x, ∑ y, v x * v y * (partitionFunction n β (fun i x y ↦ J i (x - y)) 0 *
        spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 x y) := fun v ↦ by
    simp only [fieldOperator, Finset.sum_mul_sum, Matrix.sum_mul, smul_mul_smul_comm,
      Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, partitionFunction_mul_spinCorrelation n β hs]
  rw [hv, hv, sum_cos_sin_eq k _ (fun z ↦ partitionFunction n β (fun i x y ↦ J i (x - y)) 0 *
    spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0 z) fun x y ↦ by
      rw [spinCorrelation_comm, spinCorrelation_eq_zero_left]]
  simp only [cosTransform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private theorem re_trace_sq_nonneg {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ)
    {H : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ} (hH : H.IsHermitian) (v : V → ℝ) :
    0 ≤ (fieldOperator n v * fieldOperator n v * NormedSpace.exp (-H)).trace.re := by
  have h := (IsHermitian.posDef_exp hH.neg).posSemidef.conjTranspose_mul_mul_same
    (fieldOperator n v)
  rw [(isHermitian_fieldOperator n v).eq] at h
  have h1 := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rwa [trace_mul_comm, ← Matrix.mul_assoc] at h1

/-- The Fourier transform of `⟨S³₀S³ₓ⟩` is nonnegative (arXiv:2204.12896, equation
`pos corr fct`). -/
theorem cosTransform_spinCorrelation_nonneg {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (β : ℝ)
    {J : Fin 3 → Torus d ℓ → ℝ} (hsymm : ∀ i z, J i (-z) = J i z) (k : Torus d ℓ) :
    0 ≤ cosTransform (spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0) k := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have hH := (isHermitian_spinHamiltonian n hs 0).smul (IsSelfAdjoint.all β)
  have h := add_nonneg (re_trace_sq_nonneg n hH (torusCos k)) (re_trace_sq_nonneg n hH (torusSin k))
  rw [re_trace_sq_cos_add_sin n β hsymm, ← mul_assoc] at h
  have hZ := partitionFunction_pos n β hs 0
  have hL : (0 : ℝ) < (ℓ : ℝ) ^ d := by have := NeZero.pos ℓ; positivity
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- **The infrared bound for the usual correlation function** (arXiv:2204.12896, Lemma
`lem IRB corr fct`, for reflection positive couplings). On the torus of even side length `2m`,
let the couplings `J¹, -J², J³` be reflection positive. Then the Fourier transform of `⟨S³₀S³ₓ⟩`
is at most `√(e(k)/(2ε(k))) + 1/(2βε(k))` for every wave vector `k` with `ε(k) > 0`.

**Corrected (false-source, long-range couplings):** the source's positive definite couplings are
replaced by reflection positive ones; see `docs/paper-gaps/bu22_long_range_couplings.tex`. -/
theorem cosTransform_spinCorrelation_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {J : Fin 3 → Torus d (2 * m) → ℝ} (h0 : IsReflectionPositiveCoupling (J 0))
    (h1 : IsReflectionPositiveCoupling fun z ↦ -J 1 z) (h2 : IsReflectionPositiveCoupling (J 2))
    (hsymm : ∀ i z, J i (-z) = J i z) {k : Torus d (2 * m)} (hk : 0 < dispersion (J 2) k) :
    cosTransform (spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0) k ≤
      √(commutatorSymbol n β J k / (2 * dispersion (J 2) k)) +
        1 / (2 * β * dispersion (J 2) k) := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have hH := (isHermitian_spinHamiltonian n hs 0).smul (IsSelfAdjoint.all β)
  set H := β • spinHamiltonian n (fun i x y ↦ J i (x - y)) 0
  set Z := partitionFunction n β (fun i x y ↦ J i (x - y)) 0
  set ε := dispersion (J 2) k
  set e := commutatorSymbol n β J k
  set L : ℝ := ((2 * m : ℕ) : ℝ) ^ d
  have hZ : 0 < Z := partitionFunction_pos n β hs 0
  have hL : 0 < L := by have := NeZero.pos m; positivity
  have he : 0 ≤ e := commutatorSymbol_nonneg n hβ hsymm k
  have hfb : ∀ v : Torus d (2 * m) → ℝ,
      (fieldOperator n v * fieldOperator n v * NormedSpace.exp (-H)).trace.re ≤
      √((duhamelForm H (fieldOperator n v) (fieldOperator n v)).re) *
        √((doubleCommutator H (fieldOperator n v) * NormedSpace.exp (-H)).trace.re) / 2 +
        (duhamelForm H (fieldOperator n v) (fieldOperator n v)).re := fun v ↦ by
    have h := hH.falk_bruch_sqrt (fieldOperator n v)
    rw [(isHermitian_fieldOperator n v).eq, Real.sqrt_mul (hH.duhamelForm_self_nonneg _),
      Matrix.add_mul, trace_add, Complex.add_re, add_self_div_two] at h
    exact h
  have hc := hfb (torusCos k)
  have hs' := hfb (torusSin k)
  have hsum := re_trace_sq_cos_add_sin n β hsymm k
  have hD := duhamelForm_cos_add_sin_le n hβ h0 h1 h2 hsymm hk
  have hDD := doubleCommutator_cos_add_sin n β hsymm k
  have p1 := hH.duhamelForm_self_nonneg (fieldOperator n (torusCos k))
  have p2 := hH.duhamelForm_self_nonneg (fieldOperator n (torusSin k))
  have q1 := hH.re_trace_doubleCommutator_nonneg (fieldOperator n (torusCos k))
  have q2 := hH.re_trace_doubleCommutator_nonneg (fieldOperator n (torusSin k))
  set a1 := (duhamelForm H (fieldOperator n (torusCos k)) (fieldOperator n (torusCos k))).re
  set a2 := (duhamelForm H (fieldOperator n (torusSin k)) (fieldOperator n (torusSin k))).re
  set b1 := (doubleCommutator H (fieldOperator n (torusCos k)) *
    NormedSpace.exp (-H)).trace.re
  set b2 := (doubleCommutator H (fieldOperator n (torusSin k)) *
    NormedSpace.exp (-H)).trace.re
  -- the Cauchy–Schwarz inequality for the two fields
  have hCS : √a1 * √b1 + √a2 * √b2 ≤ √((a1 + a2) * (b1 + b2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.sq_sqrt p1, Real.sq_sqrt p2, Real.sq_sqrt q1, Real.sq_sqrt q2,
      sq_nonneg (√a1 * √b2 - √a2 * √b1)]
  have hroot : √((a1 + a2) * (b1 + b2)) ≤ 2 * (L * Z) * √(e / (2 * ε)) := by
    rw [hDD, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    calc (a1 + a2) * (4 * β * L * Z * e) ≤ (L / (2 * β * ε) * Z) * (4 * β * L * Z * e) := by
          gcongr
      _ = _ := by field_simp; ring
  rw [← mul_le_mul_iff_right₀ (mul_pos hL hZ)]
  calc _ = L * (Z * _) := mul_assoc _ _ _
    _ ≤ (√a1 * √b1 + √a2 * √b2) / 2 + (a1 + a2) := by rw [← hsum]; linarith
    _ ≤ L * Z * √(e / (2 * ε)) + L / (2 * β * ε) * Z := by linarith
    _ = _ := by ring

end TorusModel

end ManyBody
