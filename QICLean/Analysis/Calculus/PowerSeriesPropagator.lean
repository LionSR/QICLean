/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution

/-!
# Truncated power series of a propagator

Let `A 0, A 1, …` be elements of a normed algebra. The coefficients of the power series solving
`Y' = (∑_j t^j A_j) Y`, `Y(0) = 1`, are given by `Y_0 = 1` and
`(n + 1) Y_{n+1} = ∑_{j ≤ n} A_j Y_{n-j}`. If `‖A_j‖ ≤ a γ^j` then `‖Y_n‖ ≤ (a + γ)^n`, and the
partial sum of order `P` solves the equation, with the generator truncated at order `P`, up to an
error at most `a P (P + 1) r^P` as long as `(a + γ) t ≤ r ≤ 1`. For a skew-adjoint generator this
bounds the distance to the exact evolution.

## Main definitions

* `PowerSeriesPropagator.coeff` — the coefficients `Y_n`.
* `PowerSeriesPropagator.partialSum` — the polynomial `∑_{n ≤ P} t^n Y_n`.

## Main results

* `PowerSeriesPropagator.norm_coeff_le`, `PowerSeriesPropagator.norm_partialSum_le`.
* `PowerSeriesPropagator.norm_residual_le` — the error in the differential equation.
* `PowerSeriesPropagator.norm_partialSum_apply_sub_le` — the distance to the evolution.
-/

@[expose] public section

open Finset
open Set (Icc right_mem_Icc)

namespace PowerSeriesPropagator

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The coefficients of the solution of `Y' = (∑_j t^j A_j) Y`, `Y(0) = 1`. -/
noncomputable def coeff (A : ℕ → 𝔸) : ℕ → 𝔸
  | 0 => 1
  | n + 1 => ((n : ℝ) + 1)⁻¹ • ∑ j : Fin (n + 1), A j * coeff A (n - j)

@[simp] theorem coeff_zero (A : ℕ → 𝔸) : coeff A 0 = 1 := by rw [coeff]

theorem coeff_succ (A : ℕ → 𝔸) (n : ℕ) :
    coeff A (n + 1) = ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), A j * coeff A (n - j) := by
  rw [coeff, Finset.sum_range fun j ↦ A j * coeff A (n - j)]

theorem succ_smul_coeff_succ (A : ℕ → 𝔸) (n : ℕ) :
    ((n : ℝ) + 1) • coeff A (n + 1) = ∑ j ∈ range (n + 1), A j * coeff A (n - j) := by
  rw [coeff_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The partial sum of order `P` of the power series. -/
noncomputable def partialSum (A : ℕ → 𝔸) (P : ℕ) (t : ℝ) : 𝔸 :=
  ∑ n ∈ range (P + 1), t ^ n • coeff A n

@[simp] theorem partialSum_zero (A : ℕ → 𝔸) (P : ℕ) : partialSum A P 0 = 1 := by
  rw [partialSum, sum_range_succ', sum_eq_zero fun n _ ↦ by simp]
  simp

/-- The generator truncated at order `P`. -/
noncomputable def generator (A : ℕ → 𝔸) (P : ℕ) (t : ℝ) : 𝔸 :=
  ∑ j ∈ range P, t ^ j • A j

theorem hasDerivAt_partialSum (A : ℕ → 𝔸) (P : ℕ) (t : ℝ) :
    HasDerivAt (partialSum A P)
      (∑ n ∈ range P, t ^ n • ∑ j ∈ range (n + 1), A j * coeff A (n - j)) t := by
  have h : ∀ n ∈ range (P + 1), HasDerivAt (fun t : ℝ ↦ t ^ n • coeff A n)
      (((n : ℝ) * t ^ (n - 1)) • coeff A n) t := fun n _ ↦ (hasDerivAt_pow n t).smul_const _
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← succ_smul_coeff_succ, smul_smul]
  push_cast
  rw [mul_comm]

/-- The products of the truncated generator and the partial sum of total order at least `P`. -/
theorem generator_mul_partialSum_sub (A : ℕ → 𝔸) (P : ℕ) (t : ℝ) :
    generator A P t * partialSum A P t -
        ∑ n ∈ range P, t ^ n • ∑ j ∈ range (n + 1), A j * coeff A (n - j) =
      ∑ p ∈ (range P ×ˢ range (P + 1)).filter fun p ↦ P ≤ p.1 + p.2,
        t ^ (p.1 + p.2) • (A p.1 * coeff A p.2) := by
  have h1 : generator A P t * partialSum A P t =
      ∑ p ∈ range P ×ˢ range (P + 1), t ^ (p.1 + p.2) • (A p.1 * coeff A p.2) := by
    rw [generator, partialSum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, pow_add]
  have h2 : ∑ n ∈ range P, t ^ n • ∑ j ∈ range (n + 1), A j * coeff A (n - j) =
      ∑ p ∈ (range P ×ˢ range (P + 1)).filter fun p ↦ ¬ P ≤ p.1 + p.2,
        t ^ (p.1 + p.2) • (A p.1 * coeff A p.2) := by
    simp only [smul_sum]
    rw [sum_sigma']
    refine sum_nbij' (fun p ↦ (p.2, p.1 - p.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, j⟩ h
      simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢
      omega
    · rintro ⟨i, j⟩ h
      simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢
      omega
    · rintro ⟨n, j⟩ h
      simp only [mem_sigma, mem_range] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨i, j⟩ _
      simp
    · rintro ⟨n, j⟩ h
      simp only [mem_sigma, mem_range] at h
      simp only
      rw [show j + (n - j) = n by omega]
  rw [h1, h2, ← sum_filter_add_sum_filter_not (range P ×ˢ range (P + 1))
    (fun p ↦ P ≤ p.1 + p.2), add_sub_cancel_right]

theorem commute_coeff {A : ℕ → 𝔸} {x : 𝔸} (h : ∀ j, Commute x (A j)) (n : ℕ) :
    Commute x (coeff A n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ]
      exact (Commute.sum_right _ _ _ fun j _ ↦ (h j).mul_right (ih _ (by omega))).smul_right _

theorem commute_partialSum {A : ℕ → 𝔸} {x : 𝔸} (h : ∀ j, Commute x (A j)) (P : ℕ) (t : ℝ) :
    Commute x (partialSum A P t) :=
  Commute.sum_right _ _ _ fun n _ ↦ (commute_coeff h n).smul_right _

section Map

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (φ : 𝔸 →+* 𝔹)
  (hφ : ∀ (r : ℝ) (x : 𝔸), φ (r • x) = r • φ x)

include hφ

theorem map_coeff (A : ℕ → 𝔸) (n : ℕ) : φ (coeff A n) = coeff (fun j ↦ φ (A j)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ, coeff_succ, hφ, map_sum]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ih _ (by omega)]

theorem map_partialSum (A : ℕ → 𝔸) (P : ℕ) (t : ℝ) :
    φ (partialSum A P t) = partialSum (fun j ↦ φ (A j)) P t := by
  simp only [partialSum, map_sum, hφ, map_coeff φ hφ]

theorem map_generator (A : ℕ → 𝔸) (P : ℕ) (t : ℝ) :
    φ (generator A P t) = generator (fun j ↦ φ (A j)) P t := by
  simp only [generator, map_sum, hφ]

end Map

variable [NormOneClass 𝔸] {A : ℕ → 𝔸} {a γ : ℝ}

theorem norm_coeff_le (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hA : ∀ j, ‖A j‖ ≤ a * γ ^ j) (n : ℕ) :
    ‖coeff A n‖ ≤ (a + γ) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
        inv_mul_le_iff₀ (by positivity)]
      calc ‖∑ j ∈ range (n + 1), A j * coeff A (n - j)‖
          ≤ ∑ j ∈ range (n + 1), (a + γ) ^ (n + 1) := by
            refine norm_sum_le_of_le _ fun j hj ↦ ?_
            have hj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc ‖A j * coeff A (n - j)‖ ≤ (a * γ ^ j) * (a + γ) ^ (n - j) :=
                  (norm_mul_le _ _).trans (by gcongr; exacts [hA j, ih _ (by omega)])
              _ ≤ ((a + γ) * (a + γ) ^ j) * (a + γ) ^ (n - j) := by gcongr <;> linarith
              _ = (a + γ) ^ (n + 1) := by
                rw [mul_assoc, ← pow_add, show j + (n - j) = n by omega, pow_succ']
        _ = ((n : ℝ) + 1) * (a + γ) ^ (n + 1) := by simp

theorem norm_smul_coeff_le (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hA : ∀ j, ‖A j‖ ≤ a * γ ^ j) {t r : ℝ}
    (ht : 0 ≤ t) (hr : (a + γ) * t ≤ r) (n : ℕ) : ‖t ^ n • coeff A n‖ ≤ r ^ n := by
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht _)]
  calc t ^ n * ‖coeff A n‖ ≤ t ^ n * (a + γ) ^ n := by gcongr; exact norm_coeff_le ha hγ hA n
    _ = ((a + γ) * t) ^ n := by rw [mul_pow, mul_comm]
    _ ≤ r ^ n := by gcongr

/-- For `(a + γ) t ≤ 1/2` the partial sums have norm at most `2`. -/
theorem norm_partialSum_le (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hA : ∀ j, ‖A j‖ ≤ a * γ ^ j) {t : ℝ}
    (ht : 0 ≤ t) (hr : (a + γ) * t ≤ 1 / 2) (P : ℕ) : ‖partialSum A P t‖ ≤ 2 := by
  refine (norm_sum_le_of_le _ fun n _ ↦ norm_smul_coeff_le ha hγ hA ht hr n).trans ?_
  have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (P + 1)
  rw [this, div_le_iff_of_neg (by norm_num)]
  have : 0 ≤ (1 / 2 : ℝ) ^ (P + 1) := by positivity
  linarith

/-- The error of the partial sum in the differential equation with the truncated generator. -/
theorem norm_residual_le (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hA : ∀ j, ‖A j‖ ≤ a * γ ^ j) {t r : ℝ}
    (ht : 0 ≤ t) (hr : (a + γ) * t ≤ r) (hr1 : r ≤ 1) (P : ℕ) :
    ‖(∑ n ∈ range P, t ^ n • ∑ j ∈ range (n + 1), A j * coeff A (n - j)) -
      generator A P t * partialSum A P t‖ ≤ a * (P * (P + 1)) * r ^ P := by
  have hr0 : 0 ≤ r := (mul_nonneg (add_nonneg ha hγ) ht).trans hr
  rw [norm_sub_rev, generator_mul_partialSum_sub]
  calc _ ≤ ∑ _p ∈ (range P ×ˢ range (P + 1)).filter fun p ↦ P ≤ p.1 + p.2, a * r ^ P := by
        refine norm_sum_le_of_le _ fun p hp ↦ ?_
        have hp := (Finset.mem_filter.mp hp).2
        have h1 : γ * t ≤ r := (by nlinarith : γ * t ≤ (a + γ) * t).trans hr
        calc ‖t ^ (p.1 + p.2) • (A p.1 * coeff A p.2)‖
            = ‖(t ^ p.1 • A p.1) * (t ^ p.2 • coeff A p.2)‖ := by
              rw [smul_mul_smul_comm, pow_add]
          _ ≤ (a * r ^ p.1) * r ^ p.2 := by
              refine (norm_mul_le _ _).trans ?_
              gcongr
              · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht _)]
                calc t ^ p.1 * ‖A p.1‖ ≤ t ^ p.1 * (a * γ ^ p.1) := by gcongr; exact hA _
                  _ = a * (γ * t) ^ p.1 := by rw [mul_pow]; ring
                  _ ≤ _ := by gcongr
              · exact norm_smul_coeff_le ha hγ hA ht hr _
          _ = a * r ^ (p.1 + p.2) := by rw [pow_add]; ring
          _ ≤ a * r ^ P := by
              gcongr ?_ * ?_
              exact pow_le_pow_of_le_one hr0 hr1 hp
    _ ≤ ∑ _p ∈ range P ×ˢ range (P + 1), a * r ^ P :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = _ := by rw [sum_const, card_product, card_range, card_range, nsmul_eq_mul]; push_cast; ring

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The truncated power series approximates the evolution.** Let `x' = -i H(t) x` on `[0, h]`
with `H(t)` symmetric, and let the generator be within `ρ` of the polynomial of the coefficients
`A_j`, `‖A_j‖ ≤ a γ^j`. If `(a + γ) h ≤ r ≤ 1/2`, then the partial sum of order `P` applied to
`x(0)` is within `h (2 ρ + a P (P + 1) r^P) ‖x(0)‖` of `x(h)`. -/
theorem norm_partialSum_apply_sub_le [Nontrivial E] {H : ℝ → E →L[ℂ] E} {h ρ a γ r : ℝ}
    (hh : 0 ≤ h) (hH : ∀ t ∈ Icc 0 h, (H t : E →ₗ[ℂ] E).IsSymmetric) {A : ℕ → E →L[ℂ] E}
    (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hA : ∀ j, ‖A j‖ ≤ a * γ ^ j) (hr : (a + γ) * h ≤ r)
    (hr1 : r ≤ 1 / 2) {P : ℕ}
    (hgen : ∀ t ∈ Icc 0 h, ‖generator A P t - (-Complex.I) • H t‖ ≤ ρ) {x : ℝ → E}
    (hx : ∀ t ∈ Icc 0 h, HasDerivWithinAt x (-Complex.I • H t (x t)) (Icc 0 h) t) :
    ‖partialSum A P h (x 0) - x h‖ ≤ (2 * ρ + a * (P * (P + 1)) * r ^ P) * ‖x 0‖ * h := by
  set R : ℝ → E →L[ℂ] E := fun t ↦
    (∑ n ∈ range P, t ^ n • ∑ j ∈ range (n + 1), A j * coeff A (n - j)) -
      ((-Complex.I) • H t) * partialSum A P t
  have hR : ∀ t ∈ Icc 0 h, ‖R t‖ ≤ 2 * ρ + a * (P * (P + 1)) * r ^ P := by
    intro t ht
    have hr' : (a + γ) * t ≤ r :=
      (mul_le_mul_of_nonneg_left ht.2 (add_nonneg ha hγ)).trans hr
    have e : R t = ((∑ n ∈ range P, t ^ n • ∑ j ∈ range (n + 1), A j * coeff A (n - j)) -
        generator A P t * partialSum A P t) +
        (generator A P t - (-Complex.I) • H t) * partialSum A P t := by
      simp only [R]; rw [sub_mul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_residual_le ha hγ hA ht.1 hr' (hr1.trans (by norm_num)) P
    have h2 : ‖(generator A P t - (-Complex.I) • H t) * partialSum A P t‖ ≤ ρ * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul (hgen t ht)
        (norm_partialSum_le ha hγ hA ht.1 (hr'.trans hr1) P) (norm_nonneg _)
        ((norm_nonneg _).trans (hgen t ht)))
    linarith
  have hy : ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t ↦ partialSum A P t (x 0) - x t)
      (-Complex.I • H t (partialSum A P t (x 0) - x t) + R t (x 0)) (Icc 0 h) t := by
    intro t ht
    let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E (x 0)).restrictScalars ℝ
    have h1 := ((ev.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_partialSum A P t)).hasDerivWithinAt (s := Icc 0 h)).fun_sub (hx t ht)
    refine h1.congr_deriv ?_
    have e : ((-Complex.I) • H t * partialSum A P t) (x 0) =
        -Complex.I • H t (partialSum A P t (x 0)) := rfl
    simp only [ev, R, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
      sub_apply, e, map_sub, smul_sub]
    abel
  have hfin := LinearEvolution.norm_le_of_forced hH hy
    (B := (2 * ρ + a * (P * (P + 1)) * r ^ P) * ‖x 0‖)
    (fun t ht ↦ ((R t).le_opNorm _).trans (by gcongr; exact hR t ht)) (right_mem_Icc.mpr hh)
  simpa using hfin

end PowerSeriesPropagator
