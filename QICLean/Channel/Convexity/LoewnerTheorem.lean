/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod
import QICLean.Channel.Convexity.HerglotzNevanlinna

/-!
# Loewner's Theorem (Wolf, Theorem 5.9)

This file proves Loewner's characterization of operator-monotone functions on `(0, ∞)`
(Wolf, *Quantum Channels & Operations*, Chapter 5, Theorem 5.9, Eq. (5.19)), establishing the
full three-way equivalence between:

1. **Operator monotonicity:** `IsOperatorMonotoneOn (Set.Ioi 0) f`.
2. **Pick analytic continuation:** `HasPickContinuation f`, i.e., `f` extends to a holomorphic
   function `F` on the slit plane `{z : ℂ | z.im ≠ 0 ∨ 0 < z.re}` mapping the open upper
   half-plane `{z : ℂ | 0 < z.im}` into the closed upper half-plane `{z : ℂ | 0 ≤ z.im}`.
3. **Loewner--Pick integral representation:** `LoewnerIntegralRep f`, i.e., there exist `a, b ∈ ℝ`
   with `0 ≤ b` and a finite Borel measure `μ` supported on `(-∞, 0]` such that
   `f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` for all `x > 0`.

**Local fix (constant-function Pick boundary):** Wolf Theorem 5.9 prints strict positivity
`Im F(z) > 0` in item (2), which fails for constant functions `f(x) = c` (which are operator
monotone and satisfy item (3) with `b = 0, μ = 0`, yet have `Im F(z) = 0`). Documented in
`docs/paper-gaps/wolf_ch5_thm59_constant_pick_boundary.tex`. We formalize:

* `Matrix.loewner_tfae`: the unrestricted equivalence with `0 ≤ (F z).im` (`HasPickContinuation`).
* `Matrix.loewner_tfae_of_not_const`: the strict-Pick equivalence (`HasStrictPickContinuation`,
  `0 < (F z).im`) for every non-constant function on `(0, ∞)`.
* `Matrix.not_hasStrictPickContinuation_const`: explicit refutation of strict Pick positivity for
  constant functions.

Note also that continuity of `f` on `(0, ∞)` is not needed as an extra hypothesis because every
operator-monotone function on `(0, ∞)` is automatically continuous on `(0, ∞)`
(`Matrix.IsOperatorMonotoneOn.continuousOn_Ioi_of_Ioi`), and every function with a Pick
continuation or Loewner integral representation is analytic on `(0, ∞)`.

## Main results

* `Matrix.LoewnerIntegralRep`, `Matrix.HasPickContinuation`, `Matrix.HasStrictPickContinuation`
* `Matrix.LoewnerIntegralRep.isOperatorMonotoneOn`: `(3) ⇒ (1)`.
* `Matrix.LoewnerIntegralRep.hasPickContinuation` and `.hasStrictPickContinuation`: `(3) ⇒ (2)`.
* `Matrix.HasPickContinuation.loewnerIntegralRep`: `(2) ⇒ (3)` via Herglotz--Nevanlinna and
  Stieltjes vanishing on `(0, ∞)`.
* `Matrix.loewner_tfae` and `Matrix.loewner_tfae_of_not_const`: Wolf, Theorem 5.9.
* `Matrix.not_hasStrictPickContinuation_const`: constant-function boundary refutation.

## References

* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9, Eq. (5.19).
* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
-/

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Matrix

/-! ### Predicates for Loewner's theorem -/

/-- The Loewner--Pick integral representation on `(0, ∞)` (Wolf, Theorem 5.9, Eq. (5.19)):
`f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` for all `x > 0`, with `b ≥ 0` and
a finite Borel measure `μ` supported on `(-∞, 0]`. -/
def LoewnerIntegralRep (f : ℝ → ℝ) : Prop :=
  ∃ (a b : ℝ) (μ : Measure ℝ),
    0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Set.Iic (0 : ℝ))ᶜ = 0 ∧
    ∀ x > 0, f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ

/-- `f : ℝ → ℝ` admits a Pick analytic continuation to the slit plane `ℂ \ (-∞, 0]` mapping the
open upper half-plane into the closed upper half-plane (`0 ≤ (F z).im`). -/
def HasPickContinuation (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} ∧
    (∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ)) ∧
    ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im

/-- `f : ℝ → ℝ` admits a strict Pick analytic continuation to the slit plane `ℂ \ (-∞, 0]`
mapping the open upper half-plane strictly into itself (`0 < (F z).im`). -/
def HasStrictPickContinuation (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} ∧
    (∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ)) ∧
    ∀ z : ℂ, 0 < z.im → 0 < (F z).im

/-! ### Auxiliary bounds for the Nevanlinna--Pick kernel -/

section KernelAux

private theorem abs_loewnerKernel_real_le {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) :
    |(1 + x * y) / (y - x)| ≤ x + x⁻¹ := by
  have hden_pos : 0 < x - y := by linarith
  rw [abs_div, show |y - x| = x - y by rw [abs_of_neg (by linarith)]; ring]
  rw [div_le_iff₀ hden_pos]
  have h1 : |1 + x * y| ≤ 1 + x * (-y) := by
    calc |1 + x * y| ≤ |1| + |x * y| := abs_add_le _ _
      _ = 1 + x * (-y) := by rw [abs_one, abs_mul, abs_of_pos hx, abs_of_nonpos hy]
  have h2 : (x + x⁻¹) * (x - y) = x ^ 2 + 1 + x * (-y) + x⁻¹ * (-y) := by
    field_simp [hx.ne']; ring
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  have hinv : 0 ≤ x⁻¹ * (-y) := mul_nonneg (inv_nonneg.mpr hx.le) (by linarith)
  linarith

private theorem norm_sub_ofReal_ge_im (y : ℝ) (z : ℂ) : |z.im| ≤ ‖(y : ℂ) - z‖ := by
  have h := Complex.abs_im_le_norm ((y : ℂ) - z)
  simpa using h

private theorem norm_sub_ofReal_ge_re (y : ℝ) (z : ℂ) : |y - z.re| ≤ ‖(y : ℂ) - z‖ := by
  have h := Complex.abs_re_le_norm ((y : ℂ) - z)
  simpa using h

private theorem norm_nevanlinnaKernel_le {z : ℂ} {y r : ℝ} (hr : 0 < r)
    (hdist : r ≤ ‖(y : ℂ) - z‖) :
    ‖(1 + z * (y : ℂ)) / ((y : ℂ) - z)‖ ≤ r⁻¹ + ‖z‖ * (1 + ‖z‖ / r) := by
  have hden_pos : 0 < ‖(y : ℂ) - z‖ := lt_of_lt_of_le hr hdist
  rw [norm_div, div_le_iff₀ hden_pos]
  have hy_le : |y| ≤ ‖(y : ℂ) - z‖ + ‖z‖ := by
    calc |y| = |(y - z.re) + z.re| := by ring_nf
      _ ≤ |y - z.re| + |z.re| := abs_add_le _ _
      _ ≤ ‖(y : ℂ) - z‖ + ‖z‖ := add_le_add (norm_sub_ofReal_ge_re y z) (Complex.abs_re_le_norm z)
  have hnum : ‖1 + z * (y : ℂ)‖ ≤ 1 + ‖z‖ * |y| := by
    calc ‖1 + z * (y : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖z * (y : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖z‖ * |y| := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 1 ≤ r⁻¹ * ‖(y : ℂ) - z‖ := by
    rw [inv_mul_eq_div, one_le_div hr]; exact hdist
  have h2 : ‖z‖ ≤ (‖z‖ / r) * ‖(y : ℂ) - z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hdist (norm_nonneg z)
  have h3 : |y| ≤ (1 + ‖z‖ / r) * ‖(y : ℂ) - z‖ := by linarith
  have h4 : ‖z‖ * |y| ≤ ‖z‖ * (1 + ‖z‖ / r) * ‖(y : ℂ) - z‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg z)
  linarith

private theorem im_nevanlinnaKernel (y : ℝ) (z : ℂ) :
    ((1 + z * (y : ℂ)) / ((y : ℂ) - z)).im =
      (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2) := by
  have hnsq : Complex.normSq ((y : ℂ) - z) = (y - z.re) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [Complex.div_im, hnsq]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem norm_nevanlinnaKernel_deriv_le {z : ℂ} {y r : ℝ} (hr : 0 < r)
    (hdist : r ≤ ‖(y : ℂ) - z‖) :
    ‖(1 + (y : ℂ) ^ 2) / ((y : ℂ) - z) ^ 2‖ ≤ r⁻¹ ^ 2 + (1 + ‖z‖ / r) ^ 2 := by
  have hden_pos : 0 < ‖(y : ℂ) - z‖ := lt_of_lt_of_le hr hdist
  have hy_le : |y| ≤ (1 + ‖z‖ / r) * ‖(y : ℂ) - z‖ := by
    have h1 : |y| ≤ ‖(y : ℂ) - z‖ + ‖z‖ := by
      calc |y| = |(y - z.re) + z.re| := by ring_nf
        _ ≤ |y - z.re| + |z.re| := abs_add_le _ _
        _ ≤ ‖(y : ℂ) - z‖ + ‖z‖ := add_le_add (norm_sub_ofReal_ge_re y z) (Complex.abs_re_le_norm z)
    have h2 : ‖z‖ ≤ (‖z‖ / r) * ‖(y : ℂ) - z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hdist (norm_nonneg z)
    linarith
  have hysq : y ^ 2 ≤ (1 + ‖z‖ / r) ^ 2 * ‖(y : ℂ) - z‖ ^ 2 := by
    have hsq := mul_self_le_mul_self (abs_nonneg y) hy_le
    have hsq' : |y| ^ 2 ≤ ((1 + ‖z‖ / r) * ‖(y : ℂ) - z‖) ^ 2 := by simpa only [sq] using hsq
    rw [sq_abs, mul_pow] at hsq'
    exact hsq'
  have h1sq : 1 ≤ r⁻¹ ^ 2 * ‖(y : ℂ) - z‖ ^ 2 := by
    have h1 : 1 ≤ r⁻¹ * ‖(y : ℂ) - z‖ := by rw [inv_mul_eq_div, one_le_div hr]; exact hdist
    have := mul_self_le_mul_self zero_le_one h1
    simpa [sq, mul_mul_mul_comm] using this
  have hnum : ‖1 + (y : ℂ) ^ 2‖ = 1 + y ^ 2 := by
    rw [show (1 : ℂ) + (y : ℂ) ^ 2 = ((1 + y ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_div, norm_pow, hnum, div_le_iff₀ (sq_pos_of_pos hden_pos)]
  linarith

private theorem integrable_nevanlinnaKernel_of_dist {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} {s : Set ℝ} {r : ℝ} (hr : 0 < r) (hs : MeasurableSet s)
    (hdist : ∀ y ∈ s, r ≤ ‖(y : ℂ) - z‖) :
    IntegrableOn (fun y : ℝ ↦ (1 + z * (y : ℂ)) / ((y : ℂ) - z)) s μ := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + z * (y : ℂ)) / ((y : ℂ) - z))
      (μ.restrict s) :=
    ((measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable)).div
      (Complex.continuous_ofReal.measurable.sub measurable_const)).aestronglyMeasurable
  refine Integrable.of_bound hmeas (r⁻¹ + ‖z‖ * (1 + ‖z‖ / r)) ?_
  refine (ae_restrict_iff' hs).mpr (Eventually.of_forall fun y hy ↦ ?_)
  exact norm_nevanlinnaKernel_le hr (hdist y hy)

end KernelAux

/-! ### Direction `(3) ⇒ (1)`: integral representation implies operator monotonicity -/

section RepToOpMon

/-- `(3) ⇒ (1)` of Wolf, Theorem 5.9: every function admitting a Loewner integral representation
is operator monotone on `(0, ∞)`. -/
theorem LoewnerIntegralRep.isOperatorMonotoneOn {f : ℝ → ℝ} (hf : LoewnerIntegralRep f) :
    IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f := by
  obtain ⟨a, b, μ, hb, hμ_fin, -, hrep⟩ := hf
  have hInt_mon : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ))
      (fun x ↦ ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) := by
    intro d A B hA hB hspA hspB hAB
    let K : ℝ → ℝ → ℝ := fun y x ↦ (1 + x * y) / (y - x)
    have hK_int : ∀ x > 0, IntegrableOn (fun y ↦ K y x) (Set.Iic (0 : ℝ)) μ := fun x hx ↦ by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ K y x) (μ.restrict (Set.Iic (0 : ℝ))) :=
        ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_id.sub measurable_const)).aestronglyMeasurable
      refine Integrable.of_bound hmeas (x + x⁻¹) ?_
      exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact abs_loewnerKernel_real_le hx hy)
    have hK_mat_int : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian →
        spectrum ℝ M ⊆ Set.Ioi 0 →
        Integrable (fun y ↦ cfc (K y) M) (μ.restrict (Set.Iic (0 : ℝ))) := by
      intro M hM hspM
      let U : Matrix (Fin d) (Fin d) ℂ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      let P : Fin d → Matrix (Fin d) (Fin d) ℂ := fun i ↦
        U * diagonal (fun j ↦ if j = i then (1 : ℂ) else 0) * star U
      have hdecomp : ∀ y : ℝ, cfc (K y) M = ∑ i : Fin d, (K y (hM.eigenvalues i)) • P i := by
        intro y
        rw [hM.cfc_eq, hM.cfc_form]
        have hdiag : diagonal (fun i : Fin d ↦ (K y (hM.eigenvalues i) : ℂ)) =
            ∑ i : Fin d, (K y (hM.eigenvalues i)) •
              diagonal (fun j : Fin d ↦ if j = i then (1 : ℂ) else 0) := by
          ext r s
          simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
          by_cases hrs : r = s
          · subst hrs
            simp [diagonal_apply_eq]
          · simp [diagonal_apply_ne _ hrs]
        rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [P, U]
        rw [Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hdecomp]
      have hterm : ∀ i : Fin d,
          Integrable (fun y ↦ (K y (hM.eigenvalues i)) • P i)
            (μ.restrict (Set.Iic (0 : ℝ))) := fun i ↦ by
        have hki := hK_int _ (hspM (hM.eigenvalues_mem_spectrum_real i))
        have hcont_k : ContinuousOn (fun y : ℝ ↦ K y (hM.eigenvalues i)) (Set.Iic (0 : ℝ)) := by
          refine (continuousOn_const.add
            (continuousOn_const.mul continuousOn_id)).div
            (continuousOn_id.sub continuousOn_const) fun y hy ↦ ?_
          have hlam : 0 < hM.eigenvalues i := hspM (hM.eigenvalues_mem_spectrum_real i)
          have hy' : y ≤ 0 := hy
          exact sub_ne_zero.mpr (lt_of_le_of_lt hy' hlam).ne
        have hcont : ContinuousOn (fun y : ℝ ↦ (K y (hM.eigenvalues i)) • P i)
            (Set.Iic (0 : ℝ)) := hcont_k.smul continuousOn_const
        refine ⟨hcont.aestronglyMeasurable measurableSet_Iic,
          (hki.norm.mul_const ‖P i‖).hasFiniteIntegral.mono' ?_⟩
        exact Eventually.of_forall fun y ↦ by rw [norm_smul]
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hterm i).add ih
    have hK_le : ∀ y ∈ Set.Iic (0 : ℝ), cfc (K y) A ≤ cfc (K y) B := by
      intro y hy
      have hy_nonpos : y ≤ 0 := hy
      have hmon_y : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (K y) := by
        have hbase : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ))
            (fun x : ℝ ↦ (1 + y ^ 2) * (-(x + (-y))⁻¹) + (-y)) :=
          ((isOperatorMonotoneOn_neg_inv_add (I := Set.Ioi (0 : ℝ)) (c := -y)
            fun x hx ↦ by have : 0 < x := hx; linarith).const_mul (by positivity)).add_const (-y)
        refine hbase.congr fun x hx ↦ ?_
        have hxpos : 0 < x := hx
        have hne1 : x + -y ≠ 0 := by linarith
        have hne2 : y - x ≠ 0 := by linarith
        dsimp [K]
        field_simp [hne1, hne2]
        ring
      exact hmon_y d A B hA hB hspA hspB hAB
    rw [hA.cfc_integral_of_eigenvalues K
        (fun i ↦ hK_int _ (hspA (hA.eigenvalues_mem_spectrum_real i))),
      hB.cfc_integral_of_eigenvalues K
        (fun i ↦ hK_int _ (hspB (hB.eigenvalues_mem_spectrum_real i)))]
    exact Matrix.integral_le_map_integral LinearMap.id
      (hK_mat_int B hB hspB) (hK_mat_int A hA hspA)
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hK_le))
  have hsum : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ))
      (fun x ↦ a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) := by
    have hlin : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun x ↦ a + b * x) :=
      ((isOperatorMonotoneOn_id (Set.Ioi (0 : ℝ))).const_mul hb).add_const a |>.congr
        fun _ _ ↦ by dsimp; ring
    exact hlin.add hInt_mon
  exact hsum.congr fun x hx ↦ (hrep x hx).symm

end RepToOpMon

/-! ### Direction `(3) ⇒ (2)`: integral representation implies Pick continuation -/

section RepToPick

private theorem LoewnerIntegralRep.exists_pick_extension {f : ℝ → ℝ}
    {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hrep : ∀ x > 0, f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) :
    let F : ℂ → ℂ := fun z ↦
      (a : ℂ) + (b : ℂ) * z + ∫ y in Set.Iic (0 : ℝ), (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ
    DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} ∧
    (∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ)) ∧
    (∀ z : ℂ, 0 < z.im →
      (F z).im = b * z.im +
        ∫ y in Set.Iic (0 : ℝ), (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2) ∂μ) := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · -- Holomorphicity on the slit plane `Ω = {z | z.im ≠ 0 ∨ 0 < z.re}`
    intro z₀ hz₀
    have hr_ex : ∃ r > 0, ∀ z ∈ ball z₀ r, ∀ y ∈ Set.Iic (0 : ℝ), r ≤ ‖(y : ℂ) - z‖ := by
      rcases hz₀ with him | hre
      · refine ⟨|z₀.im| / 2, half_pos (abs_pos.mpr him), fun z hz y _ ↦ ?_⟩
        have hsub : |z₀.im - z.im| < |z₀.im| / 2 := by
          calc |z₀.im - z.im| = |(z₀ - z).im| := by simp
            _ ≤ ‖z₀ - z‖ := Complex.abs_im_le_norm _
            _ = dist z z₀ := by rw [dist_comm, dist_eq_norm]
            _ < |z₀.im| / 2 := hz
        have him_ge : |z₀.im| / 2 ≤ |z.im| := by
          have := abs_sub_abs_le_abs_sub z₀.im z.im
          linarith
        exact him_ge.trans (norm_sub_ofReal_ge_im y z)
      · refine ⟨z₀.re / 2, half_pos hre, fun z hz y hy ↦ ?_⟩
        have hsub : |z₀.re - z.re| < z₀.re / 2 := by
          calc |z₀.re - z.re| = |(z₀ - z).re| := by simp
            _ ≤ ‖z₀ - z‖ := Complex.abs_re_le_norm _
            _ = dist z z₀ := by rw [dist_comm, dist_eq_norm]
            _ < z₀.re / 2 := hz
        have hre_ge : z₀.re / 2 ≤ z.re := by linarith [(abs_lt.mp hsub).2]
        have hy_le : y ≤ 0 := hy
        have habs : z₀.re / 2 ≤ |y - z.re| := by
          rw [abs_of_neg (by linarith)]; linarith
        exact habs.trans (norm_sub_ofReal_ge_re y z)
    obtain ⟨r, hr, hdist⟩ := hr_ex
    let M : ℝ := ‖z₀‖ + r
    have hdiff_int : HasDerivAt
        (fun z : ℂ ↦ ∫ y in Set.Iic (0 : ℝ), (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ)
        (∫ y in Set.Iic (0 : ℝ), (1 + (y : ℂ) ^ 2) / ((y : ℂ) - z₀) ^ 2 ∂μ) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := μ.restrict (Set.Iic (0 : ℝ)))
        (F := fun (z : ℂ) (y : ℝ) ↦ (1 + z * (y : ℂ)) / ((y : ℂ) - z))
        (F' := fun (z : ℂ) (y : ℝ) ↦ (1 + (y : ℂ) ^ 2) / ((y : ℂ) - z) ^ 2)
        (bound := fun (_ : ℝ) ↦ r⁻¹ ^ 2 + (1 + M / r) ^ 2)
        (ball_mem_nhds z₀ hr) ?_ ?_ ?_ ?_ ?_ ?_).2
      · refine Eventually.of_forall fun z ↦ ?_
        exact ((measurable_const.add
          (measurable_const.mul Complex.continuous_ofReal.measurable)).div
          (Complex.continuous_ofReal.measurable.sub measurable_const)).aestronglyMeasurable
      · exact integrable_nevanlinnaKernel_of_dist hr measurableSet_Iic
          (fun y hy ↦ hdist z₀ (mem_ball_self hr) y hy)
      · exact ((measurable_const.add (Complex.continuous_ofReal.measurable.pow_const 2)).div
          ((Complex.continuous_ofReal.measurable.sub measurable_const).pow_const
            2)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy z hz ↦ ?_)
        have hz_norm : ‖z‖ ≤ M := by
          have : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hz
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ M := by dsimp [M]; linarith
        calc ‖(1 + (y : ℂ) ^ 2) / ((y : ℂ) - z) ^ 2‖
            ≤ r⁻¹ ^ 2 + (1 + ‖z‖ / r) ^ 2 := norm_nevanlinnaKernel_deriv_le hr (hdist z hz y hy)
          _ ≤ r⁻¹ ^ 2 + (1 + M / r) ^ 2 := by
              gcongr
      · exact integrable_const _
      · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy z hz ↦ ?_)
        have hne : (y : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (hdist z hz y hy))
        have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w * (y : ℂ)) (y : ℂ) z := by
          simpa using ((hasDerivAt_id z).mul_const (y : ℂ)).const_add 1
        have h2 : HasDerivAt (fun w : ℂ ↦ (y : ℂ) - w) (-1 : ℂ) z := by
          simpa using (hasDerivAt_id z).const_sub (y : ℂ)
        have hq := h1.div h2 hne
        refine hq.congr_deriv ?_
        congr 1; ring
    have hF_deriv : HasDerivAt F
        ((b : ℂ) + ∫ y in Set.Iic (0 : ℝ), (1 + (y : ℂ) ^ 2) / ((y : ℂ) - z₀) ^ 2 ∂μ) z₀ := by
      have hlin : HasDerivAt (fun z : ℂ ↦ (a : ℂ) + (b : ℂ) * z) (b : ℂ) z₀ := by
        simpa using ((hasDerivAt_id z₀).const_mul (b : ℂ)).const_add (a : ℂ)
      exact hlin.add hdiff_int
    exact hF_deriv.differentiableAt.differentiableWithinAt
  · -- Agreement with `f` on `(0, ∞)`
    intro x hx
    dsimp only [F]
    rw [hrep x hx]
    push_cast
    congr 1
    have hint : IntegrableOn (fun y : ℝ ↦ (1 + x * y) / (y - x)) (Set.Iic (0 : ℝ)) μ := by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + x * y) / (y - x))
          (μ.restrict (Set.Iic (0 : ℝ))) :=
        ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_id.sub measurable_const)).aestronglyMeasurable
      refine Integrable.of_bound hmeas (x + x⁻¹) ?_
      exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact abs_loewnerKernel_real_le hx hy)
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint
    simpa [Function.comp_def] using hcomm
  · -- Imaginary part formula on `{z | 0 < z.im}`
    intro z hz
    have hint : IntegrableOn (fun y : ℝ ↦ (1 + z * (y : ℂ)) / ((y : ℂ) - z)) (Set.Iic (0 : ℝ)) μ :=
      integrable_nevanlinnaKernel_of_dist (μ := μ) hz measurableSet_Iic
        (fun y _ ↦ by simpa [abs_of_pos hz] using norm_sub_ofReal_ge_im y z)
    have him_int := Complex.imCLM.integral_comp_comm hint
    have hcongr : Set.EqOn (fun y : ℝ ↦ ((1 + z * (y : ℂ)) / ((y : ℂ) - z)).im)
        (fun y : ℝ ↦ (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2)) (Set.Iic (0 : ℝ)) :=
      fun y _ ↦ im_nevanlinnaKernel y z
    change ((a : ℂ) + (b : ℂ) * z +
      ∫ y in Set.Iic (0 : ℝ), (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ).im = _
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add]
    congr 1
    rw [← Complex.imCLM_apply, ← him_int]
    exact setIntegral_congr_fun measurableSet_Iic hcongr

/-- `(3) ⇒ (2)` of Wolf, Theorem 5.9 (unrestricted): every function admitting a Loewner integral
representation has a Pick analytic continuation mapping the upper half-plane into
`{z | 0 ≤ z.im}`. -/
theorem LoewnerIntegralRep.hasPickContinuation {f : ℝ → ℝ} (hf : LoewnerIntegralRep f) :
    HasPickContinuation f := by
  obtain ⟨a, b, μ, hb, hμ_fin, -, hrep⟩ := hf
  have ⟨hdiff, hagree, him⟩ := LoewnerIntegralRep.exists_pick_extension hrep
  refine ⟨_, hdiff, hagree, fun z hz ↦ ?_⟩
  rw [him z hz]
  refine add_nonneg (mul_nonneg hb hz.le) ?_
  refine setIntegral_nonneg measurableSet_Iic fun y _ ↦ ?_
  positivity

/-- `(3) ⇒ (2)` of Wolf, Theorem 5.9 (strict Pick positivity for non-constant functions):
a non-constant function with a Loewner integral representation has a strict Pick continuation
with `0 < (F z).im` on the open upper half-plane. -/
theorem LoewnerIntegralRep.hasStrictPickContinuation {f : ℝ → ℝ} (hf : LoewnerIntegralRep f)
    (hnc : ¬∃ c : ℝ, ∀ x > 0, f x = c) : HasStrictPickContinuation f := by
  obtain ⟨a, b, μ, hb, hμ_fin, hsupp, hrep⟩ := hf
  have ⟨hdiff, hagree, him⟩ := LoewnerIntegralRep.exists_pick_extension hrep
  refine ⟨_, hdiff, hagree, fun z hz ↦ ?_⟩
  rw [him z hz]
  have hint_nn : 0 ≤ ∫ y in Set.Iic (0 : ℝ),
      (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2) ∂μ :=
    setIntegral_nonneg measurableSet_Iic fun y _ ↦ by positivity
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [zero_mul, zero_add]
    have hμ_ne : μ.restrict (Set.Iic (0 : ℝ)) ≠ 0 := by
      intro h0
      refine hnc ⟨a, fun x hx ↦ ?_⟩
      rw [hrep x hx, h0]; simp
    have hpos_fn : ∀ y : ℝ, 0 < (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2) :=
      fun y ↦ by positivity
    have hint_fn : Integrable
        (fun y : ℝ ↦ (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2))
        (μ.restrict (Set.Iic (0 : ℝ))) := by
      have hker := integrable_nevanlinnaKernel_of_dist (μ := μ) (s := Set.Iic (0 : ℝ))
        hz measurableSet_Iic
        (fun y _ ↦ by simpa [abs_of_pos hz] using norm_sub_ofReal_ge_im y z)
      have him_int := Complex.imCLM.integrable_comp hker
      refine him_int.congr ?_
      exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y _ ↦
        im_nevanlinnaKernel y z)
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos_fn y).le) hint_fn]
    have hsupp_eq : Function.support
        (fun y : ℝ ↦ (1 + y ^ 2) * z.im / ((y - z.re) ^ 2 + z.im ^ 2)) = Set.univ := by
      ext y; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hpos_fn y).ne'
    rw [hsupp_eq, pos_iff_ne_zero]
    intro huniv0
    exact hμ_ne (Measure.measure_univ_eq_zero.mp huniv0)
  · linarith [mul_pos hb_pos hz]

end RepToPick

/-! ### Direction `(2) ⇒ (3)`: Pick continuation implies Loewner integral representation -/

section PickToRep

/-- Along a compact interval `[c, d] ⊂ (0, ∞)` on which `F` is real, the integral of
`Im F (x + i ε)` over `[c, d]` tends to `0` as `ε ↓ 0`. -/
private theorem tendsto_intervalIntegral_im_nhdsGT {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re})
    (hF_agree : ∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ))
    (hF_im : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    Tendsto (fun ε : ℝ ↦ ∫ x in c..d, (F ((x : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Compact rectangle `[c, d] × [0, 1]` inside the slit plane `Ω`
  let Krect : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) ''
    (Set.Icc c d ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact Krect :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hK_sub : Krect ⊆ {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
    exact Or.inr (by simp; linarith [hx.1])
  have hFim_uc : UniformContinuousOn (fun z : ℂ ↦ (F z).im) Krect :=
    hK_comp.uniformContinuousOn_of_continuous
      (Complex.continuous_im.comp_continuousOn (hF_diff.continuousOn.mono hK_sub))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hFim_uc
    (η / (2 * (d - c))) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun ε hε hεd ↦ ?_⟩
  have hε_pos : 0 < ε := hε
  have hε_lt_δ : ε < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hεd
    exact lt_of_lt_of_le hεd (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hεd
    exact le_of_lt (lt_of_lt_of_le hεd (min_le_right _ _))
  have hbd : ∀ x ∈ Set.Icc c d, (F ((x : ℂ) + (ε : ℂ) * I)).im ≤ η / (2 * (d - c)) := by
    intro x hx
    have hmem1 : (x : ℂ) + (ε : ℂ) * I ∈ Krect :=
      ⟨(x, ε), ⟨hx, ⟨hε_pos.le, hε_le_1⟩⟩, rfl⟩
    have hmem2 : (x : ℂ) + ((0 : ℝ) : ℂ) * I ∈ Krect :=
      ⟨(x, 0), ⟨hx, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    have hdist_pts : dist ((x : ℂ) + (ε : ℂ) * I) ((x : ℂ) + ((0 : ℝ) : ℂ) * I) < δ := by
      rw [dist_eq_norm]
      have hsub : (x : ℂ) + (ε : ℂ) * I - ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = (ε : ℂ) * I := by
        simp
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le]
      exact hε_lt_δ
    have hc0 := hclose _ hmem1 _ hmem2 hdist_pts
    have hF0 : (F ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
      simp [hF_agree x (by linarith [hx.1])]
    rw [hF0, Real.dist_eq, sub_zero, abs_of_nonneg (hF_im _ (by simp [hε_pos]))] at hc0
    exact hc0.le
  have hcont_x : ContinuousOn (fun x : ℝ ↦ (F ((x : ℂ) + (ε : ℂ) * I)).im) (Set.Icc c d) := by
    refine Complex.continuous_im.comp_continuousOn ?_
    refine hF_diff.continuousOn.comp (by fun_prop) fun x hx ↦ ?_
    exact Or.inr (by simp; linarith [hx.1])
  have hnn : 0 ≤ ∫ x in c..d, (F ((x : ℂ) + (ε : ℂ) * I)).im :=
    intervalIntegral.integral_nonneg hcd.le fun x hx ↦ hF_im _ (by simp [hε_pos])
  have hle : ∫ x in c..d, (F ((x : ℂ) + (ε : ℂ) * I)).im ≤
      ∫ _ in c..d, (η / (2 * (d - c))) :=
    intervalIntegral.integral_mono_on hcd.le (hcont_x.intervalIntegrable_of_Icc hcd.le)
      intervalIntegrable_const hbd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hval : (d - c) * (η / (2 * (d - c))) = η / 2 := by
    field_simp [show d - c ≠ 0 by linarith]
  rw [hval] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Pointwise Poisson bound: the `μ`-integral over `(c, d)` of the Poisson kernel at
`x + i ε` is at most `Im F (x + i ε)`. -/
private theorem integral_poisson_le_im {F : ℂ → ℂ}
    {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hb : 0 ≤ b)
    (hF_rep : ∀ z : ℂ, 0 < z.im →
      F z = (a : ℂ) + (b : ℂ) * z + ∫ y : ℝ, (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ)
    (c d : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ y in Set.Ioo c d, ε / (ε ^ 2 + (x - y) ^ 2) ∂μ ≤ (F ((x : ℂ) + (ε : ℂ) * I)).im := by
  have hz : 0 < ((x : ℂ) + (ε : ℂ) * I).im := by simp [hε]
  have hker_int : Integrable (fun y : ℝ ↦
      (1 + ((x : ℂ) + (ε : ℂ) * I) * (y : ℂ)) / ((y : ℂ) - ((x : ℂ) + (ε : ℂ) * I))) μ := by
    have := integrable_nevanlinnaKernel_of_dist (μ := μ) (s := Set.univ) hε MeasurableSet.univ
      (z := (x : ℂ) + (ε : ℂ) * I) fun y _ ↦ by
        simpa [abs_of_pos hε] using norm_sub_ofReal_ge_im y ((x : ℂ) + (ε : ℂ) * I)
    simpa using this
  have him_eq : (F ((x : ℂ) + (ε : ℂ) * I)).im =
      b * ε + ∫ y : ℝ, (1 + y ^ 2) * ε / ((y - x) ^ 2 + ε ^ 2) ∂μ := by
    rw [hF_rep _ hz]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hker_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simpa using im_nevanlinnaKernel y ((x : ℂ) + (ε : ℂ) * I)
  rw [him_eq]
  have hint_all : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * ε / ((y - x) ^ 2 + ε ^ 2)) μ := by
    refine (Complex.imCLM.integrable_comp hker_int).congr (Eventually.of_forall fun y ↦ ?_)
    simpa using im_nevanlinnaKernel y ((x : ℂ) + (ε : ℂ) * I)
  have hint_sub : IntegrableOn (fun y : ℝ ↦ ε / (ε ^ 2 + (x - y) ^ 2)) (Set.Ioo c d) μ := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ ε / (ε ^ 2 + (x - y) ^ 2))
        (μ.restrict (Set.Ioo c d)) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    refine Integrable.of_bound hmeas ε⁻¹ (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ε / (ε ^ 2 + (x - y) ^ 2) ≤ ε / ε ^ 2 :=
          div_le_div_of_nonneg_left hε.le (sq_pos_of_pos hε)
            (by nlinarith [sq_nonneg (x - y)])
      _ = ε⁻¹ := by field_simp [hε.ne']
  have hstep1 : ∫ y in Set.Ioo c d, ε / (ε ^ 2 + (x - y) ^ 2) ∂μ ≤
      ∫ y in Set.Ioo c d, (1 + y ^ 2) * ε / ((y - x) ^ 2 + ε ^ 2) ∂μ := by
    refine setIntegral_mono_on hint_sub hint_all.integrableOn measurableSet_Ioo fun y _ ↦ ?_
    have hden_eq : ε ^ 2 + (x - y) ^ 2 = (y - x) ^ 2 + ε ^ 2 := by ring
    rw [hden_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg y]
  have hstep2 : ∫ y in Set.Ioo c d, (1 + y ^ 2) * ε / ((y - x) ^ 2 + ε ^ 2) ∂μ ≤
      ∫ y : ℝ, (1 + y ^ 2) * ε / ((y - x) ^ 2 + ε ^ 2) ∂μ :=
    setIntegral_le_integral hint_all (Eventually.of_forall fun y ↦ by positivity)
  linarith [mul_nonneg hb hε.le]

/-- Stieltjes lower bound: for `ε > 0`, the `μ`-integral over `(c, d)` of
`arctan ((d - y) / ε) - arctan ((c - y) / ε)` is at most `∫ x in c..d, Im F (x + i ε)`. -/
private theorem integral_arctan_le_intervalIntegral_im {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re})
    {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hb : 0 ≤ b)
    (hF_rep : ∀ z : ℂ, 0 < z.im →
      F z = (a : ℂ) + (b : ℂ) * z + ∫ y : ℝ, (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ)
    {c d : ℝ} (hc : 0 < c) (hcd : c < d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in Set.Ioo c d, (Real.arctan ((d - y) / ε) - Real.arctan ((c - y) / ε)) ∂μ ≤
      ∫ x in c..d, (F ((x : ℂ) + (ε : ℂ) * I)).im := by
  have hpt : ∀ x : ℝ,
      ∫ y in Set.Ioo c d, ε / (ε ^ 2 + (x - y) ^ 2) ∂μ ≤ (F ((x : ℂ) + (ε : ℂ) * I)).im :=
    integral_poisson_le_im hb hF_rep c d hε
  -- Swap `x` and `y` integrals via Fubini
  have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦ ε / (ε ^ 2 + (x - y) ^ 2))
      ((volume.restrict (Set.Ioc c d)).prod (μ.restrict (Set.Ioo c d))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x y : ℝ ↦ ε / (ε ^ 2 + (x - y) ^ 2))
        ((volume.restrict (Set.Ioc c d)).prod (μ.restrict (Set.Ioo c d))) := by
      refine (Continuous.aestronglyMeasurable ?_)
      exact continuous_const.div (continuous_const.add
        ((continuous_fst.sub continuous_snd).pow 2)) fun p ↦
          (by positivity : (0 : ℝ) < ε ^ 2 + (p.1 - p.2) ^ 2).ne'
    refine Integrable.of_bound hmeas ε⁻¹ (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry]
    rw [abs_of_nonneg (by positivity)]
    calc ε / (ε ^ 2 + (p.1 - p.2) ^ 2) ≤ ε / ε ^ 2 :=
          div_le_div_of_nonneg_left hε.le (sq_pos_of_pos hε)
            (by nlinarith [sq_nonneg (p.1 - p.2)])
      _ = ε⁻¹ := by field_simp [hε.ne']
  have hswap := integral_integral_swap hprod_int
  have hinner : ∀ y : ℝ, ∫ x in Set.Ioc c d, ε / (ε ^ 2 + (x - y) ^ 2) ∂volume =
      Real.arctan ((d - y) / ε) - Real.arctan ((c - y) / ε) := fun y ↦ by
    rw [← intervalIntegral.integral_of_le hcd.le,
      intervalIntegral.integral_comp_sub_right (fun u ↦ ε / (ε ^ 2 + u ^ 2)) y,
      integral_div_sq_add_sq]
  simp_rw [hinner] at hswap
  rw [← hswap, intervalIntegral.integral_of_le hcd.le]
  have hint_L : IntegrableOn (fun x : ℝ ↦ ∫ y in Set.Ioo c d, ε / (ε ^ 2 + (x - y) ^ 2) ∂μ)
      (Set.Ioc c d) volume := hprod_int.integral_prod_left
  have hint_R : IntegrableOn (fun x : ℝ ↦ (F ((x : ℂ) + (ε : ℂ) * I)).im)
      (Set.Ioc c d) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (F ((x : ℂ) + (ε : ℂ) * I)).im) (Set.Icc c d) :=
      Complex.continuous_im.comp_continuousOn
        (hF_diff.continuousOn.comp (by fun_prop) fun x hx ↦ Or.inr (by simp; linarith [hx.1]))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact setIntegral_mono_on hint_L hint_R measurableSet_Ioc fun x _ ↦ hpt x

/-- As `ε ↓ 0`, the `μ`-integral over `(c, d)` of
`arctan ((d - y) / ε) - arctan ((c - y) / ε)` tends to `π μ (c, d)`. -/
private theorem tendsto_integral_arctan_nhdsGT {μ : Measure ℝ} [IsFiniteMeasure μ] {c d : ℝ} :
    Tendsto
      (fun ε : ℝ ↦
        ∫ y in Set.Ioo c d, (Real.arctan ((d - y) / ε) - Real.arctan ((c - y) / ε)) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (π * (μ (Set.Ioo c d)).toReal)) := by
  have hlim_pt : ∀ y ∈ Set.Ioo c d,
      Tendsto (fun ε : ℝ ↦ Real.arctan ((d - y) / ε) - Real.arctan ((c - y) / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 π) := fun y hy ↦ by
    have hd_pos : 0 < d - y := sub_pos.mpr hy.2
    have hc_neg : c - y < 0 := sub_neg.mpr hy.1
    have h1 : Tendsto (fun ε : ℝ ↦ (d - y) / ε) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hd_pos tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun ε : ℝ ↦ (c - y) / ε) (𝓝[>] (0 : ℝ)) atBot := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg hc_neg
        tendsto_inv_nhdsGT_zero
    have ha1 : Tendsto (fun ε : ℝ ↦ Real.arctan ((d - y) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 (π / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    have ha2 : Tendsto (fun ε : ℝ ↦ Real.arctan ((c - y) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 (-(π / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2
    simpa [sub_neg_eq_add, add_halves] using ha1.sub ha2
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ π)
    (μ := μ.restrict (Set.Ioo c d)) (l := 𝓝[>] (0 : ℝ))
    (Eventually.of_forall fun ε ↦
      ((Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const ε)).sub
        (Real.continuous_arctan.comp
          ((continuous_const.sub continuous_id).div_const ε))).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]
      calc |Real.arctan ((d - y) / ε) - Real.arctan ((c - y) / ε)|
          ≤ |Real.arctan ((d - y) / ε)| + |Real.arctan ((c - y) / ε)| := abs_sub _ _
        _ ≤ π / 2 + π / 2 := add_le_add
            (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
            (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
        _ = π := add_halves π)
    (integrable_const π)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hlim_pt))
  simpa [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] using hdom

/-- Boundary values on `(0, ∞)`: if `F` is analytic on the slit plane, agrees with `f` on
`(0, ∞)`, and has a Nevanlinna representation with measure supported on `(-∞, 0]` in the
upper half-plane, then `f` has the corresponding real Loewner integral representation. -/
private theorem eq_loewner_integral_of_nevanlinna_Iic {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re})
    (hF_agree : ∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ))
    {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hF_rep : ∀ z : ℂ, 0 < z.im →
      F z = (a : ℂ) + (b : ℂ) * z +
        ∫ y in Set.Iic (0 : ℝ), (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ)
    {x : ℝ} (hx : 0 < x) :
    f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ := by
  -- Pass `ε ↓ 0` in `F (x + ε * I)` via dominated convergence on `Set.Iic 0`
  have hF_lim : Tendsto (fun ε : ℝ ↦ F ((x : ℂ) + (ε : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (f x : ℂ)) := by
    rw [← hF_agree x hx]
    have hca : ContinuousAt F (x : ℂ) :=
      hF_diff.continuousOn.continuousAt (by
        refine IsOpen.mem_nhds ?_ (Or.inr (by simpa using hx))
        rw [Set.ofPred_or]
        exact (isOpen_ne_fun Complex.continuous_im continuous_const).union
          (isOpen_lt continuous_const Complex.continuous_re))
    have hpath : Tendsto (fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have hcont : Continuous (fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * I) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hca.tendsto.comp hpath
  have hint_lim : Tendsto
      (fun ε : ℝ ↦ ∫ y in Set.Iic (0 : ℝ),
        (1 + ((x : ℂ) + (ε : ℂ) * I) * (y : ℂ)) / ((y : ℂ) - ((x : ℂ) + (ε : ℂ) * I)) ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in Set.Iic (0 : ℝ), (1 + (x : ℂ) * (y : ℂ)) / ((y : ℂ) - (x : ℂ)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ x⁻¹ + (x + 1) * (1 + (x + 1) / x))
      (μ := μ.restrict (Set.Iic (0 : ℝ))) (l := 𝓝[>] (0 : ℝ))
      (Eventually.of_forall fun ε ↦
        ((measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable)).div
          (Complex.continuous_ofReal.measurable.sub measurable_const)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ ?_)
      have hy_le : y ≤ 0 := hy
      have hdist : x ≤ ‖(y : ℂ) - ((x : ℂ) + (ε : ℂ) * I)‖ := by
        have habs : x ≤ |y - ((x : ℂ) + (ε : ℂ) * I).re| := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          rw [abs_of_neg (by linarith)]; linarith
        exact habs.trans (norm_sub_ofReal_ge_re y _)
      have hnorm_z : ‖(x : ℂ) + (ε : ℂ) * I‖ ≤ x + 1 := by
        calc ‖(x : ℂ) + (ε : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(ε : ℂ) * I‖ := norm_add_le _ _
          _ = x + ε := by
              rw [Complex.norm_real, Real.norm_of_nonneg hx.le, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          _ ≤ x + 1 := by linarith [hε.2]
      calc ‖(1 + ((x : ℂ) + (ε : ℂ) * I) * (y : ℂ)) / ((y : ℂ) - ((x : ℂ) + (ε : ℂ) * I))‖
          ≤ x⁻¹ + ‖(x : ℂ) + (ε : ℂ) * I‖ * (1 + ‖(x : ℂ) + (ε : ℂ) * I‖ / x) :=
            norm_nevanlinnaKernel_le hx hdist
        _ ≤ x⁻¹ + (x + 1) * (1 + (x + 1) / x) := by gcongr
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ ?_)
      have hy_le : y ≤ 0 := hy
      have hne : (y : ℂ) - (x : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ (1 + ((x : ℂ) + (ε : ℂ) * I) * (y : ℂ)) /
            ((y : ℂ) - ((x : ℂ) + (ε : ℂ) * I))) 0 := by
        have hnum : Continuous fun ε : ℝ ↦ 1 + ((x : ℂ) + (ε : ℂ) * I) * (y : ℂ) := by
          fun_prop
        have hden : Continuous fun ε : ℝ ↦ (y : ℂ) - ((x : ℂ) + (ε : ℂ) * I) := by fun_prop
        have hden0 : (y : ℂ) - ((x : ℂ) + ((0 : ℝ) : ℂ) * I) ≠ 0 := by
          rw [Complex.ofReal_zero, zero_mul, add_zero]; exact hne
        exact hnum.continuousAt.div hden.continuousAt hden0
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_lim : Tendsto
      (fun ε : ℝ ↦ (a : ℂ) + (b : ℂ) * ((x : ℂ) + (ε : ℂ) * I) +
        ∫ y in Set.Iic (0 : ℝ),
          (1 + ((x : ℂ) + (ε : ℂ) * I) * (y : ℂ)) / ((y : ℂ) - ((x : ℂ) + (ε : ℂ) * I)) ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((a : ℂ) + (b : ℂ) * (x : ℂ) +
        ∫ y in Set.Iic (0 : ℝ), (1 + (x : ℂ) * (y : ℂ)) / ((y : ℂ) - (x : ℂ)) ∂μ)) := by
    have hlin : Tendsto (fun ε : ℝ ↦ (a : ℂ) + (b : ℂ) * ((x : ℂ) + (ε : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) + (b : ℂ) * (x : ℂ))) := by
      have hcont : Continuous (fun ε : ℝ ↦ (a : ℂ) + (b : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) := by
        fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hlin.add hint_lim
  have heq_C : (f x : ℂ) = (a : ℂ) + (b : ℂ) * (x : ℂ) +
      ∫ y in Set.Iic (0 : ℝ), (1 + (x : ℂ) * (y : ℂ)) / ((y : ℂ) - (x : ℂ)) ∂μ := by
    refine tendsto_nhds_unique hF_lim (hrhs_lim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    exact (hF_rep ((x : ℂ) + (ε : ℂ) * I) (by simp [hε'])).symm
  have hint_real : IntegrableOn (fun y : ℝ ↦ (1 + x * y) / (y - x)) (Set.Iic (0 : ℝ)) μ := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + x * y) / (y - x))
        (μ.restrict (Set.Iic (0 : ℝ))) :=
      ((measurable_const.add (measurable_const.mul measurable_id)).div
        (measurable_id.sub measurable_const)).aestronglyMeasurable
    refine Integrable.of_bound hmeas (x + x⁻¹) ?_
    exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact abs_loewnerKernel_real_le hx hy)
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
  have hcast_eq : ∫ y in Set.Iic (0 : ℝ), (1 + (x : ℂ) * (y : ℂ)) / ((y : ℂ) - (x : ℂ)) ∂μ =
      ((∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ : ℝ) : ℂ) := by
    simpa [Function.comp_def] using hcomm
  rw [hcast_eq] at heq_C
  exact_mod_cast heq_C

private theorem exists_nevanlinna_Iic_of_extension {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∨ 0 < z.re})
    (hF_agree : ∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ))
    (hF_im : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) :
    ∃ (a b : ℝ) (μ : Measure ℝ),
      0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Set.Iic (0 : ℝ))ᶜ = 0 ∧
      (∀ z : ℂ, 0 < z.im →
        F z = (a : ℂ) + (b : ℂ) * z +
          ∫ y in Set.Iic (0 : ℝ), (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ) ∧
      (∀ x > 0, f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) := by
  have hF_uhp : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    hF_diff.mono fun z hz ↦ Or.inl (ne_of_gt hz)
  obtain ⟨a, b, μ, hb, hμ_fin, hF_rep⟩ := nevanlinna_representation_upperHalfPlane hF_uhp hF_im
  -- Step 1: Stieltjes vanishing on `(0, ∞)` (`μ (Set.Iic 0)ᶜ = 0`)
  have hμ_Ioo : ∀ c d : ℝ, 0 < c → c < d → μ (Set.Ioo c d) = 0 := by
    intro c d hc hcd
    have hlhs_lim := tendsto_intervalIntegral_im_nhdsGT hF_diff hF_agree hF_im hc hcd
    have hrhs_lim := tendsto_integral_arctan_nhdsGT (μ := μ) (c := c) (d := d)
    have hle_lim : π * (μ (Set.Ioo c d)).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto hrhs_lim hlhs_lim
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hε ↦
          integral_arctan_le_intervalIntegral_im hF_diff hb hF_rep hc hcd hε))
    have htoReal0 : (μ (Set.Ioo c d)).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle_lim Real.pi_pos) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top μ _)
  have hμ_supp : μ (Set.Iic (0 : ℝ))ᶜ = 0 := by
    have hunion : (Set.Iic (0 : ℝ))ᶜ = ⋃ n : ℕ, Set.Ioo (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hy
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hy
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt y
        refine ⟨max n₁ n₂, ?_, ?_⟩
        · have hle : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_max_left n₁ n₂)
          have h1 : (((max n₁ n₂ : ℕ) : ℝ) + 2)⁻¹ ≤ ((n₁ : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
          rw [one_div] at hn₁
          exact lt_of_le_of_lt h1 hn₁
        · have hle : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_max_right n₁ n₂)
          linarith
      · rintro ⟨n, h1, _⟩
        exact lt_trans (by positivity) h1
    rw [hunion]
    refine measure_iUnion_null fun n ↦ hμ_Ioo _ _ (by positivity) ?_
    have hlt1 : (((n : ℝ) + 2)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hμ_rest : μ.restrict (Set.Iic (0 : ℝ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ_supp)
  have hF_rep' : ∀ z : ℂ, 0 < z.im →
      F z = (a : ℂ) + (b : ℂ) * z +
        ∫ y in Set.Iic (0 : ℝ), (1 + z * (y : ℂ)) / ((y : ℂ) - z) ∂μ := fun z hz ↦ by
    rw [hμ_rest]; exact hF_rep z hz
  exact ⟨a, b, μ, hb, hμ_fin, hμ_supp, hF_rep', fun x hx ↦
    eq_loewner_integral_of_nevanlinna_Iic hF_diff hF_agree hF_rep' hx⟩

/-- `(2) ⇒ (3)` of Wolf, Theorem 5.9: every function admitting a Pick analytic continuation
admits a Loewner integral representation. -/
theorem HasPickContinuation.loewnerIntegralRep {f : ℝ → ℝ} (hf : HasPickContinuation f) :
    LoewnerIntegralRep f := by
  obtain ⟨F, hF_diff, hF_agree, hF_im⟩ := hf
  obtain ⟨a, b, μ, hb, hμ_fin, hsupp, -, hrep⟩ :=
    exists_nevanlinna_Iic_of_extension hF_diff hF_agree hF_im
  exact ⟨a, b, μ, hb, hμ_fin, hsupp, hrep⟩

/-- Constant functions on `(0, ∞)` do not admit a strict Pick continuation (`0 < (F z).im`),
refuting the printed strict inequality in Wolf Theorem 5.9 (2) for constant functions. -/
theorem not_hasStrictPickContinuation_const (c : ℝ) :
    ¬HasStrictPickContinuation (fun _ ↦ c) := by
  intro ⟨F, hF_diff, hF_agree, hF_im_pos⟩
  obtain ⟨a, b, μ, hb, hμ_fin, hsupp, hF_rep, hrep⟩ :=
    exists_nevanlinna_Iic_of_extension hF_diff hF_agree (fun z hz ↦ (hF_im_pos z hz).le)
  have hint : ∀ x > 0, IntegrableOn (fun y : ℝ ↦ (1 + x * y) / (y - x)) (Set.Iic (0 : ℝ)) μ :=
    fun x hx ↦ by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + x * y) / (y - x))
          (μ.restrict (Set.Iic (0 : ℝ))) :=
        ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_id.sub measurable_const)).aestronglyMeasurable
      refine Integrable.of_bound hmeas (x + x⁻¹) ?_
      exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact abs_loewnerKernel_real_le hx hy)
  have h1 := hrep 1 zero_lt_one
  have h2 := hrep 2 (by norm_num)
  have hdiff : b + ∫ y in Set.Iic (0 : ℝ), (1 + y ^ 2) / ((2 - y) * (1 - y)) ∂μ = 0 := by
    have hsub : (∫ y in Set.Iic (0 : ℝ), (1 + 2 * y) / (y - 2) ∂μ) -
        (∫ y in Set.Iic (0 : ℝ), (1 + 1 * y) / (y - 1) ∂μ) =
        ∫ y in Set.Iic (0 : ℝ), (1 + y ^ 2) / ((2 - y) * (1 - y)) ∂μ := by
      rw [← integral_sub (hint 2 (by norm_num)) (hint 1 zero_lt_one)]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      have hy_le : y ≤ 0 := hy
      have h2y : y - 2 ≠ 0 := by linarith
      have h1y : y - 1 ≠ 0 := by linarith
      rw [div_sub_div _ _ h2y h1y]
      have hden : (y - 2) * (y - 1) = (2 - y) * (1 - y) := by ring
      rw [hden]; congr 1; ring
    linarith
  have hint_nn : 0 ≤ ∫ y in Set.Iic (0 : ℝ), (1 + y ^ 2) / ((2 - y) * (1 - y)) ∂μ :=
    setIntegral_nonneg measurableSet_Iic fun y hy ↦ by
      have hy' : y ≤ 0 := hy
      have h2y : 0 < 2 - y := by linarith
      have h1y : 0 < 1 - y := by linarith
      positivity
  have hb0 : b = 0 := by linarith
  have hint0 : ∫ y in Set.Iic (0 : ℝ), (1 + y ^ 2) / ((2 - y) * (1 - y)) ∂μ = 0 := by linarith
  have hint_pos : IntegrableOn (fun y : ℝ ↦ (1 + y ^ 2) / ((2 - y) * (1 - y)))
      (Set.Iic (0 : ℝ)) μ := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + y ^ 2) / ((2 - y) * (1 - y)))
        (μ.restrict (Set.Iic (0 : ℝ))) :=
      ((measurable_const.add (measurable_id.pow_const 2)).div
        ((measurable_const.sub measurable_id).mul
          (measurable_const.sub measurable_id))).aestronglyMeasurable
    refine Integrable.of_bound hmeas 2 ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ ?_)
    have hy_le : y ≤ 0 := hy
    have h2y : 0 < 2 - y := by linarith
    have h1y : 0 < 1 - y := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y hy ↦ by
      have hy' : y ≤ 0 := hy
      have h2y : 0 < 2 - y := by linarith
      have h1y : 0 < 1 - y := by linarith
      positivity)) hint_pos).mp hint0
  have hμIic0 : μ (Set.Iic (0 : ℝ)) = 0 := by
    have hnull : (μ.restrict (Set.Iic (0 : ℝ))) (Set.Iic (0 : ℝ)) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
      have hy_le : y ≤ 0 := hy
      have h2y : 0 < 2 - y := by linarith
      have h1y : 0 < 1 - y := by linarith
      have hpos : 0 < (1 + y ^ 2) / ((2 - y) * (1 - y)) := by positivity
      exact hpos.ne'
    simpa using hnull
  have hμ0 : μ = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self (Set.Iic (0 : ℝ))]
    exact measure_mono_null Set.Subset.rfl (measure_union_null hμIic0 hsupp)
  have hFI : F I = (a : ℂ) := by
    have h := hF_rep I (by simp)
    rw [hb0, hμ0] at h
    simpa using h
  have hpos := hF_im_pos I (by simp)
  rw [hFI, Complex.ofReal_im] at hpos
  exact lt_irrefl 0 hpos

end PickToRep

/-! ### Main TFAE statements (Wolf, Theorem 5.9) -/

/-- **Loewner's Theorem (Wolf, Theorem 5.9, unrestricted):** For `f : ℝ → ℝ`, the following are
equivalent:
1. `f` is operator monotone on `(0, ∞)`.
2. `f` admits a Pick analytic continuation to the slit plane `ℂ \ (-∞, 0]` mapping `{z | 0 < z.im}`
   into `{z | 0 ≤ z.im}`.
3. `f` admits the Loewner--Pick integral representation (Wolf, Eq. (5.19)). -/
theorem loewner_tfae (f : ℝ → ℝ) :
    List.TFAE
      [IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f,
       HasPickContinuation f,
       LoewnerIntegralRep f] := by
  tfae_have 1 → 3 := fun hf ↦ hf.exists_loewner_integral_representation
  tfae_have 3 → 2 := fun hf ↦ hf.hasPickContinuation
  tfae_have 2 → 3 := fun hf ↦ hf.loewnerIntegralRep
  tfae_have 3 → 1 := fun hf ↦ hf.isOperatorMonotoneOn
  tfae_finish

/-- **Loewner's Theorem for non-constant functions (Wolf, Theorem 5.9 with strict Pick
positivity):** If `f : ℝ → ℝ` is not constant on `(0, ∞)`, then operator monotonicity on `(0, ∞)`,
existence of a strict Pick continuation (`0 < (F z).im`), and the Loewner--Pick integral
representation are equivalent. -/
theorem loewner_tfae_of_not_const {f : ℝ → ℝ} (hnc : ¬∃ c : ℝ, ∀ x > 0, f x = c) :
    List.TFAE
      [IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f,
       HasStrictPickContinuation f,
       LoewnerIntegralRep f] := by
  tfae_have 1 → 3 := fun hf ↦ hf.exists_loewner_integral_representation
  tfae_have 3 → 2 := fun hf ↦ hf.hasStrictPickContinuation hnc
  tfae_have 2 → 3 := fun ⟨F, h1, h2, h3⟩ ↦
    HasPickContinuation.loewnerIntegralRep ⟨F, h1, h2, fun z hz ↦ (h3 z hz).le⟩
  tfae_have 3 → 1 := fun hf ↦ hf.isOperatorMonotoneOn
  tfae_finish

end Matrix
