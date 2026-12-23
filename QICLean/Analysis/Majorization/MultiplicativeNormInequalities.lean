/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Majorization.KyFanDominance
import Aesop.Main
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Majorization.CompoundMatrix
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.Analysis.TraceInequality.SchattenVariational

/-!
# Multiplicative inequalities for unitarily invariant norms

Using the compound-matrix reduction of `QICLean.Analysis.Majorization.CompoundMatrix`, this module
formalizes the multiplicative items of Wolf's theorem on unitarily invariant norms:

* **Wolf Theorem 8.2(1) (Equation (8.2)), Hölder's inequality:**
  `N (A * B) ≤ N (|A|^p)^(1/p) * N (|B|^q)^(1/q)` for `1 < p, q` with `p⁻¹ + q⁻¹ = 1`, together
  with the endpoint `N (A * B) ≤ N (|A|) * ‖B‖` (`p = 1, q = ∞`).
* **Wolf Theorem 8.2(3), normal product inequality:**
  `N (A * B) ≤ N (B * A)` whenever `A * B` is normal.
* **Wolf Theorem 8.2(6) (Equation (8.5)), Araki--Lieb--Thirring inequalities:**
  `N ((B * A * B)^p) ≤ N (B^p * A^p * B^p)` and `N (|B * A|^p) ≤ N (B^p * A^p)` for `A, B ≥ 0`
  and `p ≥ 1`, with the reversed inequalities for `p ∈ (0, 1]`.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 8.1, local source
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, Theorem "Unitarily invariant norms",
  items 1, 3, and 6 (Equations (8.2) and (8.5)), lines 106--142.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {d : ℕ}

/-! ### Ordered eigenvalues and singular values of powers -/

/-- For a Hermitian matrix on `Fin d`, the decreasing sort of `eigenvalues` equals `eigenvalues₀`
transported along `finCongr (Fintype.card_fin d).symm`. -/
theorem IsHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (i : Fin d) :
    TNLean.decreasingSort hM.eigenvalues i =
      hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i) := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let σ : Equiv.Perm (Fin d) := e.symm.trans (finCongr (Fintype.card_fin d))
  have hcomp : hM.eigenvalues = (fun j : Fin d ↦
      hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j)) ∘ σ := by
    ext j
    simp [IsHermitian.eigenvalues, σ, e]
  have hanti : Antitone (fun j : Fin d ↦
      hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j)) := fun a b hab ↦
    hM.eigenvalues₀_antitone (Fin.le_def.mpr (by simpa using Fin.le_def.mp hab))
  have hsort : TNLean.decreasingSort hM.eigenvalues =
      fun j : Fin d ↦ hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j) := by
    rw [hcomp, TNLean.decreasingSort_comp_perm, TNLean.decreasingSort_eq_self hanti]
  exact congrFun hsort i

/-- For a positive semidefinite matrix on `Fin d`, the decreasing singular values equal the
decreasing eigenvalues. -/
theorem PosSemidef.decreasingSort_singularValues_eq_eigenvalues
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    TNLean.decreasingSort (singularValues M) =
      TNLean.decreasingSort hM.isHermitian.eigenvalues := by
  have hM2 : Mᴴ * M = cfc (fun x : ℝ ↦ max x 0 ^ 2) M := by
    rw [hM.isHermitian.eq]
    have hsq : M * M = cfc (fun x : ℝ ↦ x * x) M := by
      rw [cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _)
        (M.finite_real_spectrum.continuousOn _),
        show (fun x : ℝ ↦ x) = id from rfl, cfc_id ℝ M hM.isHermitian.isSelfAdjoint]
    rw [hsq]
    refine cfc_congr fun x hx ↦ ?_
    rw [max_eq_left (spectrum_nonneg_of_nonneg hM.nonneg hx), sq]
  have hmono : Monotone (fun x : ℝ ↦ max x 0 ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ (le_max_right a 0) (max_le_max_right 0 hab) 2
  have heig_sq : ∀ i : Fin d,
      TNLean.decreasingSort (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i =
        TNLean.decreasingSort hM.isHermitian.eigenvalues i ^ 2 := by
    intro i
    have hM2_h := (posSemidef_conjTranspose_mul_self M).isHermitian
    rw [hM2_h.decreasingSort_eigenvalues_eq_eigenvalues₀,
      hM.isHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀]
    set j : Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm i
    have h1 := hM.isHermitian.eigenvalues₀_cfc_monotone (fun x : ℝ ↦ max x 0 ^ 2) hmono j
    have h2 : (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues₀ j =
        (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max x 0 ^ 2) (a := M)).isHermitian.eigenvalues₀ j := by
      congr 1
    rw [h2, h1, max_eq_left (hM.eigenvalues₀_nonneg j)]
  have hsqrt_sort : TNLean.decreasingSort (singularValues M) = fun i ↦
      √(TNLean.decreasingSort (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) := by
    let v := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues
    have hanti : Antitone (fun i ↦ √(TNLean.decreasingSort v i)) :=
      fun a b hab ↦ Real.sqrt_le_sqrt (TNLean.antitone_decreasingSort v hab)
    have hcomp : (fun i ↦ √(TNLean.decreasingSort v i)) =
        (fun i ↦ √(v i)) ∘ TNLean.decreasingPerm v := rfl
    rw [show singularValues M = fun i ↦ √(v i) from rfl,
      ← TNLean.decreasingSort_comp_perm _ (TNLean.decreasingPerm v), ← hcomp,
      TNLean.decreasingSort_eq_self hanti]
  ext i
  rw [hsqrt_sort]
  dsimp only
  rw [heig_sq i]
  exact Real.sqrt_sq (hM.eigenvalues_nonneg _)

/-- Singular values of `|A|^p` (`p > 0`) are the `p`-th powers of the singular values of `A`. -/
theorem decreasingSort_singularValues_abs_rpow (A : Matrix (Fin d) (Fin d) ℂ)
    {p : ℝ} (hp : 0 < p) :
    TNLean.decreasingSort (singularValues (CFC.abs A ^ p)) =
      fun i ↦ TNLean.decreasingSort (singularValues A) i ^ p := by
  have hAbs : (CFC.abs A).PosSemidef := abs_posSemidef A
  have hAp : (CFC.abs A ^ p).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hAbs_sv : TNLean.decreasingSort (singularValues (CFC.abs A)) =
      TNLean.decreasingSort (singularValues A) := by
    have hAA : (CFC.abs A)ᴴ * CFC.abs A = Aᴴ * A := by
      rw [hAbs.isHermitian.eq, CFC.abs, star_eq_conjTranspose,
        CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]
    have hsv_eq : singularValues (CFC.abs A) = singularValues A := by
      ext i; simp only [singularValues]; congr 3
    rw [hsv_eq]
  have hAp_cfc : CFC.abs A ^ p = cfc (fun x : ℝ ↦ max x 0 ^ p) (CFC.abs A) := by
    rw [CFC.rpow_eq_cfc_real hAbs.nonneg]
    refine cfc_congr fun x hx ↦ ?_
    rw [max_eq_left (spectrum_nonneg_of_nonneg hAbs.nonneg hx)]
  have hmono : Monotone (fun x : ℝ ↦ max x 0 ^ p) := fun a b hab ↦
    Real.rpow_le_rpow (le_max_right a 0) (max_le_max_right 0 hab) hp.le
  ext i
  rw [hAp.decreasingSort_singularValues_eq_eigenvalues, ← hAbs_sv,
    hAbs.decreasingSort_singularValues_eq_eigenvalues,
    hAp.isHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀,
    hAbs.isHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀]
  set j : Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm i
  have h1 := hAbs.isHermitian.eigenvalues₀_cfc_monotone (fun x : ℝ ↦ max x 0 ^ p) hmono j
  have h2 : hAp.isHermitian.eigenvalues₀ j =
      (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max x 0 ^ p)
        (a := CFC.abs A)).isHermitian.eigenvalues₀ j := by
    congr 1
  rw [h2, h1, max_eq_left (hAbs.eigenvalues₀_nonneg j)]

/-- Operator norm of a positive real power of a positive semidefinite matrix:
`‖A ^ p‖ = ‖A‖ ^ p` for `A ≥ 0` and `0 < p`. -/
private lemma posSemidef_l2_opNorm_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    ‖A ^ p‖ = ‖A‖ ^ p := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup n ℂ := hA.isHermitian.eigenvectorUnitary.property
  have hU' : Uᴴ ∈ unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  have hA_eq : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, star_eq_conjTranspose] using hA.isHermitian.spectral_form
  have hAp_eq : A ^ p =
      U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)) * Uᴴ := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, hA.isHermitian.cfc_form,
      star_eq_conjTranspose]
  have hnormA : ‖A‖ = ‖fun i : n ↦ (hA.isHermitian.eigenvalues i : ℂ)‖ := by
    conv_lhs => rw [hA_eq]
    rw [CStarRing.norm_mul_mem_unitary _ hU', CStarRing.norm_mem_unitary_mul _ hU,
      l2_opNorm_diagonal]
  have hnormAp : ‖A ^ p‖ = ‖fun i : n ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)‖ := by
    conv_lhs => rw [hAp_eq]
    rw [CStarRing.norm_mul_mem_unitary _ hU', CStarRing.norm_mem_unitary_mul _ hU,
      l2_opNorm_diagonal]
  rw [hnormAp, hnormA]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hA.eigenvalues_nonneg i) p)]
    have hle := norm_le_pi_norm (fun j : n ↦ (hA.isHermitian.eigenvalues j : ℂ)) i
    rw [Complex.norm_real, Real.norm_of_nonneg (hA.eigenvalues_nonneg i)] at hle
    exact Real.rpow_le_rpow (hA.eigenvalues_nonneg i) hle hp.le
  · have hle_base : ‖fun i : n ↦ (hA.isHermitian.eigenvalues i : ℂ)‖ ≤
        ‖fun i : n ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)‖ ^ p⁻¹ := by
      rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      intro i
      rw [Complex.norm_real, Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
      have hle := norm_le_pi_norm (fun j : n ↦ ((hA.isHermitian.eigenvalues j ^ p : ℝ) : ℂ)) i
      rw [Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hA.eigenvalues_nonneg i) p)] at hle
      calc hA.isHermitian.eigenvalues i
          = (hA.isHermitian.eigenvalues i ^ p) ^ p⁻¹ := by
            rw [← Real.rpow_mul (hA.eigenvalues_nonneg i), mul_inv_cancel₀ hp.ne', Real.rpow_one]
        _ ≤ ‖fun j : n ↦ ((hA.isHermitian.eigenvalues j ^ p : ℝ) : ℂ)‖ ^ p⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hA.eigenvalues_nonneg i) p) hle
              (inv_pos.mpr hp).le
    calc ‖fun i : n ↦ (hA.isHermitian.eigenvalues i : ℂ)‖ ^ p
        ≤ (‖fun i : n ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)‖ ^ p⁻¹) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle_base hp.le
      _ = ‖fun i : n ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-! ### Wolf Theorem 8.2(1): Hölder's inequality for unitarily invariant norms -/

/-- **Horn's multiplicative inequality** for singular values:
`∏_{i < k} s_i↓(A B) ≤ ∏_{i < k} (s_i↓(A) s_i↓(B))`. -/
theorem prod_decreasingSort_singularValues_mul_le (A B : Matrix (Fin d) (Fin d) ℂ)
    {k : ℕ} (hk : k ≤ d) :
    ∏ r : Fin k, TNLean.decreasingSort (singularValues (A * B)) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ ≤
      ∏ r : Fin k,
        (TNLean.decreasingSort (singularValues A) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ *
          TNLean.decreasingSort (singularValues B) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) := by
  rw [Finset.prod_mul_distrib, ← l2_opNorm_compoundMatrix (A * B) hk,
    ← l2_opNorm_compoundMatrix A hk, ← l2_opNorm_compoundMatrix B hk, compoundMatrix_mul]
  exact norm_mul_le _ _

private lemma eq_zero_of_abs_rpow_eq_zero {A : Matrix (Fin d) (Fin d) ℂ}
    {p : ℝ} (hp : 0 < p) (hAp : CFC.abs A ^ p = 0) : A = 0 := by
  have hnorm : ‖CFC.abs A‖ ^ p = 0 := by
    rw [← posSemidef_l2_opNorm_rpow (abs_posSemidef A) hp, hAp, norm_zero]
  have hAbs0 : CFC.abs A = 0 :=
    norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hnorm)
  obtain ⟨U, _, hAU⟩ := exists_unitary_mul_abs A
  rw [hAU, hAbs0, Matrix.mul_zero]

/-- **Wolf Theorem 8.2(1), Hölder's inequality for unitarily invariant norms (Equation (8.2)):**
for any unitarily invariant norm `N`, `p, q > 1` with `p⁻¹ + q⁻¹ = 1`, and `A, B ∈ M_d(ℂ)`,
`N (A * B) ≤ N (|A|^p)^(1/p) * N (|B|^q)^(1/q)`. -/
theorem IsUnitarilyInvariantNorm.mul_le_rpow_abs_mul_rpow_abs
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    (A B : Matrix (Fin d) (Fin d) ℂ) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    N (A * B) ≤ N (CFC.abs A ^ p) ^ p⁻¹ * N (CFC.abs B ^ q) ^ q⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hNA_nn : 0 ≤ N (CFC.abs A ^ p) := hN.nonneg _
  have hNB_nn : 0 ≤ N (CFC.abs B ^ q) := hN.nonneg _
  have hN0 : N 0 = 0 := by simpa using hN.smul 0 0
  by_cases hA0 : N (CFC.abs A ^ p) = 0
  · have hAz : A = 0 := eq_zero_of_abs_rpow_eq_zero hp0 (hN.eq_zero _ hA0)
    have hLHS0 : N (A * B) = 0 := by rw [hAz, Matrix.zero_mul, hN0]
    rw [hLHS0]
    exact mul_nonneg (Real.rpow_nonneg hNA_nn _) (Real.rpow_nonneg hNB_nn _)
  by_cases hB0 : N (CFC.abs B ^ q) = 0
  · have hBz : B = 0 := eq_zero_of_abs_rpow_eq_zero hq0 (hN.eq_zero _ hB0)
    have hLHS0 : N (A * B) = 0 := by rw [hBz, Matrix.mul_zero, hN0]
    rw [hLHS0]
    exact mul_nonneg (Real.rpow_nonneg hNA_nn _) (Real.rpow_nonneg hNB_nn _)
  have hNA_pos : 0 < N (CFC.abs A ^ p) := lt_of_le_of_ne hNA_nn (Ne.symm hA0)
  have hNB_pos : 0 < N (CFC.abs B ^ q) := lt_of_le_of_ne hNB_nn (Ne.symm hB0)
  set α : ℝ := N (CFC.abs A ^ p) ^ p⁻¹
  set β : ℝ := N (CFC.abs B ^ q) ^ q⁻¹
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hNA_pos _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hNB_pos _
  let a : Fin d → ℝ := fun i ↦ TNLean.decreasingSort (singularValues A) i / α
  let b : Fin d → ℝ := fun i ↦ TNLean.decreasingSort (singularValues B) i / β
  let z : Fin d → ℝ := fun i ↦ a i ^ p / p + b i ^ q / q
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg (singularValues_nonneg A _) hα_pos.le
  have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ div_nonneg (singularValues_nonneg B _) hβ_pos.le
  have hab_anti : Antitone (fun i ↦ a i * b i) := fun i j hij ↦
    mul_le_mul (div_le_div_of_nonneg_right (TNLean.antitone_decreasingSort _ hij) hα_pos.le)
      (div_le_div_of_nonneg_right (TNLean.antitone_decreasingSort _ hij) hβ_pos.le)
      (hb_nn j) (ha_nn i)
  have hz_anti : Antitone z := fun i j hij ↦
    add_le_add
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (ha_nn j)
          (div_le_div_of_nonneg_right (TNLean.antitone_decreasingSort _ hij) hα_pos.le) hp0.le)
        hp0.le)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (hb_nn j)
          (div_le_div_of_nonneg_right (TNLean.antitone_decreasingSort _ hij) hβ_pos.le) hq0.le)
        hq0.le)
  have hsub_prod : TNLean.VectorSubmajorized
      (fun i ↦ singularValues (A * B) i / (α * β)) (fun i ↦ a i * b i) := by
    refine vectorSubmajorized_of_prod_decreasingSort_le
      (fun i ↦ div_nonneg (singularValues_nonneg (A * B) i) (mul_pos hα_pos hβ_pos).le)
      (fun i ↦ mul_nonneg (ha_nn i) (hb_nn i)) fun k hk ↦ ?_
    have hsort_div : TNLean.decreasingSort (fun i ↦ singularValues (A * B) i / (α * β)) =
        fun i ↦ TNLean.decreasingSort (singularValues (A * B)) i / (α * β) := by
      have hanti : Antitone (fun i ↦ TNLean.decreasingSort (singularValues (A * B)) i / (α * β)) :=
        fun i j hij ↦ div_le_div_of_nonneg_right (TNLean.antitone_decreasingSort _ hij)
          (mul_pos hα_pos hβ_pos).le
      have hcomp : (fun i ↦ TNLean.decreasingSort (singularValues (A * B)) i / (α * β)) =
          (fun i ↦ singularValues (A * B) i / (α * β)) ∘
            TNLean.decreasingPerm (singularValues (A * B)) := rfl
      rw [← TNLean.decreasingSort_comp_perm _ (TNLean.decreasingPerm (singularValues (A * B))),
        ← hcomp, TNLean.decreasingSort_eq_self hanti]
    rw [hsort_div, TNLean.decreasingSort_eq_self hab_anti]
    simp only [a, b, div_mul_div_comm]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    exact div_le_div_of_nonneg_right (prod_decreasingSort_singularValues_mul_le A B hk)
      (Finset.prod_nonneg fun _ _ ↦ (mul_pos hα_pos hβ_pos).le)
  have hsub_z : TNLean.VectorSubmajorized
      (fun i ↦ singularValues (A * B) i / (α * β)) z := by
    intro k hk
    refine (hsub_prod k hk).trans ?_
    rw [TNLean.decreasingSort_eq_self hab_anti, TNLean.decreasingSort_eq_self hz_anti]
    simp only [TNLean.vectorPrefix]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Real.young_inequality_of_nonneg (ha_nn i) (hb_nn i)
      (Real.holderConjugate_iff.mpr ⟨hp, hpq⟩)
  have hN_le : N (diagonal fun i ↦ ((singularValues (A * B) i / (α * β) : ℝ) : ℂ)) ≤
      N (diagonal fun i ↦ (z i : ℂ)) :=
    hN.diagonal_le_of_vectorSubmajorized
      (fun i ↦ div_nonneg (singularValues_nonneg (A * B) i) (mul_pos hα_pos hβ_pos).le) hsub_z
  have hLHS : N (diagonal fun i ↦ ((singularValues (A * B) i / (α * β) : ℝ) : ℂ)) =
      N (A * B) / (α * β) := by
    have hdiag : diagonal (fun i ↦ ((singularValues (A * B) i / (α * β) : ℝ) : ℂ)) =
        (((α * β)⁻¹ : ℝ) : ℂ) • diagonal (fun i ↦ (singularValues (A * B) i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
    rw [hdiag, hN.smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hα_pos hβ_pos).le),
      ← hN.apply_eq_diagonal_singularValues (A * B), inv_mul_eq_div]
  have hdiag_pow (M : Matrix (Fin d) (Fin d) ℂ) {r : ℝ} (hr : 0 < r) :
      N (diagonal fun i ↦ ((TNLean.decreasingSort (singularValues M) i ^ r : ℝ) : ℂ)) =
        N (CFC.abs M ^ r) := by
    rw [hN.apply_eq_diagonal_singularValues (CFC.abs M ^ r),
      ← hN.diagonal_comp_perm (singularValues (CFC.abs M ^ r))
        (TNLean.decreasingPerm (singularValues (CFC.abs M ^ r)))]
    congr 1; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Function.comp_apply]
      have h1 := congrFun (decreasingSort_singularValues_abs_rpow M hr) i
      change ((TNLean.decreasingSort (singularValues M) i ^ r : ℝ) : ℂ) =
        ((TNLean.decreasingSort (singularValues (CFC.abs M ^ r)) i : ℝ) : ℂ)
      rw [h1]
    · simp [hij]
  have hRHS : N (diagonal fun i ↦ (z i : ℂ)) ≤ 1 := by
    have hsplit : diagonal (fun i ↦ (z i : ℂ)) =
        ((p⁻¹ * α ^ (-p) : ℝ) : ℂ) •
          diagonal (fun i ↦ ((TNLean.decreasingSort (singularValues A) i ^ p : ℝ) : ℂ)) +
        ((q⁻¹ * β ^ (-q) : ℝ) : ℂ) •
          diagonal (fun i ↦ ((TNLean.decreasingSort (singularValues B) i ^ q : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [z, a, b, diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hdsA : 0 ≤ TNLean.decreasingSort (singularValues A) i := singularValues_nonneg A _
        have hdsB : 0 ≤ TNLean.decreasingSort (singularValues B) i := singularValues_nonneg B _
        rw [Real.div_rpow hdsA hα_pos.le, Real.div_rpow hdsB hβ_pos.le,
          Real.rpow_neg hα_pos.le, Real.rpow_neg hβ_pos.le]
        push_cast; ring
      · simp [hij]
    rw [hsplit]
    refine (hN.add_le _ _).trans ?_
    rw [hN.smul, hN.smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hα_pos.le _)),
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hq0.le) (Real.rpow_nonneg hβ_pos.le _)),
      hdiag_pow A hp0, hdiag_pow B hq0]
    have hαp : α ^ (-p) * N (CFC.abs A ^ p) = 1 := by
      have h1 : α ^ (-p) = N (CFC.abs A ^ p) ^ (-1 : ℝ) := by
        simp only [α, ← Real.rpow_mul hNA_pos.le]
        congr 1; field_simp
      rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hNA_pos.ne']
    have hβq : β ^ (-q) * N (CFC.abs B ^ q) = 1 := by
      have h1 : β ^ (-q) = N (CFC.abs B ^ q) ^ (-1 : ℝ) := by
        simp only [β, ← Real.rpow_mul hNB_pos.le]
        congr 1; field_simp
      rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hNB_pos.ne']
    rw [mul_assoc, hαp, mul_one, mul_assoc, hβq, mul_one, hpq]
  rw [hLHS] at hN_le
  exact (div_le_one (mul_pos hα_pos hβ_pos)).mp (hN_le.trans hRHS)

/-- Endpoint (`p = 1, q = ∞`) of Wolf Theorem 8.2(1) (Equation (8.2)):
`N (A * B) ≤ N (|A|) * ‖B‖` for every unitarily invariant norm `N`. -/
theorem IsUnitarilyInvariantNorm.mul_le_abs_mul_opNorm
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    N (A * B) ≤ N (CFC.abs A) * ‖B‖ := by
  have hAbs_eq : N (CFC.abs A) = N A := by
    obtain ⟨U, hU, hAU⟩ := exists_unitary_mul_abs A
    conv_rhs => rw [hAU]
    simpa [Matrix.mul_one] using (hN.unitary_mul_mul U hU 1 (one_mem _) (CFC.abs A)).symm
  rw [hAbs_eq]
  have hBnn : 0 ≤ ‖B‖ := norm_nonneg B
  have h1 : N (A * B) ≤ N ((‖B‖ : ℂ) • A) := by
    refine hN.le_of_l2_opNorm_compoundMatrix_le fun k hk ↦ ?_
    rw [compoundMatrix_mul]
    refine (norm_mul_le _ _).trans ?_
    have hsmul : compoundMatrix k ((‖B‖ : ℂ) • A) =
        ((‖B‖ : ℂ) ^ k) • compoundMatrix k A := by
      ext I J
      simp [compoundMatrix, Matrix.submatrix_smul]
    have hB_bound : ‖compoundMatrix k B‖ ≤ ‖B‖ ^ k := by
      rw [l2_opNorm_compoundMatrix B hk]
      calc ∏ r : Fin k, TNLean.decreasingSort (singularValues B) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
          ≤ ∏ _r : Fin k, ‖B‖ := by
            refine Finset.prod_le_prod₀ (fun r _ ↦ singularValues_nonneg B _) fun r _ ↦ ?_
            have h1k : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le r.isLt hk)
            have htop : TNLean.decreasingSort (singularValues B) ⟨0, h1k⟩ = ‖B‖ := by
              have hc1 := l2_opNorm_compoundMatrix B h1k
              have hnorm1 : ‖compoundMatrix 1 B‖ = ‖B‖ := by
                obtain ⟨U, hU, V, hV, hB⟩ := exists_unitary_mul_diagonal_singularValues_mul B
                rw [hB, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_diagonal,
                  CStarRing.norm_mul_mem_unitary _ (compoundMatrix_mem_unitaryGroup 1 hV),
                  CStarRing.norm_mem_unitary_mul _ (compoundMatrix_mem_unitaryGroup 1 hU),
                  CStarRing.norm_mul_mem_unitary _ hV, CStarRing.norm_mem_unitary_mul _ hU,
                  l2_opNorm_diagonal, l2_opNorm_diagonal]
                apply le_antisymm
                · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
                  intro I
                  simpa using
                    norm_le_pi_norm (fun i : Fin d ↦ (singularValues B i : ℂ)) (compoundEmb I 0)
                · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
                  intro i
                  let I : CompoundIndex d 1 := ⟨{i}, Finset.card_singleton i⟩
                  have hI0 : compoundEmb I 0 = i :=
                    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem I.val I.property 0)
                  simpa [hI0] using norm_le_pi_norm
                    (fun J : CompoundIndex d 1 ↦
                      ∏ r : Fin 1, (singularValues B (compoundEmb J r) : ℂ)) I
              simpa [hnorm1] using hc1.symm
            rw [← htop]
            exact TNLean.antitone_decreasingSort (singularValues B) (Nat.zero_le _)
        _ = ‖B‖ ^ k := by simp
    rw [hsmul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hBnn,
      mul_comm (‖B‖ ^ k)]
    exact mul_le_mul_of_nonneg_left hB_bound (norm_nonneg (compoundMatrix k A))
  refine h1.trans_eq ?_
  rw [hN.smul, Complex.norm_real, Real.norm_of_nonneg hBnn, mul_comm]

/-! ### Wolf Theorem 8.2(3): normal product inequality -/

/-- **Wolf Theorem 8.2(3):** if `A * B` is normal, then `N (A * B) ≤ N (B * A)` for every
unitarily invariant norm `N`. -/
theorem IsUnitarilyInvariantNorm.mul_le_mul_comm_of_isStarNormal
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} [IsStarNormal (A * B)] :
    N (A * B) ≤ N (B * A) := by
  refine hN.le_of_l2_opNorm_compoundMatrix_le fun k _ ↦ ?_
  have hnorm_comm : Commute (star (compoundMatrix k (A * B))) (compoundMatrix k (A * B)) := by
    rw [star_eq_conjTranspose, ← compoundMatrix_conjTranspose]
    change compoundMatrix k (A * B)ᴴ * compoundMatrix k (A * B) =
      compoundMatrix k (A * B) * compoundMatrix k (A * B)ᴴ
    rw [← compoundMatrix_mul, ← compoundMatrix_mul]
    congr 1
    simpa [star_eq_conjTranspose] using (IsStarNormal.star_comm_self (x := A * B)).eq
  have : IsStarNormal (compoundMatrix k (A * B)) := ⟨hnorm_comm⟩
  have hspec : spectrum ℂ (compoundMatrix k (A * B)) = spectrum ℂ (compoundMatrix k (B * A)) := by
    have hcp : (compoundMatrix k (A * B)).charpoly = (compoundMatrix k (B * A)).charpoly := by
      rw [compoundMatrix_mul, compoundMatrix_mul, Matrix.charpoly_mul_comm]
    ext z
    simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    have h1 : (algebraMap ℂ (Matrix (CompoundIndex d k) (CompoundIndex d k) ℂ) z -
        compoundMatrix k (A * B)).det = (compoundMatrix k (A * B)).charpoly.eval z :=
      (Matrix.eval_charpoly (compoundMatrix k (A * B)) z).symm
    have h2 : (algebraMap ℂ (Matrix (CompoundIndex d k) (CompoundIndex d k) ℂ) z -
        compoundMatrix k (B * A)).det = (compoundMatrix k (B * A)).charpoly.eval z :=
      (Matrix.eval_charpoly (compoundMatrix k (B * A)) z).symm
    rw [h1, h2, hcp]
  have hqspec : quasispectrum ℂ (compoundMatrix k (A * B)) =
      quasispectrum ℂ (compoundMatrix k (B * A)) := by
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, hspec]
  have hsr : spectralRadius ℂ (compoundMatrix k (A * B)) =
      spectralRadius ℂ (compoundMatrix k (B * A)) := by
    simp only [spectralRadius, hqspec]
  have hle : (‖compoundMatrix k (A * B)‖₊ : ENNReal) ≤ ‖compoundMatrix k (B * A)‖₊ := by
    rw [← IsStarNormal.spectralRadius_eq_nnNorm (compoundMatrix k (A * B)), hsr]
    simpa only [eNorm_eq_nnNorm] using spectralRadius_le_eNorm ℂ (compoundMatrix k (B * A))
  exact_mod_cast hle

/-! ### Wolf Theorem 8.2(6): Araki--Lieb--Thirring inequalities -/

/-- **Cordes' operator-norm inequality:** for positive semidefinite `A, B` and `p ∈ (0, 1]`,
`‖B^p * A^p * B^p‖ ≤ ‖(B * A * B)^p‖`. -/
private lemma l2_opNorm_conj_rpow_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ‖B ^ p * A ^ p * B ^ p‖ ≤ ‖(B * A * B) ^ p‖ := by
  have hBAB : (B * A * B).PosSemidef := by
    simpa [hB.isHermitian.eq] using hA.conjTranspose_mul_mul_same B
  rw [posSemidef_l2_opNorm_rpow hBAB hp0]
  have hpd : ∀ {C : Matrix n n ℂ}, C.PosDef → ‖C ^ p * A ^ p * C ^ p‖ ≤ ‖C * A * C‖ ^ p := by
    intro C hC
    have hCAC : (C * A * C).PosSemidef := by
      simpa [hC.isHermitian.eq] using hA.conjTranspose_mul_mul_same C
    set c : ℝ := ‖C * A * C‖
    have hc_nn : 0 ≤ c := norm_nonneg _
    by_cases hc0 : c = 0
    · have hCAC0 : C * A * C = 0 := norm_eq_zero.mp hc0
      have hA0 : A = 0 := by
        have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
        calc A = (C⁻¹ * C) * A * (C * C⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hCdet, Matrix.mul_nonsing_inv _ hCdet,
                Matrix.one_mul, Matrix.mul_one]
          _ = C⁻¹ * (C * A * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hCAC0, Matrix.mul_zero, Matrix.zero_mul]
      have hAp0 : (0 : Matrix n n ℂ) ^ p = 0 := CFC.zero_rpow hp0.ne'
      simp [hA0, hAp0, hc0, Real.zero_rpow hp0.ne']
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      have hle : C * A * C ≤ c • (1 : Matrix n n ℂ) := by
        have hdiv : c⁻¹ • (C * A * C) ≤ 1 := by
          refine (CStarAlgebra.norm_le_one_iff_of_nonneg _
            (hCAC.smul (inv_nonneg.mpr hc_pos.le)).nonneg).mp ?_
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
            inv_mul_cancel₀ hc_pos.ne']
        have hsc := smul_le_smul_of_nonneg_left hdiv hc_pos.le
        rwa [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] at hsc
      have hCinvA : c⁻¹ • A ≤ C ^ (-2 : ℝ) := by
        have h1 : C ^ (-1 : ℝ) * (C * A * C) * C ^ (-1 : ℝ) ≤
            C ^ (-1 : ℝ) * (c • (1 : Matrix n n ℂ)) * C ^ (-1 : ℝ) := by
          rw [Matrix.le_iff] at hle ⊢
          have hc := hle.conjTranspose_mul_mul_same (C ^ (-1 : ℝ))
          rwa [(hC.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hc
        have hlhs : C ^ (-1 : ℝ) * (C * A * C) * C ^ (-1 : ℝ) = A := by
          calc C ^ (-1 : ℝ) * (C * A * C) * C ^ (-1 : ℝ)
              = (C ^ (-1 : ℝ) * C ^ (1 : ℝ)) * A * (C ^ (1 : ℝ) * C ^ (-1 : ℝ)) := by
                simp only [hC.rpow_one, Matrix.mul_assoc]
            _ = A := by rw [hC.rpow_neg_mul_rpow, hC.rpow_mul_rpow_neg, Matrix.one_mul,
                Matrix.mul_one]
        have hrhs : C ^ (-1 : ℝ) * (c • (1 : Matrix n n ℂ)) * C ^ (-1 : ℝ) =
            c • (C ^ (-2 : ℝ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hC.rpow_mul_rpow]
          norm_num
        rw [hlhs, hrhs] at h1
        have hsc := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
        rwa [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hsc
      have hlh := CFC.rpow_le_rpow ⟨hp0.le, hp1⟩ hCinvA
      have hLHS_pow : (c⁻¹ • A) ^ p = c⁻¹ ^ p • A ^ p := by
        have hca : (c⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr hc_pos.le)
        rw [CFC.rpow_eq_cfc_real hca.nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
          ← cfc_comp_smul c⁻¹ (fun x : ℝ ↦ x ^ p) A
            ((A.finite_real_spectrum.image _).continuousOn _),
          ← cfc_smul (c⁻¹ ^ p) (fun x : ℝ ↦ x ^ p) A (A.finite_real_spectrum.continuousOn _)]
        refine cfc_congr fun x hx ↦ ?_
        simp [smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr hc_pos.le)
          (spectrum_nonneg_of_nonneg hA.nonneg hx)]
      have hRHS_pow : (C ^ (-2 : ℝ)) ^ p = C ^ (-(2 * p)) := by
        rw [hC.rpow_rpow]; ring_nf
      rw [hLHS_pow, hRHS_pow] at hlh
      have hconj : C ^ p * (c⁻¹ ^ p • A ^ p) * C ^ p ≤ C ^ p * C ^ (-(2 * p)) * C ^ p := by
        rw [Matrix.le_iff] at hlh ⊢
        have hc := hlh.conjTranspose_mul_mul_same (C ^ p)
        rwa [(hC.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hc
      have hC_cancel : C ^ p * C ^ (-(2 * p)) * C ^ p = 1 := by
        rw [hC.rpow_mul_rpow, hC.rpow_mul_rpow]
        have : p + -(2 * p) + p = 0 := by ring
        rw [this, hC.rpow_zero]
      rw [hC_cancel, Matrix.mul_smul, Matrix.smul_mul] at hconj
      have hmul := smul_le_smul_of_nonneg_left hconj (Real.rpow_nonneg hc_pos.le p)
      have hcancel_c : c ^ p * c⁻¹ ^ p = 1 := by
        rw [← Real.mul_rpow hc_pos.le (inv_nonneg.mpr hc_pos.le),
          mul_inv_cancel₀ hc_pos.ne', Real.one_rpow]
      rw [smul_smul, hcancel_c, one_smul] at hmul
      have hpsd : (C ^ p * A ^ p * C ^ p).PosSemidef := by
        have hAp : (A ^ p).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
        simpa [(hC.rpow_isHermitian p).eq] using hAp.conjTranspose_mul_mul_same (C ^ p)
      have hdiv : (c ^ p)⁻¹ • (C ^ p * A ^ p * C ^ p) ≤ 1 := by
        have hsc := smul_le_smul_of_nonneg_left hmul
          (inv_nonneg.mpr (Real.rpow_pos_of_pos hc_pos p).le)
        rwa [smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc_pos p).ne', one_smul] at hsc
      have hnn := (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (hpsd.smul (inv_nonneg.mpr (Real.rpow_pos_of_pos hc_pos p).le)).nonneg).mpr hdiv
      rw [norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hc_pos p).le)] at hnn
      exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hc_pos p)).mp hnn |>.trans_eq (mul_one _)
  have htendB : Filter.Tendsto (fun k : ℕ ↦ B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))
      Filter.atTop (nhds B) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using Filter.Tendsto.add tendsto_const_nhds (h0.smul_const (1 : Matrix n n ℂ))
  have htendBp : Filter.Tendsto
      (fun k : ℕ ↦ (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) ^ p)
      Filter.atTop (nhds (B ^ p)) := by
    have hEq (k : ℕ) : (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) ^ p =
        cfc (fun x : ℝ ↦ x ^ p) (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) :=
      CFC.rpow_eq_cfc_real (hB.add (PosSemidef.one.smul (by positivity))).nonneg
    simp_rw [hEq, CFC.rpow_eq_cfc_real hB.nonneg]
    let ev := hB.isHermitian.eigenvalues
    let U : Matrix n n ℂ := hB.isHermitian.eigenvectorUnitary.val
    have hUU : U * star U = 1 :=
      Unitary.mul_star_self_of_mem hB.isHermitian.eigenvectorUnitary.property
    have hform (k : ℕ) :
        cfc (fun x : ℝ ↦ x ^ p) (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) =
          U * diagonal (fun i ↦ (((ev i + 1 / ((k : ℝ) + 1)) ^ p : ℝ) : ℂ)) * star U := by
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hBeq : B + ε • 1 = U * diagonal (fun i ↦ ((ev i + ε : ℝ) : ℂ)) * star U := by
        have h1 : ε • (1 : Matrix n n ℂ) = U * diagonal (fun _ ↦ (ε : ℂ)) * star U := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← Matrix.smul_one_eq_diagonal (ε : ℂ),
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
          rfl
        rw [hB.isHermitian.spectral_form, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
        congr 2; ext i; push_cast; rfl
      have hDh : (diagonal (fun i ↦ ((ev i + ε : ℝ) : ℂ))).IsHermitian := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [conjTranspose_apply]
        · simp [conjTranspose_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
      rw [hBeq, cfc_conj_unitary hDh (fun x : ℝ ↦ x ^ p) hB.isHermitian.eigenvectorUnitary,
        cfc_diagonal _ (fun x : ℝ ↦ x ^ p) ((Set.finite_range _).continuousOn _)]
    have hBcfc : cfc (fun x : ℝ ↦ x ^ p) B =
        U * diagonal (fun i ↦ (((ev i) ^ p : ℝ) : ℂ)) * star U := by
      rw [hB.isHermitian.cfc_eq, hB.isHermitian.cfc_form]
    rw [hBcfc]
    simp_rw [hform]
    let diagLM : (n → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
      { toFun := diagonal
        map_add' := fun u v ↦ (diagonal_add u v).symm
        map_smul' := fun c u ↦ by ext i j; by_cases hij : i = j <;> simp [hij] }
    have hdiag_t : Filter.Tendsto
        (fun k : ℕ ↦ diagonal (fun i ↦ (((ev i + 1 / ((k : ℝ) + 1)) ^ p : ℝ) : ℂ)))
        Filter.atTop (nhds (diagonal (fun i ↦ (((ev i) ^ p : ℝ) : ℂ)))) := by
      refine (diagLM.continuous_of_finiteDimensional.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i ↦ ?_)
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have harg : Filter.Tendsto (fun k : ℕ ↦ ev i + 1 / ((k : ℝ) + 1))
          Filter.atTop (nhds (ev i)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := ev i)).add h0
      exact (Complex.continuous_ofReal.tendsto _).comp
        (((Real.continuous_rpow_const hp0.le).tendsto (ev i)).comp harg)
    exact ((continuous_mul_const (star U)).comp (continuous_const_mul U)).tendsto _ |>.comp hdiag_t
  have hlhs_t : Filter.Tendsto
      (fun k : ℕ ↦ ‖(B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) ^ p * A ^ p *
        (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) ^ p‖)
      Filter.atTop (nhds ‖B ^ p * A ^ p * B ^ p‖) :=
    ((htendBp.mul tendsto_const_nhds).mul htendBp).norm
  have hrhs_t : Filter.Tendsto
      (fun k : ℕ ↦ ‖(B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)) * A *
        (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))‖ ^ p)
      Filter.atTop (nhds (‖B * A * B‖ ^ p)) :=
    ((Real.continuous_rpow_const hp0.le).tendsto _).comp
      ((htendB.mul tendsto_const_nhds).mul htendB).norm
  refine le_of_tendsto_of_tendsto hlhs_t hrhs_t (Filter.Eventually.of_forall fun k ↦ ?_)
  have hBk : (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul (by positivity)).add_posSemidef hB
  exact hpd hBk

private lemma l2_opNorm_compoundMatrix_rpow_conj_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    ‖compoundMatrix k ((B * A * B) ^ p)‖ ≤ ‖compoundMatrix k (B ^ p * A ^ p * B ^ p)‖ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p⁻¹ := inv_pos.mpr hp0
  have hq1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hAp : (A ^ p).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hBp : (B ^ p).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hBAB : (B * A * B).PosSemidef := by
    simpa [hB.isHermitian.eq] using hA.conjTranspose_mul_mul_same B
  have hBpApBp : (B ^ p * A ^ p * B ^ p).PosSemidef := by
    simpa [hBp.isHermitian.eq] using hAp.conjTranspose_mul_mul_same (B ^ p)
  have hrpow_inv (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
      (M ^ p) ^ p⁻¹ = M := by
    have hMp : (M ^ p).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
    rw [CFC.rpow_eq_cfc_real hMp.nonneg, CFC.rpow_eq_cfc_real hM.nonneg,
      ← cfc_comp' (fun x : ℝ ↦ x ^ p⁻¹) (fun x : ℝ ↦ x ^ p) M
        ((M.finite_real_spectrum.image _).continuousOn _)
        (M.finite_real_spectrum.continuousOn _) hM.isHermitian.isSelfAdjoint]
    have h1 : cfc (fun x : ℝ ↦ (x ^ p) ^ p⁻¹) M = cfc (fun x : ℝ ↦ x) M := by
      refine cfc_congr fun x hx ↦ ?_
      rw [← Real.rpow_mul (spectrum_nonneg_of_nonneg hM.nonneg hx), mul_inv_cancel₀ hp0.ne',
        Real.rpow_one]
    rw [h1, show (fun x : ℝ ↦ x) = id from rfl, cfc_id ℝ M hM.isHermitian.isSelfAdjoint]
  have hstep := l2_opNorm_conj_rpow_le (compoundMatrix_posSemidef k hAp)
    (compoundMatrix_posSemidef k hBp) hq0 hq1
  rw [← compoundMatrix_rpow k hAp p⁻¹, ← compoundMatrix_rpow k hBp p⁻¹,
    hrpow_inv A hA, hrpow_inv B hB, ← compoundMatrix_mul, ← compoundMatrix_mul,
    ← compoundMatrix_mul, ← compoundMatrix_mul, ← compoundMatrix_rpow k hBpApBp p⁻¹,
    compoundMatrix_rpow k hBpApBp p⁻¹,
    posSemidef_l2_opNorm_rpow (compoundMatrix_posSemidef k hBpApBp) hq0] at hstep
  rw [compoundMatrix_rpow k hBAB p,
    posSemidef_l2_opNorm_rpow (compoundMatrix_posSemidef k hBAB) hp0]
  calc ‖compoundMatrix k (B * A * B)‖ ^ p
      ≤ (‖compoundMatrix k (B ^ p * A ^ p * B ^ p)‖ ^ p⁻¹) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hstep hp0.le
    _ = ‖compoundMatrix k (B ^ p * A ^ p * B ^ p)‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hp0.ne', Real.rpow_one]

/-- **Wolf Theorem 8.2(6), Araki--Lieb--Thirring inequality for `p ∈ (0, 1]` (Equation (8.5)):**
for `A, B ≥ 0` and `0 < p ≤ 1`, `N (B^p * A^p * B^p) ≤ N ((B * A * B)^p)`. -/
theorem IsUnitarilyInvariantNorm.conj_rpow_le_rpow_conj
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    N (B ^ p * A ^ p * B ^ p) ≤ N ((B * A * B) ^ p) := by
  have hBAB : (B * A * B).PosSemidef := by
    simpa [hB.isHermitian.eq] using hA.conjTranspose_mul_mul_same B
  refine hN.le_of_l2_opNorm_compoundMatrix_le fun k _ ↦ ?_
  rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_rpow k hB p,
    compoundMatrix_rpow k hA p, compoundMatrix_rpow k hBAB p,
    compoundMatrix_mul, compoundMatrix_mul]
  exact l2_opNorm_conj_rpow_le (compoundMatrix_posSemidef k hA)
    (compoundMatrix_posSemidef k hB) hp0 hp1

/-- **Wolf Theorem 8.2(6), Araki--Lieb--Thirring inequality for `p ≥ 1` (Equation (8.5)):**
for `A, B ≥ 0` and `1 ≤ p`, `N ((B * A * B)^p) ≤ N (B^p * A^p * B^p)`. -/
theorem IsUnitarilyInvariantNorm.rpow_conj_le_conj_rpow
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) :
    N ((B * A * B) ^ p) ≤ N (B ^ p * A ^ p * B ^ p) :=
  hN.le_of_l2_opNorm_compoundMatrix_le fun k _ ↦
    l2_opNorm_compoundMatrix_rpow_conj_le hA hB hp k

private lemma posSemidef_rpow_two {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    M ^ (2 : ℝ) = M * M := by
  rw [CFC.rpow_eq_cfc_real hM.nonneg]
  have h1 : cfc (fun x : ℝ ↦ x ^ (2 : ℝ)) M = cfc (fun x : ℝ ↦ x * x) M := by
    refine cfc_congr fun x _ ↦ ?_
    rw [Real.rpow_two, sq]
  rw [h1, cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _),
    show (fun x : ℝ ↦ x) = id from rfl, cfc_id ℝ M hM.isHermitian.isSelfAdjoint]

private lemma l2_opNorm_compoundMatrix_abs_rpow_sq {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    ‖compoundMatrix k (CFC.abs (B * A) ^ p)‖ ^ 2 =
      ‖compoundMatrix k ((A * B ^ (2 : ℝ) * A) ^ p)‖ ∧
    ‖compoundMatrix k (B ^ p * A ^ p)‖ ^ 2 =
      ‖compoundMatrix k (A ^ p * (B ^ (2 : ℝ)) ^ p * A ^ p)‖ := by
  have hB2 : (B ^ (2 : ℝ)).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hBA_sq : (B * A)ᴴ * (B * A) = A * B ^ (2 : ℝ) * A := by
    rw [conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq, posSemidef_rpow_two hB]
    simp only [Matrix.mul_assoc]
  have hAbs_sq : CFC.abs (B * A) ^ p * CFC.abs (B * A) ^ p = (A * B ^ (2 : ℝ) * A) ^ p := by
    have hAbs : (CFC.abs (B * A)).PosSemidef := abs_posSemidef (B * A)
    have hAbs2 : (CFC.abs (B * A) ^ (2 : ℝ)).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
    have h1 : CFC.abs (B * A) ^ p * CFC.abs (B * A) ^ p = CFC.abs (B * A) ^ (2 * p) := by
      rw [CFC.rpow_eq_cfc_real hAbs.nonneg, CFC.rpow_eq_cfc_real hAbs.nonneg,
        ← cfc_mul _ _ _ ((CFC.abs (B * A)).finite_real_spectrum.continuousOn _)
          ((CFC.abs (B * A)).finite_real_spectrum.continuousOn _)]
      refine cfc_congr fun x hx ↦ ?_
      rw [← Real.rpow_add_of_nonneg (spectrum_nonneg_of_nonneg hAbs.nonneg hx) hp.le hp.le,
        two_mul]
    rw [h1]
    have h2 : A * B ^ (2 : ℝ) * A = CFC.abs (B * A) ^ (2 : ℝ) := by
      rw [← hBA_sq, posSemidef_rpow_two hAbs, CFC.abs, star_eq_conjTranspose,
        CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg]
    rw [h2, CFC.rpow_eq_cfc_real hAbs2.nonneg, CFC.rpow_eq_cfc_real hAbs.nonneg,
      CFC.rpow_eq_cfc_real hAbs.nonneg,
      ← cfc_comp' (fun x : ℝ ↦ x ^ p) (fun x : ℝ ↦ x ^ (2 : ℝ)) (CFC.abs (B * A))
        (((CFC.abs (B * A)).finite_real_spectrum.image _).continuousOn _)
        ((CFC.abs (B * A)).finite_real_spectrum.continuousOn _) hAbs.isHermitian.isSelfAdjoint]
    refine cfc_congr fun x hx ↦ ?_
    rw [← Real.rpow_mul (spectrum_nonneg_of_nonneg hAbs.nonneg hx)]
  have hBp2 : (B ^ (2 : ℝ)) ^ p = B ^ p * B ^ p := by
    rw [CFC.rpow_eq_cfc_real hB2.nonneg, CFC.rpow_eq_cfc_real hB.nonneg,
      CFC.rpow_eq_cfc_real hB.nonneg,
      ← cfc_comp' (fun x : ℝ ↦ x ^ p) (fun x : ℝ ↦ x ^ (2 : ℝ)) B
        ((B.finite_real_spectrum.image _).continuousOn _)
        (B.finite_real_spectrum.continuousOn _) hB.isHermitian.isSelfAdjoint,
      ← cfc_mul _ _ B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    have hx0 := spectrum_nonneg_of_nonneg hB.nonneg hx
    rw [← Real.rpow_mul hx0, ← Real.rpow_add_of_nonneg hx0 hp.le hp.le, two_mul]
  constructor
  · have hH : (CFC.abs (B * A) ^ p).IsHermitian :=
      (nonneg_iff_posSemidef.mp CFC.rpow_nonneg : (CFC.abs (B * A) ^ p).PosSemidef).isHermitian
    rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose,
      ← compoundMatrix_conjTranspose, ← compoundMatrix_mul, hH.eq, hAbs_sq]
  · have hApH : (A ^ p).IsHermitian :=
      (nonneg_iff_posSemidef.mp CFC.rpow_nonneg : (A ^ p).PosSemidef).isHermitian
    have hBpH : (B ^ p).IsHermitian :=
      (nonneg_iff_posSemidef.mp CFC.rpow_nonneg : (B ^ p).PosSemidef).isHermitian
    rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose,
      ← compoundMatrix_conjTranspose, ← compoundMatrix_mul, conjTranspose_mul,
      hApH.eq, hBpH.eq, hBp2]
    simp only [Matrix.mul_assoc]

/-- **Wolf Theorem 8.2(6), second Araki--Lieb--Thirring inequality for `p ≥ 1` (Equation (8.5)):**
for `A, B ≥ 0` and `1 ≤ p`, `N (|B * A|^p) ≤ N (B^p * A^p)`. -/
theorem IsUnitarilyInvariantNorm.rpow_abs_mul_le_mul_rpow
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) :
    N (CFC.abs (B * A) ^ p) ≤ N (B ^ p * A ^ p) := by
  have hp0 : 0 < p := by linarith
  have hB2 : (B ^ (2 : ℝ)).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  refine hN.le_of_l2_opNorm_compoundMatrix_le fun k _ ↦ ?_
  obtain ⟨hL, hR⟩ := l2_opNorm_compoundMatrix_abs_rpow_sq hA hB hp0 k
  have hsq : ‖compoundMatrix k (CFC.abs (B * A) ^ p)‖ ^ 2 ≤
      ‖compoundMatrix k (B ^ p * A ^ p)‖ ^ 2 := by
    rw [hL, hR]
    exact l2_opNorm_compoundMatrix_rpow_conj_le hB2 hA hp k
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Wolf Theorem 8.2(6), second Araki--Lieb--Thirring inequality for `p ∈ (0, 1]`
(Equation (8.5)):** for `A, B ≥ 0` and `0 < p ≤ 1`, `N (B^p * A^p) ≤ N (|B * A|^p)`. -/
theorem IsUnitarilyInvariantNorm.mul_rpow_le_rpow_abs_mul
    {N : Matrix (Fin d) (Fin d) ℂ → ℝ} (hN : IsUnitarilyInvariantNorm N)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    N (B ^ p * A ^ p) ≤ N (CFC.abs (B * A) ^ p) := by
  have hB2 : (B ^ (2 : ℝ)).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hABA : (A * B ^ (2 : ℝ) * A).PosSemidef := by
    simpa [hA.isHermitian.eq] using hB2.conjTranspose_mul_mul_same A
  refine hN.le_of_l2_opNorm_compoundMatrix_le fun k _ ↦ ?_
  obtain ⟨hL, hR⟩ := l2_opNorm_compoundMatrix_abs_rpow_sq hA hB hp0 k
  have hsq : ‖compoundMatrix k (B ^ p * A ^ p)‖ ^ 2 ≤
      ‖compoundMatrix k (CFC.abs (B * A) ^ p)‖ ^ 2 := by
    rw [hL, hR, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_rpow k hA p,
      compoundMatrix_rpow k hB2 p, compoundMatrix_rpow k hABA p,
      compoundMatrix_mul, compoundMatrix_mul]
    exact l2_opNorm_conj_rpow_le (compoundMatrix_posSemidef k hB2)
      (compoundMatrix_posSemidef k hA) hp0 hp1
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end Matrix
