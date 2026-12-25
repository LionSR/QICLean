/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Majorization.KyFanDominance
import QICLean.Analysis.Majorization.CompoundMatrix
import QICLean.Analysis.TraceInequality.SchattenVariational
import Aesop.Main
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.FiniteKroneckerPowers
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.FunctionalCalculus.ShiftedDensityPowers
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Order.WeylMonotonicity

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

open Finset Majorization
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

namespace Matrix

variable {d : ℕ}

/-! ### Ordered eigenvalues and singular values of powers -/

/-- For a Hermitian matrix on `Fin d`, the decreasing sort of `eigenvalues` equals `eigenvalues₀`
transported along `finCongr (Fintype.card_fin d).symm`. -/
theorem IsHermitian.decreasingSort_eigenvalues_eq_eigenvalues₀
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (i : Fin d) :
    decreasingSort hM.eigenvalues i =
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
  have hsort : decreasingSort hM.eigenvalues =
      fun j : Fin d ↦ hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j) := by
    rw [hcomp, decreasingSort_comp_perm, decreasingSort_eq_self hanti]
  exact congrFun hsort i

/-- For a positive semidefinite matrix on `Fin d`, the decreasing singular values equal the
decreasing eigenvalues. -/
theorem PosSemidef.decreasingSort_singularValues_eq_eigenvalues
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    decreasingSort (singularValues M) =
      decreasingSort hM.isHermitian.eigenvalues := by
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
      decreasingSort (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i =
        decreasingSort hM.isHermitian.eigenvalues i ^ 2 := by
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
  have hsqrt_sort : decreasingSort (singularValues M) = fun i ↦
      √(decreasingSort (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) := by
    let v := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues
    have hanti : Antitone (fun i ↦ √(decreasingSort v i)) :=
      fun a b hab ↦ Real.sqrt_le_sqrt (antitone_decreasingSort v hab)
    have hcomp : (fun i ↦ √(decreasingSort v i)) =
        (fun i ↦ √(v i)) ∘ decreasingPerm v := rfl
    rw [show singularValues M = fun i ↦ √(v i) from rfl,
      ← decreasingSort_comp_perm _ (decreasingPerm v), ← hcomp,
      decreasingSort_eq_self hanti]
  ext i
  rw [hsqrt_sort]
  dsimp only
  rw [heig_sq i]
  exact Real.sqrt_sq (hM.eigenvalues_nonneg _)

/-- Singular values of `|A|^p` (`p > 0`) are the `p`-th powers of the singular values of `A`. -/
theorem decreasingSort_singularValues_abs_rpow (A : Matrix (Fin d) (Fin d) ℂ)
    {p : ℝ} (hp : 0 < p) :
    decreasingSort (singularValues (CFC.abs A ^ p)) =
      fun i ↦ decreasingSort (singularValues A) i ^ p := by
  have hAbs : (CFC.abs A).PosSemidef := abs_posSemidef A
  have hAp : (CFC.abs A ^ p).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hAbs_sv : decreasingSort (singularValues (CFC.abs A)) =
      decreasingSort (singularValues A) := by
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

/-! ### Wolf Theorem 8.2(1): Hölder's inequality for unitarily invariant norms -/

/-- **Horn's multiplicative inequality** for singular values:
`∏_{i < k} s_i↓(A B) ≤ ∏_{i < k} (s_i↓(A) s_i↓(B))`. -/
theorem prod_decreasingSort_singularValues_mul_le (A B : Matrix (Fin d) (Fin d) ℂ)
    {k : ℕ} (hk : k ≤ d) :
    ∏ r : Fin k, decreasingSort (singularValues (A * B)) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ ≤
      ∏ r : Fin k,
        (decreasingSort (singularValues A) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ *
          decreasingSort (singularValues B) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) := by
  rw [Finset.prod_mul_distrib, ← l2_opNorm_compoundMatrix (A * B) hk,
    ← l2_opNorm_compoundMatrix A hk, ← l2_opNorm_compoundMatrix B hk, compoundMatrix_mul]
  exact norm_mul_le _ _

private lemma eq_zero_of_abs_rpow_eq_zero {A : Matrix (Fin d) (Fin d) ℂ}
    {p : ℝ} (hp : 0 < p) (hAp : CFC.abs A ^ p = 0) : A = 0 := by
  have hnorm : ‖CFC.abs A‖ ^ p = 0 := by
    rw [← CFC.norm_rpow _ hp (abs_posSemidef A).nonneg, hAp, norm_zero]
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
  let a : Fin d → ℝ := fun i ↦ decreasingSort (singularValues A) i / α
  let b : Fin d → ℝ := fun i ↦ decreasingSort (singularValues B) i / β
  let z : Fin d → ℝ := fun i ↦ a i ^ p / p + b i ^ q / q
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg (singularValues_nonneg A _) hα_pos.le
  have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ div_nonneg (singularValues_nonneg B _) hβ_pos.le
  have hab_anti : Antitone (fun i ↦ a i * b i) := fun i j hij ↦
    mul_le_mul (div_le_div_of_nonneg_right (antitone_decreasingSort _ hij) hα_pos.le)
      (div_le_div_of_nonneg_right (antitone_decreasingSort _ hij) hβ_pos.le)
      (hb_nn j) (ha_nn i)
  have hz_anti : Antitone z := fun i j hij ↦
    add_le_add
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (ha_nn j)
          (div_le_div_of_nonneg_right (antitone_decreasingSort _ hij) hα_pos.le) hp0.le)
        hp0.le)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (hb_nn j)
          (div_le_div_of_nonneg_right (antitone_decreasingSort _ hij) hβ_pos.le) hq0.le)
        hq0.le)
  have hsub_prod : VectorSubmajorized
      (fun i ↦ singularValues (A * B) i / (α * β)) (fun i ↦ a i * b i) := by
    refine vectorSubmajorized_of_prod_decreasingSort_le
      (fun i ↦ div_nonneg (singularValues_nonneg (A * B) i) (mul_pos hα_pos hβ_pos).le)
      (fun i ↦ mul_nonneg (ha_nn i) (hb_nn i)) fun k hk ↦ ?_
    have hsort_div : decreasingSort (fun i ↦ singularValues (A * B) i / (α * β)) =
        fun i ↦ decreasingSort (singularValues (A * B)) i / (α * β) := by
      have hanti : Antitone (fun i ↦ decreasingSort (singularValues (A * B)) i / (α * β)) :=
        fun i j hij ↦ div_le_div_of_nonneg_right (antitone_decreasingSort _ hij)
          (mul_pos hα_pos hβ_pos).le
      have hcomp : (fun i ↦ decreasingSort (singularValues (A * B)) i / (α * β)) =
          (fun i ↦ singularValues (A * B) i / (α * β)) ∘
            decreasingPerm (singularValues (A * B)) := rfl
      rw [← decreasingSort_comp_perm _ (decreasingPerm (singularValues (A * B))),
        ← hcomp, decreasingSort_eq_self hanti]
    rw [hsort_div, decreasingSort_eq_self hab_anti]
    simp only [a, b, div_mul_div_comm]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    exact div_le_div_of_nonneg_right (prod_decreasingSort_singularValues_mul_le A B hk)
      (Finset.prod_nonneg fun _ _ ↦ (mul_pos hα_pos hβ_pos).le)
  have hsub_z : VectorSubmajorized
      (fun i ↦ singularValues (A * B) i / (α * β)) z := by
    intro k hk
    refine (hsub_prod k hk).trans ?_
    rw [decreasingSort_eq_self hab_anti, decreasingSort_eq_self hz_anti]
    simp only [vectorPrefix]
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
      N (diagonal fun i ↦ ((decreasingSort (singularValues M) i ^ r : ℝ) : ℂ)) =
        N (CFC.abs M ^ r) := by
    rw [hN.apply_eq_diagonal_singularValues (CFC.abs M ^ r),
      ← hN.diagonal_comp_perm (singularValues (CFC.abs M ^ r))
        (decreasingPerm (singularValues (CFC.abs M ^ r)))]
    congr 1; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Function.comp_apply]
      have h1 := congrFun (decreasingSort_singularValues_abs_rpow M hr) i
      change ((decreasingSort (singularValues M) i ^ r : ℝ) : ℂ) =
        ((decreasingSort (singularValues (CFC.abs M ^ r)) i : ℝ) : ℂ)
      rw [h1]
    · simp [hij]
  have hRHS : N (diagonal fun i ↦ (z i : ℂ)) ≤ 1 := by
    have hsplit : diagonal (fun i ↦ (z i : ℂ)) =
        ((p⁻¹ * α ^ (-p) : ℝ) : ℂ) •
          diagonal (fun i ↦ ((decreasingSort (singularValues A) i ^ p : ℝ) : ℂ)) +
        ((q⁻¹ * β ^ (-q) : ℝ) : ℂ) •
          diagonal (fun i ↦ ((decreasingSort (singularValues B) i ^ q : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [z, a, b, diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hdsA : 0 ≤ decreasingSort (singularValues A) i := singularValues_nonneg A _
        have hdsB : 0 ≤ decreasingSort (singularValues B) i := singularValues_nonneg B _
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
      exact (Finset.prod_le_prod₀ (fun r _ ↦ singularValues_nonneg B _)
        fun r _ ↦ singularValues_le_l2_opNorm B _).trans_eq (by simp)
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
  have hconj {D M K : Matrix n n ℂ} (hD : D.IsHermitian) (h : M ≤ K) :
      D * M * D ≤ D * K * D := by
    simpa only [star_eq_conjTranspose, hD.eq] using star_left_conjugate_le_conjugate h D
  have hpsd {C D : Matrix n n ℂ} (hC : C.IsHermitian) (hD : D.PosSemidef) :
      0 ≤ C * D * C := by simpa using hconj hC hD.nonneg
  rw [CFC.norm_rpow _ hp0 (hpsd hB.isHermitian hA)]
  -- For `C > 0` and `c = ‖C A C‖`, operator monotonicity takes `A ≤ c C⁻²` to `Aᵖ ≤ cᵖ C⁻²ᵖ`.
  have hpd {C : Matrix n n ℂ} (hC : C.PosDef) : ‖C ^ p * A ^ p * C ^ p‖ ≤ ‖C * A * C‖ ^ p := by
    set c : ℝ := ‖C * A * C‖
    have hc : 0 ≤ c := norm_nonneg _
    have hle : C * A * C ≤ c • (1 : Matrix n n ℂ) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        (CStarAlgebra.norm_le_iff_le_algebraMap _ hc (hpsd hC.isHermitian hA)).mp le_rfl
    have hA_le : A ≤ c • C ^ (-2 : ℝ) := by
      have h := hconj (hC.rpow_isHermitian (-1)) hle
      have hlhs : C ^ (-1 : ℝ) * (C * A * C) * C ^ (-1 : ℝ) = A := by
        calc _ = (C ^ (-1 : ℝ) * C ^ (1 : ℝ)) * A * (C ^ (1 : ℝ) * C ^ (-1 : ℝ)) := by
              simp only [hC.rpow_one, Matrix.mul_assoc]
          _ = A := by simp [hC.rpow_neg_mul_rpow, hC.rpow_mul_rpow_neg]
      rw [hlhs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hC.rpow_mul_rpow] at h
      convert h using 3; norm_num
    have hpow := CFC.rpow_le_rpow ⟨hp0.le, hp1⟩ hA_le
    rw [(hC.rpow _).posSemidef.smul_rpow hc, hC.rpow_rpow] at hpow
    have h := hconj (hC.rpow_isHermitian p) hpow
    rw [Matrix.mul_smul, Matrix.smul_mul, hC.rpow_mul_rpow, hC.rpow_mul_rpow,
      show p + -2 * p + p = 0 by ring, hC.rpow_zero] at h
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.rpow_nonneg hc p)
      (hpsd (hC.rpow_isHermitian p) (nonneg_iff_posSemidef.mp CFC.rpow_nonneg))).mpr
        (by simpa only [Algebra.algebraMap_eq_smul_one] using h)
  -- Both sides are continuous on the positive semidefinite cone, so shift `B` by `ε > 0`.
  have hshift : Filter.Tendsto (fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℂ)) (𝓝[>] 0)
      (𝓝[{M | M.PosSemidef}] B) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((by fun_prop : Continuous fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℂ)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
        (hB.add_smul_one_posDef hε).posSemidef⟩
  have hBp := (continuousOn_rpow_posSemidef hp0.le B hB).tendsto.comp hshift
  have hB1 := hshift.mono_right nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((hBp.mul_const (A ^ p)).mul hBp).norm
    (((hB1.mul_const A).mul hB1).norm.rpow_const (Or.inr hp0.le)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using hpd (hB.add_smul_one_posDef hε)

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
  have hrpow_inv (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) : (M ^ p) ^ p⁻¹ = M := by
    rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ hp0.le hq0.le hM.nonneg, mul_inv_cancel₀ hp0.ne',
      CFC.rpow_one _ hM.nonneg]
  have hstep := l2_opNorm_conj_rpow_le (compoundMatrix_posSemidef k hAp)
    (compoundMatrix_posSemidef k hBp) hq0 hq1
  rw [← compoundMatrix_rpow k hAp p⁻¹, ← compoundMatrix_rpow k hBp p⁻¹,
    hrpow_inv A hA, hrpow_inv B hB, ← compoundMatrix_mul, ← compoundMatrix_mul,
    ← compoundMatrix_mul, ← compoundMatrix_mul, ← compoundMatrix_rpow k hBpApBp p⁻¹,
    compoundMatrix_rpow k hBpApBp p⁻¹,
    CFC.norm_rpow _ hq0 (compoundMatrix_posSemidef k hBpApBp).nonneg] at hstep
  rw [compoundMatrix_rpow k hBAB p,
    CFC.norm_rpow _ hp0 (compoundMatrix_posSemidef k hBAB).nonneg]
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
  rw [← pow_two, ← CFC.rpow_natCast M 2 hM.nonneg, Nat.cast_ofNat]

private lemma posSemidef_rpow_two_rpow {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) : (M ^ (2 : ℝ)) ^ p = M ^ p * M ^ p := by
  rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ zero_le_two hp hM.nonneg, mul_comm,
    ← CFC.rpow_rpow_of_exponent_nonneg _ _ _ hp zero_le_two hM.nonneg,
    posSemidef_rpow_two (nonneg_iff_posSemidef.mp CFC.rpow_nonneg)]

private lemma l2_opNorm_compoundMatrix_abs_rpow_sq {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    ‖compoundMatrix k (CFC.abs (B * A) ^ p)‖ ^ 2 =
      ‖compoundMatrix k ((A * B ^ (2 : ℝ) * A) ^ p)‖ ∧
    ‖compoundMatrix k (B ^ p * A ^ p)‖ ^ 2 =
      ‖compoundMatrix k (A ^ p * (B ^ (2 : ℝ)) ^ p * A ^ p)‖ := by
  have hBA_sq : (B * A)ᴴ * (B * A) = A * B ^ (2 : ℝ) * A := by
    rw [conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq, posSemidef_rpow_two hB]
    simp only [Matrix.mul_assoc]
  have hAbs_sq : CFC.abs (B * A) ^ p * CFC.abs (B * A) ^ p = (A * B ^ (2 : ℝ) * A) ^ p := by
    have hAbs : (CFC.abs (B * A)).PosSemidef := abs_posSemidef (B * A)
    rw [← posSemidef_rpow_two_rpow hAbs hp.le, ← hBA_sq, posSemidef_rpow_two hAbs, CFC.abs,
      star_eq_conjTranspose, CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg]
  have hBp2 : (B ^ (2 : ℝ)) ^ p = B ^ p * B ^ p := posSemidef_rpow_two_rpow hB hp.le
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
