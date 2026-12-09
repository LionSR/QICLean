/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Majorization.LidskiiInequalities
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Russo--Dye theorem, Schatten norm comparisons, moment inequalities, and Ky Fan variation

This module completes the remaining Section 8.1 results of Wolf Chapter 8:

* **Wolf Theorem 8.1 (Russo--Dye):** every contraction `A ∈ M_d(ℂ)` (`‖A‖ ≤ 1`) is the midpoint of
  two unitary matrices; hence the closed unit ball of `M_d(ℂ)` equals the real convex hull of
  `unitaryGroup (Fin d) ℂ`, and every linear map attains its operator norm on unitaries.
  **Source completion (ellipsis):** Wolf's lecture notes (`Wolf2012Quantum`, p. 131) print an
  ellipsis placeholder inside the statement of the Russo--Dye theorem; we formalize the standard
  finite-dimensional Russo--Dye theorem on `M_d(ℂ)`. Documented in
  `docs/paper-gaps/wolf_ch8_thm81_russo_dye_ellipsis.tex`.
* **Wolf Equations (8.1) and (8.7) (Schatten norm comparisons):** monotonicity
  `‖A‖_∞ ≤ ‖A‖_{p'} ≤ ‖A‖_p ≤ ‖A‖_1` for `1 ≤ p ≤ p'`, strict inequality
  `‖A‖_{p'} < ‖A‖_p ↔ 2 ≤ A.rank` for `1 ≤ p < p'`, and dimension comparison
  `‖A‖_p ≤ d^(1/p - 1/p') * ‖A‖_{p'}`.
* **Wolf Proposition 8.1 (Moment inequalities, Equation (8.8)):**
  `(Re tr(ρ X^p))^{p'} ≤ (Re tr(ρ X^{p'}))^p` for density operators `ρ`, `X ≥ 0`, and
  `1 ≤ p ≤ p'`.
* **Wolf Equation (8.9) (Ky Fan variational characterization):**
  `‖A‖_(k) = sup {‖tr(Aᴴ B)‖ | Bᴴ B ≤ 1, rank(B) ≤ k}` for `k ≤ d`, with attainment.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 8.1, local source
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`: Theorem "Russo--Dye", lines 40--42;
  Equations (8.1) and (8.7), lines 77--86 and 150--153; Proposition "Moment inequalities"
  (Equation (8.8)), lines 158--168; Equation (8.9), lines 172--175.
-/

open Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {d : ℕ}

/-! ### Wolf Theorem 8.1: Russo--Dye theorem -/

/-- Every contraction `A ∈ M_d(ℂ)` (`‖A‖ ≤ 1`) is the midpoint of two unitary matrices. -/
theorem exists_eq_midpoint_unitary_of_l2_opNorm_le_one {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : ‖A‖ ≤ 1) :
    ∃ U₁ ∈ unitaryGroup (Fin d) ℂ, ∃ U₂ ∈ unitaryGroup (Fin d) ℂ,
      A = ((1 / 2 : ℝ) : ℂ) • (U₁ + U₂) := by
  obtain ⟨U, hU, V, hV, hSVD⟩ := exists_unitary_mul_diagonal_singularValues_mul A
  have hs_le : ∀ i : Fin d, singularValues A i ≤ 1 := by
    intro i
    have hnorm : ‖diagonal (fun j : Fin d ↦ (singularValues A j : ℂ))‖ = ‖A‖ := by
      conv_rhs => rw [hSVD]
      rw [CStarRing.norm_mul_mem_unitary _ hV, CStarRing.norm_mem_unitary_mul _ hU]
    have hle := norm_le_pi_norm (fun j : Fin d ↦ (singularValues A j : ℂ)) i
    rw [← l2_opNorm_diagonal, hnorm, Complex.norm_real,
      Real.norm_of_nonneg (singularValues_nonneg A i)] at hle
    exact hle.trans hA
  let θ : Fin d → ℝ := fun i ↦ Real.arccos (singularValues A i)
  let D₁ : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)
  let D₂ : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦ Complex.exp (-(θ i : ℂ) * Complex.I)
  have hD_unit (σ : Fin d → ℝ) :
      diagonal (fun i ↦ Complex.exp ((σ i : ℂ) * Complex.I)) ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have h0 : (σ i : ℂ) * -Complex.I + (σ i : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
    · simp [hij]
  have hD₁ : D₁ ∈ unitaryGroup (Fin d) ℂ := hD_unit θ
  have hD₂ : D₂ ∈ unitaryGroup (Fin d) ℂ := by
    have heq : D₂ = diagonal fun i ↦ Complex.exp (((-θ i : ℝ) : ℂ) * Complex.I) := by
      ext i j; by_cases hij : i = j <;> simp [D₂, hij]
    rw [heq]; exact hD_unit (fun i ↦ -θ i)
  refine ⟨U * D₁ * V, Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hD₁) hV,
    U * D₂ * V, Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hD₂) hV, ?_⟩
  have hmid : ((1 / 2 : ℝ) : ℂ) • (D₁ + D₂) = diagonal (fun i ↦ (singularValues A i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D₁, D₂, Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq, smul_eq_mul]
      have hcos : Complex.exp ((θ i : ℂ) * Complex.I) + Complex.exp (-(θ i : ℂ) * Complex.I) =
          2 * Complex.cos (θ i : ℂ) := by
        rw [Complex.cos]; ring
      rw [hcos, ← Complex.ofReal_cos,
        Real.cos_arccos (by linarith [singularValues_nonneg A i]) (hs_le i)]
      push_cast; ring
    · simp [D₁, D₂, hij]
  calc A = U * diagonal (fun i ↦ (singularValues A i : ℂ)) * V := hSVD
    _ = U * (((1 / 2 : ℝ) : ℂ) • (D₁ + D₂)) * V := by rw [hmid]
    _ = ((1 / 2 : ℝ) : ℂ) • (U * D₁ * V + U * D₂ * V) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- **Wolf Theorem 8.1 (Russo--Dye), convex-hull characterization:** the closed unit ball of
`M_d(ℂ)` in operator norm equals the real convex hull of `unitaryGroup (Fin d) ℂ`. -/
theorem convexHull_unitaryGroup_eq_closedBall :
    convexHull ℝ (unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) =
      Metric.closedBall (0 : Matrix (Fin d) (Fin d) ℂ) 1 := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_closedBall (0 : Matrix (Fin d) (Fin d) ℂ) 1)
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hU).le
  · intro A hA
    rw [Metric.mem_closedBall, dist_zero_right] at hA
    obtain ⟨U₁, hU₁, U₂, hU₂, hmid⟩ := exists_eq_midpoint_unitary_of_l2_opNorm_le_one hA
    have hconv := (convex_convexHull ℝ (unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)))
      (subset_convexHull ℝ _ hU₁) (subset_convexHull ℝ _ hU₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • U₁ + (1 / 2 : ℝ) • U₂ = A := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), ← smul_add]
      exact hmid.symm
    rwa [← heq]

/-- **Wolf Theorem 8.1 (Russo--Dye), operator norm bound:** a complex-linear map `Φ` on `M_d(ℂ)`
satisfies `‖Φ A‖ ≤ M * ‖A‖` whenever `‖Φ U‖ ≤ M` for every unitary `U`. -/
theorem norm_map_le_of_unitaryGroup {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] E) {M : ℝ}
    (hM : ∀ U ∈ unitaryGroup (Fin d) ℂ, ‖Φ U‖ ≤ M) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖Φ A‖ ≤ M * ‖A‖ := by
  by_cases hA0 : ‖A‖ = 0
  · have hAz : A = 0 := norm_eq_zero.mp hA0
    simp [hAz]
  · have hApos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
    let B : Matrix (Fin d) (Fin d) ℂ := ((‖A‖⁻¹ : ℝ) : ℂ) • A
    have hB : ‖B‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le),
        inv_mul_cancel₀ hApos.ne']
    obtain ⟨U₁, hU₁, U₂, hU₂, hmid⟩ := exists_eq_midpoint_unitary_of_l2_opNorm_le_one hB
    have hΦB : ‖Φ B‖ ≤ M := by
      rw [hmid, map_smul, map_add, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri := norm_add_le (Φ U₁) (Φ U₂)
      linarith [hM U₁ hU₁, hM U₂ hU₂]
    have hΦA : Φ B = ((‖A‖⁻¹ : ℝ) : ℂ) • Φ A := map_smul Φ _ A
    rw [hΦA, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le)] at hΦB
    exact (inv_mul_le_iff₀ hApos).mp hΦB |>.trans_eq (mul_comm _ _)

/-! ### Wolf Equations (8.1) and (8.7): Schatten `p`-norm comparisons -/

private lemma rank_eq_card_pos_abs_eigenvalues (A : Matrix (Fin d) (Fin d) ℂ) :
    A.rank = (Finset.univ.filter fun i : Fin d ↦
      0 < (abs_posSemidef A).isHermitian.eigenvalues i).card := by
  obtain ⟨U, hU, hAU⟩ := exists_unitary_mul_abs A
  let P : Matrix (Fin d) (Fin d) ℂ := CFC.abs A
  have hP : P.PosSemidef := abs_posSemidef A
  let E : Matrix (Fin d) (Fin d) ℂ := hP.isHermitian.eigenvectorUnitary
  have hE : E ∈ unitaryGroup (Fin d) ℂ := hP.isHermitian.eigenvectorUnitary.property
  have hE' : Eᴴ ∈ unitaryGroup (Fin d) ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hE
  have hspec : A = (U * E) * diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) * Eᴴ := by
    have hPs : P = E * diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) * Eᴴ := by
      simpa [E, star_eq_conjTranspose] using hP.isHermitian.spectral_form
    calc A = U * P := hAU
      _ = U * (E * diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) * Eᴴ) :=
          congrArg (U * ·) hPs
      _ = (U * E) * diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) * Eᴴ := by
          simp only [Matrix.mul_assoc]
  have hrank_mul_unit (M V : Matrix (Fin d) (Fin d) ℂ) (hV : V ∈ unitaryGroup (Fin d) ℂ) :
      (V * M).rank = M.rank ∧ (M * V).rank = M.rank := by
    have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr
      ⟨Vᴴ, by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV⟩
    have hV'_unit : IsUnit Vᴴ := isUnit_iff_exists_inv.mpr
      ⟨V, by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV⟩
    constructor
    · apply le_antisymm
      · exact Matrix.rank_mul_le_right V M
      · calc M.rank = (Vᴴ * (V * M)).rank := by
              rw [← Matrix.mul_assoc, show Vᴴ * V = 1 from by
                simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV, Matrix.one_mul]
          _ ≤ (V * M).rank := Matrix.rank_mul_le_right Vᴴ (V * M)
    · apply le_antisymm
      · exact Matrix.rank_mul_le_left M V
      · calc M.rank = ((M * V) * Vᴴ).rank := by
              rw [Matrix.mul_assoc, show V * Vᴴ = 1 from by
                simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV, Matrix.mul_one]
          _ ≤ (M * V).rank := Matrix.rank_mul_le_left (M * V) Vᴴ
  have hrank_eq : A.rank = (diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ))).rank := by
    rw [hspec, (hrank_mul_unit _ Eᴴ hE').2,
      (hrank_mul_unit _ (U * E) (Submonoid.mul_mem _ hU hE)).1]
  rw [hrank_eq]
  have hdiag_rank : (diagonal (fun i : Fin d ↦ (hP.isHermitian.eigenvalues i : ℂ))).rank =
      (Finset.univ.filter fun i : Fin d ↦ (hP.isHermitian.eigenvalues i : ℂ) ≠ 0).card := by
    rw [Matrix.rank_diagonal]
    simp [Fintype.card_subtype]
  rw [hdiag_rank]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_ne_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hP.eigenvalues_nonneg i) hne.symm, fun hpos ↦ hpos.ne'⟩

/-- **Wolf Equation (8.1), monotonicity of Schatten norms:** for `1 ≤ p ≤ p'`,
`‖A‖_{p'} ≤ ‖A‖_p`. -/
theorem schattenNorm_antitone (A : Matrix (Fin d) (Fin d) ℂ) {p p' : ℝ}
    (hp : 1 ≤ p) (hpp' : p ≤ p') :
    schattenNorm A p' ≤ schattenNorm A p := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  set lam : Fin d → ℝ := (abs_posSemidef A).isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := (abs_posSemidef A).eigenvalues_nonneg
  rw [schattenNorm_eq_sum, schattenNorm_eq_sum]
  set S : ℝ := (∑ i, lam i ^ p) ^ p⁻¹
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) _) _
  by_cases hS0 : S = 0
  · have hsum0 : ∑ i, lam i ^ p = 0 := (Real.rpow_eq_zero
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) _) (inv_ne_zero hp0.ne')).mp hS0
    have hlam0 : ∀ i, lam i = 0 := fun i ↦ by
      have hi : lam i ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (hlam j) p).mp hsum0 i
          (Finset.mem_univ i)
      exact (Real.rpow_eq_zero (hlam i) hp0.ne').mp hi
    have hzero : ∀ i, lam i ^ p' = 0 := fun i ↦ by rw [hlam0 i, Real.zero_rpow hp'0.ne']
    change (∑ i, lam i ^ p') ^ p'⁻¹ ≤ S
    simp [hzero, Real.zero_rpow (inv_ne_zero hp'0.ne'), hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hSp : S ^ p = ∑ i, lam i ^ p := by
      simp only [S, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) _),
        inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    have hx_le_one : ∀ i, lam i / S ≤ 1 := fun i ↦ by
      rw [div_le_one hS_pos]
      have h1 : lam i ^ p ≤ ∑ j, lam j ^ p :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j) p) (Finset.mem_univ i)
      rw [← hSp] at h1
      calc lam i = (lam i ^ p) ^ p⁻¹ := by
            rw [← Real.rpow_mul (hlam i), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
        _ ≤ (S ^ p) ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg (hlam i) p) h1 (inv_pos.mpr hp0).le
        _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    have hsum_le : ∑ i, (lam i / S) ^ p' ≤ 1 := by
      calc ∑ i, (lam i / S) ^ p'
          ≤ ∑ i, (lam i / S) ^ p :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : lam i = 0
              · simp [hi, Real.zero_rpow hp0.ne', Real.zero_rpow hp'0.ne']
              · exact Real.rpow_le_rpow_of_exponent_ge
                  (div_pos (lt_of_le_of_ne (hlam i) (Ne.symm hi)) hS_pos) (hx_le_one i) hpp'
        _ = (∑ i, lam i ^ p) / S ^ p := by
            simp_rw [Real.div_rpow (hlam _) hS_pos.le, Finset.sum_div]
        _ = 1 := by rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
    have hsum_scaled : ∑ i, lam i ^ p' ≤ S ^ p' := by
      have h1 : (∑ i, lam i ^ p') / S ^ p' ≤ 1 := by
        simpa [Real.div_rpow (hlam _) hS_pos.le, Finset.sum_div] using hsum_le
      exact (div_le_one (Real.rpow_pos_of_pos hS_pos p')).mp h1
    calc (∑ i, lam i ^ p') ^ p'⁻¹
        ≤ (S ^ p') ^ p'⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) _)
            hsum_scaled (inv_pos.mpr hp'0).le
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hp'0.ne', Real.rpow_one]

/-- **Wolf Equation (8.1), operator-norm lower bound:** `‖A‖ ≤ ‖A‖_p` for `1 ≤ p`. -/
theorem l2_opNorm_le_schattenNorm (A : Matrix (Fin d) (Fin d) ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ‖A‖ ≤ schattenNorm A p := by
  have hp0 : 0 < p := by linarith
  set lam : Fin d → ℝ := (abs_posSemidef A).isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := (abs_posSemidef A).eigenvalues_nonneg
  have hnormA : ‖A‖ = ‖fun i : Fin d ↦ (lam i : ℂ)‖ := by
    obtain ⟨U, hU, hAU⟩ := exists_unitary_mul_abs A
    let E : Matrix (Fin d) (Fin d) ℂ := (abs_posSemidef A).isHermitian.eigenvectorUnitary
    have hE : E ∈ unitaryGroup (Fin d) ℂ :=
      (abs_posSemidef A).isHermitian.eigenvectorUnitary.property
    have hE' : Eᴴ ∈ unitaryGroup (Fin d) ℂ := by
      simpa [star_eq_conjTranspose] using Unitary.star_mem hE
    have hspec : A = (U * E) * diagonal (fun i ↦ (lam i : ℂ)) * Eᴴ := by
      rw [hAU]
      have hPs : CFC.abs A = E * diagonal (fun i ↦ (lam i : ℂ)) * Eᴴ := by
        simpa [E, lam, star_eq_conjTranspose] using (abs_posSemidef A).isHermitian.spectral_form
      rw [hPs]; simp only [Matrix.mul_assoc]
    conv_lhs => rw [hspec]
    rw [CStarRing.norm_mul_mem_unitary _ hE',
      CStarRing.norm_mem_unitary_mul _ (Submonoid.mul_mem _ hU hE), l2_opNorm_diagonal]
  rw [hnormA, schattenNorm_eq_sum]
  rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) _) _)]
  intro i
  rw [Complex.norm_real, Real.norm_of_nonneg (hlam i)]
  have hle : lam i ^ p ≤ ∑ j, lam j ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j) p) (Finset.mem_univ i)
  calc lam i = (lam i ^ p) ^ p⁻¹ := by
        rw [← Real.rpow_mul (hlam i), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    _ ≤ (∑ j, lam j ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hlam i) p) hle (inv_pos.mpr hp0).le

/-- **Wolf Equation (8.1), strict monotonicity criterion:** for `1 ≤ p < p'`,
`‖A‖_{p'} < ‖A‖_p` if and only if `A` has rank at least two. -/
theorem schattenNorm_lt_iff_two_le_rank (A : Matrix (Fin d) (Fin d) ℂ) {p p' : ℝ}
    (hp : 1 ≤ p) (hpp' : p < p') :
    schattenNorm A p' < schattenNorm A p ↔ 2 ≤ A.rank := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  set lam : Fin d → ℝ := (abs_posSemidef A).isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := (abs_posSemidef A).eigenvalues_nonneg
  let posSet : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < lam i
  have hrank : A.rank = posSet.card := rank_eq_card_pos_abs_eigenvalues A
  rw [hrank, schattenNorm_eq_sum, schattenNorm_eq_sum]
  constructor
  · intro hlt
    by_contra hle
    have hcard : posSet.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · have hemp : posSet = ∅ := Finset.card_eq_zero.mp h0
      have hlam0 : ∀ i, lam i = 0 := fun i ↦ by
        by_contra hne
        have hpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm hne)
        have hmem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hemp] at hmem; exact Finset.notMem_empty i hmem
      have hzero (r : ℝ) (hr : 0 < r) : (∑ i, lam i ^ r) ^ r⁻¹ = 0 := by
        simp [hlam0, Real.zero_rpow hr.ne', Real.zero_rpow (inv_ne_zero hr.ne')]
      rw [hzero p' hp'0, hzero p hp0] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hlam0 : ∀ i ≠ i₀, lam i = 0 := fun i hi ↦ by
        by_contra hne
        have hpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm hne)
        have hmem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hi hmem
      have hsum (r : ℝ) (hr : 0 < r) : (∑ i, lam i ^ r) ^ r⁻¹ = lam i₀ := by
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hlam0 i hi, Real.zero_rpow hr.ne'])
          (fun h ↦ absurd (Finset.mem_univ i₀) h), ← Real.rpow_mul (hlam i₀),
          mul_inv_cancel₀ hr.ne', Real.rpow_one]
      rw [hsum p' hp'0, hsum p hp0] at hlt
      exact lt_irrefl _ hlt
  · intro h2
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < posSet.card)
    have hlam1 : 0 < lam i₁ := (Finset.mem_filter.mp hi₁).2
    have hlam2 : 0 < lam i₂ := (Finset.mem_filter.mp hi₂).2
    set S : ℝ := (∑ i, lam i ^ p) ^ p⁻¹
    have hsum_pos : 0 < ∑ i, lam i ^ p :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hlam1 p)
        (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j) p) (Finset.mem_univ i₁))
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hsum_pos _
    have hSp : S ^ p = ∑ i, lam i ^ p := by
      simp only [S, ← Real.rpow_mul hsum_pos.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    have hx_le : ∀ i, lam i / S ≤ 1 := fun i ↦ by
      rw [div_le_one hS_pos]
      have h1 : lam i ^ p ≤ S ^ p := by
        rw [hSp]; exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j) p)
          (Finset.mem_univ i)
      calc lam i = (lam i ^ p) ^ p⁻¹ := by
            rw [← Real.rpow_mul (hlam i), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
        _ ≤ (S ^ p) ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg (hlam i) p) h1 (inv_pos.mpr hp0).le
        _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    have hx1_lt : lam i₁ / S < 1 := by
      rw [div_lt_one hS_pos]
      have hpair : lam i₁ ^ p + lam i₂ ^ p ≤ ∑ i, lam i ^ p := by
        have hsub : ({i₁, i₂} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
          Real.rpow_nonneg (hlam j) p
        rwa [Finset.sum_pair hne] at hs
      have hlt_p : lam i₁ ^ p < S ^ p := by
        rw [hSp]; linarith [Real.rpow_pos_of_pos hlam2 p]
      calc lam i₁ = (lam i₁ ^ p) ^ p⁻¹ := by
            rw [← Real.rpow_mul (hlam i₁), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
        _ < (S ^ p) ^ p⁻¹ :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (hlam i₁) p) hlt_p (inv_pos.mpr hp0)
        _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    have hstrict : (lam i₁ / S) ^ p' < (lam i₁ / S) ^ p :=
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hlam1 hS_pos) hx1_lt hpp'
    have hsum_lt : ∑ i, (lam i / S) ^ p' < 1 := by
      calc ∑ i, (lam i / S) ^ p'
          < ∑ i, (lam i / S) ^ p :=
            Finset.sum_lt_sum
              (fun i _ ↦ by
                by_cases hi : lam i = 0
                · simp [hi, Real.zero_rpow hp0.ne', Real.zero_rpow hp'0.ne']
                · exact Real.rpow_le_rpow_of_exponent_ge
                    (div_pos (lt_of_le_of_ne (hlam i) (Ne.symm hi)) hS_pos) (hx_le i) hpp'.le)
              ⟨i₁, Finset.mem_univ i₁, hstrict⟩
        _ = (∑ i, lam i ^ p) / S ^ p := by
            simp_rw [Real.div_rpow (hlam _) hS_pos.le, Finset.sum_div]
        _ = 1 := by rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
    have hsum_scaled : ∑ i, lam i ^ p' < S ^ p' := by
      have h1 : (∑ i, lam i ^ p') / S ^ p' < 1 := by
        simpa [Real.div_rpow (hlam _) hS_pos.le, Finset.sum_div] using hsum_lt
      exact (div_lt_one (Real.rpow_pos_of_pos hS_pos p')).mp h1
    calc (∑ i, lam i ^ p') ^ p'⁻¹
        < (S ^ p') ^ p'⁻¹ :=
          Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) _)
            hsum_scaled (inv_pos.mpr hp'0)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hp'0.ne', Real.rpow_one]

/-- **Wolf Equation (8.7), dimension comparison of Schatten norms:** for `1 ≤ p ≤ p'`,
`‖A‖_p ≤ d^(1/p - 1/p') * ‖A‖_{p'}`. -/
theorem schattenNorm_le_card_rpow_mul (A : Matrix (Fin d) (Fin d) ℂ) {p p' : ℝ}
    (hp : 1 ≤ p) (hpp' : p ≤ p') :
    schattenNorm A p ≤ (d : ℝ) ^ (p⁻¹ - p'⁻¹) * schattenNorm A p' := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  rcases eq_or_lt_of_le hpp' with rfl | hlt
  · simp
  · set lam : Fin d → ℝ := (abs_posSemidef A).isHermitian.eigenvalues
    have hlam : ∀ i, 0 ≤ lam i := (abs_posSemidef A).eigenvalues_nonneg
    set r : ℝ := p' / p
    have hr1 : 1 < r := (one_lt_div hp0).mpr hlt
    set s : ℝ := r / (r - 1)
    have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr1
    have hs1 : 1 < s := (one_lt_div hr_sub_pos).mpr (by linarith)
    have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr
      ⟨hr1, by simp only [s]; field_simp; ring⟩
    have hhold := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
      (fun i ↦ lam i ^ p) (fun _ ↦ (1 : ℝ)) hrs
    have hLHS : ∑ i : Fin d, lam i ^ p * 1 = ∑ i : Fin d, lam i ^ p := by simp
    have hA_term : (∑ i : Fin d, |lam i ^ p| ^ r) ^ r⁻¹ = (∑ i : Fin d, lam i ^ p') ^ (p / p') := by
      have hr_inv : r⁻¹ = p / p' := by simp only [r, inv_div]
      rw [hr_inv]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hlam i) p), ← Real.rpow_mul (hlam i)]
      congr 1; simp only [r]; field_simp
    have h1_term : (∑ _i : Fin d, |(1 : ℝ)| ^ s) ^ s⁻¹ = (d : ℝ) ^ (1 - p / p') := by
      have hs_inv : s⁻¹ = 1 - p / p' := by
        have h1 := hrs.inv_add_inv_eq_one
        have hr_inv : r⁻¹ = p / p' := by simp only [r, inv_div]
        linarith
      simp [hs_inv]
    simp_rw [one_div] at hhold
    rw [hLHS, hA_term, h1_term] at hhold
    rw [schattenNorm_eq_sum, schattenNorm_eq_sum]
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) p) hhold (inv_pos.mpr hp0).le
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (hlam i) p') _)
        (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i) p'),
      ← Real.rpow_mul (Nat.cast_nonneg d)] at hpow
    have he1 : p / p' * p⁻¹ = p'⁻¹ := by field_simp
    have he2 : (1 - p / p') * p⁻¹ = p⁻¹ - p'⁻¹ := by field_simp
    rw [he1, he2, mul_comm] at hpow
    exact hpow

/-! ### Wolf Proposition 8.1: Moment inequalities (Equation (8.8)) -/

/-- **Wolf Proposition 8.1 (Moment inequalities, Equation (8.8)):** for a density operator `ρ`
(`ρ ≥ 0`, `tr ρ = 1`), `X ≥ 0`, and `1 ≤ p ≤ p'`,
`(Re tr(ρ * X^p))^{p'} ≤ (Re tr(ρ * X^{p'}))^p`. -/
theorem PosSemidef.re_trace_mul_rpow_le {ρ X : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hX : X.PosSemidef)
    {p p' : ℝ} (hp : 1 ≤ p) (hpp' : p ≤ p') :
    (ρ * X ^ p).trace.re ^ p' ≤ (ρ * X ^ p').trace.re ^ p := by
  have hp0 : 0 < p := by linarith
  let U : Matrix (Fin d) (Fin d) ℂ := hX.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin d) ℂ := hX.isHermitian.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  let Q : Matrix (Fin d) (Fin d) ℂ := Uᴴ * ρ * U
  have hQ : Q.PosSemidef := hρ.conjTranspose_mul_mul_same U
  let w : Fin d → ℝ := fun i ↦ (Q i i).re
  let lam : Fin d → ℝ := hX.isHermitian.eigenvalues
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hQ.diag_nonneg (i := i)).1
  have hw_sum : ∑ i : Fin d, w i = 1 := by
    have htr : Q.trace = 1 := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hρ1]
    have hre := congrArg Complex.re htr
    simpa [w, Matrix.trace, Complex.re_sum] using hre
  have htr_rpow (r : ℝ) : (ρ * X ^ r).trace.re = ∑ i : Fin d, w i * lam i ^ r := by
    have hXr : X ^ r = U * diagonal (fun i ↦ ((lam i ^ r : ℝ) : ℂ)) * Uᴴ := by
      rw [CFC.rpow_eq_cfc_real hX.nonneg, hX.isHermitian.cfc_eq, hX.isHermitian.cfc_form,
        star_eq_conjTranspose]
    have h1 : (ρ * X ^ r).trace = (Q * diagonal (fun i ↦ ((lam i ^ r : ℝ) : ℂ))).trace := by
      rw [hXr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Q, Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, Complex.mul_re]
  rw [htr_rpow p, htr_rpow p']
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (p' / p)) :=
    convexOn_rpow ((one_le_div hp0).mpr hpp')
  have hj := hconv.map_sum_le (t := Finset.univ) (w := w) (p := fun i ↦ lam i ^ p)
    (fun i _ ↦ hw_nn i) hw_sum (fun i _ ↦ Real.rpow_nonneg (hX.eigenvalues_nonneg i) p)
  simp only [smul_eq_mul] at hj
  have hrhs_eq : ∑ i : Fin d, w i * (lam i ^ p) ^ (p' / p) = ∑ i : Fin d, w i * lam i ^ p' := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hX.eigenvalues_nonneg i), mul_div_cancel₀ _ hp0.ne']
  rw [hrhs_eq] at hj
  have hLHS_nn : 0 ≤ ∑ i : Fin d, w i * lam i ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (Real.rpow_nonneg (hX.eigenvalues_nonneg i) p)
  calc (∑ i : Fin d, w i * lam i ^ p) ^ p'
      = ((∑ i : Fin d, w i * lam i ^ p) ^ (p' / p)) ^ p := by
        rw [← Real.rpow_mul hLHS_nn, div_mul_cancel₀ _ hp0.ne']
    _ ≤ (∑ i : Fin d, w i * lam i ^ p') ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg hLHS_nn _) hj hp0.le

/-! ### Wolf Equation (8.9): Ky Fan variational characterization -/

private lemma exists_unitary_mul_diagonal_decreasingSort_singularValues
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ, ∃ V ∈ unitaryGroup (Fin d) ℂ,
      A = U * diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) * V := by
  obtain ⟨U, hU, V, hV, hSVD⟩ := exists_unitary_mul_diagonal_singularValues_mul A
  let σ : Equiv.Perm (Fin d) := TNLean.decreasingPerm (singularValues A)
  let P : Matrix (Fin d) (Fin d) ℂ := σ⁻¹.permMatrix ℂ
  have hP : P ∈ unitaryGroup (Fin d) ℂ := σ⁻¹.permMatrix_mem_unitaryGroup
  have hP' : Pᴴ ∈ unitaryGroup (Fin d) ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hP
  have hdiag : P * diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) * Pᴴ =
      diagonal (fun i ↦ (singularValues A i : ℂ)) := by
    simp only [P, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [submatrix_apply, diagonal_apply, Equiv.Perm.inv_def, TNLean.decreasingSort, σ]
  refine ⟨U * P, Submonoid.mul_mem _ hU hP, Pᴴ * V, Submonoid.mul_mem _ hP' hV, ?_⟩
  conv_lhs => rw [hSVD, ← hdiag]
  simp only [Matrix.mul_assoc]

/-- The trace norm is invariant under multiplication by unitaries on both sides. -/
private lemma schattenNorm_one_conjTranspose_mul_mul_conjTranspose
    {U V : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (hV : V ∈ unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm (Uᴴ * B * Vᴴ) 1 = schattenNorm B 1 := by
  set C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * B * Vᴴ with hCdef
  have hCabs : (Cᴴ * C).charpoly = (Bᴴ * B).charpoly := by
    have hUU : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    have hVV : Vᴴ * V = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
    have hC2 : Cᴴ * C = V * (Bᴴ * B) * Vᴴ := by
      simp only [hCdef, conjTranspose_mul, conjTranspose_conjTranspose]
      calc V * (Bᴴ * U) * (Uᴴ * B * Vᴴ)
          = V * Bᴴ * (U * Uᴴ) * B * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (Bᴴ * B) * Vᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hC2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hC_sv : TNLean.decreasingSort (singularValues C) =
      TNLean.decreasingSort (singularValues B) := by
    have hC_h := (posSemidef_conjTranspose_mul_self C).isHermitian
    have hsort := hC_h.decreasingSort_eigenvalues_eq_of_charpoly
      (posSemidef_conjTranspose_mul_self B).isHermitian hCabs
    have hsqrt_sort (M : Matrix (Fin d) (Fin d) ℂ) :
        TNLean.decreasingSort (singularValues M) =
          fun i ↦ √(TNLean.decreasingSort
            (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) := by
      let v := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues
      have hanti : Antitone (fun i ↦ √(TNLean.decreasingSort v i)) :=
        fun a b hab ↦ Real.sqrt_le_sqrt (TNLean.antitone_decreasingSort v hab)
      have hcomp : (fun i ↦ √(TNLean.decreasingSort v i)) =
          (fun i ↦ √(v i)) ∘ TNLean.decreasingPerm v := rfl
      rw [show singularValues M = fun i ↦ √(v i) from rfl,
        ← TNLean.decreasingSort_comp_perm _ (TNLean.decreasingPerm v), ← hcomp,
        TNLean.decreasingSort_eq_self hanti]
    rw [hsqrt_sort C, hsqrt_sort B, hsort]
  have hsch1 (M : Matrix (Fin d) (Fin d) ℂ) :
      schattenNorm M 1 = ∑ i : Fin d, TNLean.decreasingSort (singularValues M) i := by
    rw [schattenNorm_eq_sum]
    simp only [inv_one, Real.rpow_one]
    rw [← Equiv.sum_comp (TNLean.decreasingPerm (abs_posSemidef M).isHermitian.eigenvalues)
      (abs_posSemidef M).isHermitian.eigenvalues]
    have hAbs_sv : TNLean.decreasingSort (abs_posSemidef M).isHermitian.eigenvalues =
        TNLean.decreasingSort (singularValues M) := by
      rw [← (abs_posSemidef M).decreasingSort_singularValues_eq_eigenvalues]
      have hAA : (CFC.abs M)ᴴ * CFC.abs M = Mᴴ * M := by
        rw [(abs_posSemidef M).isHermitian.eq, CFC.abs, star_eq_conjTranspose,
          CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg]
      have hsv_eq : singularValues (CFC.abs M) = singularValues M := by
        ext i; simp only [singularValues]; congr 3
      rw [hsv_eq]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun hAbs_sv i
  rw [hsch1 C, hsch1 B, hC_sv]

private lemma norm_trace_conjTranspose_mul_le_kyFanNorm (A B : Matrix (Fin d) (Fin d) ℂ)
    {k : ℕ} (hk : k ≤ d) (hB1 : Bᴴ * B ≤ 1) (hBrank : B.rank ≤ k) :
    ‖(Aᴴ * B).trace‖ ≤ kyFanNorm A k := by
  obtain ⟨U, hU, V, hV, hSVD⟩ := exists_unitary_mul_diagonal_decreasingSort_singularValues A
  set s : Fin d → ℝ := TNLean.decreasingSort (singularValues A)
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ singularValues_nonneg A _
  have hs_anti : Antitone s := TNLean.antitone_decreasingSort (singularValues A)
  let C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * B * Vᴴ
  have hB_norm : ‖B‖ ≤ 1 := by
    have hsq : ‖B‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose]
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (posSemidef_conjTranspose_mul_self B).nonneg).mpr hB1
    nlinarith [norm_nonneg B]
  have hU' : Uᴴ ∈ unitaryGroup (Fin d) ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  have hV' : Vᴴ ∈ unitaryGroup (Fin d) ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hV
  have hC_norm : ‖C‖ ≤ 1 := by
    simpa [C, CStarRing.norm_mul_mem_unitary _ hV', CStarRing.norm_mem_unitary_mul _ hU']
      using hB_norm
  have htr_eq : (Aᴴ * B).trace = ∑ i : Fin d, (s i : ℂ) * C i i := by
    have h1 : (Aᴴ * B).trace = (diagonal (fun i ↦ (s i : ℂ)) * C).trace := by
      conv_lhs => rw [hSVD]
      rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose]
      have hdiagH : diagonal (star fun i ↦ (s i : ℂ)) = diagonal (fun i ↦ (s i : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiagH]
      calc (Vᴴ * (diagonal (fun i ↦ (s i : ℂ)) * Uᴴ) * B).trace
          = (Vᴴ * (diagonal (fun i ↦ (s i : ℂ)) * Uᴴ * B)).trace := by simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i ↦ (s i : ℂ)) * Uᴴ * B * Vᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i ↦ (s i : ℂ)) * C).trace := by simp only [C, Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let q : Fin d → ℝ := fun i ↦ ‖C i i‖
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ norm_nonneg _
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ by
    let e : EuclideanSpace ℂ (Fin d) := (EuclideanSpace.equiv (Fin d) ℂ).symm (Pi.single i (1 : ℂ))
    have he : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e, apply_ite]
    have hmul := C.l2_opNorm_mulVec e
    have hent : C i i = ((EuclideanSpace.equiv (Fin d) ℂ).symm (C *ᵥ e)).ofLp i := by
      simp [e]
    calc q i = ‖((EuclideanSpace.equiv (Fin d) ℂ).symm (C *ᵥ e)).ofLp i‖ := by rw [← hent]
      _ ≤ ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (C *ᵥ e)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖C‖ * ‖e‖ := hmul
      _ ≤ 1 := by rw [he, mul_one]; exact hC_norm
  -- Bound `∑ i, ‖C i i‖ ≤ ‖C‖₁ = ‖B‖₁ ≤ k` via phase diagonal unitary and `rank B ≤ k`.
  have hqsum : ∑ i : Fin d, q i ≤ (k : ℝ) := by
    let D : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦
      if h : C i i = 0 then (1 : ℂ) else C i i / (‖C i i‖ : ℂ)
    have hD : D ∈ unitaryGroup (Fin d) ℂ := by
      rw [mem_unitaryGroup_iff']
      ext i j
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def]
        by_cases h0 : C i i = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte, map_div₀, Complex.conj_ofReal]
          rw [div_mul_div_comm, Complex.conj_mul']
          have hne : (‖C i i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          field_simp
      · simp [hij]
    have hDtr : (Dᴴ * C).trace = ((∑ i : Fin d, q i : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [D, diagonal_conjTranspose, Matrix.diag_apply, Matrix.mul_apply, diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply,
        RCLike.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : C i i = 0
      · simp [q, h0]
      · simp only [h0, ↓reduceDIte, map_div₀, Complex.conj_ofReal, q]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        have hne : (‖C i i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        field_simp
    have hC1_eq : schattenNorm C 1 = schattenNorm B 1 :=
      schattenNorm_one_conjTranspose_mul_mul_conjTranspose hU hV B
    have hD_norm : ‖D‖ ≤ 1 := by
      rcases isEmpty_or_nonempty (Fin d) with h | h
      · rw [Subsingleton.elim D 0, norm_zero]; exact zero_le_one
      · exact (CStarRing.norm_of_mem_unitary hD).le
    have hsum_le_C1 : ∑ i : Fin d, q i ≤ schattenNorm C 1 := by
      have h1 := norm_trace_conjTranspose_mul_le_schattenNorm_one C D
      have htr_symm : ‖(Cᴴ * D).trace‖ = ‖(Dᴴ * C).trace‖ := by
        have hc : (Cᴴ * D)ᴴ = Dᴴ * C := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        rw [← Complex.norm_conj, ← RCLike.star_def, ← Matrix.trace_conjTranspose, hc]
      rw [htr_symm, hDtr, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hq0 i)] at h1
      calc ∑ i : Fin d, q i ≤ schattenNorm C 1 * ‖D‖ := h1
        _ ≤ schattenNorm C 1 * 1 := mul_le_mul_of_nonneg_left hD_norm (schattenNorm_nonneg C 1)
        _ = schattenNorm C 1 := mul_one _
    have hB1_le_k : schattenNorm B 1 ≤ (k : ℝ) := by
      rw [schattenNorm_eq_sum]
      simp only [inv_one, Real.rpow_one]
      let P := (abs_posSemidef B).isHermitian.eigenvalues
      let posB : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < P i
      have hP_le : ∀ i, P i ≤ 1 := fun i ↦ by
        have h1 : P i ≤ ‖B‖ := by
          have hnormB : ‖B‖ = ‖fun j : Fin d ↦ (P j : ℂ)‖ := by
            obtain ⟨W, hW, hBW⟩ := exists_unitary_mul_abs B
            let E : Matrix (Fin d) (Fin d) ℂ := (abs_posSemidef B).isHermitian.eigenvectorUnitary
            have hE : E ∈ unitaryGroup (Fin d) ℂ :=
              (abs_posSemidef B).isHermitian.eigenvectorUnitary.property
            have hE' : Eᴴ ∈ unitaryGroup (Fin d) ℂ := by
              simpa [star_eq_conjTranspose] using Unitary.star_mem hE
            have hspec : B = (W * E) * diagonal (fun j ↦ (P j : ℂ)) * Eᴴ := by
              rw [hBW]
              have hPs : CFC.abs B = E * diagonal (fun j ↦ (P j : ℂ)) * Eᴴ := by
                simpa [E, P, star_eq_conjTranspose] using
                  (abs_posSemidef B).isHermitian.spectral_form
              rw [hPs]; simp only [Matrix.mul_assoc]
            conv_lhs => rw [hspec]
            rw [CStarRing.norm_mul_mem_unitary _ hE',
              CStarRing.norm_mem_unitary_mul _ (Submonoid.mul_mem _ hW hE), l2_opNorm_diagonal]
          have hle := norm_le_pi_norm (fun j : Fin d ↦ (P j : ℂ)) i
          rw [← hnormB, Complex.norm_real,
            Real.norm_of_nonneg ((abs_posSemidef B).eigenvalues_nonneg i)] at hle
          exact hle
        exact h1.trans hB_norm
      have hsum_posB : ∑ i : Fin d, P i = ∑ i ∈ posB, P i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [posB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi ((abs_posSemidef B).eigenvalues_nonneg i)
      calc ∑ i : Fin d, P i = ∑ i ∈ posB, P i := hsum_posB
        _ ≤ ∑ _i ∈ posB, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hP_le i
        _ = (posB.card : ℝ) := by simp
        _ = (B.rank : ℝ) := by rw [rank_eq_card_pos_abs_eigenvalues B]
        _ ≤ (k : ℝ) := by exact_mod_cast hBrank
    exact hsum_le_C1.trans (hC1_eq.trans_le hB1_le_k)
  have htri : ‖(Aᴴ * B).trace‖ ≤ ∑ i : Fin d, q i * s i := by
    rw [htr_eq]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_nn i), mul_comm]
  refine htri.trans ?_
  rw [kyFanNorm]
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · simp only [TNLean.vectorPrefix]
    rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hs_nn i) (hq1 i)
  · set t : ℝ := s ⟨k, hk_lt⟩
    have ht_nn : 0 ≤ t := hs_nn _
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < k
    have hScard : (S.card : ℝ) = (k : ℝ) := by
      have hc : S.card = k := by
        rw [show S = Finset.univ.map ⟨fun r : Fin k ↦ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
            fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)⟩ from by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ by
            have : r.val = i.val := congrArg Fin.val hr
            exact this ▸ r.isLt⟩]
        simp
      exact_mod_cast hc
    have hdiff : (∑ i : Fin d, q i * s i) - TNLean.vectorPrefix s k =
        ∑ i ∈ S, (q i - 1) * (s i - t) + ∑ i ∈ Sᶜ, q i * (s i - t) +
          ((∑ i : Fin d, q i) - (k : ℝ)) * t := by
      have hsplit : ∑ i : Fin d, q i * (s i - t) =
          ∑ i ∈ S, q i * (s i - t) + ∑ i ∈ Sᶜ, q i * (s i - t) :=
        (Finset.sum_add_sum_compl S _).symm
      have h1 : ∑ i : Fin d, q i * (s i - t) =
          (∑ i : Fin d, q i * s i) - (∑ i : Fin d, q i) * t := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h2 : ∑ i ∈ S, (s i - t) = TNLean.vectorPrefix s k - (k : ℝ) * t := by
        simp only [TNLean.vectorPrefix, S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          hScard]
      have h3 : ∑ i ∈ S, (q i - 1) * (s i - t) =
          ∑ i ∈ S, q i * (s i - t) - ∑ i ∈ S, (s i - t) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hle1 : ∑ i ∈ S, (q i - 1) * (s i - t) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq1 i))
        (sub_nonneg.mpr (hs_anti (show i ≤ ⟨k, hk_lt⟩ from hi.le)))
    have hle2 : ∑ i ∈ Sᶜ, q i * (s i - t) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact mul_nonpos_of_nonneg_of_nonpos (hq0 i)
        (sub_nonpos.mpr (hs_anti (show (⟨k, hk_lt⟩ : Fin d) ≤ i from hi)))
    have hle3 : ((∑ i : Fin d, q i) - (k : ℝ)) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqsum) ht_nn
    linarith

/-- Attainment in Wolf Equation (8.9): `kyFanNorm A k` is the maximum of `‖tr(Aᴴ B)‖` over
contractions `B` (`Bᴴ B ≤ 1`) of rank at most `k`. -/
theorem isGreatest_norm_trace_conjTranspose_mul_kyFanNorm (A : Matrix (Fin d) (Fin d) ℂ)
    {k : ℕ} (hk : k ≤ d) :
    IsGreatest
      {r : ℝ | ∃ B : Matrix (Fin d) (Fin d) ℂ, Bᴴ * B ≤ 1 ∧ B.rank ≤ k ∧
        r = ‖(Aᴴ * B).trace‖}
      (kyFanNorm A k) := by
  constructor
  · obtain ⟨U, hU, V, hV, hSVD⟩ := exists_unitary_mul_diagonal_decreasingSort_singularValues A
    let D : Matrix (Fin d) (Fin d) ℂ := diagonal fun i : Fin d ↦ if i.val < k then (1 : ℂ) else 0
    let B : Matrix (Fin d) (Fin d) ℂ := U * D * V
    have hUU : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have hVV : Vᴴ * V = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
    have hB1 : Bᴴ * B ≤ 1 := by
      rw [Matrix.le_iff]
      have hD_le : (1 - Dᴴ * D).PosSemidef := by
        have heq : 1 - Dᴴ * D = diagonal fun i : Fin d ↦ if i.val < k then (0 : ℂ) else 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; by_cases hik : i.val < k <;> simp [D, diagonal_conjTranspose, hik]
          · simp [D, diagonal_conjTranspose, hij]
        rw [heq]
        exact PosSemidef.diagonal fun i ↦ by
          change (0 : ℂ) ≤ if i.val < k then 0 else 1
          split_ifs <;> simp
      have h1B : 1 - Bᴴ * B = Vᴴ * (1 - Dᴴ * D) * V := by
        have hBB : Bᴴ * B = Vᴴ * (Dᴴ * D) * V := by
          simp only [B, conjTranspose_mul]
          calc Vᴴ * (Dᴴ * Uᴴ) * (U * D * V)
              = Vᴴ * Dᴴ * (Uᴴ * U) * D * V := by simp only [Matrix.mul_assoc]
            _ = Vᴴ * (Dᴴ * D) * V := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVV, hBB]
      rw [h1B]
      exact hD_le.conjTranspose_mul_mul_same V
    have hBrank : B.rank ≤ k := by
      have hDrank : D.rank = k := by
        rw [Matrix.rank_diagonal]
        have hfilt : (Finset.univ.filter fun i : Fin d ↦ (if i.val < k then (1 : ℂ) else 0) ≠ 0) =
            Finset.univ.filter fun i : Fin d ↦ i.val < k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        have hcard : Fintype.card {i : Fin d // (if i.val < k then (1 : ℂ) else 0) ≠ 0} =
            (Finset.univ.filter fun i : Fin d ↦ i.val < k).card := by
          rw [Fintype.card_subtype, hfilt]
        rw [hcard]
        rw [show Finset.univ.filter (fun i : Fin d ↦ i.val < k) =
            Finset.univ.map ⟨fun r : Fin k ↦ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
              fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)⟩ from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ by
            have : r.val = i.val := congrArg Fin.val hr
            exact this ▸ r.isLt⟩]
        simp
      calc B.rank ≤ (U * D).rank := Matrix.rank_mul_le_left (U * D) V
        _ ≤ D.rank := Matrix.rank_mul_le_right U D
        _ = k := hDrank
    have htr : (Aᴴ * B).trace = (kyFanNorm A k : ℂ) := by
      conv_lhs => rw [hSVD]
      simp only [B, conjTranspose_mul, diagonal_conjTranspose]
      have hdiagH : diagonal (star fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) =
          diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiagH]
      have hmul :
          Vᴴ * (diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) * Uᴴ) *
              (U * D * V) =
            Vᴴ * (diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) * D) * V := by
        calc Vᴴ * (diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) * Uᴴ) *
                (U * D * V)
            = Vᴴ * diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) *
                (Uᴴ * U) * D * V := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (diagonal (fun i ↦ (TNLean.decreasingSort (singularValues A) i : ℂ)) * D) *
                V := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmul, Matrix.trace_mul_cycle, show V * Vᴴ = 1 from by
        simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV, Matrix.one_mul,
        Matrix.trace]
      simp only [D, diagonal_mul_diagonal, Matrix.diag_apply, diagonal_apply_eq, kyFanNorm,
        TNLean.vectorPrefix, Complex.ofReal_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    refine ⟨B, hB1, hBrank, ?_⟩
    rw [htr, Complex.norm_real, Real.norm_of_nonneg]
    rw [kyFanNorm, TNLean.vectorPrefix]
    exact Finset.sum_nonneg fun i _ ↦ singularValues_nonneg A _
  · rintro r ⟨B, hB1, hBrank, rfl⟩
    exact norm_trace_conjTranspose_mul_le_kyFanNorm A B hk hB1 hBrank

/-- **Wolf Equation (8.9), Ky Fan variational characterization:** for `A ∈ M_d(ℂ)` and `k ≤ d`,
`‖A‖_(k) = sSup {‖tr(Aᴴ B)‖ | Bᴴ B ≤ 1 ∧ B.rank ≤ k}`. -/
theorem kyFanNorm_eq_sSup_norm_trace_conjTranspose_mul (A : Matrix (Fin d) (Fin d) ℂ)
    {k : ℕ} (hk : k ≤ d) :
    kyFanNorm A k =
      sSup {r : ℝ | ∃ B : Matrix (Fin d) (Fin d) ℂ, Bᴴ * B ≤ 1 ∧ B.rank ≤ k ∧
        r = ‖(Aᴴ * B).trace‖} :=
  (isGreatest_norm_trace_conjTranspose_mul_kyFanNorm A hk).csSup_eq.symm

end Matrix
