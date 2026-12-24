/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySpan
public import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
public import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.TraceFormDuality
import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim

/-!
# Sylvester-inertia Kraus-rank ceiling and sharp confusability-span bounds

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves two families of sharp
bounds linking \(r = \operatorname{krausRank}(K) = \dim_{\mathbb{C}} S_1(K)\) and
\(W = S(K)^\perp\):

1. **Sylvester-inertia Kraus-rank ceiling:** for any Hermitian \(H \in S(K)^\perp\) with \(p\)
   positive and \(q\) negative eigenvalues, \(\operatorname{krausRank}(K) \le D(D - \max(p, q))\).
   Hence \(S(K) \neq M_D(\mathbb{C}) \implies \operatorname{krausRank}(K) \le D(D - 2)\), and
   \(\operatorname{krausRank}(K) > D(D - 2) \implies S(K) = M_D(\mathbb{C})\) and
   \(C_0(E_K) = 0\).
2. **Right-multiplication kernel, adjoint-kernel refinement, sharp \(D = 4, 5\), and
   \(r \ge 2D + 3\):**
   * For any \(Z \in W\) of rank \(k\), \(\dim_{\mathbb{C}}\{B \in S_1(K) : B Z = 0\} \ge
     r - (D - 1)(k - 1)\). When \(k = 3\), \(r \ge 2D - 1\) yields a nonzero \(B \in S_1(K)\) with
     \(B Z = 0\) and \(\operatorname{rank}(B) \le D - 3\); when \(r \ge 2D + 3\), it yields
     \(\operatorname{rank}(B) \le D - 4\).
   * For any \(B \in S_1(K)\) of rank \(b\), restricting \(Z \mapsto B Z\) to
     \(K_B^\dagger = \{Z \in W : Z B^\dagger = 0\}\) gives
     \(\dim_{\mathbb{C}} W \le (b - 1)(D - 1) + \min\bigl((D - b - 2)(D - 2),\;
     (b - 1)(D - b - 1) + \mathbf{1}_{4 \le D - b}(D - b - 2)^2\bigr)\).
   * At \(D = 4\), every nonzero \(Z \in W\) has rank \(4\), forcing
     \(\dim_{\mathbb{C}} W \le 1\).
   * At \(D = 5\), splitting on rank-three elements in \(W\) gives
     \(\dim_{\mathbb{C}} W \le 6\).
   * When \(D \ge 4\) and \(r \ge 2D + 3\), \(\dim_{\mathbb{C}} W \le (D - 2)^2 - 3\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.krausRank_le_mul_sub_max_inertia_of_isHermitian_orth`,
  `Kraus.krausRank_le_mul_sub_two_of_confusabilitySpan_ne_top`,
  `Kraus.confusabilitySpan_eq_top_of_mul_sub_two_lt_krausRank`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_mul_sub_two_lt_krausRank`: Sylvester-inertia ceiling
  and full-span / capacity-vanishing corollaries.
* `Kraus.finrank_ker_mulRight_wordSpan_one_ge`,
  `Kraus.exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three`,
  `Kraus.exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three`:
  right-multiplication kernel bound and rank-three annihilator extraction.
* `Kraus.finrank_projSupportedSubmodule_eq_zero_of_rank_le_three`: supported slices of rank at
  most three vanish.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_adjoint_kernel`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice`: adjoint-kernel
  refinement, without and with the dimension of the supported slice.
* `Kraus.rank_eq_four_of_mem_orthogonal_confusabilitySpan_of_eq_four`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_one_of_le_four`: sharp \(D = 4\) bounds.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_six_of_le_five`: sharpened \(D = 5\) bounds.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_three_of_krausRank_ge`:
  high-Kraus-rank (\(r \ge 2D + 3\)) codimension sharpening.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Theorem A: Sylvester-inertia Kraus-rank ceiling -/

/-- **Sylvester-inertia Kraus-rank ceiling (all dimensions, without trace preservation).**
For any finite Kraus family \(K\) on \(M_D(\mathbb{C})\) and any Hermitian matrix
\(H \in S(K)^\perp\) having \(p\) strictly positive and \(q\) strictly negative eigenvalues,
\(\operatorname{krausRank}(K) \le D(D - \max(p, q))\); here \(p\) and \(q\) are the ranks of the
positive and negative parts \(H^\pm\). Indeed, if \(A \in S_1(K)\) vanishes on
\((\operatorname{ran} H^+)^\perp\), then \(A H^- = 0\), hence \(A H^+ = 0\) and \(A = 0\). -/
theorem krausRank_le_mul_sub_max_inertia_of_isHermitian_orth
    {ι : Type*} (K : ι → Mat) {H : Mat} (hH : H.IsHermitian)
    (hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0) :
    krausRank K ≤ D * (D - max H⁺.rank H⁻.rank) := by
  have key {S T : Mat} (hS : S.IsHermitian) (hST : S * T = 0)
      (h : ∀ A ∈ wordSpan K 1, A * S = 0 → A * T = 0) : krausRank K ≤ D * (D - T.rank) := by
    obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range T.mulVecLin)
    have hPS : P * S = 0 := by
      simpa [conjTranspose_mul, hPh, hS.eq] using
        congrArg conjTranspose ((mul_eq_zero_iff_of_range_eq hPrange S).2 hST)
    have h₁ := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ (1 - P))
    have h₂ := finrank_map_mulRight_le (wordSpan K 1) (1 - P)
    have h₃ : wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ (1 - P)) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun A ⟨hA, hA0⟩ ↦ by
        have hAP : A = A * P := sub_eq_zero.1 <| by
          rw [← hA0.out]; exact (mul_one_sub A P).symm
        rw [hAP, mul_eq_zero_iff_of_range_eq hPrange]
        exact h A hA (by rw [hAP, Matrix.mul_assoc, hPS, Matrix.mul_zero])
    rw [h₃, finrank_bot, add_zero] at h₁
    rw [rank_one_sub_idem hPidem, hPrank, finrank_range_mulVecLin, h₁] at h₂
    exact h₂
  rcases max_choice H⁺.rank H⁻.rank with h | h <;> rw [h]
  · exact key (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)).isHermitian
      (CFC.negPart_mul_posPart H)
      fun A hA ↦ (mul_posPart_eq_zero_iff_mul_negPart_eq_zero K hH hHorth hA).2
  · exact key (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)).isHermitian
      (CFC.posPart_mul_negPart H)
      fun A hA ↦ (mul_posPart_eq_zero_iff_mul_negPart_eq_zero K hH hHorth hA).1

/-- **Kraus-rank ceiling for non-full confusability span (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(S(K) \neq M_D(\mathbb{C})\), then \(\operatorname{krausRank}(K) \le D(D - 2)\). -/
theorem krausRank_le_mul_sub_two_of_confusabilitySpan_ne_top {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (hne : confusabilitySpan K ≠ ⊤) :
    krausRank K ≤ D * (D - 2) := by
  obtain ⟨Z, hZmem, hZne⟩ : ∃ Z : Mat,
      Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ∧ Z ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    refine Matrix.eq_top_of_trace_separating fun Z hZ ↦ hall Z ?_
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro X hX; rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact hZ X hX
  obtain ⟨H, hHmem, hHH, hHne⟩ :=
    exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan K hZmem hZne
  have hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mp hHmem
  exact (krausRank_le_mul_sub_max_inertia_of_isHermitian_orth K hHH hHorth).trans
    (Nat.mul_le_mul_left D (Nat.sub_le_sub_left
      ((two_le_rank_posPart_negPart K hPI hHH hHne hHorth).1.trans (le_max_left _ _)) D))

/-- **Full confusability span above the Kraus-rank threshold \(D(D - 2)\) (all dimensions, without
trace preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(\operatorname{krausRank}(K) > D(D - 2)\), then \(S(K) = M_D(\mathbb{C})\). -/
theorem confusabilitySpan_eq_top_of_mul_sub_two_lt_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hr : D * (D - 2) < krausRank K) :
    confusabilitySpan K = ⊤ := by
  by_contra hne
  have hle := krausRank_le_mul_sub_two_of_confusabilitySpan_ne_top K hPI hne
  omega

/-- **Regularized zero-error vanishing above Kraus rank \(D(D - 2)\) (all dimensions, without
trace preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(\operatorname{krausRank}(K) > D(D - 2)\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_mul_sub_two_lt_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hr : D * (D - 2) < krausRank K) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) :=
  not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top K
    (confusabilitySpan_eq_top_of_mul_sub_two_lt_krausRank K hPI hr)

/-! ### Theorem B: Right-multiplication kernel, adjoint-kernel bound, and sharp \(D = 4, 5\) -/

/-- **Right-multiplication kernel bound in \(S_1(K)\) (all dimensions, without trace
preservation).** For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(Z \in S(K)^\perp\), the matrices \(B \in S_1(K)\) with \(B Z = 0\) form a space of dimension at
least \(\operatorname{krausRank}(K) - (D - 1)(\operatorname{rank}(Z) - 1)\). -/
theorem finrank_ker_mulRight_wordSpan_one_ge {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    krausRank K - (D - 1) * (Z.rank - 1) ≤
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z) : Submodule ℂ Mat) := by
  have hrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ Z)
  have hran := finrank_map_mulRight_wordSpan_one_le K hPI hZ
  change _ = krausRank K at hrn
  omega

/-- **Rank-three right-annihilator extraction in \(S_1(K)\) (without trace preservation).**
For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), every matrix
\(Z \in S(K)^\perp\) of rank \(3\) is left-annihilated by a nonzero \(B \in S_1(K)\) of rank
at most \(D - 3\). -/
theorem exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hZ3 : Z.rank = 3) :
    ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B * Z = 0 ∧ B.rank ≤ D - 3 := by
  have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
  have hD3 : 3 ≤ D := hZ3 ▸ Matrix.rank_le_height Z
  have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ
  rw [hZ3] at hker
  obtain ⟨B, ⟨hB, hBZ⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z))
    fun h0 ↦ by rw [h0, finrank_bot] at hker; omega
  have hsum := rank_add_rank_le_card_of_mul_eq_zero (show B * Z = 0 from hBZ)
  rw [Fintype.card_fin] at hsum
  exact ⟨B, hB, hBne, hBZ, by omega⟩

/-- **High-Kraus-rank (\(r \ge 2D + 3\)) rank-three right-annihilator extraction (without trace
preservation).** If \(E_K\) is positivity-improving with \(\operatorname{krausRank}(K) \ge 2D + 3\)
and \(Z \in S(K)^\perp\) has rank \(3\), then some nonzero \(B \in S_1(K)\) satisfies
\(B Z = 0\) and \(\operatorname{rank}(B) \le D - 4\). -/
theorem exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hr : 2 * D + 3 ≤ krausRank K) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hZ3 : Z.rank = 3) :
    ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B * Z = 0 ∧ B.rank ≤ D - 4 := by
  have hD4 : 4 ≤ D := by
    by_contra hlt
    have htop := confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three (by omega) K hPI
    have hZ0 : Z = 0 := (Matrix.trace_mul_right_eq_zero_iff Z).mp fun X ↦ by
      rw [Matrix.trace_mul_comm]
      exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ X (htop ▸ Submodule.mem_top)
    rw [hZ0, Matrix.rank_zero] at hZ3; omega
  have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ
  obtain ⟨Q, hQh, hQidem, -, hQrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker Zᴴ.mulVecLin)
  have hQrank := rank_add_rank_of_range_eq_ker hQrange
  rw [Matrix.rank_conjTranspose, hZ3] at hQrank
  by_contra hall; push Not at hall
  have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := Q) (t := D - 4)
    (U := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z))
    (fun B hB ↦ ⟨B, by
      have h := proj_mul_eq_self_of_range_eq_ker hQidem hQrange (Z := Bᴴ) <| by
        rw [← Matrix.conjTranspose_mul, show B * Z = 0 from hB.2, Matrix.conjTranspose_zero]
      simpa [rectTwoSidedMul, Matrix.conjTranspose_mul, hQh] using congrArg conjTranspose h⟩)
    fun B hB hne ↦ hall B hB.1 hne hB.2
  rw [rank_one_mat, show D - (D - 4) = 4 by omega, show Q.rank - (D - 4) = 1 by omega] at hle
  rw [hZ3] at hker
  omega

/-- **Vanishing of rank-at-most-three Hermitian projection slices (without trace preservation).**
For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any Hermitian matrix
\(P \in M_D(\mathbb{C})\) of rank at most \(3\), the \(P\)-supported slice of \(S(K)^\perp\) is
trivial. -/
theorem finrank_projSupportedSubmodule_eq_zero_of_rank_le_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat} (hPh : Pᴴ = P) (hP3 : P.rank ≤ 3) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) = 0 := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  let WP := projSupportedSubmodule W P
  have hbot : WP = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro Z hZ; by_contra hZne
    have hWP_adj : ∀ X ∈ WP, Xᴴ ∈ WP := fun X hX ↦
      ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hX.1,
        by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hX.2.2,
        by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hX.2.1⟩
    obtain ⟨H, hHWP, hHH, hHne⟩ := Matrix.exists_isHermitian_mem_ne_zero hWP_adj hZ hZne
    have hH4 :=
      four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
        K hPI hHH hHne ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHWP.1)
    have hHle : H.rank ≤ P.rank := by
      rw [← hHWP.2.1]; exact Matrix.rank_mul_le_left P H
    omega
  change Module.finrank ℂ WP = 0; rw [hbot, finrank_bot]

/-- Let the space \(W\) be closed under adjoints and let \(P\) be the orthogonal projection onto
\(\ker B\). Left multiplication by \(B\) on the adjoints of the matrices \(Z \in W\) with
\(B Z = 0\) has its kernel in the \(P\)-supported slice \(W_P\). -/
lemma finrank_inf_ker_mulLeft_le_add_projSlice {W : Submodule ℂ Mat} (hW : ∀ Z ∈ W, Zᴴ ∈ W)
    {B P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤
      Module.finrank ℂ ((W ⊓ LinearMap.range (rectTwoSidedMul (1 : Mat) Pᴴ)).map
        (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ (projSupportedSubmodule W P) := by
  rw [← finrank_inf_ker_mulRight_conjTranspose hW,
    ← finrank_map_add_inf_ker (W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ))
      (LinearMap.mulLeft ℂ B)]
  have hZP : ∀ Z ∈ W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ), Z * P = Z := fun Z hZ ↦
    mul_proj_eq_self_of_range_eq_ker hPh hPidem hPrange hZ.2
  refine Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono fun Z hZ ↦ ⟨hZ.1, Z, ?_⟩))
    (Submodule.finrank_mono fun Z hZ ↦
      ⟨hZ.1.1, proj_mul_eq_self_of_range_eq_ker hPidem hPrange hZ.2, hZP Z hZ.1⟩)
  change 1 * Z * Pᴴ = Z
  rw [Matrix.one_mul, hPh, hZP Z hZ]

/-- **Adjoint-kernel bound.** Let \(B \in S_1(K)\) and let \(P\) be the orthogonal projection onto
\(\ker B\). Left multiplication by \(B\) on the adjoints of the matrices \(Z \in S(K)^\perp\) with
\(B Z = 0\) has its kernel in the \(P\)-supported slice \(W_P\), so that space has dimension at most
\((\operatorname{rank}(B) - 1)(D - \operatorname{rank}(B) - 1) + \dim_{\mathbb{C}} W_P\). -/
lemma finrank_orth_inf_ker_mulLeft_le_add_projSlice {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤
      (B.rank - 1) * (D - B.rank - 1) + Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) := by
  have hPrank := rank_add_rank_of_range_eq_ker hPrange
  have hran := finrank_map_mulLeft_orth_inf_range_le K hPI (1 : Mat) P hB
  rw [Matrix.mul_one, show P.rank = D - B.rank by omega] at hran
  exact (finrank_inf_ker_mulLeft_le_add_projSlice
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K) hPh hPidem hPrange).trans
      (Nat.add_le_add_right hran _)

/-- **Adjoint-kernel refinement of the low-rank Kraus element bound (all dimensions, without trace
preservation).** For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(B \in S_1(K)\) with \(b = \operatorname{rank}(B)\),
\(\dim_{\mathbb{C}} S(K)^\perp \le (b - 1)(D - 1) + \min\bigl((D - b - 2)(D - 2),\;
(b - 1)(D - b - 1) + \mathbf{1}_{4 \le D - b}(D - b - 2)^2\bigr)\). -/
theorem finrank_orthogonal_confusabilitySpan_le_adjoint_kernel {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (B.rank - 1) * (D - 1) +
        min ((D - B.rank - 2) * (D - 2))
          ((B.rank - 1) * (D - B.rank - 1) +
            if 4 ≤ D - B.rank then (D - B.rank - 2) ^ 2 else 0) := by
  obtain ⟨P, hPh, hPidem, -, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hPrank := rank_add_rank_of_range_eq_ker hPrange
  have hrn := finrank_map_add_inf_ker
    ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) (LinearMap.mulLeft ℂ B)
  have hran := finrank_map_mulLeft_orth_le K hPI hB
  have hker := finrank_orth_inf_ker_mulLeft_le K hPI B
  have hker' := finrank_orth_inf_ker_mulLeft_le_add_projSlice K hPI hB hPh hPidem hPrange
  have hslice : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤
        if 4 ≤ D - B.rank then (D - B.rank - 2) ^ 2 else 0 := by
    split_ifs with h4
    · have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 2)
        (U := projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P)
        (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩) fun Z hZ hne ↦ by
          have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1)
          omega
      rwa [show P.rank = D - B.rank by omega, ← sq] at h
    · exact (finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh (by omega)).le
  have hmin := le_min hker (hker'.trans (Nat.add_le_add_left hslice _))
  omega

/-- **Slice-refined adjoint-kernel bound (all dimensions, without trace preservation).**
Replaces \((D - b - 2)^2\) in `finrank_orthogonal_confusabilitySpan_le_adjoint_kernel` by the
exact supported slice \(\dim_{\mathbb{C}} W_P\) of the orthogonal projection \(P\) onto
\(\ker B\). -/
theorem finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (B.rank - 1) * (D - 1) + (B.rank - 1) * (D - B.rank - 1) +
        Module.finrank ℂ (projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) := by
  have hrn := finrank_map_add_inf_ker
    ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) (LinearMap.mulLeft ℂ B)
  have hran := finrank_map_mulLeft_orth_le K hPI hB
  have hker := finrank_orth_inf_ker_mulLeft_le_add_projSlice K hPI hB hPh hPidem hPrange
  omega

/-- **No rank-three element in \(S(K)^\perp\) at \(D = 4\) (without trace preservation).**
For every positivity-improving finite Kraus family \(K\) on \(M_4(\mathbb{C})\), every nonzero
matrix \(Z \in S(K)^\perp\) is invertible (\(\operatorname{rank}(Z) = 4\)). -/
theorem rank_eq_four_of_mem_orthogonal_confusabilitySpan_of_eq_four
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K))
    (hZne : Z ≠ 0) :
    Z.rank = 4 := by
  have hge3 : 3 ≤ Z.rank := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
  have hle4 : Z.rank ≤ 4 := Matrix.rank_le_height Z
  by_contra hne4
  have hZ3 : Z.rank = 3 := by omega
  obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ hZ3
  have hB1 : B.rank = 1 := by
    have := one_le_rank_of_ne_zero hBne; omega
  have hWle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel K hPI hB
  rw [hB1] at hWle
  have hW0 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K)) = 0 := by
    simpa using hWle
  have hWbot : (Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K) = ⊥ :=
    Submodule.finrank_eq_zero.mp hW0
  exact hZne (by rwa [hWbot, Submodule.mem_bot] at hZ)

/-- **Exact sharp codimension ceiling for \(D \le 4\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 4\)
satisfies \(\dim_{\mathbb{C}} S(K)^\perp \le 1\). -/
theorem finrank_orthogonal_confusabilitySpan_le_one_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 1 := by
  by_cases hD3 : D ≤ 3
  · have htop := confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three hD3 K hPI
    have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
    have hfin : Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
      rw [htop, finrank_top, Module.finrank_matrix]; simp [sq]
    omega
  · have hD4 : D = 4 := by omega
    subst hD4
    have h := finrank_le_mul_sub_of_forall_rank_gt (m := 4) (n := 4) (r := 3)
      ((Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K))
      fun Z hZ hZne ↦ by
        rw [rank_eq_four_of_mem_orthogonal_confusabilitySpan_of_eq_four K hPI hZ hZne]
        omega
    simpa using h

private lemma finrank_orth_le_sub_three_sq_of_no_rank_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno3 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z.rank ≠ 3) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 3) * (D - 3) :=
  finrank_le_mul_sub_of_forall_rank_gt (m := D) (n := D) (r := 3) _ fun Z hZ hZne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
    have hne3 := hno3 Z hZ; omega

/-- **Sharpened codimension ceiling for \(D \le 5\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 5\)
satisfies \(\dim_{\mathbb{C}} S(K)^\perp \le 6\). -/
theorem finrank_orthogonal_confusabilitySpan_le_six_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 6 := by
  by_cases hD4 : D ≤ 4
  · exact (finrank_orthogonal_confusabilitySpan_le_one_of_le_four hD4 K hPI).trans (by omega)
  · have hD5 : D = 5 := by omega
    subst hD5
    by_cases hex3 : ∃ Z ∈ (Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K),
        Z.rank = 3
    · obtain ⟨Z, hZ, hZ3⟩ := hex3
      obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
        exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ hZ3
      have hBpos := one_le_rank_of_ne_zero hBne
      have hWle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel K hPI hB
      rcases (show B.rank = 1 ∨ B.rank = 2 by omega) with hB1 | hB2
      · rw [hB1] at hWle; norm_num at hWle; omega
      · rw [hB2] at hWle; norm_num at hWle; omega
    · push Not at hex3
      exact (finrank_orth_le_sub_three_sq_of_no_rank_three K hPI hex3).trans (by norm_num)

/-- **High-Kraus-rank (\(r \ge 2D + 3\)) codimension sharpening (without trace preservation).**
For \(D \ge 4\) and any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with
\(\operatorname{krausRank}(K) \ge 2D + 3\),
\(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 - 3\). -/
theorem finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_three_of_krausRank_ge
    (hD : 4 ≤ D) {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 2 * D + 3 ≤ krausRank K) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 2) ^ 2 - 3 := by
  have hsq : 3 ≤ (D - 2) ^ 2 := by
    have : 2 ^ 2 ≤ (D - 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  by_cases hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), Z.rank = 3
  · obtain ⟨Z, hZ, hZ3⟩ := hex3
    obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
      exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three K hPI hr hZ hZ3
    have hBpos := one_le_rank_of_ne_zero hBne
    have hWle := finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one K hPI hB
    have halg : (B.rank - 1) * (D - 1) + (D - B.rank - 2) * (D - 2) ≤ (D - 2) ^ 2 - 3 := by
      rw [Nat.sub_sub]
      zify [hBpos, show 1 ≤ D by omega, show B.rank + 2 ≤ D by omega,
        show 2 ≤ D by omega, hsq]
      have hB4 : (B.rank : ℤ) + 4 ≤ (D : ℤ) := by omega
      linarith
    exact hWle.trans halg
  · push Not at hex3
    have h := finrank_orth_le_sub_three_sq_of_no_rank_three K hPI hex3
    have halg : (D - 3) * (D - 3) ≤ (D - 2) ^ 2 - 3 := by
      zify [show 3 ≤ D by omega, show 2 ≤ D by omega, hsq]; linarith
    exact h.trans halg

end Kraus

end
