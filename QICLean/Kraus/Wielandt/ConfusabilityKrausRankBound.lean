/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySpan
public import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Analysis.FunctionalCalculus.SimultaneousCongruence

/-!
# Kraus-span rank-nullity bound on confusability spans and zero-error vanishing

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves a universal Kraus-rank
lower bound and couples it with the sharp determinantal rank-avoiding bound via rank-nullity for
left multiplication by a low-rank Kraus operator:

1. **Universal Kraus-rank lower bound without trace preservation:** the bound
   \(\dim_{\mathbb{C}} S_1(K) X \ge D + \operatorname{rank}(X) - 1\) at \(X = 1\) is
   \(\operatorname{krausRank}(K) \ge 2D - 1\).
2. **Low-rank Kraus element bound and universal confusability-span sharpening:** every
   \(B \in S_1(K)\) maps \(S(K)^\perp\) into
   \(\operatorname{span}_{\mathbb{C}}\{K_i^\dagger\}^\perp\), whose nonzero elements have rank at
   least two, so rank-nullity for \(Z \mapsto B Z\) on \(S(K)^\perp\) gives
   \(\dim_{\mathbb{C}} S(K)^\perp \le (\operatorname{rank}(B) - 1)(D - 1) +
   (D - \operatorname{rank}(B) - 2)(D - 2)\). For \(D \ge 3\), the Kraus-rank bound produces a
   nonzero \(B \in S_1(K)\) with \(\operatorname{rank}(B) \le D - \lfloor\sqrt{2D - 2}\rfloor\),
   strengthening \((D - 2)^2\) to
   \(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\) and
   \(\dim_{\mathbb{C}} S(K) \ge 4D - 5 + \lfloor\sqrt{2D - 2}\rfloor\).
3. **Unconditional \(D \le 3\), \(D \le 5\), and two-shot \(D \le 7\) consequences:**
   * \(S(K) = M_D(\mathbb{C})\) for \(D \le 3\) without assuming trace preservation;
   * \(\dim_{\mathbb{C}} S(K)^\perp \le 8\) for \(D \le 5\), closing all \(k\)-shot and
     regularized zero-error vanishing unconditionally for \(D \le 5\) without trace preservation
     and upgrading the unconditional regularized zero-error dichotomy at the exact index \(q(E)\)
     to all \(1 \le D \le 5\);
   * \(\dim_{\mathbb{C}} S(K)^\perp \le 23\) for \(D \le 7\), closing two-shot zero-error
     vanishing unconditionally for \(D \le 7\) without trace preservation.

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_isTracePreserving_same_zeroError_of_isPositivityImproving`: a
  positivity-improving family is gauge equivalent to a trace-preserving one with the same Kraus
  rank, confusability-span dimension and zero-error transmission.
* `Kraus.two_mul_sub_one_le_krausRank_of_isPositivityImproving`: universal bound
  \(\operatorname{krausRank}(K) \ge 2D - 1\) without trace preservation.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one`: rank-nullity upper bound
  from any \(B \in S_1(K)\); `Kraus.finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one` and
  `Kraus.finrank_projSupportedSubmodule_le_of_mem_wordSpan_one` are the corresponding bounds for
  \(S(K)^\perp \cap \{X C Y^\dagger\}\) and for the \(P\)-supported slice
  `Kraus.projSupportedSubmodule`.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt`: the universal bound
  \(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\) for
  \(D \ge 3\).
* `Kraus.confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three`: full confusability span
  for \(D \le 3\) without trace preservation.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_eight_of_le_five`,
  `Kraus.not_hasKShotZeroErrorBit_of_le_five`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five`,
  `Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_five`: unconditional all-shot
  vanishing and regularized dichotomy at \(q(E)\) for \(D \le 5\).
* `Kraus.finrank_orthogonal_confusabilitySpan_le_twentyThree_of_le_seven`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_le_seven`: unconditional two-shot vanishing for
  \(D \le 7\).

## References

* H. Flanders, *On spaces of linear transformations with bounded rank*, J. London Math. Soc.
  37 (1962), 10--16.
* R. Westwick, *Spaces of matrices of fixed rank*, Linear and Multilinear Algebra 20 (1987),
  171--174.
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

/-! ### Universal Kraus-rank lower bound without trace preservation -/

/-- **Universal Kraus-rank lower bound for positivity-improving maps (without trace preservation).**
For any finite Kraus family \(K\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is positivity-improving,
the Kraus rank satisfies \(\operatorname{krausRank}(K) \ge 2D - 1\). -/
theorem two_mul_sub_one_le_krausRank_of_isPositivityImproving {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    2 * D - 1 ≤ krausRank K := by
  by_cases hD : D = 0
  · simp [hD]
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hD)
  have h := add_rank_le_finrank_map_mulRight_wordSpan_one K hPI (one_ne_zero (α := Mat))
  rw [LinearMap.mulRight_one, Submodule.map_id, rank_one_mat] at h
  change _ ≤ krausRank K + 1 at h
  omega

/-- A positivity-improving power requires at least `2D-1` words, counted
using only linearly independent letters. No trace preservation is required. -/
theorem two_mul_sub_one_le_krausRank_pow_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (h : IsPositivityImproving (mapLM K ^ n)) : 2 * D - 1 ≤ krausRank K ^ n := by
  rw [← transferMap_block] at h
  have hdim := two_mul_sub_one_le_krausRank_of_isPositivityImproving (block K n) h
  rw [krausRank, wordSpan_block_one] at hdim
  exact hdim.trans (wordSpan_finrank_le_krausRank_pow K n)

/-- A logarithmic lower bound on the first positivity-improving power.
An admissible power is required since the index of the empty set is zero. -/
theorem clog_le_positivityImprovingIndex {ι : Type*} [Fintype ι] (K : ι → Mat)
    (h : ∃ q : ℕ, IsPositivityImproving (mapLM K ^ q)) :
    Nat.clog (krausRank K) (2 * D - 1) ≤ positivityImprovingIndex (mapLM K) :=
  Nat.clog_le_of_le_pow (two_mul_sub_one_le_krausRank_pow_of_isPositivityImproving K
    (isPositivityImproving_pow_positivityImprovingIndex h))

/-! ### Low-rank Kraus element bound and universal confusability-span sharpening -/

/-- Left multiplication by \(B \in S_1(K)\) maps the slice
\(S(K)^\perp \cap \operatorname{ran}(C \mapsto X C Y^\dagger)\) onto a space of dimension at most
\((\operatorname{rank}(B X) - 1)(\operatorname{rank}(Y) - 1)\). -/
lemma finrank_map_mulLeft_orth_inf_range_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ)).map (LinearMap.mulLeft ℂ B)) ≤
      ((B * X).rank - 1) * (Y.rank - 1) := by
  have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B * X) (B := Yᴴ) (t := 1)
    (U := ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ)).map (LinearMap.mulLeft ℂ B))
    (by
      rintro _ ⟨_, ⟨_, C, rfl⟩, rfl⟩
      exact ⟨C, by simp [rectTwoSidedMul, Matrix.mul_assoc]⟩)
    (by
      rintro _ ⟨Z, hZ, rfl⟩ hne
      exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI (mul_mem_orth_conjKrausSpan K hB hZ.1) hne)
  rwa [Matrix.rank_conjTranspose] at h

/-- The matrices \(Z\) of the slice
\(S(K)^\perp \cap \operatorname{ran}(C \mapsto X C Y^\dagger)\) with \(B Z = 0\) form a space of
dimension at most
\((\operatorname{rank}(X) - \operatorname{rank}(B X) - 2)(\operatorname{rank}(Y) - 2)\). -/
lemma finrank_orth_inf_range_inf_ker_mulLeft_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) (B : Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ) ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) :
          Submodule ℂ Mat) ≤
      (X.rank - (B * X).rank - 2) * (Y.rank - 2) := by
  obtain ⟨P, _, hPidem, hPrank, hPrange⟩ := exists_orthProj_onto_submodule
    (LinearMap.range X.mulVecLin ⊓ LinearMap.ker B.mulVecLin)
  have hdim := rank_mul_add_finrank_range_inf_ker B X
  have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := Yᴴ) (t := 2)
    (U := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B))
    (by
      rintro _ ⟨⟨_, C, rfl⟩, hBZ⟩
      refine ⟨X * C, ?_⟩
      change P * (X * C) * Yᴴ = X * C * Yᴴ
      rw [Matrix.mul_assoc P]
      refine proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ ?_
      rw [hPrange]
      refine ⟨⟨(C * Yᴴ).col j, ?_⟩, ?_⟩
      · rw [Matrix.mulVecLin_apply, Matrix.mul_assoc]
        rfl
      · exact congrArg (fun M : Mat ↦ M.col j) (show B * (X * C * Yᴴ) = 0 from hBZ))
    (fun M hM hne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hM.1.1)
      omega)
  rwa [hPrank, Matrix.rank_conjTranspose, show Module.finrank ℂ
    (LinearMap.range X.mulVecLin ⊓ LinearMap.ker B.mulVecLin : Submodule ℂ (Fin D → ℂ)) =
      X.rank - (B * X).rank by omega] at h

/-- **Rectangular asymmetric two-sided slice bound (left form, without trace preservation).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), any rectangular
matrices \(X, Y \in M_{D \times N}(\mathbb{C})\), and any \(B \in S_1(K)\),
\(\dim_{\mathbb{C}}(S(K)^\perp \cap \operatorname{ran}(C \mapsto X C Y^\dagger)) \le
(\operatorname{rank}(B X) - 1)(\operatorname{rank}(Y) - 1) +
(\operatorname{rank}(X) - \operatorname{rank}(B X) - 2)(\operatorname{rank}(Y) - 2)\). -/
theorem finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      ((B * X).rank - 1) * (Y.rank - 1) + (X.rank - (B * X).rank - 2) * (Y.rank - 2) := by
  have h₀ := finrank_map_add_inf_ker ((Matrix.traceBilinForm (Fin D)).orthogonal
    (confusabilitySpan K) ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ)) (LinearMap.mulLeft ℂ B)
  have h₁ := finrank_map_mulLeft_orth_inf_range_le K hPI X Y hB
  have h₂ := finrank_orth_inf_range_inf_ker_mulLeft_le K hPI X Y B
  omega

private lemma range_rectTwoSidedMul_one :
    LinearMap.range (rectTwoSidedMul (1 : Mat) (1 : Mat)ᴴ) = ⊤ :=
  LinearMap.range_eq_top.mpr fun C ↦ ⟨C, by simp [rectTwoSidedMul]⟩

/-- For \(B \in S_1(K)\), the space \(B S(K)^\perp\) has dimension at most
\((\operatorname{rank}(B) - 1)(D - 1)\). -/
lemma finrank_map_mulLeft_orth_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (LinearMap.mulLeft ℂ B)) ≤ (B.rank - 1) * (D - 1) := by
  have h := finrank_map_mulLeft_orth_inf_range_le K hPI (1 : Mat) 1 hB
  rwa [range_rectTwoSidedMul_one, inf_top_eq, Matrix.mul_one, rank_one_mat] at h

/-- The matrices \(Z \in S(K)^\perp\) with \(B Z = 0\) form a space of dimension at most
\((D - \operatorname{rank}(B) - 2)(D - 2)\). -/
lemma finrank_orth_inf_ker_mulLeft_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (B : Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤
      (D - B.rank - 2) * (D - 2) := by
  have h := finrank_orth_inf_range_inf_ker_mulLeft_le K hPI (1 : Mat) 1 B
  rwa [range_rectTwoSidedMul_one, inf_top_eq, Matrix.mul_one, rank_one_mat] at h

/-- **Low-rank Kraus element bound on \(\dim_{\mathbb{C}} S(K)^\perp\) (without trace
preservation).** For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) and
any matrix \(B \in S_1(K)\) in its one-letter Kraus span,
\(\dim_{\mathbb{C}} S(K)^\perp \le (\operatorname{rank}(B) - 1)(D - 1) +
(D - \operatorname{rank}(B) - 2)(D - 2)\). -/
theorem finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (B.rank - 1) * (D - 1) + (D - B.rank - 2) * (D - 2) := by
  have h₀ := finrank_map_add_inf_ker ((Matrix.traceBilinForm (Fin D)).orthogonal
    (confusabilitySpan K)) (LinearMap.mulLeft ℂ B)
  have h₁ := finrank_map_mulLeft_orth_le K hPI hB
  have h₂ := finrank_orth_inf_ker_mulLeft_le K hPI B
  omega

/-- The slice of a matrix subspace \(W \subseteq M_D(\mathbb{C})\) supported inside a projection
\(P\): \(\{Z \in W : P Z = Z \land Z P = Z\}\). -/
def projSupportedSubmodule (W : Submodule ℂ Mat) (P : Mat) : Submodule ℂ Mat where
  carrier := {Z | Z ∈ W ∧ P * Z = Z ∧ Z * P = Z}
  add_mem' := fun h1 h2 ↦
    ⟨W.add_mem h1.1 h2.1,
      by rw [Matrix.mul_add, h1.2.1, h2.2.1], by rw [Matrix.add_mul, h1.2.2, h2.2.2]⟩
  zero_mem' := ⟨W.zero_mem, by simp, by simp⟩
  smul_mem' := fun c _ hZ ↦
    ⟨W.smul_mem c hZ.1, by rw [Matrix.mul_smul, hZ.2.1], by rw [Matrix.smul_mul, hZ.2.2]⟩

/-- **Subspace-slice rank-nullity bound (all dimensions, without trace preservation).**
For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), any matrix
\(P \in M_D(\mathbb{C})\), and any \(B \in S_1(K)\), the \(P\)-supported slice
\(W_P = \{Z \in S(K)^\perp : P Z = Z = Z P\}\) satisfies
\(\dim_{\mathbb{C}} W_P \le (\operatorname{rank}(B P) - 1)(\operatorname{rank}(P) - 1) +
(\operatorname{rank}(P) - \operatorname{rank}(B P) - 2)(\operatorname{rank}(P) - 2)\). -/
theorem finrank_projSupportedSubmodule_le_of_mem_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (P : Mat)
    {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤
      ((B * P).rank - 1) * (P.rank - 1) + (P.rank - (B * P).rank - 2) * (P.rank - 2) := by
  have h := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI P Pᴴ hB
  rw [Matrix.rank_conjTranspose, conjTranspose_conjTranspose] at h
  have hle : projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P ≤
        (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul P P) :=
    fun Z hZ ↦ ⟨hZ.1, Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩
  exact (Submodule.finrank_mono hle).trans h

private lemma sqrt_two_mul_sub_two_le (hD : 3 ≤ D) :
    Nat.sqrt (2 * D - 2) ≤ D - 1 ∧ Nat.sqrt (2 * D - 2) ≤ (D - 2) ^ 2 + 1 := by
  have hs_le : Nat.sqrt (2 * D - 2) ≤ D - 1 := by
    have hs_sq : Nat.sqrt (2 * D - 2) * Nat.sqrt (2 * D - 2) ≤ 2 * D - 2 := Nat.sqrt_le _
    by_contra hlt
    have hsq : D * D ≤ Nat.sqrt (2 * D - 2) * Nat.sqrt (2 * D - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * D - 2 ≤ 2 * D := Nat.sub_le _ _
    nlinarith
  have hle_rhs : D - 1 ≤ (D - 2) ^ 2 + 1 := by
    zify [show 1 ≤ D by omega, show 2 ≤ D by omega]; nlinarith
  exact ⟨hs_le, hs_le.trans hle_rhs⟩

/-- **Universal sharpened upper bound on \(\dim_{\mathbb{C}} S(K)^\perp\) for \(D \ge 3\)
(without trace preservation).** For any positivity-improving finite Kraus family \(K\) on
\(M_D(\mathbb{C})\) with \(D \ge 3\),
\(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\). -/
theorem finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (hD : 3 ≤ D)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 2) ^ 2 + 1 - Nat.sqrt (2 * D - 2) := by
  set s : ℕ := Nat.sqrt (2 * D - 2)
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s * s ≤ 2 * D - 2 := Nat.sqrt_le (2 * D - 2)
  have hs_le : s ≤ D - 1 := (sqrt_two_mul_sub_two_le hD).1
  have hs_le_rhs : s ≤ (D - 2) ^ 2 + 1 := (sqrt_two_mul_sub_two_le hD).2
  have hkr : 2 * D - 1 ≤ krausRank K :=
    two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
  have hex : ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B.rank ≤ D - s := by
    by_contra hall; push Not at hall
    have hle := finrank_le_mul_sub_of_forall_rank_gt (m := D) (n := D) (r := D - s)
      (wordSpan K 1) hall
    have hsub : D - (D - s) = s := by omega
    rw [hsub] at hle
    change krausRank K ≤ s * s at hle
    omega
  obtain ⟨B, hBmem, hBne, hBrank_le⟩ := hex
  have hBrank_pos : 1 ≤ B.rank := one_le_rank_of_ne_zero hBne
  have hbound := finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one K hPI hBmem
  have halg : (B.rank - 1) * (D - 1) + (D - B.rank - 2) * (D - 2) ≤ (D - 2) ^ 2 + 1 - s := by
    rw [Nat.sub_sub]
    zify [hBrank_pos, show 1 ≤ D by omega, show B.rank + 2 ≤ D by omega,
      show 2 ≤ D by omega, hs_le_rhs]
    have hBs : (B.rank : ℤ) + (s : ℤ) ≤ (D : ℤ) := by omega
    linarith
  exact hbound.trans halg

/-! ### Unconditional \(D \le 3\), \(D \le 5\), and two-shot \(D \le 7\) vanishing -/

/-- **Full confusability span for \(D \le 3\) without trace preservation.** Every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 3\) has full
confusability span \(S(K) = M_D(\mathbb{C})\). -/
theorem confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three (hD : D ≤ 3)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    confusabilitySpan K = ⊤ := by
  have horth0 :
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) = 0 := by
    by_cases hD2 : D ≤ 2
    · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq K hPI
      have h0 : (D - 2) ^ 2 = 0 := by
        have : D - 2 = 0 := by omega
        rw [this]; norm_num
      omega
    · have hD3 : D = 3 := by omega
      subst hD3
      have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (by omega) K hPI
      have hsqrt : Nat.sqrt (2 * 3 - 2) = 2 := by
        rw [show 2 * 3 - 2 = 2 * 2 by norm_num, Nat.sqrt_eq]
      rw [hsqrt] at h
      omega
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have hle := Submodule.finrank_le (confusabilitySpan K)
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **Codimension at most 8 for all \(D \le 5\) (without trace preservation).** Every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 5\) satisfies
\(\dim_{\mathbb{C}} S(K)^\perp \le 8\). -/
theorem finrank_orthogonal_confusabilitySpan_le_eight_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 8 := by
  by_cases hD2 : D ≤ 2
  · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq K hPI
    have h0 : (D - 2) ^ 2 = 0 := by
      have : D - 2 = 0 := by omega
      rw [this]; norm_num
    omega
  · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (by omega) K hPI
    have hs2 : 2 ≤ Nat.sqrt (2 * D - 2) := Nat.le_sqrt.mpr (by omega)
    have hsq : (D - 2) ^ 2 ≤ 9 := (Nat.pow_le_pow_left (by omega : D - 2 ≤ 3) 2).trans (by norm_num)
    omega

/-- **Unconditional all-shot zero-error vanishing for \(D \le 5\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 5\)
transmits no \(k\)-shot zero-error bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le_eight_of_le_five hD K hPI
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI (by omega) k

/-- **Unconditional regularized zero-error vanishing for \(D \le 5\) (without trace
preservation).** Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with
\(D \le 5\) has zero regularized zero-error classical capacity: \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_le_five hD K hPI k hbit

open Classical in
/-- **Parameterized regularized zero-error dichotomy at the exact positivity-improving index
\(q(E)\).** For a trace-preserving finite Kraus family of Kraus rank
\(r = \dim_{\mathbb{C}} S_1(K)\) (`Module.finrank ℂ (wordSpan K 1)`) on \(M_D(\mathbb{C})\)
whose channel \(E\) has a full-rank fixed point, whenever every positivity-improving power \(E^n\)
has zero regularized zero-error classical capacity, either every power \(E^n\) has nonzero
regularized zero-error capacity, or \(E\) is irreducible and primitive with
\(q(E) \le i(K) \le (D^2 - r + 1) D^2\), \(E^{q(E)}\) is positivity-improving, and every power
\(E^n\) with \(n \ge q(E)\) satisfies \(C_0(E^n) = 0\). -/
theorem regularizedZeroError_dichotomy_positivityImprovingIndex_of
    [NeZero D] {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ)
    (hvanish : ∀ n : ℕ, IsPositivityImproving ((mapLM K) ^ n) →
      ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) := by
  rcases zeroError_dichotomy_positivityImprovingIndex K hTP hρ hρfix with
    hbit | ⟨hIrr, hPrim, hPIq, hqle, hile, _⟩
  · exact Or.inl fun n ↦ hasRegularizedZeroErrorCapacity_of_hasOneShotZeroErrorBit (hbit n)
  · refine Or.inr ⟨hIrr, hPrim, hPIq, hqle, hile, fun n hn ↦ ?_⟩
    have hCh : IsChannel (mapLM K) := isChannel_mapLM K hTP
    exact hvanish n (hPIq.pow_of_ge hCh.pos hCh.tp hn)

open Classical in
/-- **Unconditional regularized zero-error dichotomy at the exact positivity-improving index
\(q(E)\) for \(D \le 5\).** For a trace-preserving finite Kraus family of Kraus rank
\(r = \dim_{\mathbb{C}} S_1(K)\) (`Module.finrank ℂ (wordSpan K 1)`) on \(M_D(\mathbb{C})\)
with \(1 \le D \le 5\) whose channel \(E\) has a full-rank fixed point, either every power
\(E^n\) has nonzero regularized zero-error classical capacity, or \(E\) is irreducible and
primitive with \(q(E) \le i(K) \le (D^2 - r + 1) D^2\), \(E^{q(E)}\) is positivity-improving,
and every power \(E^n\) with \(n \ge q(E)\) satisfies \(C_0(E^n) = 0\).
Source: arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`), proved unconditionally for
\(D \le 5\). -/
theorem regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_five
    [NeZero D] (hD : D ≤ 5) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) :=
  regularizedZeroError_dichotomy_positivityImprovingIndex_of K hTP hρ hρfix fun n hPIn ↦ by
    rw [← transferMap_block K n] at hPIn ⊢
    exact not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five hD (block K n)
      hPIn

/-- **Codimension at most 23 for all \(D \le 7\) (without trace preservation).** Every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 7\) satisfies
\(\dim_{\mathbb{C}} S(K)^\perp \le 23\). -/
theorem finrank_orthogonal_confusabilitySpan_le_twentyThree_of_le_seven (hD : D ≤ 7)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 23 := by
  by_cases hD5 : D ≤ 5
  · exact (finrank_orthogonal_confusabilitySpan_le_eight_of_le_five hD5 K hPI).trans (by omega)
  · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (by omega) K hPI
    have hs3 : 3 ≤ Nat.sqrt (2 * D - 2) := Nat.le_sqrt.mpr (by omega)
    have hsq : (D - 2) ^ 2 ≤ 25 :=
      (Nat.pow_le_pow_left (by omega : D - 2 ≤ 5) 2).trans (by norm_num)
    omega

/-- **Unconditional two-shot zero-error vanishing for \(D \le 7\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 7\)
transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_le_seven (hD : D ≤ 7)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le_twentyThree_of_le_seven hD K hPI
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  exact not_hasKShotZeroErrorBit_two_of_codim_le_twentyThree K hPI (by omega)

/-! ### Gauge equivalence to trace preservation -/

/-- Right multiplication of a Kraus family by one matrix does not increase the Kraus rank or the
dimension of the confusability span. -/
private theorem finrank_spans_mul_right_le {ι : Type*} (K : ι → Mat) (R : Mat) :
    krausRank (fun i ↦ K i * R) ≤ krausRank K ∧
      Module.finrank ℂ (confusabilitySpan fun i ↦ K i * R) ≤
        Module.finrank ℂ (confusabilitySpan K) := by
  constructor
  · have hmap : wordSpan (fun i ↦ K i * R) 1 = (wordSpan K 1).map (LinearMap.mulRight ℂ R) := by
      rw [wordSpan_one, wordSpan_one, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [krausRank, hmap]
    exact Submodule.finrank_map_le _ _
  · have hmap : confusabilitySpan (fun i ↦ K i * R) =
        (confusabilitySpan K).map (rectTwoSidedMul Rᴴ R) := by
      rw [confusabilitySpan, confusabilitySpan, Submodule.map_span, ← Set.range_comp]
      congr 2; ext1 p
      change (K p.1 * R)ᴴ * (K p.2 * R) = Rᴴ * ((K p.1)ᴴ * K p.2) * R
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmap]
    exact Submodule.finrank_map_le _ _

/-- A `k`-shot zero-error pair of the family `K i * R` with `R` left-invertible gives one of `K`:
apply the `k`-th tensor power of `R` to both vectors. -/
private theorem hasKShotZeroErrorBit_of_mul_right {ι : Type*} [Fintype ι] (K : ι → Mat)
    {R S : Mat} (hSR : S * R = 1) {k : ℕ}
    (h : HasKShotZeroErrorBit k (mapLM fun i ↦ K i * R)) : HasKShotZeroErrorBit k (mapLM K) := by
  rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow] at h ⊢
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ := h
  have hinj : ∀ v, v ≠ 0 → (tensorPowMatrix fun _ : Fin k ↦ R) *ᵥ v ≠ 0 := fun v hv h0 ↦ hv (by
    simpa [Matrix.mulVec_mulVec, tensorPowMatrix_mul, hSR, tensorPowMatrix_one] using
      congrArg ((tensorPowMatrix fun _ : Fin k ↦ S) *ᵥ ·) h0)
  refine ⟨_, _, hinj φ hφ, hinj ψ hψ, fun N hN ↦ ?_⟩
  have h := horth (fun j ↦ Rᴴ * N j * R)
    fun j ↦ conjTranspose_mul_mul_mem_confusabilitySpan K R (hN j)
  rwa [← tensorPowMatrix_mul, ← tensorPowMatrix_mul, ← tensorPowMatrix_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec] at h

/-- **Gauge equivalence to trace preservation for positivity-improving Kraus families.**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), the Gram operator
\(G = \sum_i K_i^\dagger K_i\) is positive definite, and rescaling \(\tilde{K}_i = K_i G^{-1/2}\)
produces a trace-preserving, positivity-improving Kraus family with identical Kraus rank,
confusability-span dimension, complement dimension, and \(k\)-shot zero-error transmission for
every \(k \in \mathbb{N}\). -/
theorem exists_isTracePreserving_same_zeroError_of_isPositivityImproving {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ∃ K' : ι → Mat,
      IsTP K' ∧
      IsPositivityImproving (mapLM K') ∧
      krausRank K' = krausRank K ∧
      Module.finrank ℂ (confusabilitySpan K') = Module.finrank ℂ (confusabilitySpan K) ∧
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K')) =
        Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ∧
      (∀ k : ℕ, HasKShotZeroErrorBit k (mapLM K') ↔ HasKShotZeroErrorBit k (mapLM K)) := by
  set G : Mat := ∑ i : ι, (K i)ᴴ * K i
  have hG : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, G, Matrix.conjTranspose_sum], fun v hv ↦ ?_⟩
    have hpos := hPI _ (Matrix.posSemidef_vecMulVec_self_star v) (by simpa using hv)
    have : Nonempty (Fin D) := ⟨(Function.ne_iff.mp hv).choose⟩
    convert hpos.trace_pos using 1
    simp only [G, Matrix.sum_mulVec, dotProduct_sum, mapLM_apply, map_apply, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
      dotProduct_comm (K i *ᵥ v), ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  set S : Mat := CFC.sqrt G
  have hS := hG.isUnit_det_cfc_sqrt
  have hRS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS
  have hSR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have hback : (fun i ↦ K i * S⁻¹ * S) = K := by
    ext1 i; rw [Matrix.mul_assoc, hRS, Matrix.mul_one]
  have hle := finrank_spans_mul_right_le K S⁻¹
  have hge := finrank_spans_mul_right_le (fun i ↦ K i * S⁻¹) S
  rw [hback] at hge
  have hSdim := le_antisymm hle.2 hge.2
  refine ⟨fun i ↦ K i * S⁻¹, ?_, fun ρ hρ hρne ↦ ?_, le_antisymm hle.1 hge.1, hSdim, ?_, fun k ↦
    ⟨hasKShotZeroErrorBit_of_mul_right K hSR, fun h ↦ ?_⟩⟩
  · rw [IsTP, ← Matrix.conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef G hG]
    simp only [Matrix.conjTranspose_mul, G, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, S]
  · have hmap : mapLM (fun i ↦ K i * S⁻¹) ρ = mapLM K (S⁻¹ * ρ * S⁻¹ᴴ) := by
      simp only [mapLM_apply, map_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmap]
    refine hPI _ (hρ.mul_mul_conjTranspose_same _) fun h0 ↦ hρne ?_
    have h1 : S⁻¹ᴴ * Sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hSR, Matrix.conjTranspose_one]
    calc ρ = (S * S⁻¹) * ρ * (S⁻¹ᴴ * Sᴴ) := by rw [hSR, h1, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * ρ * S⁻¹ᴴ) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · have h1 := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
    have h2 := finrank_orthogonal_confusabilitySpan_add_finrank_sq fun i ↦ K i * S⁻¹
    omega
  · exact hasKShotZeroErrorBit_of_mul_right _ hRS (by rwa [hback])

end Kraus

end
