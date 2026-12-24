/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport
public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
import QICLean.Kraus.Wielandt.ConfusabilityMultiShotBound

/-!
# Asymmetric two-sided slice bounds and rank-one reduction

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves two bounds on parts of
\(S(K)^\perp\):

1. **Engine 1 (Rectangular asymmetric two-sided slice bound):** for any rectangular matrices
   \(X, Y \in M_{D \times N}(\mathbb{C})\) and any \(B \in S_1(K)\), restricting left
   multiplication \(Z \mapsto B Z\) to \(W_2 = S(K)^\perp \cap \operatorname{ran}(C \mapsto
   X C Y^\dagger)\) yields
   \(\dim_{\mathbb{C}} W_2 \le (\operatorname{rank}(B X) - 1)(\operatorname{rank}(Y) - 1) +
   (\operatorname{rank}(X) - \operatorname{rank}(B X) - 2)(\operatorname{rank}(Y) - 2)\), and
   symmetrically with \(X, Y\) swapped.
2. **Engine 2 (Rank-one Kraus reduction \(D \to D - 1\)):** a rank-\(1\) element
   \(A \in S_1(K)\) confines \(S(K)^\perp\) inside the supported slice of the rank-\((D - 1)\)
   orthogonal projection onto \(\ker A\), which at \(D = 6\) gives
   \(\dim_{\mathbb{C}} S(K)^\perp \le 8\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_ker_inf_ker_add_le_of_linearIndependent`: bound on the common kernel of two
  independent matrices annihilated on the left by one projection.
* `Kraus.finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one_right`,
  `Kraus.exists_mem_wordSpan_one_mul_rect_rank_le`.
* `Kraus.exists_orthProj_rank_sub_one_le_projSupported_of_rank_one`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one`.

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

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Orthogonal projections and small-slice vanishing -/

/-- **Kernel intersections of matrices annihilated by a common projection.** Let \(Q'\) be
idempotent and let every nonzero matrix of the subspace \(S\) have rank at least
\(D - \operatorname{rank}(Q')\). Suppose \(C_1, C_2 \in S\) are linearly independent with
\(Q' C_1 = Q' C_2 = 0\), and let \(P_1\) be the orthogonal projection onto \(\ker C_1\). Then
\(C_2 P_1 \ne 0\), because the \(D - \operatorname{rank}(Q')\) square block that contains both
matrices has no two-dimensional subspace of invertible matrices. A lower bound \(k\) on the rank of
\(C_2 P_1\) therefore gives
\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) + k \le \operatorname{rank}(Q')\). -/
theorem finrank_ker_inf_ker_add_le_of_linearIndependent {k : ℕ} {S : Submodule ℂ Mat}
    {Q' C₁ C₂ : Mat} (hQ'idem : Q' * Q' = Q') (hS : ∀ A ∈ S, A ≠ 0 → D ≤ A.rank + Q'.rank)
    (hC₁ : C₁ ∈ S) (hQ'C₁ : Q' * C₁ = 0) (hC₂ : C₂ ∈ S) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂])
    (hk : ∀ P₁ : Mat, P₁ᴴ = P₁ → P₁ * P₁ = P₁ → P₁.rank = Q'.rank →
      LinearMap.range P₁.mulVecLin = LinearMap.ker C₁.mulVecLin → C₂ * P₁ ≠ 0 →
      k ≤ (C₂ * P₁).rank) :
    Module.finrank ℂ
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin D → ℂ)) + k ≤
        Q'.rank := by
  obtain ⟨P₁, hP₁h, hP₁idem, hP₁rank, hP₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
  have hP'C : ∀ C : Mat, Q' * C = 0 → (1 - Q') * C = C := fun C h ↦ by
    rw [sub_mul, one_mul, h, sub_zero]
  have hrn := Matrix.rank_add_finrank_ker C₁
  rw [← hP₁rank] at hrn
  have hpos : 1 ≤ C₁.rank := one_le_rank_of_ne_zero (hli.ne_zero 0)
  have hge := hS C₁ hC₁ (hli.ne_zero 0)
  have hle : C₁.rank ≤ (1 - Q').rank := hP'C C₁ hQ'C₁ ▸ rank_mul_le_left (1 - Q') C₁
  have hP' := rank_one_sub_idem hQ'idem
  have hQ₁ := rank_one_sub_idem hP₁idem
  have hC₁P₁ : C₁ * P₁ = 0 := Matrix.toLin'.injective <| by
    rw [map_zero]
    change (C₁ * P₁).mulVecLin = 0
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_le_ker_iff.mp hP₁range.le
  have hne : C₂ * P₁ ≠ 0 := fun h0 ↦ by
    have hblock : ∀ C : Mat, Q' * C = 0 → C * P₁ = 0 →
        C ∈ LinearMap.range (rectTwoSidedMul (1 - Q') (1 - P₁)) := fun C hQC hCP ↦
      ⟨C, by change (1 - Q') * C * (1 - P₁) = C; rw [hP'C C hQC, mul_sub, mul_one, hCP, sub_zero]⟩
    obtain ⟨M, hM, hMne, hMrk⟩ := exists_rank_le_of_lt_finrank_of_le_range_rectTwoSidedMul
      (A := 1 - Q') (B := 1 - P₁) (t := C₁.rank - 1)
      (U := Submodule.span ℂ (Set.range ![C₁, C₂]))
      (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exacts [hblock C₁ hQ'C₁ hC₁P₁, hblock C₂ hQ'C₂ h0]))
      (by
        rw [finrank_span_eq_card hli, Fintype.card_fin,
          show (1 - Q').rank - (C₁.rank - 1) = 1 by omega,
          show (1 - P₁).rank - (C₁.rank - 1) = 1 by omega]
        decide)
    have hMS : M ∈ S := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [hC₁, hC₂]) hM
    have := hS M hMS hMne
    omega
  have hsum := finrank_map_add_inf_ker (LinearMap.ker C₁.mulVecLin) C₂.mulVecLin
  rw [← hP₁range, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, Matrix.finrank_range_mulVecLin,
    hP₁range, ← hP₁rank] at hsum
  have := hk P₁ hP₁h hP₁idem (by omega) hP₁range hne
  omega

/-! ### Engine 1: Rectangular asymmetric two-sided slice bound -/

/-- **Rectangular asymmetric two-sided slice bound (right form, without trace preservation).**
Conjugate-transpose symmetric companion of
`finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one`. -/
theorem finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one_right {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      ((B * Y).rank - 1) * (X.rank - 1) + (Y.rank - (B * Y).rank - 2) * (X.rank - 2) := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  have heq : Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Y Xᴴ) : Submodule ℂ Mat) :=
    finrank_eq_of_conjTranspose_iff
      (fun M ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hMW, Cᴴ, by
        rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
      (fun M ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hMW, Cᴴ, by
        rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
  rw [heq]
  exact finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI Y X hB

/-- Matrices with equal column ranges give products of equal rank under left multiplication. -/
lemma rank_mul_eq_of_range_eq {N : ℕ} {P : Mat} {X : Matrix (Fin D) (Fin N) ℂ}
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.range X.mulVecLin) (B : Mat) :
    (B * X).rank = (B * P).rank := by
  rw [← Matrix.finrank_range_mulVecLin (B * X), ← Matrix.finrank_range_mulVecLin (B * P),
    Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp,
    hPrange]

/-- **Low-rank Kraus element extraction on a rectangular column space (without trace
preservation).** For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(X \in M_{D \times N}(\mathbb{C})\) with \(\operatorname{rank}(X) \ge 1\), if
\((D - s)(\operatorname{rank}(X) - s) < D + \operatorname{rank}(X) - 1\), then some
\(B \in S_1(K)\) satisfies \(B X \neq 0\) and \(\operatorname{rank}(B X) \le s\). -/
theorem exists_mem_wordSpan_one_mul_rect_rank_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N s : ℕ}
    (X : Matrix (Fin D) (Fin N) ℂ) (hx : 1 ≤ X.rank)
    (hcond : (D - s) * (X.rank - s) < D + X.rank - 1) :
    ∃ B ∈ wordSpan K 1, B * X ≠ 0 ∧ (B * X).rank ≤ s := by
  obtain ⟨P, _, _, hPrank, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
  rw [Matrix.finrank_range_mulVecLin] at hPrank
  obtain ⟨B, hB, hBPne, hBPle⟩ := exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := s)
    (hPrank.symm ▸ hx) (hPrank.symm ▸ hcond)
  have hrank_eq := rank_mul_eq_of_range_eq hPrange B
  have hBXne : B * X ≠ 0 := fun h0 ↦ by
    have h1 := one_le_rank_of_ne_zero hBPne
    rw [← hrank_eq, h0, Matrix.rank_zero] at h1; omega
  exact ⟨B, hB, hBXne, hrank_eq.le.trans hBPle⟩

/-! ### All-shot codimension-9 closure (\(D \le 9\)) and rank-1 Kraus reduction -/

/-- For \(D \le 9\), no slice of \(S(K)^\perp\) cut out by two rank-five matrices has dimension at
least nine. -/
lemma not_slice_five_five (hD : D ≤ 9) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    {X Y : Matrix (Fin D) (Fin N) ℂ} (hX5 : X.rank = 5) (hY5 : Y.rank = 5)
    (h9 : 9 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat)) : False := by
  have h5D : 5 ≤ D := hX5 ▸ Matrix.rank_le_height X
  obtain ⟨B, hB, hBXne, hBXle⟩ :=
    exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 3) X (by omega) (by rw [hX5]; omega)
  have hBXpos := one_le_rank_of_ne_zero hBXne
  have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
  rw [hX5, hY5] at hle; omega

/-! ### Engine 2: Rank-one Kraus reduction and \(D = 6\) codimension-10 closures -/

/-- **Rank-one Kraus reduction \(D \to D - 1\) (all dimensions, without trace preservation).**
If \(E_K\) is positivity-improving and \(A \in S_1(K)\) has rank \(1\), then the orthogonal
projection \(P\) onto \(\ker A\) has rank \(D - 1\) and contains all of \(S(K)^\perp\) in its
supported slice \(W_P\). -/
theorem exists_orthProj_rank_sub_one_le_projSupported_of_rank_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {A : Mat} (hA : A ∈ wordSpan K 1) (hA1 : A.rank = 1) :
    ∃ P : Mat, Pᴴ = P ∧ P * P = P ∧ P.rank = D - 1 ∧
      (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ≤
        projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P := by
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker A.mulVecLin)
  have hPdim : P.rank = D - 1 := by
    have hrn := Matrix.rank_add_finrank_ker A
    omega
  refine ⟨P, hPh, hPidem, hPdim, fun Z hZ ↦ ?_⟩
  have hAZ0 : ∀ M ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), A * M = 0 :=
    fun M hM ↦ by
      by_contra hne
      have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI
        (mul_mem_orth_conjKrausSpan K hA hM) hne
      have hle : (A * M).rank ≤ 1 := (Matrix.rank_mul_le_left A M).trans_eq hA1
      omega
  have hPM : ∀ M ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), P * M = M :=
    fun M hM ↦ proj_mul_eq_self_of_range_eq_ker hPidem hPrange (hAZ0 M hM)
  refine ⟨hZ, hPM Z hZ, ?_⟩
  have h1 := congrArg Matrix.conjTranspose
    (hPM Zᴴ (conjTranspose_mem_orthogonal_confusabilitySpan K hZ))
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using h1

/-- **Codimension at most \(8\) at \(D = 6\) from a rank-one Kraus operator (without trace
preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hA1 : A.rank = 1) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 8 := by
  obtain ⟨P, _, _, hP5, hWle⟩ :=
    exists_orthProj_rank_sub_one_le_projSupported_of_rank_one K hPI hA hA1
  exact (Submodule.finrank_mono hWle).trans
    (finrank_projSupportedSubmodule_le_eight_of_rank_eq_five (by omega) K hPI hP5)

end Kraus

end
