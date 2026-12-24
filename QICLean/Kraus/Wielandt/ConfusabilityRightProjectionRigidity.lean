/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
public import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# Right-projection rigidity, exact \(D = 8\) two-shot filtration, and \((8, 4)\) Gram-span reduction

Develops right-projection rigidity and the exact \(D = 8\) two-shot filtration (without trace
preservation):
1. **General-\(D\) left-annihilator rank ceiling:** for any positivity-improving Kraus
   family \(K\) on \(M_D(\mathbb{C})\), idempotent projection \(P\) onto \(\ker B\), and
   \(A \in S_1(K)\),
   \(\dim_{\mathbb{C}}\{Z \in S(K)^\perp : B Z = 0\} \le
   (\operatorname{rank}(A P) - 1)_+ (D - 1) +
   (\operatorname{rank}(P) - \operatorname{rank}(A P) - 2)_+ (D - 2)\).
2. **\(D = 6\) right-projection rank-\(2\) forcing:** if \(\operatorname{rank}(P) = 3\) and
   \(K_B \neq \{0\}\), every \(A \in S_1(K)\) with \(A P \neq 0\) satisfies
   \(\operatorname{rank}(A P) \ge 2\).
3. **\(D = 8\) two-shot right-kernel ceiling (all Kraus ranks):** if a rank-\(4\) orthogonal
   projection \(P \in M_8(\mathbb{C})\) has \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 5\),
   then \(E_K\) admits no two-shot zero-error bit.
4. **Exact \(D = 8, r \ge 16\) two-shot filtration:** for any rank-\(4\) Kraus operator
   \(B \in S_1(K)\) with projections \(P\) onto \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\),
   every filtration invariant is frozen to an exact integer: \(r = 16\), \(\dim W = 32\),
   \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\) (dim \(20\)), \(\dim K_B = 12\),
   \(\dim W_P = 4\), \(\dim(Q W Q) = 12\), \(\dim U' = 8\), and \(W_0 = K_B + K_B^\dagger\).
5. **\(D = 8, r \ge 16\) right-projection rigidity and \((8, 4)\) Gram-span reduction:** every
   nonzero \(A P\) has \(\operatorname{rank}(A P) \ge 3\); \(\dim K_P^{\mathrm{right}} = 4\) with
   full vector span \(K_P^{\mathrm{right}} \cdot \operatorname{ran}(Q) = \mathbb{C}^8\);
   \(\dim K_P^{\mathrm{right}} \le 3\) is closed; linearly independent
   \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) satisfy \(\dim(\ker C_1 \cap \ker C_2) \le 1\); and
   \(K_P^{\mathrm{right}}\) yields a \(4\)-dimensional full-span constant-rank-\(4\) subspace
   \(K_{\mathrm{rect}} \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span has dimension at
   most \(4\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Two-shot orthogonality and adjoint-slice identities -/

lemma two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∀ A ∈ confusabilitySpan K, A ≠ 0 → 2 < A.rank := by
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  exact fun A hA hAne ↦ Nat.lt_of_lt_of_le (by decide)
    (three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot K hPI hX8 hY8 horth hA hAne)

/-! ### General-\(D\) left-annihilator rank ceiling and \(D = 6\) consequence -/

/-- **General-\(D\) left-annihilator rank ceiling (without trace preservation).** If
\(E_K\) is positivity-improving on \(M_D(\mathbb{C})\), \(P\) is an idempotent projecting onto
\(\ker B\), and \(A \in S_1(K)\), then
\(\dim_{\mathbb{C}}\{Z \in S(K)^\perp : B Z = 0\} \le
(\operatorname{rank}(A P) - 1)_+ (D - 1) +
(\operatorname{rank}(P) - \operatorname{rank}(A P) - 2)_+ (D - 2)\). -/
theorem finrank_kerMulLeft_le_of_mulRight_rank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P A : Mat} (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hA : A ∈ wordSpan K 1) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤
      ((A * P).rank - 1) * (D - 1) + (P.rank - (A * P).rank - 2) * (D - 2) := by
  set W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  set KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  have hPZ : ∀ Z ∈ KB, P * Z = Z := fun Z hZ ↦
    proj_mul_eq_self_of_range_eq_ker hPidem hPrange hZ.2
  have hrn := finrank_map_add_inf_ker KB (LinearMap.mulLeft ℂ A)
  have hran_le : Module.finrank ℂ (KB.map (LinearMap.mulLeft ℂ A)) ≤
      ((A * P).rank - 1) * (D - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := A * P) (B := (1 : Mat))
      (t := 1) (U := KB.map (LinearMap.mulLeft ℂ A))
      (by rintro _ ⟨Z, hZ, rfl⟩; refine ⟨Z, ?_⟩
          change (A * P) * Z * 1 = A * Z; rw [mul_one, mul_assoc, hPZ Z hZ])
      (by rintro _ ⟨Z, hZ, rfl⟩ hne
          exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
            (mul_mem_orth_conjKrausSpan K hA hZ.1) hne)
    rwa [Matrix.rank_one, Fintype.card_fin] at h
  let rA := A.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
  have hrAran : LinearMap.range rA = LinearMap.range (A * P).mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by simp [rA, mulVec_mulVec]⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by simp [rA, mulVec_mulVec]⟩⟩
  let E : Submodule ℂ (Fin D → ℂ) := (LinearMap.ker rA).map (LinearMap.range P.mulVecLin).subtype
  have hEfin : Module.finrank ℂ E = P.rank - (A * P).rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker rA
    rw [hrAran] at h1; rw [Submodule.finrank_map_subtype_eq]
    rw [Matrix.finrank_range_mulVecLin (A * P), Matrix.finrank_range_mulVecLin P] at h1
    omega
  obtain ⟨PE, _, hPEidem, hPErank, hPErange⟩ := exists_orthProj_onto_submodule E
  have hker_le : Module.finrank ℂ (KB ⊓ LinearMap.ker (LinearMap.mulLeft ℂ A) : Submodule ℂ Mat) ≤
      (P.rank - (A * P).rank - 2) * (D - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PE) (B := (1 : Mat)) (t := 2)
      (U := KB ⊓ LinearMap.ker (LinearMap.mulLeft ℂ A))
      (fun Z ⟨hZKB, hAZ⟩ ↦ ⟨Z, by
        change PE * Z * 1 = Z; rw [mul_one]
        exact proj_mul_eq_self_of_col_mem_range hPEidem fun j ↦ by
          rw [hPErange]; refine ⟨⟨Z.col j, ⟨Z.col j, by
            rw [mulVecLin_apply, ← col_mul_eq_mulVec_col, hPZ Z hZKB]⟩⟩,
            by change A *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, show A * Z = 0 from hAZ]; rfl,
            rfl⟩⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1.1); omega)
    rwa [hPErank, hEfin, Matrix.rank_one, Fintype.card_fin] at h
  omega

/-- **Right-projection rank-\(2\) forcing at \(D = 6\) (without trace preservation).** If \(E_K\) is
positivity-improving on \(M_6(\mathbb{C})\), \(P\) projects onto \(\ker B\) with
\(\operatorname{rank}(P) = 3\), and \(K_B = \{Z \in S(K)^\perp : B Z = 0\} \neq \{0\}\), then
every \(A \in S_1(K)\) with \(A P \neq 0\) satisfies \(\operatorname{rank}(A P) \ge 2\). -/
theorem two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {B P A : Mat6} (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKBne : ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≠ ⊥)
    (hA : A ∈ wordSpan K 1) (hAPne : A * P ≠ 0) :
    2 ≤ (A * P).rank := by
  by_contra hlt
  have hpos := one_le_rank_of_ne_zero hAPne
  have h1 : (A * P).rank = 1 := by omega
  have hle := finrank_kerMulLeft_le_of_mulRight_rank K hPI hPidem hPrange hA
  rw [h1, hP3] at hle
  exact hKBne (Submodule.finrank_eq_zero.mp (by omega))

/-! ### \(D = 8\) two-shot right-kernel ceiling (all Kraus ranks) -/

/-- **Unconditional \(D = 8\) two-shot closure for \(\dim K_P^{\mathrm{right}} \ge 5\) (all Kraus
ranks, without trace preservation).** If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\)
and a rank-\(4\) orthogonal projection \(P\) satisfies
\(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \ge 5\), then \(E_K\) transmits no two-shot
zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_five_le_rightKernel {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat8} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hKP5 : 5 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8)) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hle4 := finrank_rightKernel_le_four_of_twoShot_eq_eight K hPI hbit hPh hPidem hP4
  omega

/-! ### Exact \(D = 8, r \ge 16\) two-shot filtration and right-projection rigidity -/

/-- **Exact \(D = 8, r \ge 16\) two-shot filtration lock (without trace preservation).** Under
`HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, \operatorname{krausRank}(K) \ge 16\), for any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\)
onto \(\operatorname{ran} B\), every filtration invariant is frozen to an exact integer:
\(r = 16\), \(\dim W = 32\), \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\) (dim \(20\)),
\(\dim K_B = 12\), \(\dim W_P = 4\), \(\dim(Q W Q) = 12\), \(\dim U' = 8\), and
\(W_0 = K_B + K_B^\dagger\). -/
theorem exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K)
    let W₀ := W ⊓ LinearMap.ker (rectTwoSidedMul (1 - P) (1 - P))
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    krausRank K = 16 ∧ Module.finrank ℂ W = 32 ∧
    W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 20 ∧
    Module.finrank ℂ KB = 12 ∧
    Module.finrank ℂ (projSupportedSubmodule W P) = 4 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 12 ∧
    Module.finrank ℂ U' = 8 ∧
    W₀ = KB ⊔ KBadj := by
  intro W V W₀ U' KB KBadj
  obtain ⟨hW32, hr16⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_thirtyTwo_of_twoShot_eq_eight_of_sixteen_le_krausRank
      K hPI hr hbit
  change Module.finrank ℂ W = 32 at hW32
  have hP4 : P.rank = 4 := by have := rank_add_rank_of_range_eq_ker hPrange; omega
  set Q : Mat8 := 1 - P
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hKP'4 := (finrank_rangeKernel_eq_four_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hP'h hP'idem hP'range).1
  have hVB_eq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'range
  rw [hB4] at hVB_eq
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) +
    krausRank K = _ at hVB_eq
  have hVB20 : Module.finrank ℂ
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) = 20 := by omega
  have hBW_le_VB : W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hBW_le20 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤ 20 :=
    hVB20 ▸ Submodule.finrank_mono hBW_le_VB
  have hKB_le12 : Module.finrank ℂ KB ≤ 12 := by
    have h := finrank_inf_ker_mulLeft_le_of_three_le_rank (S := W) (P := 1) B
      (fun Z _ ↦ one_mul Z) fun Z hZ hne ↦
        rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
    rw [mul_one, hB4, rank_one_mat] at h
    exact h
  have hrnB := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
    Module.finrank ℂ W at hrnB
  have hBW20 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 20 := by omega
  have hKB12 : Module.finrank ℂ KB = 12 := by omega
  have hBW_eq_VB : W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) :=
    Submodule.eq_of_le_of_finrank_eq hBW_le_VB (by omega)
  have hWP_ge4 : 4 ≤ Module.finrank ℂ (projSupportedSubmodule W P) := by
    by_contra h3
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_projSupported_le_three
      K hPI hr hB hB4 hPh hPidem hPrange
      (by change Module.finrank ℂ (projSupportedSubmodule W P) ≤ 3; omega) hbit
  have hWP_le4 : Module.finrank ℂ (projSupportedSubmodule W P) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 2)
      (U := projSupportedSubmodule W P)
      (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega)
    rw [hP4] at h; omega
  have hWP4 : Module.finrank ℂ (projSupportedSubmodule W P) = 4 := by omega
  have hS2 := two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight K hPI hbit
  have hQ_ge12 : 12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) := by
    have h := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS2
      (show Qᴴ = Q by simp [Q, hPh])
    change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - 2) ^ 2 at h
    rw [hQ4] at h; omega
  obtain ⟨-, -, hdimW, hKBU'⟩ := finrank_eq_projCompress_filtration (W := W)
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K) hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  change Module.finrank ℂ KB ≤ Module.finrank ℂ U' + _ at hKBU'
  have hQ12 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 12 := by omega
  have hU'8 : Module.finrank ℂ U' = 8 := by omega
  have hW₀_eq : W₀ = KB ⊔ KBadj := (inf_ker_projCompress_eq_sup (W := W)
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K) hPh hPidem hPrange).2 (by
      change _ = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + 2 * Module.finrank ℂ KB
      omega)
  exact ⟨hr16, hW32, hBW_eq_VB, hBW20, hKB12, hWP4, hQ12, hU'8, hW₀_eq⟩

/-- **Rank-\(3\) right-projection forcing at \(D = 8, r \ge 16\) two-shot (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), for any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\), every
\(A \in S_1(K)\) with \(A P \neq 0\) satisfies \(\operatorname{rank}(A P) \ge 3\). -/
theorem three_le_rank_mulRight_of_twoShot_eq_eight_of_sixteen_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    {A : Mat8} (hA : A ∈ wordSpan K 1) (hAPne : A * P ≠ 0) :
    3 ≤ (A * P).rank := by
  by_contra hlt
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hKB12 := (exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.1
  have hP4 : P.rank = 4 := by have := rank_add_rank_of_range_eq_ker hPrange; omega
  have hpos := one_le_rank_of_ne_zero hAPne
  have hle := finrank_kerMulLeft_le_of_mulRight_rank K hPI hPidem hPrange hA
  rw [hP4] at hle
  rcases (show (A * P).rank = 1 ∨ (A * P).rank = 2 by omega) with h1 | h2
  · rw [h1] at hle; omega
  · rw [h2] at hle; omega

/-- **Exact right-kernel dimension \(4\) and full span at \(D = 8, r \ge 16\) two-shot (without
trace preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), for any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\) and
\(Q = 1 - P\), \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) and
\(K_P^{\mathrm{right}} \cdot \operatorname{ran}(Q) = \mathbb{C}^8\). -/
theorem finrank_rightKernel_eq_four_and_fullSpan_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) = 4 ∧
      Submodule.span ℂ {w : Fin 8 → ℂ |
        ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8),
        ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤ := by
  have hP4 : P.rank = 4 := by have := rank_add_rank_of_range_eq_ker hPrange; omega
  have hKP_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 4 :=
    finrank_rightKernel_le_four_of_twoShot_eq_eight K hPI hbit hPh hPidem hP4
  have hKP_ge4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) := by
    have h := finrank_le_finrank_inf_ker_mulRight_add (P := P) (t := 2) (wordSpan K 1)
      fun A hA hne ↦ three_le_rank_mulRight_of_twoShot_eq_eight_of_sixteen_le_krausRank
        K hPI hr hbit hB hB4 hPh hPidem hPrange hA hne
    rw [hP4] at h
    change krausRank K ≤ _ at h
    omega
  have hKP4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) = 4 := by omega
  refine ⟨hKP4, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [Module.finrank_pi, Fintype.card_fin]
  set E := Submodule.span ℂ {w : Fin 8 → ℂ |
    ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8),
    ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}
  have hEle8 : Module.finrank ℂ E ≤ 8 := by
    have := Submodule.finrank_le E; rwa [Module.finrank_pi, Fintype.card_fin] at this
  by_contra hne
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hElt : Module.finrank ℂ E < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) := by omega
  have hq9 := finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem
    (fun A hA _ hAne ↦ hQ4.trans_le
      (four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit A hA hAne)) hElt
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hq12 := (exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.1
  rw [hQ4] at hq9; omega

/-- **\(D = 8, r \ge 16\) two-shot closure for \(\dim K_P^{\mathrm{right}} \le 3\) (without trace
preservation).** If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\) with
\(\operatorname{krausRank}(K) \ge 16\), \(B \in S_1(K)\) has rank \(4\), and \(P\) is the
orthogonal projection onto \(\ker B\) with
\(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \le 3\), then \(E_K\) transmits no two-shot
zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_rightKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K)
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have h4 := (finrank_rightKernel_eq_four_and_fullSpan_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange).1
  omega

/-! ### Pairwise kernel-intersection bound and \((8, 4)\) Gram-span reduction -/

/-- **Pairwise kernel-intersection ceiling at \(D = 8, r \ge 16\) two-shot (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), any two
linearly independent operators \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a rank-\(4\)
idempotent projection \(Q'\) satisfy \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\). -/
theorem finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_sixteen_le_krausRank {ι : Type*}
    [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {Q' C₁ C₂ : Mat8} (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    Module.finrank ℂ
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) ≤ 1 := by
  have hno3 := four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit
  have hC₁4 : C₁.rank = 4 := by
    have h := rank_mul_le_left (1 - Q') C₁
    rw [sub_mul, one_mul, hQ'C₁, sub_zero, rank_one_sub_idem hQ'idem, hQ'4] at h
    exact le_antisymm h (hno3 C₁ hC₁ (hli.ne_zero 0))
  have h := finrank_ker_inf_ker_add_le_of_linearIndependent (k := 3) hQ'idem
    (fun A hA hAne ↦ by have := hno3 A hA hAne; omega) hC₁ hQ'C₁ hC₂ hQ'C₂ hli
    fun P₁ hP₁h hP₁idem _ hP₁range hne ↦
      three_le_rank_mulRight_of_twoShot_eq_eight_of_sixteen_le_krausRank
        K hPI hr hbit hC₁ hC₁4 hP₁h hP₁idem hP₁range hC₂ hne
  omega

/-- **Coordinated \((8, 4)\) Gram-span embedding for \(D = 8, r \ge 16\) two-shot channels
(without trace preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\),
any rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\) and
\(Q = 1 - P\) produces a basis-column matrix \(V_Q \in M_{8 \times 4}(\mathbb{C})\) onto
\(\operatorname{ran}(Q)\) and a \(4\)-dimensional full-span constant-rank-\(4\) subspace
\(K_{\mathrm{rect}} \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span embeds into
\(V_Q^\dagger (S(K) \cap Q M_8(\mathbb{C}) Q) V_Q\), has dimension at most \(4\), and contains no
nonzero matrix of rank at most \(2\). -/
theorem exists_basisColMatrix_gramSpan_le_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let Q : Mat8 := 1 - P
    ∃ (VQ : Mat84) (Krect : Submodule ℂ Mat84),
      LinearMap.range VQ.mulVecLin = LinearMap.range Q.mulVecLin ∧
      Module.finrank ℂ Krect = 4 ∧
      (∀ A ∈ Krect, A ≠ 0 → A.rank = 4) ∧
      Submodule.span ℂ {w : Fin 8 → ℂ | ∃ A ∈ Krect, ∃ v : Fin 4 → ℂ, w = A *ᵥ v} = ⊤ ∧
      gramSpan Krect ≤
        (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)).map
          (rectTwoSidedMul VQᴴ VQ) ∧
      Module.finrank ℂ (gramSpan Krect) ≤ 4 ∧
      ∀ M ∈ gramSpan Krect,
        M ≠ 0 → 3 ≤ M.rank := by
  intro Q
  obtain ⟨hKP4, hfull⟩ :=
    finrank_rightKernel_eq_four_and_fullSpan_of_twoShot_eq_eight_of_sixteen_le_krausRank
      K hPI hr hbit hB hB4 hPh hPidem hPrange
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hQ12 := (exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.1
  have hP4 : P.rank = 4 := by have := rank_add_rank_of_range_eq_ker hPrange; omega
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  obtain ⟨VQ, hVQ_ran, hdim, hrank, hgram_le, hge3⟩ := exists_basisColMatrix_rightKernel K hPh
    hPidem hQ4 (fun A hA _ hAne ↦
      four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit A hA hAne)
    (two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight K hPI hbit)
  refine ⟨VQ, _, hVQ_ran, hdim.trans hKP4, hrank, ?_, hgram_le, ?_, hge3⟩
  · rw [eq_top_iff, ← hfull, Submodule.span_le]
    rintro _ ⟨A, hA, v, hvQ, rfl⟩
    obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hvQ
    exact Submodule.subset_span ⟨A * VQ, ⟨A, hA, rfl⟩, c, by
      rw [← hc, mulVecLin_apply, mulVec_mulVec]⟩
  · have hsum := finrank_projCompress_add_finrank_confusabilitySpan_inf K hQh
    rw [hQ4, hQ12] at hsum
    refine ((Submodule.finrank_mono hgram_le).trans (Submodule.finrank_map_le _ _)).trans ?_
    change Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q) : Submodule ℂ Mat8) ≤ 4
    omega

end Kraus

end
