/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Algebra.Module.FinSpanOfFinrank
public import QICLean.Kraus.Wielandt.ConfusabilityGramThreeDim
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression

/-!
# Compression of right kernels, the sharp \(D = 6\) compression ceiling, and full span

For complex matrix subspaces and finite Kraus families \(K = (K_i)_{i \in \iota}\) (without trace
preservation), this file compresses a right kernel of constant rank to a space of injective column
matrices, in every dimension. With the lower bound \(4\) for the Gram span of a space of
\(6 \times 3\) matrices of constant rank \(3\) and dimension at least \(3\), it proves two results
at \(D = 6\) for \(K_P = \{A \in S_1(K) : A P = 0\}\), where \(P\) is an orthogonal projection of
rank \(3\) and \(Q = 1 - P\).

1. **Sharp \(D = 6\) projection-compression ceiling:** by trace duality against \(S(K) \cap
   \operatorname{ran}(C \mapsto Q C Q)\), every rank-\(3\) orthogonal projection \(P\) with
   \(\dim_{\mathbb{C}} K_P \ge 3\) and constant rank \(3\) on \(K_P \setminus \{0\}\) satisfies
   \(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 5\).
2. **Full span at \(D = 6\):** \(\dim_{\mathbb{C}} K_P \ge 3\) and
   \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \ge 5\) force full span
   \(K_P \cdot \operatorname{ran}(Q) = \mathbb{C}^6\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_basisColMatrix_rightKernel`
* `Kraus.finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel`
* `Kraus.span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress`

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

open scoped Matrix BigOperators
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Shared rank, projection, and basis-column matrix lemmas -/

open scoped ComplexOrder in
/-- A complex vector whose Hermitian self-pairing vanishes is zero. -/
lemma eq_zero_of_dotProduct_star_self_zero {n : ℕ} {v : Fin n → ℂ}
    (h : dotProduct (star v) v = 0) : v = 0 :=
  dotProduct_star_self_eq_zero.mp h

/-- The \(D \times k\) matrix whose columns are the vectors of a basis of a \(k\)-dimensional
subspace \(S \subseteq \mathbb{C}^D\). -/
def basisColMatrix {D k : ℕ} {S : Submodule ℂ (Fin D → ℂ)}
    (b : Module.Basis (Fin k) ℂ S) : Matrix (Fin D) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (b j).val i

/-- Action, injectivity, and column range of `basisColMatrix b`. -/
lemma basisColMatrix_spec {D k : ℕ} {S : Submodule ℂ (Fin D → ℂ)}
    (b : Module.Basis (Fin k) ℂ S) :
    (∀ c : Fin k → ℂ, basisColMatrix b *ᵥ c = ∑ j : Fin k, c j • (b j).val) ∧
    Function.Injective (basisColMatrix b).mulVecLin ∧
    LinearMap.range (basisColMatrix b).mulVecLin = S := by
  have hmv : ∀ c : Fin k → ℂ, basisColMatrix b *ᵥ c = ∑ j : Fin k, c j • (b j).val := fun c ↦ by
    funext i; simp only [mulVec, dotProduct, basisColMatrix, of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinj : Function.Injective (basisColMatrix b).mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      funext j; exact Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hmv c,
          ZeroMemClass.coe_zero] using (show basisColMatrix b *ᵥ c = 0 from hc))) j
  refine ⟨hmv, hinj, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, hmv]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).property
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- If \(A Q = A\) and \(A\) annihilates a basis-column matrix of \(\operatorname{ran}(Q)\), then
\(A = 0\). -/
lemma eq_zero_of_mul_basisColMatrix_eq_zero {D k : ℕ} {Q A : Matrix (Fin D) (Fin D) ℂ}
    (hAQ : A * Q = A) (b : Module.Basis (Fin k) ℂ (LinearMap.range Q.mulVecLin))
    (hAV : A * basisColMatrix b = 0) : A = 0 := by
  have hVran := (basisColMatrix_spec b).2.2
  exact Matrix.ext fun i j ↦ by
    have hcol : Q.col j ∈ LinearMap.range Q.mulVecLin := ⟨Pi.single j 1, by ext a; simp⟩
    obtain ⟨c, hc⟩ := hVran.symm ▸ hcol
    have h1 : (A * Q) i j = (A *ᵥ Q.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [← hAQ, h1, ← hc, mulVecLin_apply, mulVec_mulVec, hAV, zero_mulVec]; rfl

/-- If \(A P = 0\) and \(\operatorname{rank}(A) = \operatorname{rank}(1 - P)\), then multiplying
\(A\) on the right by a basis-column matrix of \(\operatorname{ran}(1 - P)\) yields rank \(k\). -/
lemma rank_mul_basisColMatrix_of_mul_proj_zero {D k : ℕ} {P A : Matrix (Fin D) (Fin D) ℂ}
    (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank)
    (b : Module.Basis (Fin k) ℂ (LinearMap.range (1 - P).mulVecLin)) :
    (A * basisColMatrix b).rank = k := by
  obtain ⟨_, hVinj, hVran⟩ := basisColMatrix_spec b
  have hinj : Function.Injective (A * basisColMatrix b).mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ hVinj (by
      rw [map_zero]
      exact inj_on_range_of_mul_proj_zero_rank hAP hArank (basisColMatrix b *ᵥ c)
        (hVran.le ⟨c, rfl⟩) (by rw [mulVec_mulVec]; exact hc))
  have hrn := LinearMap.finrank_range_add_finrank_ker (A * basisColMatrix b).mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
  exact hrn

/-- Compressing a supported matrix to a basis spanning the projection range preserves rank. -/
theorem rank_basis_compression_of_proj_supported {D k : ℕ} {Q Y : Matrix (Fin D) (Fin D) ℂ}
    {VQ : Matrix (Fin D) (Fin k) ℂ}
    (hQidem : Q * Q = Q) (hVQ_ran : LinearMap.range VQ.mulVecLin = LinearMap.range Q.mulVecLin)
    (hQYQ : Q * Y * Q = Y) : (VQᴴ * Y * VQ).rank = Y.rank := by
  have hYQ_ran : LinearMap.range (Y * VQ).mulVecLin = LinearMap.range Y.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩; exact ⟨VQ *ᵥ c, by simp [mulVec_mulVec]⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨c, hc⟩ : Q *ᵥ v ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ ⟨v, rfl⟩
      refine ⟨c, ?_⟩
      change (Y * VQ) *ᵥ c = Y *ᵥ v
      rw [← mulVec_mulVec, show VQ *ᵥ c = Q *ᵥ v from hc, mulVec_mulVec,
        show Y * Q = Y by rw [← hQYQ, Matrix.mul_assoc, hQidem]]
  have hVQh_inj : ∀ z ∈ LinearMap.range (Y * VQ).mulVecLin, VQᴴ *ᵥ z = 0 → z = 0 := by
    intro z hz h0
    have hzQ : z ∈ LinearMap.range Q.mulVecLin := by
      rw [hYQ_ran] at hz; obtain ⟨v, rfl⟩ := hz
      exact ⟨Y *ᵥ v, by
        change Q *ᵥ (Y *ᵥ v) = Y *ᵥ v
        rw [mulVec_mulVec, show Q * Y = Y by
          rw [← hQYQ, ← Matrix.mul_assoc Q (Q * Y), ← Matrix.mul_assoc Q Q, hQidem]]⟩
    obtain ⟨c, hc⟩ : z ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ hzQ
    refine eq_zero_of_dotProduct_star_self_zero ?_
    rw [← hc, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
      show VQᴴ *ᵥ (VQ *ᵥ c) = 0 by rw [show VQ *ᵥ c = z from hc]; exact h0, dotProduct_zero]
  have hker_zero :
      LinearMap.ker (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin)) = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨z, hz⟩ h0; rw [Submodule.mem_bot]
    exact Subtype.ext (hVQh_inj z hz h0)
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin))
  have hran_eq : LinearMap.range (VQᴴ.mulVecLin.domRestrict
      (LinearMap.range (Y * VQ).mulVecLin)) = LinearMap.range (VQᴴ * Y * VQ).mulVecLin := by
    ext u; constructor
    · rintro ⟨⟨_, ⟨c, rfl⟩⟩, rfl⟩; exact ⟨c, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨(Y * VQ) *ᵥ c, ⟨c, rfl⟩⟩, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
  rw [hran_eq, hker_zero, finrank_bot, add_zero, hYQ_ran] at hrn
  simpa only [Matrix.finrank_range_mulVecLin] using hrn

/-- **Compression of a right kernel to an injective column matrix.** Let \(P\) be an orthogonal
projection whose complement \(Q = 1 - P\) has rank \(k\), and suppose that every nonzero \(A\) in
the right kernel \(K_P = \{A \in S_1(K) : A P = 0\}\) has rank at least \(k\). For a matrix
\(V \in M_{D \times k}(\mathbb{C})\) whose columns form a basis of \(\operatorname{ran}(Q)\), the
space \(K_P V\) has the dimension of \(K_P\), all its nonzero matrices have rank \(k\), and its Gram
span lies in \(V^\dagger (S(K) \cap Q M_D(\mathbb{C}) Q) V\); in particular a lower bound on the
rank of the nonzero matrices of \(S(K)\) holds for the Gram span as well. -/
theorem exists_basisColMatrix_rightKernel {D k r : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {P : Matrix (Fin D) (Fin D) ℂ}
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hQk : (1 - P).rank = k)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → k ≤ A.rank)
    (hSrank : ∀ X ∈ confusabilitySpan K, X ≠ 0 → r ≤ X.rank) :
    ∃ V : Matrix (Fin D) (Fin k) ℂ,
      let KP := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
      let KV := KP.map (mulRightLinearMap (Fin D) ℂ V)
      let T := gramSpan KV
      LinearMap.range V.mulVecLin = LinearMap.range (1 - P).mulVecLin ∧
      Module.finrank ℂ KV = Module.finrank ℂ KP ∧
      (∀ A ∈ KV, A ≠ 0 → A.rank = k) ∧
      T ≤ (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul (1 - P) (1 - P))).map
        (rectTwoSidedMul Vᴴ V) ∧
      ∀ X ∈ T, X ≠ 0 → r ≤ X.rank := by
  set Q := 1 - P
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin)
    ((Matrix.finrank_range_mulVecLin Q).trans hQk)
  let V := basisColMatrix b
  have hVran : LinearMap.range V.mulVecLin = LinearMap.range Q.mulVecLin :=
    (basisColMatrix_spec b).2.2
  refine ⟨V, ?_⟩
  intro KP KV T
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hKPQ : ∀ A ∈ KP, A * Q = A := fun A hA ↦ by
    simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]
  have hT_le : T ≤ (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)).map
      (rectTwoSidedMul Vᴴ V) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    have hQAh : Q * Aᴴ = Aᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose (hKPQ A hA)
    refine ⟨Aᴴ * B, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hB.1, Aᴴ * B, by
      change Q * (Aᴴ * B) * Q = Aᴴ * B; rw [← mul_assoc, hQAh, mul_assoc, hKPQ B hB]⟩, ?_⟩
    change Vᴴ * (Aᴴ * B) * V = (A * V)ᴴ * (B * V); simp [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨hVran, ?_, ?_, hT_le, fun X hXT hXne ↦ ?_⟩
  · have hker : (KP ⊓ LinearMap.ker (mulRightLinearMap (Fin D) ℂ V) : Submodule ℂ _) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun A hA ↦
        eq_zero_of_mul_basisColMatrix_eq_zero (hKPQ A hA.1) b hA.2
    have := finrank_map_add_inf_ker KP (mulRightLinearMap (Fin D) ℂ V)
    rwa [hker, finrank_bot, add_zero] at this
  · rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hle := rank_mul_le_right A Q
    rw [hKPQ A hA] at hle
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2
      (le_antisymm hle (hQk.trans_le (hKPrank A hA.1 hA.2 hAne))) b
  · obtain ⟨Y, ⟨hYS, Z, hZY⟩, rfl⟩ := hT_le hXT
    have hQYQ : Q * Y * Q = Y := by
      rw [← show Q * Z * Q = Y from hZY, ← Matrix.mul_assoc Q (Q * Z), ← Matrix.mul_assoc Q Q,
        hQidem, Matrix.mul_assoc, hQidem]
    change r ≤ (Vᴴ * Y * V).rank
    rw [rank_basis_compression_of_proj_supported hQidem hVran hQYQ]
    exact hSrank Y hYS fun h0 ↦ hXne (by simp [h0])

/-! ### Sharp \(D = 6\) projection-compression ceiling and general-\(D\) full-span lemma -/

/-- **Sharp \(D = 6\) projection-compression ceiling (without trace preservation).**
For a rank-\(3\) orthogonal projection \(P \in M_6(\mathbb{C})\) with complement \(Q = 1 - P\), if
every nonzero matrix in \(K_P = \{A \in S_1(K) : A P = 0\}\) has rank \(3\) and
\(\dim_{\mathbb{C}} K_P \ge 3\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 5\). -/
theorem finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel {ι : Type*}
    (K : ι → Mat6)
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ 5 := by
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  obtain ⟨V, -, hdim, hrank, hgram_le, -⟩ := exists_basisColMatrix_rightKernel (r := 0) K hPh
    hPidem hQ3 (fun A hA hAP hAne ↦ ((hKPrank A hA hAP hAne).trans hQ3).ge)
    fun _ _ _ ↦ Nat.zero_le _
  have hSQ4 := (four_le_finrank_gramSpan_of_three_le_finrank (by simp) (.inl rfl)
    (hKP3.trans_eq hdim.symm) hrank).trans
      ((Submodule.finrank_mono hgram_le).trans (Submodule.finrank_map_le _ _))
  have hsum := finrank_projCompress_add_finrank_confusabilitySpan_inf K hQh
  rw [hQ3] at hsum
  change 4 ≤ Module.finrank ℂ
    (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q) : Submodule ℂ Mat6) at hSQ4
  omega

/-- **Full-span forcing at \(D = 6\) (without trace preservation).** For a rank-\(3\) orthogonal
projection \(P \in M_6(\mathbb{C})\) with complement \(Q = 1 - P\) and right kernel
\(K_P = \{A \in S_1(K) : A P = 0\}\), if every nonzero \(A \in K_P\) has rank \(3\),
\(\dim_{\mathbb{C}} K_P \ge 3\), and \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \ge 5\), then
\(K_P \cdot \operatorname{ran}(Q) = \mathbb{C}^6\). -/
theorem span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress {ι : Type*}
    (K : ι → Mat6)
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6))
    (hQ5 : 5 ≤ Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P)))) :
    Submodule.span ℂ {w : Fin 6 → ℂ |
      ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6),
      ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤ := by
  set E := Submodule.span ℂ {w : Fin 6 → ℂ |
    ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6),
    ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Module.finrank_pi, Fintype.card_fin]
  have hle : Module.finrank ℂ E ≤ 6 := by
    have := Submodule.finrank_le E; rwa [Module.finrank_pi, Fintype.card_fin] at this
  by_contra hne
  have hlt : Module.finrank ℂ E <
      2 * Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ Mat6) := by omega
  have hq4 := finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem
    (fun A hA hAP hAne ↦ (hKPrank A hA hAP hAne).ge) hlt
  rw [rank_one_sub_idem hPidem, hP3] at hq4; omega

end Kraus

end
