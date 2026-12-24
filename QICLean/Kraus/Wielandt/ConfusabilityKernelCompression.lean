/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound
public import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport
public import QICLean.Kraus.Wielandt.ConfusabilityBilinearBounds
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds

/-!
# Kernel-block compression, right-projected Kraus identity, and \(D = 5, 6\) sharpenings

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file develops **Engine 4**
(kernel-block compression along the complement \(Q = 1 - P\) of an orthogonal projection \(P\))
together with the exact right-projected Kraus complement identity and its immediate \(D = 5, 6\)
applications:

1. **Kernel-block compression \(q(Z) = Q Z Q\):** for an orthogonal projection \(P\) with
   complement \(Q = 1 - P\) and \(K_P = \{A \in S_1(K) : A P = 0\}\), if every nonzero
   \(A \in K_P\) has rank \(\operatorname{rank}(Q)\) and \(2 \dim_{\mathbb{C}} K_P > D\), then
   \(Q Z Q\) has rank at least \(2\) for all \(Z \in S(K)^\perp\) with \(Q Z Q \neq 0\), forcing
   \(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le (\operatorname{rank}(Q) - 1)^2\).
2. **Exact right-projected Kraus complement identity and rank-four slice sharpening:**
   two-sided rank-nullity gives
   \(\dim_{\mathbb{C}}((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(C \mapsto C P)) +
   \dim_{\mathbb{C}}\{A P^\dagger : A \in S_1(K)\} = D \operatorname{rank}(P)\). At \(D = 6\),
   when a Hermitian matrix \(P\) of rank \(4\) obeys \(\dim_{\mathbb{C}}\{A P\} \ge 11\), every
   nonzero matrix in \(W_P\) has rank \(4\), forcing \(\dim_{\mathbb{C}} W_P \le 1\).
3. **Two-step kernel-compression filtration and \(D = 5, 6\) bounds:** decomposing
   \(W = S(K)^\perp\) by \(Z \mapsto Q Z Q\) and \(Z \mapsto Q Z\) yields
   * \(\dim_{\mathbb{C}} S(K)^\perp \le 10\) at \(D = 6\) when \(\operatorname{krausRank}(K)
     \ge 14\) and \(S_1(K)\) has a rank-\(2\) element;
   * \(\dim_{\mathbb{C}} S(K)^\perp \le 3\) at \(D = 5\) when \(S_1(K)\) has a rank-\(1\)
     element, and \(\dim_{\mathbb{C}} S(K)^\perp \le 5\) at \(D = 5\) when
     \(\operatorname{krausRank}(K) \ge 11\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.two_mul_finrank_rightKernel_add_finrank_le_of_vecMulVec_mem`,
  `Kraus.finrank_range_projCompress_le_of_span_lt_two_mul`,
  `Kraus.finrank_range_projCompress_le`, `Kraus.finrank_range_projCompress_add_lt`,
  `Kraus.finrank_orth_conjKrausSpan_inf_range_mulRight_eq`,
  `Kraus.finrank_projSupportedSubmodule_le_one_of_eq_six_of_rank_eq_four_of_eleven_le_finrank`,
  `Kraus.finrank_eq_projCompress_filtration`, `Kraus.inf_ker_projCompress_eq_sup`,
  `Kraus.finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration`,
  `Kraus.finrank_kerMulLeft_offDiagonal`, `Kraus.finrank_kerMulRight_offDiagonal`,
  `Kraus.rangeCompress_orthogonal_offDiagonal`,
  `finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_rank_eq_two_of_fourteen_le_krausRank`.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_three_of_eq_five_of_exists_rank_one`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_five_of_eq_five_of_eleven_le_krausRank`.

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

/-! ### Engine 4: Kernel-block compression \(q(Z) = Q Z Q\) -/

/-- Let \(P\) be Hermitian with \(Q = 1 - P\), let every nonzero matrix in
\(K_P = \{A \in S_1(K) : A P = 0\}\) have rank at least \(\operatorname{rank}(Q)\), and suppose
\(K_P \ne 0\). If \(Q S(K)^\perp Q\) contains \(a b^\dagger\) for a nonzero
\(b \in \operatorname{ran}(Q)\) and all \(a\) in a nonzero
\(F \subseteq \operatorname{ran}(Q)\), then \(2 \dim_{\mathbb{C}} K_P + \dim_{\mathbb{C}} F\) is at
most one plus the dimension of the span of the vectors \(A v\), \(A \in K_P\),
\(v \in \operatorname{ran}(Q)\). -/
theorem two_mul_finrank_rightKernel_add_finrank_le_of_vecMulVec_mem {ι : Type*} (K : ι → Mat)
    {P : Mat} (hPh : Pᴴ = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → (1 - P).rank ≤ A.rank)
    (hKPpos : 1 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat))
    {b : Fin D → ℂ} (hb : b ≠ 0) (hbQ : (1 - P) *ᵥ b = b) {F : Submodule ℂ (Fin D → ℂ)}
    (hF : F ≤ LinearMap.range (1 - P).mulVecLin) (hFpos : 1 ≤ Module.finrank ℂ F)
    (hab : ∀ a ∈ F, vecMulVec a (star b) ∈
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) :
    2 * Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) +
      Module.finrank ℂ F ≤
    Module.finrank ℂ (Submodule.span ℂ {w : Fin D → ℂ |
      ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat),
        ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}) + 1 := by
  set Q : Mat := 1 - P
  set KP : Submodule ℂ Mat := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hAQ : ∀ A ∈ KP, A * Q = A := fun A hA ↦ by
    simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]
  have hinj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin, A *ᵥ v = 0 → v = 0 :=
    fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank hA.2
      ((rank_le_rank_one_sub_of_mul_eq_zero hA.2).antisymm (hKPrank A hA.1 hA.2 hAne))
  rw [two_mul]
  refine finrank_add_finrank_add_finrank_le_of_star_dotProduct_eq_zero (b := b) (fun A hA hAb ↦ ?_)
    hKPpos hFpos (fun A hA hAne v hv ↦ hinj A hA hAne v (hF hv))
    (fun A hA ↦ Submodule.subset_span ⟨A, hA, b, ⟨b, hbQ⟩, rfl⟩)
    (fun A hA a ha ↦ Submodule.subset_span ⟨A, hA, a, hF ha, rfl⟩) fun A₁ hA₁ A₂ hA₂ a ha ↦ ?_
  · by_contra hAne
    exact hb (hinj A hA hAne b ⟨b, hbQ⟩ hAb)
  · obtain ⟨Z, hZ, hZab⟩ := hab a ha
    have h₀ : (A₁ᴴ * A₂ * Z).trace = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ
      (A₁ᴴ * A₂) (conjTranspose_mul_mem_confusabilitySpan K hA₁.1 hA₂.1)
    have hQA₁ : Q * A₁ᴴ = A₁ᴴ := by
      simpa only [conjTranspose_mul, hQh] using congrArg conjTranspose (hAQ A₁ hA₁)
    rw [← hAQ A₂ hA₂, ← hQA₁, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
      show A₁ᴴ * (A₂ * Q * Z) * Q = A₁ᴴ * A₂ * (Q * Z * Q) by simp only [Matrix.mul_assoc],
      show Q * Z * Q = vecMulVec a (star b) from hZab, mul_vecMulVec, trace_vecMulVec,
      ← mulVec_mulVec, dotProduct_comm] at h₀
    rwa [star_mulVec, ← dotProduct_mulVec]

/-- **Kernel-block compression dimension bound (all dimensions, without trace preservation).** For
an orthogonal projection \(P\) with complement \(Q = 1 - P\) and
\(K_P = \{A \in S_1(K) : A P = 0\}\), if every nonzero matrix in \(K_P\) has rank at least
\(\operatorname{rank}(Q)\) and \(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}
\{A v : A \in K_P,\, v \in \operatorname{ran}(Q)\} < 2 \dim_{\mathbb{C}} K_P\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le (\operatorname{rank}(Q) - 1)_+^2\). -/
theorem finrank_range_projCompress_le_of_span_lt_two_mul {ι : Type*} (K : ι → Mat)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → (1 - P).rank ≤ A.rank)
    (hspan : Module.finrank ℂ (Submodule.span ℂ {w : Fin D → ℂ |
        ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat),
        ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}) <
      2 * Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ ((1 - P).rank - 1) ^ 2 := by
  have hQidem : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.mul_sub, Matrix.sub_mul, hPidem]
  rw [sq]
  refine finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := 1 - P) (B := 1 - P) (t := 1)
    (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩) ?_
  rintro _ ⟨Z, hZ, rfl⟩ hne
  change 1 < ((1 - P) * Z * (1 - P)).rank
  by_contra hle
  have hpos : 1 ≤ ((1 - P) * Z * (1 - P)).rank := one_le_rank_of_ne_zero hne
  obtain ⟨a, b, ha, hb, haQ, hbQ, hZab⟩ := exists_eq_vecMulVec_star_of_rank_eq_one
    (R := 1 - P) (Q := 1 - P) (Z := (1 - P) * Z * (1 - P)) (by simp [hPh])
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem])
    (by rw [Matrix.mul_assoc, hQidem]) (by omega)
  have h := two_mul_finrank_rightKernel_add_finrank_le_of_vecMulVec_mem K hPh hKPrank
    (by omega) hb hbQ (F := Submodule.span ℂ {a})
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨a, haQ⟩)) (finrank_span_singleton ha).ge
    fun a' ha' ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha'
      rw [smul_vecMulVec, ← hZab]
      exact Submodule.smul_mem _ _ ⟨Z, hZ, rfl⟩
  rw [finrank_span_singleton ha] at h
  omega

/-- The bound of `finrank_range_projCompress_le_of_span_lt_two_mul` when
\(2 \dim_{\mathbb{C}} K_P > D\). -/
theorem finrank_range_projCompress_le {ι : Type*} (K : ι → Mat)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hdim : D < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ ((1 - P).rank - 1) ^ 2 :=
  finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem
    (fun A hA hAP hAne ↦ (hKPrank A hA hAP hAne).ge)
    (((Submodule.finrank_le _).trans_eq (by simp)).trans_lt hdim)

/-- **Kernel-block compression of larger codimension (Theorem D4, without trace preservation).** For
an orthogonal projection \(P\) with complement \(Q = 1 - P\), if every nonzero matrix in
\(K_P = \{A \in S_1(K) : A P = 0\}\) has rank at least \(\operatorname{rank}(Q)\),
\(1 \le s < \operatorname{rank}(Q)\), and
\(D + s + 1 < 2 \dim_{\mathbb{C}} K_P + \operatorname{rank}(Q)\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} + s + 1 < \operatorname{rank}(Q)^2\). -/
theorem finrank_range_projCompress_add_lt {ι : Type*} (K : ι → Mat)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → (1 - P).rank ≤ A.rank)
    {s : ℕ} (hs : 1 ≤ s) (hsQ : s < (1 - P).rank)
    (hdim : D + s + 1 < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) + (1 - P).rank) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) + s + 1 < (1 - P).rank ^ 2 := by
  by_contra hlt
  have hQh : (1 - P)ᴴ = 1 - P := by simp [hPh]
  have hQidem : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.mul_sub, Matrix.sub_mul, hPidem]
  obtain ⟨b, hb, hbQ, F, hF, hFdim, hab⟩ := exists_vecMulVec_mem_of_finrank_ge hQh hQidem hQh hQidem
    (U := ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
      (rectTwoSidedMul (1 - P) (1 - P)))
    (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩) (c := s + 1) (s := s)
    (by rw [← sq]; omega) (by rw [Nat.add_sub_cancel_left]; omega)
  have hQD := rank_le_width (1 - P)
  have h := two_mul_finrank_rightKernel_add_finrank_le_of_vecMulVec_mem K hPh hKPrank (by omega)
    hb hbQ hF (by omega) hab
  have hE := (Submodule.finrank_le (Submodule.span ℂ {w : Fin D → ℂ |
    ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat),
      ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v})).trans_eq (Module.finrank_fin_fun ℂ)
  omega

/-- **Exact right-projected Kraus complement identity (all dimensions, without trace
preservation).** For every Kraus family \(K\) on \(M_D(\mathbb{C})\) and every matrix
\(P \in M_D(\mathbb{C})\),
\(\dim_{\mathbb{C}}((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(C \mapsto C P)) +
\dim_{\mathbb{C}}\{A P^\dagger : A \in S_1(K)\} = D \operatorname{rank}(P)\). -/
theorem finrank_orth_conjKrausSpan_inf_range_mulRight_eq {ι : Type*} (K : ι → Mat) (P : Mat) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) +
      Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Pᴴ)) =
    D * P.rank := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) (1 : Mat) Pᴴ
  dsimp only at hsum
  have hΦ : (LinearMap.mulLeft ℂ Pᴴᴴ).comp (LinearMap.mulRight ℂ (1 : Mat)) =
      LinearMap.mulLeft ℂ P := by ext M i j; simp
  have hΨ : (LinearMap.mulLeft ℂ (1 : Mat)).comp (LinearMap.mulRight ℂ Pᴴᴴ) =
      LinearMap.mulRight ℂ P := by ext M i j; simp
  rw [hΦ, hΨ, rank_one_mat, Matrix.rank_conjTranspose] at hsum
  have heq : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Pᴴ)) =
      Module.finrank ℂ ((conjKrausSpan K).map (LinearMap.mulLeft ℂ P)) :=
    finrank_eq_of_conjTranspose_iff
      (by
        rintro _ ⟨A, hA, rfl⟩
        exact ⟨Aᴴ, (mem_conjKrausSpan_iff K A).mp hA, by simp [Matrix.conjTranspose_mul]⟩)
      (by
        rintro _ ⟨A, hA, rfl⟩
        exact ⟨Aᴴ, (mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA), by
          simp [Matrix.conjTranspose_mul]⟩)
  rw [heq]; omega

/-- **Rank-four slice sharpening at \(D = 6\) when \(\dim_{\mathbb{C}}\{A P\} \ge 11\) (without
trace preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and a Hermitian
matrix \(P\) of rank \(4\) satisfies \(\dim_{\mathbb{C}}\{A P : A \in S_1(K)\} \ge 11\), then
\(W_P\) avoids rank \(3\) and hence \(\dim_{\mathbb{C}} W_P \le 1\). -/
theorem finrank_projSupportedSubmodule_le_one_of_eq_six_of_rank_eq_four_of_eleven_le_finrank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) (hP4 : P.rank = 4)
    (hLP : 11 ≤ Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P))) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) P) ≤ 1 := by
  let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  let WP := projSupportedSubmodule W P
  have hno3 : ∀ Z ∈ WP, Z ≠ 0 → 3 < Z.rank := by
    intro Z hZ hZne; by_contra hle
    have hZge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1)
    have hZ3 : Z.rank = 3 := by omega
    set LP : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) := (wordSpan K 1).map (LinearMap.mulRight ℂ P)
    have hrn := finrank_map_add_inf_ker LP (LinearMap.mulRight ℂ Z)
    have hran_le : Module.finrank ℂ (LP.map (LinearMap.mulRight ℂ Z)) ≤ 10 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
        (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Z) (t := 1)
        (U := LP.map (LinearMap.mulRight ℂ Z))
        (by rintro _ ⟨M, _, rfl⟩; exact ⟨M, by simp [rectTwoSidedMul]⟩)
        (by
          rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ hne
          have hAZ : A * P * Z = A * Z := by rw [Matrix.mul_assoc, hZ.2.1]
          exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
            (show A * P * Z ∈ _ from hAZ.symm ▸ mul_mem_orth_conjKrausSpan K hA hZ.1) hne)
      rw [rank_one_mat, hZ3] at h; omega
    obtain ⟨_, ⟨⟨A, hA, rfl⟩, hMZ⟩, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := LP ⊓ LinearMap.ker (LinearMap.mulRight ℂ Z)) fun h0 ↦ by
        rw [h0, finrank_bot] at hrn; omega
    have hMpos : 1 ≤ (A * P).rank := one_le_rank_of_ne_zero hMne
    have hAZ0 : A * Z = 0 := by
      rw [← hZ.2.1, ← Matrix.mul_assoc]
      exact hMZ
    have hAP := rank_mul_add_rank_le_of_mul_eq_zero hZ.2.1 hAZ0
    have hM1 : (A * P).rank = 1 := by omega
    have hAZ'_zero : ∀ Z' ∈ WP, A * Z' = 0 := fun Z' hZ' ↦ by
      by_contra hne
      have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI
        (mul_mem_orth_conjKrausSpan K hA hZ'.1) hne
      have hle' : (A * Z').rank ≤ 1 := by
        rw [← hZ'.2.1, ← Matrix.mul_assoc]; exact (Matrix.rank_mul_le_left (A * P) Z').trans_eq hM1
      omega
    have hWP_adj : ∀ X ∈ WP, Xᴴ ∈ WP := fun X hX ↦
      ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hX.1,
        by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hX.2.2,
        by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hX.2.1⟩
    obtain ⟨H, hHWP, hHH, hHne⟩ := Matrix.exists_isHermitian_mem_ne_zero hWP_adj hZ hZne
    have hH4 :=
      four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
        K hPI hHH hHne ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHWP.1)
    have hHle3 := rank_mul_add_rank_le_of_mul_eq_zero hHWP.2.1 (hAZ'_zero H hHWP)
    omega
  have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 3)
    (U := WP) (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩) hno3
  rw [hP4] at hle; exact hle

/-- **Two-step filtration along the kernel of a matrix.** Let `W` be a space of matrices closed
under adjoints, `P` the orthogonal projection onto `ker B` and `Q = 1 - P`. Filtering `W` by
`Z ↦ Q Z Q` and `Z ↦ Q Z` splits its dimension into those of `{Q Z Q}`, of the off-diagonal image
`U'` and of `K_B = {Z ∈ W : B Z = 0}`, and the adjoint of `K_B` maps to `U'` with kernel in the
elements of `W` supported on `P`. -/
theorem finrank_eq_projCompress_filtration {W : Submodule ℂ Mat} (hW : ∀ M ∈ W, Mᴴ ∈ W)
    {B P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let Q := 1 - P
    let U' : Submodule ℂ Mat :=
      (W ⊓ LinearMap.ker (rectTwoSidedMul Q Q)).map (LinearMap.mulLeft ℂ Q)
    let KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    Q.rank = B.rank ∧ (∀ Z : Mat, Q * Z = 0 ↔ B * Z = 0) ∧
    Module.finrank ℂ W =
      Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ U' + Module.finrank ℂ KB ∧
    Module.finrank ℂ KB ≤ Module.finrank ℂ U' + Module.finrank ℂ (projSupportedSubmodule W P) := by
  intro Q U' KB
  have hQrank : Q.rank = B.rank := by
    have hrn := rank_add_rank_of_range_eq_ker hPrange
    have h1 := rank_one_sub_idem hPidem
    change Q.rank = D - P.rank at h1; omega
  have hBQ : B * Q = B := by simp [Q, Matrix.mul_sub, mul_eq_zero_of_range_eq_ker hPrange]
  have hQB_iff : ∀ Z : Mat, Q * Z = 0 ↔ B * Z = 0 := fun Z ↦ by
    constructor
    · intro hQZ; rw [← hBQ, Matrix.mul_assoc, hQZ, Matrix.mul_zero]
    · intro hBZ
      simp [Q, Matrix.sub_mul, proj_mul_eq_self_of_range_eq_ker hPidem hPrange hBZ]
  have hKB : W ⊓ LinearMap.ker (rectTwoSidedMul Q Q) ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q) =
      KB := by
    refine Submodule.ext fun Z ↦ ⟨fun hZ ↦ ⟨hZ.1.1, (hQB_iff Z).1 hZ.2⟩, fun hZ ↦ ?_⟩
    have hQZ : Q * Z = 0 := (hQB_iff Z).2 hZ.2
    exact ⟨⟨hZ.1, by change Q * Z * Q = 0; rw [hQZ, Matrix.zero_mul]⟩, hQZ⟩
  have h₁ := finrank_map_add_inf_ker W (rectTwoSidedMul Q Q)
  have h₂ := finrank_map_add_inf_ker (W ⊓ LinearMap.ker (rectTwoSidedMul Q Q))
    (LinearMap.mulLeft ℂ Q)
  rw [hKB] at h₂
  have hle : (W ⊓ LinearMap.range (rectTwoSidedMul (1 : Mat) Pᴴ)).map (LinearMap.mulLeft ℂ B) ≤
      U'.map (LinearMap.mulLeft ℂ B) := by
    rintro _ ⟨_, ⟨hZ, C, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨hZ, ?_⟩, rfl⟩, ?_⟩
    · change Q * (1 * C * Pᴴ) * Q = 0
      rw [hPh, Matrix.mul_assoc, Matrix.mul_assoc _ P, show P * Q = 0 by
        simp [Q, Matrix.mul_sub, hPidem], Matrix.mul_zero, Matrix.mul_zero]
    · change B * (Q * _) = B * _
      rw [← Matrix.mul_assoc, hBQ]
  have h₃ := finrank_inf_ker_mulLeft_le_add_projSlice hW hPh hPidem hPrange
  have h₄ := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ U')
  exact ⟨hQrank, hQB_iff, by rw [← h₁, ← h₂, add_assoc], h₃.trans (Nat.add_le_add_right h₄ _)⟩

/-- **Splitting of the compression kernel.** Let `W` be a space of matrices closed under adjoints,
`P` the orthogonal projection onto `ker B` and `Q = 1 - P`. The spaces `K_B = {Z ∈ W : B Z = 0}` and
`{Z ∈ W : Z Bᴴ = 0}` meet in the elements of `W` supported on `P`, and they span
`{Z ∈ W : Q Z Q = 0}` as soon as the dimensions add up. -/
theorem inf_ker_projCompress_eq_sup {W : Submodule ℂ Mat} (hW : ∀ M ∈ W, Mᴴ ∈ W)
    {B P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let Q := 1 - P
    let KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    KB ⊓ KBadj = projSupportedSubmodule W P ∧
    (Module.finrank ℂ W + Module.finrank ℂ (projSupportedSubmodule W P) =
        Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + 2 * Module.finrank ℂ KB →
      W ⊓ LinearMap.ker (rectTwoSidedMul Q Q) = KB ⊔ KBadj) := by
  intro Q KB KBadj
  have hBP : B * P = 0 := mul_eq_zero_of_range_eq_ker hPrange
  have hleft : ∀ Z : Mat, B * Z = 0 ↔ P * Z = Z := fun Z ↦
    ⟨proj_mul_eq_self_of_range_eq_ker hPidem hPrange, fun h ↦ by
      rw [← h, ← Matrix.mul_assoc, hBP, Matrix.zero_mul]⟩
  have hright : ∀ Z : Mat, Z * Bᴴ = 0 ↔ Z * P = Z := fun Z ↦ by
    rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose, hleft,
      ← conjTranspose_inj, conjTranspose_mul, conjTranspose_conjTranspose, hPh]
  have hinf : KB ⊓ KBadj = projSupportedSubmodule W P := Submodule.ext fun Z ↦
    ⟨fun hZ ↦ ⟨hZ.1.1, (hleft Z).1 hZ.1.2, (hright Z).1 hZ.2.2⟩,
      fun hZ ↦ ⟨⟨hZ.1, (hleft Z).2 hZ.2.1⟩, hZ.1, (hright Z).2 hZ.2.2⟩⟩
  refine ⟨hinf, fun hdim ↦ (Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_) ?_).symm⟩
  · refine fun Z hZ ↦ ⟨hZ.1, ?_⟩
    change (1 - P) * Z * (1 - P) = 0
    rw [Matrix.sub_mul, Matrix.one_mul, (hleft Z).1 hZ.2, sub_self, Matrix.zero_mul]
  · refine fun Z hZ ↦ ⟨hZ.1, ?_⟩
    change (1 - P) * Z * (1 - P) = 0
    rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, (hright Z).1 hZ.2, sub_self,
      Matrix.mul_zero]
  · have h₁ := Submodule.finrank_sup_add_finrank_inf_eq KB KBadj
    have h₂ := finrank_map_add_inf_ker W (rectTwoSidedMul Q Q)
    rw [hinf, show Module.finrank ℂ KBadj = Module.finrank ℂ KB from
      finrank_inf_ker_mulRight_conjTranspose hW B] at h₁
    omega

/-- **Two-step kernel-compression filtration on \(S(K)^\perp\) (all dimensions, without trace
preservation).** For an orthogonal projection \(P\) onto \(\ker B\) (\(B \in S_1(K)\)) with
complement \(Q = 1 - P\), filtering \(W = S(K)^\perp\) by \(Z \mapsto Q Z Q\) and \(Z \mapsto Q Z\)
splits \(\dim_{\mathbb{C}} W\) into the compressed block \(\{Q Z Q\}\), the off-diagonal image
\(U' \subseteq \operatorname{ran}(C \mapsto Q C P)\) avoiding rank \(1\), and
\(K_B = \{Z \in W : B Z = 0\}\), with bilinear products \(A M\) (\(A P = 0, M \in U'\)) landing
in \((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(C \mapsto C P)\). -/
theorem finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat} (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K)
    let Q := 1 - P
    let U' : Submodule ℂ Mat :=
      (W ⊓ LinearMap.ker (rectTwoSidedMul Q Q)).map (LinearMap.mulLeft ℂ Q)
    let KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    Module.finrank ℂ W =
      Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ U' + Module.finrank ℂ KB ∧
    U' ≤ LinearMap.range (rectTwoSidedMul Q P) ∧
    (∀ M ∈ U', M ≠ 0 → 2 ≤ M.rank) ∧
    Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) ∧
    Module.finrank ℂ KB ≤ (B.rank - 1) * (P.rank - 1) +
      Module.finrank ℂ (projSupportedSubmodule W P) ∧
    (P.rank ≤ 3 → Module.finrank ℂ KB ≤ Module.finrank ℂ U') ∧
    (∀ A ∈ wordSpan K 1, A * P = 0 → ∀ M ∈ U',
      A * M ∈ (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat)) := by
  intro W V Q U' KB
  obtain ⟨hQrank, hQB_iff, hsum_dim, hKB⟩ := finrank_eq_projCompress_filtration
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K) hPh hPidem hPrange
  have hBP : B * P = 0 := (hQB_iff P).mp (by simp [Matrix.sub_mul, hPidem])
  have hQZ_eq_QZP : ∀ Z ∈ W ⊓ LinearMap.ker (rectTwoSidedMul Q Q), Q * Z = Q * Z * P :=
    fun Z hZ ↦ by
      have hQZQ : Q * Z * Q = 0 := hZ.2
      have h1 : Q * Z * (Q + P) = Q * Z := by simp [Q]
      rw [Matrix.mul_add, hQZQ, zero_add] at h1; exact h1.symm
  have hU'_le : U' ≤ LinearMap.range (rectTwoSidedMul Q P) := by
    rintro _ ⟨Z, hZ, rfl⟩; exact ⟨Z, (hQZ_eq_QZP Z hZ).symm⟩
  have hU'_rank : ∀ M ∈ U', M ≠ 0 → 2 ≤ M.rank := by
    rintro _ ⟨Z, hZ, rfl⟩ hne
    have hBZne : B * Z ≠ 0 := fun h0 ↦ hne ((hQB_iff Z).mpr h0)
    have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI
      (mul_mem_orth_conjKrausSpan K hB hZ.1) hBZne
    have hle : (B * Z).rank ≤ (Q * Z).rank := by
      have hBQ : B * Q = B := by simp [Q, Matrix.mul_sub, hBP]
      rw [← hBQ, Matrix.mul_assoc]; exact Matrix.rank_mul_le_right B (Q * Z)
    change 2 ≤ (Q * Z).rank; omega
  have hU'_bound : Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) := by
    rw [← hQrank]
    exact finrank_le_mul_sub_of_le_range_rectTwoSidedMul hU'_le hU'_rank
  have hKB_bound : Module.finrank ℂ KB ≤ (B.rank - 1) * (P.rank - 1) +
      Module.finrank ℂ (projSupportedSubmodule W P) :=
    hKB.trans (Nat.add_le_add_right hU'_bound _)
  have hKB_le_U' : P.rank ≤ 3 → Module.finrank ℂ KB ≤ Module.finrank ℂ U' := fun hP3 ↦ by
    have hWP0 := finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh hP3
    exact hKB.trans_eq (by rw [hWP0, add_zero])
  have hprod_mem : ∀ A ∈ wordSpan K 1, A * P = 0 → ∀ M ∈ U',
      A * M ∈ (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) := by
    rintro A hA hAP _ ⟨Z, hZ, rfl⟩
    have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
    have hAM : A * (Q * Z) = A * Z := by rw [← Matrix.mul_assoc, hAQ]
    have hAM_P : A * (Q * Z) = (A * Z) * P := by
      rw [hQZ_eq_QZP Z hZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAQ]
    exact ⟨hAM.symm ▸ mul_mem_orth_conjKrausSpan K hA hZ.1, A * Z, hAM_P.symm⟩
  exact ⟨hsum_dim, hU'_le, hU'_rank, hU'_bound, hKB_bound, hKB_le_U', hprod_mem⟩

/-- **The block of \(K_B\) from \(\operatorname{ran} B\) to \(\ker B\).** Let \(B \in S_1(K)\), let
\(P\) be the orthogonal projection onto \(\ker B\) and \(Q = 1 - P\), and let
\(K_B = \{Z \in S(K)^\perp : B Z = 0\}\). The kernel of \(Z \mapsto P Z Q\) on \(K_B\) is the space
of elements of \(S(K)^\perp\) supported on \(P\), and every nonzero \(P Z Q\) has rank at least
two. -/
theorem finrank_kerMulLeft_offDiagonal {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hPI : IsPositivityImproving (mapLM K)) {B P : Mat} (hB : B ∈ wordSpan K 1)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    Module.finrank ℂ (KB.map (rectTwoSidedMul P (1 - P))) +
        Module.finrank ℂ (projSupportedSubmodule W P) = Module.finrank ℂ KB ∧
      ∀ Y ∈ KB.map (rectTwoSidedMul P (1 - P)), Y ≠ 0 → 2 ≤ Y.rank := by
  intro W KB
  have hBP : B * P = 0 := mul_eq_zero_of_range_eq_ker hPrange
  have hPZ : ∀ {Z : Mat}, B * Z = 0 → P * Z = Z :=
    proj_mul_eq_self_of_range_eq_ker hPidem hPrange
  have hPZQ : ∀ Z ∈ KB, P * Z * (1 - P) = 0 ↔ Z * P = Z := fun Z hZ ↦ by
    rw [hPZ hZ.2, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm]
  constructor
  · have hker : projSupportedSubmodule W P = KB ⊓ LinearMap.ker (rectTwoSidedMul P (1 - P)) := by
      refine Submodule.ext fun Z ↦ ⟨fun hZ ↦ ?_, fun hZ ↦
        ⟨hZ.1.1, hPZ hZ.1.2, (hPZQ Z hZ.1).1 hZ.2⟩⟩
      have hZB : Z ∈ KB := ⟨hZ.1, by
        change B * Z = 0; rw [← hZ.2.1, ← Matrix.mul_assoc, hBP, Matrix.zero_mul]⟩
      exact ⟨hZB, (hPZQ Z hZB).2 hZ.2.2⟩
    rw [hker]
    exact finrank_map_add_inf_ker KB (rectTwoSidedMul P (1 - P))
  · rintro _ ⟨Z, hZ, rfl⟩ hne
    have hBZ : B * Zᴴ ≠ 0 := fun h0 ↦ hne ((hPZQ Z hZ).2 (by
      simpa [hPh] using congrArg conjTranspose (hPZ h0)))
    have hEq : B * Zᴴ = B * (P * Z * (1 - P))ᴴ := by
      rw [hPZ hZ.2, conjTranspose_mul, ← Matrix.mul_assoc, conjTranspose_sub, conjTranspose_one,
        hPh, Matrix.mul_sub, Matrix.mul_one, hBP, sub_zero]
    have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI (mul_mem_orth_conjKrausSpan K hB
      (conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1)) hBZ
    rw [hEq] at hgt
    exact hgt.trans_le ((rank_mul_le_right _ _).trans_eq (rank_conjTranspose _))

/-- The adjoint of `Kraus.finrank_kerMulLeft_offDiagonal`: the same dimension count and rank bound
hold for the matrices \(Q Z P\) with \(Z \in S(K)^\perp\) and \(Z B^\dagger = 0\). -/
theorem finrank_kerMulRight_offDiagonal {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hPI : IsPositivityImproving (mapLM K)) {B P : Mat} (hB : B ∈ wordSpan K 1)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    Module.finrank ℂ (KBadj.map (rectTwoSidedMul (1 - P) P)) +
        Module.finrank ℂ (projSupportedSubmodule W P) = Module.finrank ℂ KB ∧
      ∀ Y ∈ KBadj.map (rectTwoSidedMul (1 - P) P), Y ≠ 0 → 2 ≤ Y.rank := by
  intro W KB KBadj
  obtain ⟨hdim, hrank⟩ := finrank_kerMulLeft_offDiagonal K hPI hB hPh hPidem hPrange
  have h₁ : ∀ Y ∈ KBadj.map (rectTwoSidedMul (1 - P) P),
      Yᴴ ∈ KB.map (rectTwoSidedMul P (1 - P)) := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨Zᴴ, ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, ?_⟩, ?_⟩
    · simpa using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)
    · change P * Zᴴ * (1 - P) = ((1 - P) * Z * P)ᴴ
      simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPh, Matrix.mul_assoc]
  have h₂ : ∀ Y ∈ KB.map (rectTwoSidedMul P (1 - P)),
      Yᴴ ∈ KBadj.map (rectTwoSidedMul (1 - P) P) := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨Zᴴ, ⟨conjTranspose_mem_orthogonal_confusabilitySpan K hZ.1, ?_⟩, ?_⟩
    · simpa using congrArg conjTranspose (show B * Z = 0 from hZ.2)
    · change (1 - P) * Zᴴ * P = (P * Z * (1 - P))ᴴ
      simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPh, Matrix.mul_assoc]
  refine ⟨by rwa [finrank_eq_of_conjTranspose_iff h₂ h₁], fun Y hY hne ↦ ?_⟩
  rw [← rank_conjTranspose]
  exact hrank _ (h₁ Y hY) (mt conjTranspose_eq_zero.1 hne)

/-- **The two orthogonal parts of the block from \(\ker B\) to \(\operatorname{ran} B\).** Let
\(B \in S_1(K)\), let \(P\) and \(P'\) be the orthogonal projections onto \(\ker B\) and
\(\operatorname{ran} B\), and let \(U'\) be the off-diagonal image \(\{(1 - P) Z\}\) of the
\(Z \in S(K)^\perp\) with \((1 - P) Z (1 - P) = 0\). Then \(P' S_1(K) P\) and \(B U'\) are
Hilbert--Schmidt orthogonal inside \(P' M_D(\mathbb{C}) P\) and \(M \mapsto B M\) is injective on
\(U'\). In particular
\(\dim_{\mathbb{C}}(P' S_1(K) P) + \dim_{\mathbb{C}} U' \le \operatorname{rank}(B) (D -
\operatorname{rank}(B))\). -/
theorem rangeCompress_orthogonal_offDiagonal {ι : Type*} (K : ι → Mat) {B P P' : Mat}
    (hB : B ∈ wordSpan K 1) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let W₀ := W ⊓ LinearMap.ker (rectTwoSidedMul (1 - P) (1 - P))
    let U' : Submodule ℂ Mat := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let S₁₁ : Submodule ℂ Mat := (wordSpan K 1).map (rectTwoSidedMul P' P)
    let BU' : Submodule ℂ Mat := U'.map (LinearMap.mulLeft ℂ B)
    (∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0) ∧
    S₁₁ ⊓ BU' = ⊥ ∧ S₁₁ ⊔ BU' ≤ LinearMap.range (rectTwoSidedMul P' P) ∧
    Module.finrank ℂ BU' = Module.finrank ℂ U' ∧
    Module.finrank ℂ S₁₁ + Module.finrank ℂ U' ≤ B.rank * (D - B.rank) := by
  intro W W₀ U' S₁₁ BU'
  have hP'B := proj_mul_eq_self_of_range_eq hP'idem hP'range
  have hBQ : B * (1 - P) = B := by
    rw [mul_sub, mul_one, mul_eq_zero_of_range_eq_ker hPrange, sub_zero]
  have hU' : ∀ M ∈ U', M * P = M ∧ (1 - P) * M = M ∧ ∃ Z ∈ W, B * M = B * Z := by
    rintro _ ⟨Z, ⟨hZ, hQZQ⟩, rfl⟩
    have h : (1 - P) * Z * (1 - P) = 0 := hQZQ
    rw [mul_sub, mul_one, sub_eq_zero] at h
    refine ⟨h.symm, ?_, Z, hZ, ?_⟩
    · change (1 - P) * ((1 - P) * Z) = (1 - P) * Z
      rw [← mul_assoc, show (1 - P) * (1 - P) = 1 - P by simp [mul_sub, sub_mul, hPidem]]
    · change B * ((1 - P) * Z) = B * Z
      rw [← mul_assoc, hBQ]
  have horth : ∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0 := by
    intro A hA M hM
    obtain ⟨hMP, -, Z, hZ, hBM⟩ := hU' M hM
    calc ((P' * A * P)ᴴ * (B * M)).trace = (Aᴴ * (P' * (B * (M * P)))).trace := by
          rw [conjTranspose_mul, conjTranspose_mul, hPh, hP'h, mul_assoc, trace_mul_comm]
          simp only [mul_assoc]
      _ = (Aᴴ * B * Z).trace := by rw [hMP, hBM, ← mul_assoc P', hP'B, mul_assoc]
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ _
          (conjTranspose_mul_mem_confusabilitySpan K hA hB)
  have hinf : S₁₁ ⊓ BU' = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨A, hA, rfl⟩, ⟨M, hM, hBM⟩⟩
    have h := horth A hA M hM
    rw [show B * M = P' * A * P from hBM] at h
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 h
  have hsup : S₁₁ ⊔ BU' ≤ LinearMap.range (rectTwoSidedMul P' P) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨A, -, rfl⟩
      exact ⟨A, rfl⟩
    · rintro _ ⟨M, hM, rfl⟩
      refine ⟨B * M, ?_⟩
      change P' * (B * M) * P = B * M
      rw [← mul_assoc, hP'B, mul_assoc, (hU' M hM).1]
  have hBU' : Module.finrank ℂ BU' = Module.finrank ℂ U' := by
    have hker : U' ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) = ⊥ := by
      rw [eq_bot_iff]
      rintro M ⟨hM, hBM⟩
      have h := (hU' M hM).2.1
      rw [sub_mul, one_mul, proj_mul_eq_self_of_range_eq_ker hPidem hPrange hBM, sub_self] at h
      exact h.symm
    have h := finrank_map_add_inf_ker U' (LinearMap.mulLeft ℂ B)
    rwa [hker, finrank_bot, add_zero] at h
  refine ⟨horth, hinf, hsup, hBU', ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq S₁₁ BU'
  rw [hinf, finrank_bot, add_zero, hBU'] at h
  have hle := Submodule.finrank_mono hsup
  have hP := rank_add_rank_of_range_eq_ker hPrange
  rw [finrank_range_rectTwoSidedMul, rank_eq_of_range_eq hP'range,
    show P.rank = D - B.rank by omega] at hle
  omega

/-- **Codimension at most \(10\) at \(D = 6\) with \(\operatorname{krausRank}(K) \ge 14\) and a
rank-two Kraus operator (without trace preservation).** -/
theorem
    finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_rank_eq_two_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K)
    {B : Matrix (Fin 6) (Fin 6) ℂ} (hB : B ∈ wordSpan K 1) (hB2 : B.rank = 2) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  by_cases h1 : ∃ A ∈ wordSpan K 1, A.rank = 1
  · obtain ⟨A, hA, hA1⟩ := h1
    exact (finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
      K hPI hA hA1).trans (by omega)
  · push Not at h1
    obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
    have hP4 : P.rank = 4 := by
      have hrn := Matrix.rank_add_finrank_ker B
      omega
    have hQ2 : (1 - P).rank = 2 := by rw [rank_one_sub_idem hPidem, hP4]
    have hsumP : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) +
        Module.finrank ℂ
          (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _) =
        krausRank K := finrank_map_add_inf_ker _ _
    by_cases hKP4 : 4 ≤ Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _)
    · have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
        fun A hA hAP hAne ↦ by
          have hApos := one_le_rank_of_ne_zero hAne
          have hAle := rank_le_rank_one_sub_of_mul_eq_zero hAP
          have hne1 := h1 A hA; omega
      have hq1 := finrank_range_projCompress_le K hPh hPidem hKPrank (by omega)
      rw [hQ2] at hq1
      have hslice3 := finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four K hPI hP4
      obtain ⟨hdimW, _, _, hU'le, hKBle, _, _⟩ :=
        finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
      rw [hB2, hP4] at hU'le hKBle; omega
    · have hLP11 : 11 ≤ Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) := by omega
      have hslice1 :=
        finrank_projSupportedSubmodule_le_one_of_eq_six_of_rank_eq_four_of_eleven_le_finrank
          K hPI hPh hP4 hLP11
      have hle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel_projSlice
        K hPI hB hPh hPidem hPrange
      rw [hB2] at hle; omega

/-! ### Sharpened \(D = 5\) bounds via Engine 2 and Engine 4 -/

/-- **Codimension at most \(3\) at \(D = 5\) from a rank-one Kraus operator (without trace
preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_three_of_eq_five_of_exists_rank_one
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A ∈ wordSpan K 1) (hA1 : A.rank = 1) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) ≤ 3 := by
  obtain ⟨P, _, _, hP4, hWle⟩ :=
    exists_orthProj_rank_sub_one_le_projSupported_of_rank_one K hPI hA hA1
  obtain ⟨B, hB, hBPne, hBPle⟩ :=
    exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 2) (by omega) (by rw [hP4]; omega)
  have hBPpos := one_le_rank_of_ne_zero hBPne
  have hWP := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
  rw [hP4] at hWP
  exact (Submodule.finrank_mono hWle).trans (by omega)

/-- **Codimension at most \(5\) at \(D = 5\) for \(\operatorname{krausRank}(K) \ge 11\) (without
trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_five_of_eq_five_of_eleven_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 11 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) ≤ 5 := by
  by_cases h1 : ∃ A ∈ wordSpan K 1, A.rank = 1
  · obtain ⟨A, hA, hA1⟩ := h1
    exact (finrank_orthogonal_confusabilitySpan_le_three_of_eq_five_of_exists_rank_one
      K hPI hA hA1).trans (by omega)
  · push Not at h1
    by_cases hex3 :
        ∃ Z ∈ (Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K), Z.rank = 3
    · obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
      obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
        exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
      have hBpos := one_le_rank_of_ne_zero hBne
      have hB2 : B.rank = 2 := by have := h1 B hB; omega
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
      have hP3 : P.rank = 3 := by
        have hrn := Matrix.rank_add_finrank_ker B
        omega
      have hQ2 : (1 - P).rank = 2 := by rw [rank_one_sub_idem hPidem, hP3]
      set KP : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
        wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
      have hKP_ge3 : 3 ≤ Module.finrank ℂ KP := by
        have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ₀
        rw [hZ₀3] at hker
        rw [ker_mulRight_eq_of_range_eq
          (range_eq_of_range_eq_ker_of_rank_le hPrange hBZ₀ (by omega))] at hker
        change _ ≤ Module.finrank ℂ KP at hker
        omega
      have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
        fun A hA hAP hAne ↦ by
          have hApos := one_le_rank_of_ne_zero hAne
          have hAle := rank_le_rank_one_sub_of_mul_eq_zero hAP
          have hn1 := h1 A hA; omega
      have hq1 := finrank_range_projCompress_le K hPh hPidem hKPrank
        (show 5 < 2 * Module.finrank ℂ KP by omega)
      rw [hQ2] at hq1
      have hWP0 := finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh (by omega)
      obtain ⟨hdimW, _, _, hU'le, hKBle, _, _⟩ :=
        finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
      rw [hB2, hP3] at hU'le hKBle; rw [hWP0] at hKBle; omega
    · push Not at hex3
      have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 5) (n := 5) (r := 3)
        ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
          have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
          have hne := hex3 Z hZ; omega
      omega

end Kraus

end
