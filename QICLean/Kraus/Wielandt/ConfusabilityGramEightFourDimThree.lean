/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourMatching

/-!
# \((8, 4)\) Gram-span \(\dim T \le 3\) closure and non-scalar decoupled-reflection obstruction

Completes the elementary closure of the \(\dim_{\mathbb{C}} T \le 3\) regime for
constant-rank-\(4\) subspaces \(K \subseteq M_{8 \times 4}(\mathbb{C})\) and closes the
non-scalar decoupled-reflection \(\dim_{\mathbb{C}} T = 4\) branch:

1. **Complete \(\dim T \le 3\) closure at \((8, 4)\):** every \(4\)-dimensional
   constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span
   \(T\) avoids ranks \(1\) and \(2\) satisfies \(\dim_{\mathbb{C}} T \ge 4\) (combining
   orthogonal-pair normalization with the scalar quotient and non-scalar matching-graph
   obstructions).
2. **Closure of the non-scalar decoupled-reflection branch:** if
   \(P = \operatorname{diag}(p_0, \dots, p_3) > 0\) has pairwise distinct diagonal entries
   and \([M; \alpha P^{-1} M] \in K\) has Hermitian \(M \notin \operatorname{span}\{I_4, P^2\}\)
   with \(M(I_4 + |\alpha|^2 P^{-2}) M \in \operatorname{span}\{I_4, P^2, M\}\) and a
   connected component of size \(\ge 3\) in the off-diagonal support graph of \(M\), then
   \(M\) is singular, contradicting constant rank \(4\).
3. **Orthonormal Hermitian basis in \(M_4(\mathbb{C})\):** Gram--Schmidt orthonormalization
   of three \(\mathbb{R}\)-linearly independent Hermitian matrices in a real subspace of
   dimension at most \(3\).

**Scope restriction (general dimension \(D \ge 6\)):** closes \(\dim T \le 3\) and the
connected-component-\(\ge 3\) non-scalar decoupled-reflection branch of the \((8, 4)\)
Gram-span obstruction; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.four_le_finrank_gramSpan_of_eq_eight_four`
* `Kraus.not_decoupled_reflection_of_nonscalar_gramSpan_eq_four`
* `Kraus.exists_orthonormal_basis_of_finrank_le_three_hermitian`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-- Two further elements of a four-dimensional subspace complete an independent pair. -/
private lemma exists_complement_pair_d3 {K4 : Submodule ℂ Mat84}
    (hK4_dim : Module.finrank ℂ K4 = 4) {A₀ A₁ : Mat84} (hli01 : LinearIndependent ℂ ![A₀, A₁]) :
    ∃ A₂ ∈ K4, ∃ A₃ ∈ K4, ∀ α β μ ν : ℂ, (α ≠ 0 ∨ β ≠ 0) →
      α • A₂ + β • A₃ - μ • A₀ - ν • A₁ ≠ 0 := by
  let S01 : Submodule ℂ Mat84 := Submodule.span ℂ ({A₀, A₁} : Set Mat84)
  have hS01_dim : Module.finrank ℂ S01 = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({A₀, A₁} : Set Mat84)) = 2
    rw [show ({A₀, A₁} : Set Mat84) = Set.range ![A₀, A₁] by ext x; simp [or_comm],
      finrank_span_eq_card hli01, Fintype.card_fin]
  obtain ⟨A₂, hA₂4, hA₂not⟩ : ∃ A₂ ∈ K4, A₂ ∉ S01 := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show K4 ≤ S01 from hall); omega
  let S012 : Submodule ℂ Mat84 := S01 ⊔ Submodule.span ℂ {A₂}
  have hS012_dim : Module.finrank ℂ S012 = 3 := by
    have hdisj : S01 ⊓ Submodule.span ℂ {A₂} = ⊥ := by
      rw [eq_bot_iff]; rintro X ⟨hX01, hX2⟩; rw [Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX2
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [inv_smul_smul₀ hc] using S01.smul_mem c⁻¹ hX01) hA₂not
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S01 (Submodule.span ℂ {A₂})
    have hA₂ne : A₂ ≠ 0 := fun h0 ↦ hA₂not (h0 ▸ S01.zero_mem)
    rw [hdisj, finrank_bot, add_zero, hS01_dim, finrank_span_singleton hA₂ne] at hgr; exact hgr
  obtain ⟨A₃, hA₃4, hA₃not⟩ : ∃ A₃ ∈ K4, A₃ ∉ S012 := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show K4 ≤ S012 from hall); omega
  have hcomb_ne : ∀ α β μ ν : ℂ, (α ≠ 0 ∨ β ≠ 0) →
      α • A₂ + β • A₃ - μ • A₀ - ν • A₁ ≠ 0 := fun α β μ ν hab h0 ↦ by
    have hmem01 : μ • A₀ + ν • A₁ ∈ S01 :=
      S01.add_mem (S01.smul_mem μ (Submodule.subset_span (Or.inl rfl)))
        (S01.smul_mem ν (Submodule.subset_span (Or.inr rfl)))
    have heq : α • A₂ + β • A₃ = μ • A₀ + ν • A₁ := by
      have := eq_of_sub_eq_zero h0; rw [sub_eq_iff_eq_add] at this; rw [this, add_comm]
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := hab.resolve_right (not_not.mpr hβ)
      rw [hβ, zero_smul, add_zero] at heq
      have h2 := S01.smul_mem α⁻¹ (heq.symm ▸ hmem01)
      rw [inv_smul_smul₀ hα] at h2
      exact hA₂not h2
    · have hβ3 : β • A₃ ∈ S012 := by
        have h1 : β • A₃ = (μ • A₀ + ν • A₁) - α • A₂ := eq_sub_of_add_eq' heq
        rw [h1]
        exact S012.sub_mem (Submodule.mem_sup_left hmem01)
          (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self A₂)))
      exact hA₃not (by simpa [inv_smul_smul₀ hβ] using S012.smul_mem β⁻¹ hβ3)
  exact ⟨A₂, hA₂4, A₃, hA₃4, hcomb_ne⟩

/-- Self-adjointness and the rank bound transported along a congruence by an invertible `M`. -/
private lemma map_congr_props_d3 {Ksub : Submodule ℂ Mat84} {M Minv : Mat4}
    (hMinvM : Minv * M = 1) (hMMinv : M * Minv = 1)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    let T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
    let T' : Submodule ℂ Mat4 := T.map (rectTwoSidedMul Mᴴ M)
    (∀ X ∈ T', Xᴴ ∈ T') ∧ ∀ X ∈ T', X ≠ 0 → 3 ≤ X.rank := by
  intro T T'
  refine ⟨?_, ?_⟩
  · rintro _ ⟨X, hXT, rfl⟩
    have hXadj : Xᴴ ∈ T := by
      induction hXT using Submodule.span_induction with
      | mem _ hx => obtain ⟨A, hA, B, hB, rfl⟩ := hx
                    exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
      | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
    exact ⟨Xᴴ, hXadj, by
      change Mᴴ * Xᴴ * M = (Mᴴ * X * M)ᴴ; simp [conjTranspose_mul, mul_assoc]⟩
  · rintro _ ⟨X, hXT, rfl⟩ hne
    have hXne : X ≠ 0 := fun h0 ↦ hne (by change Mᴴ * X * M = 0; rw [h0, mul_zero, zero_mul])
    have hMinvh : Mᴴ * Minvᴴ = 1 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose hMinvM
    have hMinvh' : Minvᴴ * Mᴴ = 1 := mul_eq_one_comm.mp hMinvh
    have hrk : (Mᴴ * X * M).rank = X.rank := le_antisymm
      ((rank_mul_le_left (Mᴴ * X) M).trans (rank_mul_le_right Mᴴ X))
      (by have hXeq : X = Minvᴴ * (Mᴴ * X * M) * Minv := by
            simp only [mul_assoc, ← mul_assoc Minvᴴ Mᴴ, hMinvh', one_mul, hMMinv, mul_one]
          conv_lhs => rw [hXeq]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Minvᴴ _))
    change 3 ≤ (Mᴴ * X * M).rank; rw [hrk]; exact hTno2 X hXT hXne

/-! ### Complete closure of \(\dim T \le 3\) at \((8, 4)\) -/

/-- **Closure of \(\dim_{\mathbb{C}} T \le 3\) for \((8, 4)\) constant-rank-\(4\) subspaces.**
Every complex subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) of dimension at least \(4\)
whose nonzero elements all have rank \(4\), and whose Gram span
\(T = \operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K\} \subseteq M_4(\mathbb{C})\)
avoids ranks \(1\) and \(2\), satisfies \(\dim_{\mathbb{C}} T \ge 4\). -/
theorem four_le_finrank_gramSpan_of_eq_eight_four
    {Ksub : Submodule ℂ Mat84} (hdim : 4 ≤ Module.finrank ℂ Ksub)
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    4 ≤ Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) := by
  by_contra hlt
  set T : Submodule ℂ Mat4 :=
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hT3 : Module.finrank ℂ T ≤ 3 := by omega
  let bK := Module.finBasis ℂ Ksub
  let emb : Fin 4 → Fin (Module.finrank ℂ Ksub) := fun j ↦ ⟨j.val, by omega⟩
  have hK4_li : LinearIndependent ℂ (fun j : Fin 4 ↦ (bK (emb j)).val) :=
    (bK.linearIndependent.comp emb
      (fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h))).map'
      Ksub.subtype (Submodule.ker_subtype Ksub)
  let K4 : Submodule ℂ Mat84 := Submodule.span ℂ (Set.range fun j : Fin 4 ↦ (bK (emb j)).val)
  have hK4_le : K4 ≤ Ksub :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bK (emb j)).property)
  have hK4_dim : Module.finrank ℂ K4 = 4 := by rw [finrank_span_eq_card hK4_li, Fintype.card_fin]
  have hT4_le : Submodule.span ℂ {X : Mat4 | ∃ A ∈ K4, ∃ B ∈ K4, X = Aᴴ * B} ≤ T :=
    Submodule.span_mono
      (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact ⟨A, hK4_le hA, B, hK4_le hB, rfl⟩)
  obtain ⟨A₀, hA₀4, A₁, hA₁4, hA₀ne, hA₁ne, hA₀₁⟩ :=
    exists_orthogonal_pair_of_gramSpan_le_finrank (Ksub := K4) (by omega)
      ((Submodule.finrank_mono hT4_le).trans (by omega))
  have hinj_A : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin, hrank A hA hAne] at hrn; omega
  obtain ⟨M, Minv, p, Ublk, hMinvM, hMMinv, hp_pos, hC₀₀, hC₀₁, hC₁₁, _,
    hUblk_Ublkh, _, hUblk_eq⟩ := exists_simulDiag_of_orthogonal_fullRank_pair (n := 4)
      (hinj_A A₀ (hK4_le hA₀4) hA₀ne) (hinj_A A₁ (hK4_le hA₁4) hA₁ne) hA₀₁
  let C₀ := A₀ * M; let C₁ := A₁ * M
  change C₀ᴴ * C₀ = 1 at hC₀₀
  change C₀ᴴ * C₁ = 0 at hC₀₁
  have hli01 : LinearIndependent ℂ ![A₀, A₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hval : c 0 • A₀ + c 1 • A₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h1 : C₀ᴴ * ((c 0 • A₀ + c 1 • A₁) * M) = 0 := by
      rw [hval, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, show C₀ᴴ * (A₀ * M) = 1 from hC₀₀, show C₀ᴴ * (A₁ * M) = 0 from hC₀₁,
      smul_zero, add_zero] at h1
    have hc0 : c 0 = 0 := by simpa using congrFun (congrFun h1 0) 0
    rw [hc0, zero_smul, zero_add] at hval
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hval).resolve_right hA₁ne
    fin_cases j <;> assumption
  obtain ⟨A₂, hA₂4, A₃, hA₃4, hcomb_ne⟩ := exists_complement_pair_d3 hK4_dim hli01
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  change C₁ᴴ * C₁ = P2 at hC₁₁
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hP2_eq : P * P = P2 := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  let C₂ := A₂ * M; let C₃ := A₃ * M
  let T' : Submodule ℂ Mat4 := T.map (rectTwoSidedMul Mᴴ M)
  have hT'_dim : Module.finrank ℂ T' ≤ 3 := (Submodule.finrank_map_le _ _).trans hT3
  obtain ⟨hT'_adj, hT'_no2⟩ := map_congr_props_d3 (Ksub := Ksub) hMinvM hMMinv hTno2
  have hmemT' : ∀ A ∈ K4, ∀ B ∈ K4, (A * M)ᴴ * (B * M) ∈ T' := fun A hA B hB ↦
    ⟨Aᴴ * B, Submodule.subset_span ⟨A, hK4_le hA, B, hK4_le hB, rfl⟩, by
      change Mᴴ * (Aᴴ * B) * M = (A * M)ᴴ * (B * M)
      simp [conjTranspose_mul, Matrix.mul_assoc]⟩
  have hI_T' : (1 : Mat4) ∈ T' := hC₀₀ ▸ hmemT' A₀ hA₀4 A₀ hA₀4
  have hP2_T' : P2 ∈ T' := hC₁₁ ▸ hmemT' A₁ hA₁4 A₁ hA₁4
  let U₂ : Mat4 := C₀ᴴ * C₂; let V₂ : Mat4 := (C₁ * Pinv)ᴴ * C₂
  let U₃ : Mat4 := C₀ᴴ * C₃; let V₃ : Mat4 := (C₁ * Pinv)ᴴ * C₃
  have hUblk_C :
      ∀ X : Mat84, Ublkᴴ * X = stackMat4 (C₀ᴴ * X) ((C₁ * Pinv)ᴴ * X) := fun X ↦ by
    ext i j; by_cases hi : i.val < 4
    · simp only [stackMat4, of_apply, hi, ↓reduceDIte]; rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [conjTranspose_apply, hUblk_eq, hi, ↓reduceDIte]; rfl
    · simp only [stackMat4, of_apply, hi, ↓reduceDIte]; rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [conjTranspose_apply, hUblk_eq, hi, ↓reduceDIte]; rfl
  have hUblk_C₀ : Ublkᴴ * C₀ = stackMat4 1 0 := by
    rw [hUblk_C, hC₀₀]; refine congrArg (stackMat4 _) ?_
    rw [conjTranspose_mul, Matrix.mul_assoc,
      show C₁ᴴ * C₀ = 0 by simpa [conjTranspose_mul] using congrArg conjTranspose hC₀₁,
      Matrix.mul_zero]
  have hUblk_C₁ : Ublkᴴ * C₁ = stackMat4 0 P := by
    rw [hUblk_C, hC₀₁]; refine congrArg (stackMat4 _) ?_
    rw [conjTranspose_mul, hPinv_h, Matrix.mul_assoc, hC₁₁, ← hP2_eq,
      ← mul_assoc, hPinvP, one_mul]
  have hU₂_T' : U₂ ∈ T' := hmemT' A₀ hA₀4 A₂ hA₂4
  have hU₃_T' : U₃ ∈ T' := hmemT' A₀ hA₀4 A₃ hA₃4
  have hPV₂_T' : P * V₂ ∈ T' := by
    have hEq : P * V₂ = C₁ᴴ * C₂ := by
      simp only [V₂, conjTranspose_mul, hPinv_h, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    rw [hEq]; exact hmemT' A₁ hA₁4 A₂ hA₂4
  have hPV₃_T' : P * V₃ ∈ T' := by
    have hEq : P * V₃ = C₁ᴴ * C₃ := by
      simp only [V₃, conjTranspose_mul, hPinv_h, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    rw [hEq]; exact hmemT' A₁ hA₁4 A₃ hA₃4
  have hno_common : ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) →
      ∀ v : Fin 4 → ℂ, v ≠ 0 →
        ¬ ((∃ μ : ℂ, (α • U₂ + β • U₃) *ᵥ v = μ • v) ∧
           (∃ ν : ℂ, (α • (Pinv * V₂) + β • (Pinv * V₃)) *ᵥ v = ν • v)) := by
    rintro α β hab v hvne ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩
    let Dcomb := α • A₂ + β • A₃ - μ • A₀ - ν • A₁
    have hDmem : Dcomb ∈ Ksub :=
      hK4_le (K4.sub_mem (K4.sub_mem (K4.add_mem (K4.smul_mem α hA₂4) (K4.smul_mem β hA₃4))
        (K4.smul_mem μ hA₀4)) (K4.smul_mem ν hA₁4))
    have hDne : Dcomb ≠ 0 := hcomb_ne α β μ ν hab
    have hMv : M *ᵥ v ≠ 0 := fun h0 ↦
      hvne (by simpa [mulVec_mulVec, hMinvM] using congrArg (Minv *ᵥ ·) h0)
    have hUD : Ublkᴴ * (Dcomb * M) =
        stackMat4 ((α • U₂ + β • U₃) - μ • 1)
          ((α • V₂ + β • V₃) - ν • P) := by
      have hDM : Dcomb * M = α • C₂ + β • C₃ - μ • C₀ - ν • C₁ := by
        simp [Dcomb, C₀, C₁, C₂, C₃, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul]
      rw [hDM, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_smul, hUblk_C₀, hUblk_C₁, hUblk_C C₂, hUblk_C C₃]
      ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, U₂, V₂, U₃, V₃, hi]
    have hkill : (Ublkᴴ * (Dcomb * M)) *ᵥ v = 0 := by
      rw [hUD, stackMat4_mulVec_eq_zero_iff]; refine ⟨?_, ?_⟩
      · rw [sub_mulVec, hμ, smul_mulVec, one_mulVec, sub_self]
      · have hV : (α • V₂ + β • V₃) *ᵥ v = ν • (P *ᵥ v) := by
          have h1 := congrArg (P *ᵥ ·) hν
          rw [mulVec_smul, mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            ← mul_assoc, ← mul_assoc, hPPinv, one_mul, one_mul] at h1
          exact h1
        rw [sub_mulVec, hV, smul_mulVec, sub_self]
    have hDMv : Dcomb *ᵥ (M *ᵥ v) = 0 := by
      rw [mulVec_mulVec]
      have := congrArg (Ublk *ᵥ ·) hkill
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, hUblk_Ublkh, Matrix.one_mul, mulVec_zero] at this
    exact hMv (hinj_A Dcomb hDmem hDne (by simpa using hDMv))
  by_cases hnon : ∃ i j : Fin 4, p i ≠ p j
  · refine not_nonscalar_gramSpan_le_three_of_eq_eight_four hT'_dim hT'_adj hT'_no2
      hp_pos hnon hI_T' hP2_T' hU₂_T' hU₃_T' hPV₂_T' hPV₃_T' ?_ hno_common
    intro α β a b γ δ c d
    let X₁ := α • A₂ + β • A₃ - a • A₀ - b • A₁
    let X₂ := γ • A₂ + δ • A₃ - c • A₀ - d • A₁
    have hX₁ : X₁ ∈ K4 := K4.sub_mem (K4.sub_mem (K4.add_mem (K4.smul_mem α hA₂4)
      (K4.smul_mem β hA₃4)) (K4.smul_mem a hA₀4)) (K4.smul_mem b hA₁4)
    have hX₂ : X₂ ∈ K4 := K4.sub_mem (K4.sub_mem (K4.add_mem (K4.smul_mem γ hA₂4)
      (K4.smul_mem δ hA₃4)) (K4.smul_mem c hA₀4)) (K4.smul_mem d hA₁4)
    have hUX : ∀ (s t u v : ℂ),
        Ublkᴴ * ((s • A₂ + t • A₃ - u • A₀ - v • A₁) * M) =
          stackMat4 (s • U₂ + t • U₃ - u • 1)
            (s • V₂ + t • V₃ - v • P) := fun s t u v ↦ by
      have h1 : (s • A₂ + t • A₃ - u • A₀ - v • A₁) * M =
          s • C₂ + t • C₃ - u • C₀ - v • C₁ := by
        simp [C₀, C₁, C₂, C₃, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul]
      rw [h1, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_smul, hUblk_C₀, hUblk_C₁, hUblk_C C₂, hUblk_C C₃]
      ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, U₂, V₂, U₃, V₃, hi]
    have hEq : (α • U₂ + β • U₃ - a • 1)ᴴ * (γ • U₂ + δ • U₃ - c • 1) +
        (α • V₂ + β • V₃ - b • P)ᴴ * (γ • V₂ + δ • V₃ - d • P) =
        (X₁ * M)ᴴ * (X₂ * M) := by
      rw [← stackMat4_conjTranspose_mul, ← hUX α β a b, ← hUX γ δ c d, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Ublk, hUblk_Ublkh,
        Matrix.one_mul]
    dsimp only; rw [hEq]; exact hmemT' X₁ hX₁ X₂ hX₂
  · push Not at hnon
    let p₀ : ℝ := p 0
    have hp₀ : (p₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
    have hP_eq : P = (p₀ : ℂ) • (1 : Mat4) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [P, p₀, hnon i 0]
      · simp [P, one_apply_ne hij, hij]
    have hPinv_eq : Pinv = ((p₀ : ℂ)⁻¹) • (1 : Mat4) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Pinv, p₀, hnon i 0]
      · simp [Pinv, one_apply_ne hij, hij]
    have hW₂_T' : Pinv * V₂ ∈ T' := by
      have hEq : Pinv * V₂ = ((p₀ : ℂ)⁻¹ * (p₀ : ℂ)⁻¹) • (P * V₂) := by
        simp only [hPinv_eq, hP_eq, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        congr 1; field_simp [hp₀]
      rw [hEq]; exact T'.smul_mem _ hPV₂_T'
    have hW₃_T' : Pinv * V₃ ∈ T' := by
      have hEq : Pinv * V₃ = ((p₀ : ℂ)⁻¹ * (p₀ : ℂ)⁻¹) • (P * V₃) := by
        simp only [hPinv_eq, hP_eq, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        congr 1; field_simp [hp₀]
      rw [hEq]; exact T'.smul_mem _ hPV₃_T'
    obtain ⟨α, β, hab, v, hvne, hμ, hν⟩ := exists_common_eigenvector_of_quotient_le_two
      hI_T' hT'_dim hU₂_T' hU₃_T' hW₂_T' hW₃_T'
    exact hno_common α β hab v hvne ⟨hμ, hν⟩

/-! ### Closure of the non-scalar decoupled-reflection branch at \((8, 4)\) -/

/-- Linear independence of \(I_4, P^2, M\) for \(M\) outside \(\operatorname{span}\{I_4, P^2\}\). -/
private lemma linearIndependent_one_sq_mat_d3 {p : Fin 4 → ℝ}
    (ht_inj : Function.Injective fun j ↦ p j ^ 2) {M : Mat4}
    (hMnot : M ∉ Submodule.span ℂ
      ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ))} : Set Mat4)) :
    LinearIndependent ℂ ![(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)), M] := by
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  change LinearIndependent ℂ ![(1 : Mat4), P2, M]
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hsum : c 0 • (1 : Mat4) + c 1 • P2 + c 2 • M = 0 := by
    simpa [Fin.sum_univ_three] using hc
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hMeq : M = (-(c 0 / c 2)) • (1 : Mat4) + (-(c 1 / c 2)) • P2 := by
      ext i j; have h := congrFun (congrFun hsum i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
      field_simp [hne]; linear_combination h
    exact hMnot (hMeq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      (Or.inl rfl))) (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))))
  rw [hc2, zero_smul, add_zero] at hsum
  have hdiag : ∀ j : Fin 4, c 0 + c 1 * (t j : ℂ) = 0 := fun j ↦ by
    simpa [P2, t] using congrFun (congrFun hsum j) j
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination hdiag 0 - hdiag 1 :
    c 1 * ((t 0 : ℂ) - (t 1 : ℂ)) = 0)).resolve_right
      (sub_ne_zero.mpr (by exact_mod_cast fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (ht_inj h)))
  have hc0 : c 0 = 0 := by have h0 := hdiag 0; rw [hc1, zero_mul, add_zero] at h0; exact h0
  fin_cases k; exacts [hc0, hc1, hc2]

/-- Real coefficients of a Hermitian matrix in an independent Hermitian triple. -/
private lemma coeff_eq_re_d3 {P2 M X : Mat4} (hli : LinearIndependent ℂ ![(1 : Mat4), P2, M])
    (hP2h : P2ᴴ = P2) (hMh : Mᴴ = M) (hXh : Xᴴ = X) {c : Fin 3 → ℂ}
    (hMsq_eq : X = c 0 • (1 : Mat4) + c 1 • P2 + c 2 • M) : ∀ k : Fin 3, c k = ((c k).re : ℂ) := by
  intro k
  have hdiff : (c 0 - star (c 0)) • (1 : Mat4) + (c 1 - star (c 1)) • P2 +
      (c 2 - star (c 2)) • M = 0 := by
    have h1 : (c 0 • (1 : Mat4) + c 1 • P2 + c 2 • M)ᴴ =
        c 0 • (1 : Mat4) + c 1 • P2 + c 2 • M := by rw [← hMsq_eq, hXh]
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hP2h, hMh] at h1
    ext i j; have h := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
    linear_combination -h
  have h0 := Fintype.linearIndependent_iff.mp hli
    ![c 0 - star (c 0), c 1 - star (c 1), c 2 - star (c 2)]
    (by simpa [Fin.sum_univ_three] using hdiff) k
  have hck : c k - star (c k) = 0 := by fin_cases k <;> exact h0
  apply Complex.ext
  · simp
  · have := congrArg Complex.im hck
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im,
      Complex.ofReal_im] at this ⊢; linarith

/-- **Closure of the non-scalar decoupled-reflection branch at \((8, 4)\).** If
\(p : \operatorname{Fin} 4 \to \mathbb{R}_{>0}\) is injective,
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) has constant rank \(4\) on \(K \setminus \{0\}\),
\([I_4; 0] \in K\), and \(B = [M; \alpha P^{-1} M] \in K\) satisfies \(M^\dagger = M\),
\(M \notin \operatorname{span}_{\mathbb{C}}\{I_4, P^2\}\),
\(M (I_4 + |\alpha|^2 P^{-2}) M \in \operatorname{span}_{\mathbb{C}}\{I_4, P^2, M\}\), and the
off-diagonal support graph of \(M\) has a path of length \(2\) (equivalently, a connected
component of size at least \(3\)), then a contradiction follows. -/
theorem not_decoupled_reflection_of_nonscalar_gramSpan_eq_four
    {Ksub : Submodule ℂ Mat84} (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {M : Mat4} {α : ℂ}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hB : stackMat4 M (α • (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * M)) ∈ Ksub)
    (hMh : Mᴴ = M)
    (hMnot : M ∉ Submodule.span ℂ
      ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ))} : Set Mat4))
    (hMsq : M * (1 + ((‖α‖ ^ 2 : ℝ) : ℂ) •
        (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * diagonal (fun j ↦ ((p j)⁻¹ : ℂ)))) * M ∈
      Submodule.span ℂ
        ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)), M} : Set Mat4))
    (hpath : ∃ i₀ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      M i₀ i₁ ≠ 0 ∧ M i₁ i₂ ≠ 0) : False := by
  let Pinv : Mat4 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let B : Mat84 := stackMat4 M (α • (Pinv * M))
  have hinj_K : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin, hrank A hA hAne] at hrn; omega
  by_cases hα : α = 0
  · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue M.mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    let Dcomb := B - μ • stackMat4 1 0
    have hDmem : Dcomb ∈ Ksub := Ksub.sub_mem hB (Ksub.smul_mem μ hA₀)
    have hDne : Dcomb ≠ 0 := fun h0 ↦ hMnot <| by
      have hMeq : M = μ • (1 : Mat4) := Matrix.ext fun i j ↦ by
        have h := congrFun (congrFun h0 ⟨i.val, by omega⟩) j
        simpa [Dcomb, B, stackMat4, i.isLt, sub_eq_zero] using h
      rw [hMeq]; exact Submodule.smul_mem _ μ (Submodule.subset_span (Or.inl rfl))
    have hDeq : Dcomb = stackMat4 (M - μ • 1) 0 := by
      ext i j; by_cases hi : i.val < 4 <;> simp [Dcomb, B, hα, stackMat4, hi]
    have hkill : Dcomb *ᵥ v = 0 := by
      rw [hDeq, stackMat4_mulVec_eq_zero_iff]
      exact ⟨by rw [sub_mulVec, show M *ᵥ v = μ • v from hveig.apply_eq_smul, smul_mulVec,
        one_mulVec, sub_self], zero_mulVec v⟩
    exact hveig.2 (hinj_K Dcomb hDmem hDne (by simpa using hkill))
  · let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
    have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp j)
    have ht_inj : Function.Injective t := fun i j hij ↦ hp_inj (by nlinarith [hp i, hp j])
    let s : ℝ := ‖α‖ ^ 2
    have hs_pos : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hα)
    let d : Fin 4 → ℝ := fun j ↦ 1 + s * (t j)⁻¹
    have hd_pos : ∀ j, 0 < d j := fun j ↦ by
      have := mul_pos hs_pos (inv_pos.mpr (ht_pos j)); linarith
    let D₁ : Mat4 := diagonal fun j ↦ (d j : ℂ)
    have hD₁_eq : 1 + ((‖α‖ ^ 2 : ℝ) : ℂ) • (Pinv * Pinv) = D₁ := by
      rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [D₁, d, s, t, sq]
      · simp [D₁, one_apply_ne hij, hij]
    rw [hD₁_eq] at hMsq
    have hli_IP2M : LinearIndependent ℂ ![(1 : Mat4), P2, M] :=
      linearIndependent_one_sq_mat_d3 ht_inj hMnot
    have hmem_range : M * D₁ * M ∈ Submodule.span ℂ (Set.range ![(1 : Mat4), P2, M]) := by
      rwa [show ({(1 : Mat4), P2, M} : Set Mat4) = Set.range ![(1 : Mat4), P2, M] by
        ext x; simp [or_comm, or_left_comm]] at hMsq
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_range
    obtain ⟨c, hc⟩ := hmem_range
    have hMsq_eq : M * D₁ * M = c 0 • (1 : Mat4) + c 1 • P2 + c 2 • M := by
      rw [← hc, Fin.sum_univ_three]; simp [add_assoc]
    have hD₁h : D₁ᴴ = D₁ := diagonal_conjTranspose_ofReal d
    have hP2h : P2ᴴ = P2 := diagonal_conjTranspose_ofReal fun j ↦ p j ^ 2
    have hc_real := coeff_eq_re_d3 hli_IP2M hP2h hMh
      (by simp only [conjTranspose_mul, hMh, hD₁h, mul_assoc]) hMsq_eq
    let aR : ℝ := (c 0).re; let bR : ℝ := (c 1).re; let cR : ℝ := (c 2).re
    have hMsq_R :
        M * D₁ * M = (aR : ℂ) • (1 : Mat4) + (bR : ℂ) • P2 + (cR : ℂ) • M := by
      rw [hMsq_eq, hc_real 0, hc_real 1, hc_real 2]
    let Dsq : Mat4 := diagonal fun j ↦ (Real.sqrt (d j) : ℂ)
    let Dinv : Mat4 := diagonal fun j ↦ ((d j)⁻¹ : ℂ)
    have hDsq_mul : Dsq * Dsq = D₁ := by
      rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [D₁, diagonal_apply_eq]
        exact_mod_cast Real.mul_self_sqrt (hd_pos i).le
      · simp [D₁, hij]
    have hD₁_Dinv : D₁ * Dinv = 1 := by
      rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd_pos i).ne')]
      · simp [hij]
    have hDinv_D₁ : Dinv * D₁ = 1 := mul_eq_one_comm.mp hD₁_Dinv
    let K := M - ((cR / 2 : ℝ) : ℂ) • Dinv
    let S := Dsq * K * Dsq
    let μ : Fin 4 → ℝ := fun j ↦ d j * (aR + bR * t j) + cR ^ 2 / 4
    have hSsq : S * S = diagonal fun j ↦ (μ j : ℂ) := by
      have hKDK : K * D₁ * K =
          (aR : ℂ) • (1 : Mat4) + (bR : ℂ) • P2 + ((cR ^ 2 / 4 : ℝ) : ℂ) • Dinv := by
        simp only [K, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          hDinv_D₁, one_mul, mul_assoc, hD₁_Dinv, mul_one]
        rw [← mul_assoc M D₁ M, hMsq_R]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]; ring
      calc S * S = Dsq * (K * (Dsq * Dsq) * K) * Dsq := by simp only [S, mul_assoc]
        _ = Dsq * (K * D₁ * K) * Dsq := by rw [hDsq_mul]
        _ = diagonal fun j ↦ (μ j : ℂ) := by
              rw [hKDK]; ext i j
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                mul_one, Dsq, P2, Dinv, diagonal_mul_diagonal, Matrix.add_apply,
                Matrix.smul_apply, smul_eq_mul]
              by_cases hij : i = j
              · subst hij
                have hsq : (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ) = (d i : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (hd_pos i).le
                have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
                simp only [diagonal_apply_eq, μ, t, Complex.ofReal_add, Complex.ofReal_mul,
                  Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
                have h1 :
                    (Real.sqrt (d i) : ℂ) * ((d i : ℂ)⁻¹ * (Real.sqrt (d i) : ℂ)) = 1 := by
                  rw [← mul_assoc, mul_comm (Real.sqrt (d i) : ℂ), mul_assoc, hsq,
                    inv_mul_cancel₀ hdi]
                linear_combination ((aR : ℂ) + (bR : ℂ) * (p i : ℂ) ^ 2) * hsq +
                  ((cR : ℂ) ^ 2 / 4) * h1
              · simp [hij]
    have hμ_eq_edge :
        ∀ i j : Fin 4, i ≠ j → M i j ≠ 0 → μ i = μ j := fun i j hij hMij ↦ by
      have hcomm : S * (S * S) = (S * S) * S := (mul_assoc S S S).symm
      have hent := congrFun (congrFun hcomm i) j
      rw [hSsq, mul_diagonal, diagonal_mul] at hent
      have hSij : S i j = (Real.sqrt (d i) : ℂ) * (Real.sqrt (d j) : ℂ) * M i j := by
        simp only [S, Dsq, K, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.smul_apply,
          Dinv, diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, sub_zero]; ring
      have hSne : S i j ≠ 0 := by
        rw [hSij]
        exact mul_ne_zero (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos i)).ne')
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos j)).ne')) hMij
      have hC : (μ i : ℂ) = (μ j : ℂ) :=
        mul_left_cancel₀ hSne (by linear_combination -hent)
      exact_mod_cast hC
    obtain ⟨i₀, i₁, i₂, h01, h02, h12, hM01, hM12⟩ := hpath
    have hμ01 : μ i₀ = μ i₁ := hμ_eq_edge i₀ i₁ h01 hM01
    have hμ12 : μ i₁ = μ i₂ := hμ_eq_edge i₁ i₂ h12 hM12
    let μ₀ : ℝ := μ i₁
    have hquad : ∀ j : Fin 4, μ j = μ₀ →
        bR * t j ^ 2 + (aR + bR * s + cR ^ 2 / 4 - μ₀) * t j + aR * s = 0 := fun j hμj ↦ by
      have htj : t j ≠ 0 := (ht_pos j).ne'
      have h1 : (1 + s * (t j)⁻¹) * (aR + bR * t j) + cR ^ 2 / 4 = μ₀ := by
        simpa [μ, d] using hμj
      have h2 := congrArg (· * t j) h1
      field_simp [htj] at h2; linarith
    have hq0 := hquad i₀ hμ01
    have hq1 := hquad i₁ rfl
    have hq2 := hquad i₂ hμ12.symm
    have h01' : bR * (t i₁ + t i₀) + (aR + bR * s + cR ^ 2 / 4 - μ₀) = 0 :=
      (mul_eq_zero.mp (by linear_combination hq1 - hq0 : (t i₁ - t i₀) *
        (bR * (t i₁ + t i₀) + (aR + bR * s + cR ^ 2 / 4 - μ₀)) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ h01 (ht_inj h.symm))
    have h02' : bR * (t i₂ + t i₀) + (aR + bR * s + cR ^ 2 / 4 - μ₀) = 0 :=
      (mul_eq_zero.mp (by linear_combination hq2 - hq0 : (t i₂ - t i₀) *
        (bR * (t i₂ + t i₀) + (aR + bR * s + cR ^ 2 / 4 - μ₀)) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ h02 (ht_inj h.symm))
    have hbR : bR = 0 := (mul_eq_zero.mp (by linarith : bR * (t i₂ - t i₁) = 0)).resolve_right
      (sub_ne_zero.mpr fun h ↦ h12 (ht_inj h.symm))
    have hmid : aR + bR * s + cR ^ 2 / 4 - μ₀ = 0 := by
      rw [hbR] at h01' ⊢; linarith
    have haR : aR = 0 := (mul_eq_zero.mp (by rw [hmid, hbR] at hq0; linarith :
      aR * s = 0)).resolve_right hs_pos.ne'
    rw [haR, hbR, Complex.ofReal_zero, zero_smul, zero_smul, add_zero, zero_add] at hMsq_R
    let R := Dsq * M * Dsq
    have hRsq : R * R = (cR : ℂ) • R := by
      calc R * R = Dsq * (M * (Dsq * Dsq) * M) * Dsq := by simp only [R, mul_assoc]
        _ = Dsq * ((cR : ℂ) • M) * Dsq := by rw [hDsq_mul, hMsq_R]
        _ = (cR : ℂ) • R := by simp only [R, Matrix.mul_smul, Matrix.smul_mul]
    let w : Fin 4 → ℂ := (R - (cR : ℂ) • (1 : Mat4)).col i₁
    have hwne : w ≠ 0 := fun h0 ↦ by
      have hi₀ := congrFun h0 i₀
      simp only [w, col_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h01,
        smul_eq_mul, mul_zero, sub_zero, Pi.zero_apply, R, Dsq, diagonal_mul, mul_diagonal] at hi₀
      exact mul_ne_zero (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos i₀)).ne')
        hM01) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos i₁)).ne') hi₀
    have hRw : R *ᵥ w = 0 := by
      have h0 : R * (R - (cR : ℂ) • (1 : Mat4)) = 0 := by
        rw [Matrix.mul_sub, hRsq, Matrix.mul_smul, mul_one, sub_self]
      rw [show w = (R - (cR : ℂ) • 1).col i₁ from rfl, ← col_mul_eq_mulVec_col, h0]; rfl
    let v : Fin 4 → ℂ := Dsq *ᵥ w
    have hvne : v ≠ 0 := fun h0 ↦ hwne <| funext fun j ↦ by
      have hj := congrFun h0 j
      simp only [v, Dsq, mulVec_diagonal, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos j)).ne')
    have hMv : M *ᵥ v = 0 := funext fun j ↦ by
      have hDv : Dsq *ᵥ (M *ᵥ v) = 0 := by
        rw [mulVec_mulVec, show v = Dsq *ᵥ w from rfl, mulVec_mulVec]; exact hRw
      have hj := congrFun hDv j
      simp only [Dsq, mulVec_diagonal, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos j)).ne')
    have hBne : B ≠ 0 := fun h0 ↦ hM01 <| by
      have := congrFun (congrFun h0 ⟨i₀.val, by omega⟩) i₁
      simpa [B, stackMat4, i₀.isLt] using this
    have hBv : B *ᵥ v = 0 := by
      rw [show B = stackMat4 M (α • (Pinv * M)) from rfl, stackMat4_mulVec_eq_zero_iff]
      exact ⟨hMv, by rw [smul_mulVec, ← mulVec_mulVec, hMv, mulVec_zero, smul_zero]⟩
    exact hvne (hinj_K B hB hBne (by simpa using hBv))

/-! ### Orthonormal Hermitian basis in \(M_4(\mathbb{C})\) -/

/-- **Gram--Schmidt orthonormalization of three Hermitian matrices in \(M_4(\mathbb{C})\).**
If \(H_1, H_2, H_3\) are \(\mathbb{R}\)-linearly independent inside a real subspace
\(T_{H,0} \subseteq M_4(\mathbb{C})\) of Hermitian matrices with \(\dim_{\mathbb{R}} T_{H,0}
\le 3\), then there exists a Hilbert--Schmidt orthonormal basis \((B_1, B_2, B_3)\) of
\(T_{H,0}\) satisfying \(Z = \sum_{a=1}^3 \operatorname{Re}\operatorname{tr}(Z B_a) B_a\) for
every \(Z \in T_{H,0}\). -/
theorem exists_orthonormal_basis_of_finrank_le_three_hermitian {TH0 : Submodule ℝ Mat4}
    (hTH0_le3 : Module.finrank ℝ TH0 ≤ 3)
    (hTH0_h : ∀ X ∈ TH0, Xᴴ = X)
    {H₁ H₂ H₃ : Mat4} (hH₁ : H₁ ∈ TH0) (hH₂ : H₂ ∈ TH0) (hH₃ : H₃ ∈ TH0)
    (hliH : LinearIndependent ℝ ![H₁, H₂, H₃]) :
    ∃ B₁ B₂ B₃ : Mat4, B₁ ∈ TH0 ∧ B₂ ∈ TH0 ∧ B₃ ∈ TH0 ∧
      Submodule.span ℝ (Set.range ![B₁, B₂, B₃]) = TH0 ∧
      (∀ Z ∈ TH0, Z = (Z * B₁).trace.re • B₁ + (Z * B₂).trace.re • B₂ +
        (Z * B₃).trace.re • B₃) := by
  let ip : Mat4 → Mat4 → ℝ := fun A B ↦ (A * B).trace.re
  have hip_comm : ∀ A B : Mat4, ip A B = ip B A := fun A B ↦ by
    dsimp only [ip]; rw [trace_mul_comm]
  have hip_smul_left : ∀ (c : ℝ) (A B : Mat4), ip (c • A) B = c * ip A B := fun c A B ↦ by
    simp only [ip, Complex.real_smul, Matrix.smul_mul, trace_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hip_smul_right : ∀ (c : ℝ) (A B : Mat4), ip A (c • B) = c * ip A B := fun c A B ↦ by
    rw [hip_comm, hip_smul_left, hip_comm]
  have hip_sub_right : ∀ A B C : Mat4, ip A (B - C) = ip A B - ip A C := fun A B C ↦ by
    simp only [ip, Matrix.mul_sub, trace_sub, Complex.sub_re]
  have hip_add_left : ∀ A B C : Mat4, ip (A + B) C = ip A C + ip B C := fun A B C ↦ by
    simp only [ip, Matrix.add_mul, trace_add, Complex.add_re]
  have hip_add_right : ∀ A B C : Mat4, ip A (B + C) = ip A B + ip A C := fun A B C ↦ by
    rw [hip_comm, hip_add_left, hip_comm B, hip_comm C]
  have hip_pos : ∀ A : Mat4, Aᴴ = A → A ≠ 0 → 0 < ip A A := fun A hAh hAne ↦ by
    have htr :
        (Aᴴ * A).trace = ((∑ i : Fin 4, ∑ j : Fin 4, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    have htr' : (A * A).trace = ((∑ i : Fin 4, ∑ j : Fin 4, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      simpa [hAh] using htr
    have hip_eq : ip A A = ∑ i : Fin 4, ∑ j : Fin 4, ‖A i j‖ ^ 2 := by
      rw [show ip A A = (A * A).trace.re from rfl, htr', Complex.ofReal_re]
    rw [hip_eq]; by_contra hle; push Not at hle
    have h0 : (Aᴴ * A).trace = 0 := by
      rw [htr]
      have hsum0 : ∑ i : Fin 4, ∑ j : Fin 4, ‖A i j‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hsum0, Complex.ofReal_zero]
    exact hAne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)
  have hH₁ne : H₁ ≠ 0 := fun h0 ↦ by
    have := Fintype.linearIndependent_iff.mp hliH ![1, 0, 0] (by simp [Fin.sum_univ_three, h0]) 0
    exact one_ne_zero this
  have hB₁_ex :
      ∃ B₁ : Mat4, B₁ ∈ TH0 ∧ ip B₁ B₁ = 1 ∧ ∃ a₁ : ℝ, B₁ = a₁ • H₁ := by
    let n1 : ℝ := Real.sqrt (ip H₁ H₁)
    have hn1 : 0 < n1 := Real.sqrt_pos.mpr (hip_pos H₁ (hTH0_h H₁ hH₁) hH₁ne)
    refine ⟨n1⁻¹ • H₁, TH0.smul_mem _ hH₁, ?_, n1⁻¹, rfl⟩
    rw [hip_smul_left, hip_smul_right]
    have hsq : n1 ^ 2 = ip H₁ H₁ := Real.sq_sqrt (hip_pos H₁ (hTH0_h H₁ hH₁) hH₁ne).le
    field_simp [hn1.ne']; linarith
  obtain ⟨B₁, hB₁_mem, hB₁_norm, a₁, hB₁_eq⟩ := hB₁_ex
  have hB₂_ex : ∃ B₂ : Mat4, B₂ ∈ TH0 ∧ ip B₂ B₂ = 1 ∧ ip B₁ B₂ = 0 ∧
      ∃ b₁ b₂ : ℝ, B₂ = b₁ • H₁ + b₂ • H₂ := by
    let W₂ : Mat4 := H₂ - ip B₁ H₂ • B₁
    have hW₂_mem : W₂ ∈ TH0 := TH0.sub_mem hH₂ (TH0.smul_mem _ hB₁_mem)
    have hW₂_eq : W₂ = (-(ip B₁ H₂ * a₁)) • H₁ + (1 : ℝ) • H₂ := by
      simp only [W₂, hB₁_eq]; module
    have hW₂ne : W₂ ≠ 0 := fun h0 ↦ by
      have hdep :
          (-(ip B₁ H₂ * a₁)) • H₁ + (1 : ℝ) • H₂ + (0 : ℝ) • H₃ = 0 := by
        rw [zero_smul, add_zero, ← hW₂_eq, h0]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hliH ![-(ip B₁ H₂ * a₁), 1, 0]
        (by simpa [Fin.sum_univ_three] using hdep) 1)
    let n2 : ℝ := Real.sqrt (ip W₂ W₂)
    have hn2 : 0 < n2 := Real.sqrt_pos.mpr (hip_pos W₂ (hTH0_h W₂ hW₂_mem) hW₂ne)
    refine ⟨n2⁻¹ • W₂, TH0.smul_mem _ hW₂_mem, ?_, ?_,
      n2⁻¹ * (-(ip B₁ H₂ * a₁)), n2⁻¹, ?_⟩
    · rw [hip_smul_left, hip_smul_right]
      have hsq : n2 ^ 2 = ip W₂ W₂ :=
        Real.sq_sqrt (hip_pos W₂ (hTH0_h W₂ hW₂_mem) hW₂ne).le
      field_simp [hn2.ne']; linarith
    · rw [hip_smul_right, show ip B₁ W₂ = 0 by
        rw [hip_sub_right, hip_smul_right, hB₁_norm, mul_one, sub_self], mul_zero]
    · rw [hW₂_eq]; module
  obtain ⟨B₂, hB₂_mem, hB₂_norm, hB₁₂, b₁, b₂, hB₂_eq⟩ := hB₂_ex
  have hB₂₁ : ip B₂ B₁ = 0 := by rw [hip_comm, hB₁₂]
  have hB₃_ex :
      ∃ B₃ : Mat4, B₃ ∈ TH0 ∧ ip B₃ B₃ = 1 ∧ ip B₁ B₃ = 0 ∧ ip B₂ B₃ = 0 := by
    let W₃ : Mat4 := H₃ - ip B₁ H₃ • B₁ - ip B₂ H₃ • B₂
    have hW₃_mem : W₃ ∈ TH0 :=
      TH0.sub_mem (TH0.sub_mem hH₃ (TH0.smul_mem _ hB₁_mem)) (TH0.smul_mem _ hB₂_mem)
    have hW₃_eq : W₃ = (-(ip B₁ H₃ * a₁) - ip B₂ H₃ * b₁) • H₁ +
        (-(ip B₂ H₃ * b₂)) • H₂ + (1 : ℝ) • H₃ := by
      simp only [W₃, hB₁_eq, hB₂_eq]; module
    have hW₃ne : W₃ ≠ 0 := fun h0 ↦ by
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hliH
        ![-(ip B₁ H₃ * a₁) - ip B₂ H₃ * b₁, -(ip B₂ H₃ * b₂), 1]
        (by simpa [Fin.sum_univ_three] using (hW₃_eq.symm.trans h0)) 2)
    let n3 : ℝ := Real.sqrt (ip W₃ W₃)
    have hn3 : 0 < n3 := Real.sqrt_pos.mpr (hip_pos W₃ (hTH0_h W₃ hW₃_mem) hW₃ne)
    refine ⟨n3⁻¹ • W₃, TH0.smul_mem _ hW₃_mem, ?_, ?_, ?_⟩
    · rw [hip_smul_left, hip_smul_right]
      have hsq : n3 ^ 2 = ip W₃ W₃ :=
        Real.sq_sqrt (hip_pos W₃ (hTH0_h W₃ hW₃_mem) hW₃ne).le
      field_simp [hn3.ne']; linarith
    · rw [hip_smul_right, show ip B₁ W₃ = 0 by
        rw [hip_sub_right, hip_sub_right, hip_smul_right, hip_smul_right, hB₁_norm, hB₁₂]
        ring, mul_zero]
    · rw [hip_smul_right, show ip B₂ W₃ = 0 by
        rw [hip_sub_right, hip_sub_right, hip_smul_right, hip_smul_right, hB₂₁, hB₂_norm]
        ring, mul_zero]
  obtain ⟨B₃, hB₃_mem, hB₃_norm, hB₁₃, hB₂₃⟩ := hB₃_ex
  have hB₃₁ : ip B₃ B₁ = 0 := by rw [hip_comm, hB₁₃]
  have hB₃₂ : ip B₃ B₂ = 0 := by rw [hip_comm, hB₂₃]
  have hB_li : LinearIndependent ℝ ![B₁, B₂, B₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hsum : c 0 • B₁ + c 1 • B₂ + c 2 • B₃ = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hdot :
        ∀ Y : Mat4, c 0 * ip Y B₁ + c 1 * ip Y B₂ + c 2 * ip Y B₃ = 0 := fun Y ↦ by
      have h0 : ip Y (c 0 • B₁ + c 1 • B₂ + c 2 • B₃) = 0 := by
        rw [hsum]; simp [ip]
      rwa [hip_add_right, hip_add_right, hip_smul_right, hip_smul_right, hip_smul_right] at h0
    fin_cases k
    · change c 0 = 0; have h := hdot B₁; rw [hB₁_norm, hB₁₂, hB₁₃] at h; linarith
    · change c 1 = 0; have h := hdot B₂; rw [hB₂₁, hB₂_norm, hB₂₃] at h; linarith
    · change c 2 = 0; have h := hdot B₃; rw [hB₃₁, hB₃₂, hB₃_norm] at h; linarith
  have hB_span : Submodule.span ℝ (Set.range ![B₁, B₂, B₃]) = TH0 := by
    have hle : Submodule.span ℝ (Set.range ![B₁, B₂, B₃]) ≤ TH0 := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      fin_cases k; exacts [hB₁_mem, hB₂_mem, hB₃_mem]
    have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![B₁, B₂, B₃])) = 3 := by
      rw [finrank_span_eq_card hB_li, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
  refine ⟨B₁, B₂, B₃, hB₁_mem, hB₂_mem, hB₃_mem, hB_span, fun Z hZ ↦ ?_⟩
  have hmem : Z ∈ Submodule.span ℝ (Set.range ![B₁, B₂, B₃]) := hB_span.symm ▸ hZ
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hsum : ∑ i : Fin 3, c i • ![B₁, B₂, B₃] i =
      c 0 • B₁ + c 1 • B₂ + c 2 • B₃ := by simp [Fin.sum_univ_three]
  rw [hsum]
  have hcoeff : ∀ Y : Mat4,
      ip (c 0 • B₁ + c 1 • B₂ + c 2 • B₃) Y =
        c 0 * ip B₁ Y + c 1 * ip B₂ Y + c 2 * ip B₃ Y := fun Y ↦ by
    rw [hip_add_left, hip_add_left, hip_smul_left, hip_smul_left, hip_smul_left]
  change _ = ip _ B₁ • B₁ + ip _ B₂ • B₂ + ip _ B₃ • B₃
  rw [hcoeff B₁, hcoeff B₂, hcoeff B₃, hB₁_norm, hB₂_norm, hB₃_norm,
    hB₁₂, hB₂₁, hB₁₃, hB₃₁, hB₂₃, hB₃₂]
  simp

end Kraus

end
