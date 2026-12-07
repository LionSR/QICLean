/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityLeftKernelRigidity
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity

/-!
# Elementary \((8, 4)\) Gram-span reduction, orthogonal pairs, and \(M_4(\mathbb{C})\) rigidity

Strengthens the \(D = 8, r \ge 16\) two-shot \((8, 4)\) Gram-span reduction with the
rank-\(\ge 3\) constraint on nonzero Gram-span elements and establishes the structural
foundations for \((8, 4)\) Gram-span rigidity:

1. **Vertical block stacking:** `stackMat4 U V` builds
   \(\begin{pmatrix} U \\ V \end{pmatrix} \in M_{8 \times 4}(\mathbb{C})\) with Gram product
   \(U_1^\dagger U_2 + V_1^\dagger V_2\).
2. **Rank-\(\ge 3\) \((8, 4)\) two-shot Gram-span reduction:** under
   `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), the \(4\)-dimensional full-span
   constant-rank-\(4\) subspace \(K_{\mathrm{rect}} \subseteq M_{8 \times 4}(\mathbb{C})\)
   has Gram span \(T \subseteq M_4(\mathbb{C})\) of dimension at most \(4\) whose every
   nonzero element has rank at least \(3\).
3. **General orthogonal-pair extraction:** whenever a complex matrix subspace
   \(K \subseteq M_{m \times n}(\mathbb{C})\) has \(\dim K \ge 2\) and
   \(\dim \operatorname{GramSpan}(K) \le \dim K\), there exist nonzero \(A_0, A_1 \in K\)
   with \(A_0^\dagger A_1 = 0\).
4. **Irreducibility and strict diagonal distinctness in \(M_4(\mathbb{C})\):** every
   self-adjoint subspace \(T \subseteq M_4(\mathbb{C})\) of dimension at least \(4\) avoiding
   ranks \(1\) and \(2\) has no proper nontrivial invariant subspace; if \(T\) avoids ranks
   \(1, 2\) and contains \(I_4\) and a non-scalar positive diagonal \(P^2\), then all four
   diagonal entries of \(P\) are pairwise distinct.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the strengthened \((8, 4)\)
reduction and structural \(M_4(\mathbb{C})\) rigidity theorems for the \(D = 8, r = 16\)
two-shot frontier; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.stackMat4`
* `Kraus.stackMat4_conjTranspose_mul`
* `Kraus.stackMat4_mulVec_eq_zero_iff`
* `Kraus.exists_fullSpan_gramSpan_le_four_rank_ge_three_of_twoShot_eq_eight_of_sixteen_le_krausRank`
* `Kraus.exists_orthogonal_pair_of_gramSpan_le_finrank`
* `Kraus.irreducible_of_four_dim_rank_ge_three_of_eq_four`
* `Kraus.distinct_diag_of_nonscalar_gramSpan_rank_ge_three`
* `Kraus.exists_orthonormal_basis_of_finrank_le_three_hermitian`

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Vertical block stacking in \(M_{8 \times 4}(\mathbb{C})\) -/

/-- Vertical stacking \(\begin{pmatrix} U \\ V \end{pmatrix} \in M_{8 \times 4}(\mathbb{C})\) of
two \(4 \times 4\) complex matrices. -/
def stackMat4 (U V : Mat4) : Mat84 :=
  Matrix.of fun i j ↦ if hi : i.1 < 4 then U ⟨i.1, hi⟩ j else V ⟨i.1 - 4, by omega⟩ j

/-- Gram product of two vertically stacked \(8 \times 4\) matrices. -/
lemma stackMat4_conjTranspose_mul (U₁ V₁ U₂ V₂ : Mat4) :
    (stackMat4 U₁ V₁)ᴴ * stackMat4 U₂ V₂ = U₁ᴴ * U₂ + V₁ᴴ * V₂ := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, Matrix.add_apply, stackMat4, of_apply]
  have hsplit : (Finset.univ : Finset (Fin 8)) =
      (Finset.univ.image fun k : Fin 4 ↦ (⟨k.1, by omega⟩ : Fin 8)) ∪
      (Finset.univ.image fun k : Fin 4 ↦ (⟨k.1 + 4, by omega⟩ : Fin 8)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases hi : i.1 < 4
    · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨i.1 - 4, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hdisj : Disjoint
      (Finset.univ.image fun k : Fin 4 ↦ (⟨k.1, by omega⟩ : Fin 8))
      (Finset.univ.image fun k : Fin 4 ↦ (⟨k.1 + 4, by omega⟩ : Fin 8)) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val hEq; dsimp at this; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.sum_image (fun _ _ _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [k.2]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnot : ¬ (k.1 + 4 < 4) := by omega
    simp [hnot]

/-- Action of a vertically stacked matrix on a vector vanishes iff both blocks annihilate it. -/
lemma stackMat4_mulVec_eq_zero_iff (U V : Mat4) (v : Fin 4 → ℂ) :
    stackMat4 U V *ᵥ v = 0 ↔ U *ᵥ v = 0 ∧ V *ᵥ v = 0 := by
  constructor
  · intro h; constructor <;> ext i
    · have hi := congrFun h ⟨i.1, by omega⟩
      simpa [mulVec, dotProduct, stackMat4, i.2] using hi
    · have hi := congrFun h ⟨i.1 + 4, by omega⟩
      have hnot : ¬ (i.1 + 4 < 4) := by omega
      have hsub : (⟨i.1 + 4 - 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
      simpa [mulVec, dotProduct, stackMat4, hnot, hsub] using hi
  · rintro ⟨hU, hV⟩; ext i
    by_cases hi : i.1 < 4
    · simpa [mulVec, dotProduct, stackMat4, hi] using congrFun hU ⟨i.1, hi⟩
    · simpa [mulVec, dotProduct, stackMat4, hi] using congrFun hV ⟨i.1 - 4, by omega⟩

/-! ### Rank-\(\ge 3\) \((8, 4)\) two-shot Gram-span reduction -/

/-- **Rank-\(\ge 3\) \((8, 4)\) Gram-span reduction for \(D = 8, r \ge 16\) two-shot channels
(without trace preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\),
any rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\) produces
a \(4\)-dimensional full-span constant-rank-\(4\) subspace
\(K_{\mathrm{rect}} \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span
\(T \subseteq M_4(\mathbb{C})\) has dimension at most \(4\) and satisfies
\(\operatorname{rank}(M) \ge 3\) for every nonzero \(M \in T\). -/
theorem exists_fullSpan_gramSpan_le_four_rank_ge_three_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    ∃ Krect : Submodule ℂ Mat84,
      Module.finrank ℂ Krect = 4 ∧
      (∀ A ∈ Krect, A ≠ 0 → A.rank = 4) ∧
      Submodule.span ℂ
        {w : Fin 8 → ℂ | ∃ A ∈ Krect, ∃ v : Fin 4 → ℂ, w = A *ᵥ v} = ⊤ ∧
      Module.finrank ℂ (Submodule.span ℂ
        {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C}) ≤ 4 ∧
      (∀ M ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C},
        M ≠ 0 → 3 ≤ M.rank) := by
  obtain ⟨hKP4, hfull⟩ :=
    finrank_rightKernel_eq_four_and_fullSpan_of_twoShot_eq_eight_of_sixteen_le_krausRank
      K hPI hr hbit hB hB4 hPh hPidem hPrange
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hQ12 := (exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.1
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  set Q : Mat8 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  set KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKPrank : ∀ A ∈ KP, A ≠ 0 → A.rank = (1 - P).rank := fun A hA hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hge4 : 4 ≤ A.rank := by
      by_contra h3
      exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
        (le_refl 8) K hPI hA.1 hAne (by omega) hbit
    have hle4 : A.rank ≤ 4 := (hAQ ▸ rank_mul_le_right A Q).trans_eq hQ4
    change A.rank = Q.rank; omega
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin) hQ4
  let VQ : Mat84 := basisColMatrix bQ
  have hVQ_ran := (basisColMatrix_spec bQ).2.2
  let rVQ : Mat8 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ A * VQ, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hrVQ_inj : Function.Injective (rVQ.domRestrict KP) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ Subtype.ext <|
      eq_zero_of_mul_basisColMatrix_eq_zero
        (by simp [Q, mul_sub, show A * P = 0 from hA.2]) bQ h0
  set Krect : Submodule ℂ Mat84 := KP.map rVQ
  set S_Q : Submodule ℂ Mat8 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
  have hgram_le : Submodule.span ℂ {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C} ≤
      S_Q.map (rectTwoSidedMul VQᴴ VQ) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨C, hC, rfl⟩, rfl⟩
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
    have hQAh : Q * Aᴴ = Aᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hAQ
    refine ⟨Aᴴ * C, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hC.1, Aᴴ * C, by
      change Q * (Aᴴ * C) * Q = Aᴴ * C; rw [← mul_assoc, hQAh, mul_assoc, hCQ]⟩, ?_⟩
    change VQᴴ * (Aᴴ * C) * VQ = (A * VQ)ᴴ * (C * VQ)
    simp [conjTranspose_mul, Matrix.mul_assoc]
  have hconf_ge3 : ∀ Y ∈ confusabilitySpan K, Y ≠ 0 → 3 ≤ Y.rank := by
    obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
      (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
    have hne : ∀ f : (Fin 2 → Fin 8) → ℂ,
        f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
      fun f hf h0 ↦ hf <| funext fun x ↦ by
        rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
        exact congrFun (congrFun h0 _) _
    have horth' : ∀ A ∈ confusabilitySpan K, ∀ C ∈ confusabilitySpan K,
        ((Matrix.of fun a b ↦ φ ![a, b])ᴴ * A *
          (Matrix.of fun c d ↦ ψ ![c, d]) * Cᵀ).trace = 0 :=
      fun A hA C hC ↦ (twoShot_trace_eq φ ψ A C).trans (horth ![A, C] fun j ↦ by
        fin_cases j <;> simpa)
    obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI
      (hne ψ hψ) (hne φ hφ) horth'
    exact fun Y hY hYne ↦ three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot
      K hPI hX8 hY8 horth' hY hYne
  refine ⟨Krect, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Krect = LinearMap.range (rVQ.domRestrict KP) by ext M; simp [Krect],
      LinearMap.finrank_range_of_inj hrVQ_inj]; exact hKP4
  · rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rVQ, h0])
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2 (hKPrank A hA hAne) bQ
  · rw [eq_top_iff, ← hfull, Submodule.span_le]
    rintro _ ⟨A, hA, v, hvQ, rfl⟩
    obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hvQ
    exact Submodule.subset_span ⟨A * VQ, ⟨A, hA, rfl⟩, c, by
      rw [← hc, mulVecLin_apply, mulVec_mulVec]⟩
  · set W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    have hsum := finrank_map_add_finrank_inf_range_eq W Q Q; dsimp only at hsum
    have horthW : (Matrix.traceBilinForm (Fin 8)).orthogonal W = confusabilitySpan K :=
      LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
        (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h)
        (confusabilitySpan K)
    rw [hQh, horthW, mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q, hQ4] at hsum
    change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ S_Q = 4 * 4 at hsum
    have hSQ4 : Module.finrank ℂ S_Q = 4 := by omega
    exact ((Submodule.finrank_mono hgram_le).trans (Submodule.finrank_map_le _ _)).trans_eq hSQ4
  · intro M hM hMne
    obtain ⟨Y, ⟨hYconf, Z, hZ⟩, rfl⟩ := hgram_le hM
    have hYQ : Y * Q = Y := by
      rw [← hZ]; change Q * Z * Q * Q = Q * Z * Q; rw [mul_assoc, hQidem]
    have hQY : Q * Y = Y := by
      rw [← hZ]; change Q * (Q * Z * Q) = Q * Z * Q; rw [← mul_assoc, ← mul_assoc, hQidem]
    have hYne : Y ≠ 0 := fun h0 ↦ hMne (by change VQᴴ * Y * VQ = 0; rw [h0, Matrix.mul_zero,
      Matrix.zero_mul])
    have hVQhinj : ∀ w ∈ LinearMap.range Q.mulVecLin, VQᴴ *ᵥ w = 0 → w = 0 :=
      fun w hw h0 ↦ by
        obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hw
        refine eq_zero_of_dotProduct_star_self_zero ?_
        calc dotProduct (star w) w = dotProduct (star (VQ *ᵥ c)) w := by rw [← hc]; rfl
          _ = dotProduct (star c) (VQᴴ *ᵥ w) := by rw [star_mulVec, dotProduct_mulVec]
          _ = 0 := by rw [h0, dotProduct_zero]
    have hYVran : LinearMap.range (Y * VQ).mulVecLin = LinearMap.range Y.mulVecLin := by
      refine le_antisymm
        (by rintro _ ⟨c, rfl⟩; exact ⟨VQ *ᵥ c, by simp [mulVec_mulVec]⟩) ?_
      rintro _ ⟨v, rfl⟩
      obtain ⟨c, hc⟩ : Q *ᵥ v ∈ LinearMap.range VQ.mulVecLin :=
        hVQ_ran.symm ▸ ⟨v, rfl⟩
      exact ⟨c, by change (Y * VQ) *ᵥ c = Y *ᵥ v
                   rw [← mulVec_mulVec, show VQ *ᵥ c = Q *ᵥ v from hc, mulVec_mulVec, hYQ]⟩
    have hMran : LinearMap.range (VQᴴ * Y * VQ).mulVecLin =
        (LinearMap.range Y.mulVecLin).map VQᴴ.mulVecLin := by
      rw [Matrix.mul_assoc, ← hYVran]; ext y
      exact ⟨by rintro ⟨c, rfl⟩
                exact ⟨(Y * VQ) *ᵥ c, ⟨c, rfl⟩, by simp [mulVec_mulVec]⟩,
        by rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, by simp [mulVec_mulVec]⟩⟩
    have hYleQ : LinearMap.range Y.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
      rintro _ ⟨v, rfl⟩; exact ⟨Y *ᵥ v, by simp [mulVec_mulVec, hQY]⟩
    have hMrk : (VQᴴ * Y * VQ).rank = Y.rank := by
      change Module.finrank ℂ (LinearMap.range (VQᴴ * Y * VQ).mulVecLin) = _
      rw [hMran, show (LinearMap.range Y.mulVecLin).map VQᴴ.mulVecLin =
            LinearMap.range (VQᴴ.mulVecLin.domRestrict (LinearMap.range Y.mulVecLin)) by
              ext y; simp,
          LinearMap.finrank_range_of_inj (by
            refine (injective_iff_map_eq_zero _).mpr fun ⟨w, hw⟩ h0 ↦ Subtype.ext ?_
            exact hVQhinj w (hYleQ hw) h0)]
      rfl
    change 3 ≤ (VQᴴ * Y * VQ).rank; rw [hMrk]; exact hconf_ge3 Y hYconf hYne

/-! ### General orthogonal-pair extraction -/

/-- **General orthogonal-pair extraction.** For any complex matrix subspace
\(K \subseteq M_{m \times n}(\mathbb{C})\) with \(\dim_{\mathbb{C}} K \ge 2\) whose Gram span
\(T = \operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K\}\) satisfies
\(\dim_{\mathbb{C}} T \le \dim_{\mathbb{C}} K\), there exist nonzero \(A_0, A_1 \in K\) with
\(A_0^\dagger A_1 = 0\). -/
theorem exists_orthogonal_pair_of_gramSpan_le_finrank {m n : ℕ}
    {Ksub : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    (hdim : 2 ≤ Module.finrank ℂ Ksub)
    (hgram : Module.finrank ℂ
      (Submodule.span ℂ
        {X : Matrix (Fin n) (Fin n) ℂ | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤
        Module.finrank ℂ Ksub) :
    ∃ A₀ ∈ Ksub, ∃ A₁ ∈ Ksub, A₀ ≠ 0 ∧ A₁ ≠ 0 ∧ A₀ᴴ * A₁ = 0 := by
  set T : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    Submodule.span ℂ {X | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  let bK := Module.finBasis ℂ Ksub
  let i0 : Fin (Module.finrank ℂ Ksub) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ Ksub) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  let X := (bK i0).1; let Y := (bK i1).1
  have hXne : X ≠ 0 := fun h0 ↦ bK.ne_zero i0 (Subtype.ext h0)
  let φX : Ksub →ₗ[ℂ] T :=
    { toFun := fun Z ↦ ⟨Xᴴ * Z.1, Submodule.subset_span ⟨X, (bK i0).2, Z.1, Z.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
  let φY : Ksub →ₗ[ℂ] T :=
    { toFun := fun Z ↦ ⟨Yᴴ * Z.1, Submodule.subset_span ⟨Y, (bK i1).2, Z.1, Z.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
  by_cases hker : LinearMap.ker φX = ⊥
  · have hinjX := LinearMap.ker_eq_bot.mp hker
    have hsurjX : Function.Surjective φX := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by
        have h1 := Submodule.finrank_le (LinearMap.range φX)
        rw [LinearMap.finrank_range_of_inj hinjX] at h1 ⊢; omega))
    let eX : Ksub ≃ₗ[ℂ] T := LinearEquiv.ofBijective φX ⟨hinjX, hsurjX⟩
    have : Nontrivial Ksub := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (eX.symm.toLinearMap.comp φY)
    obtain ⟨⟨Z, hZ⟩, hZeig⟩ := hμ.exists_hasEigenvector
    have hYZ : Yᴴ * Z = μ • (Xᴴ * Z) := by
      have h1 := congrArg eX hZeig.apply_eq_smul
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eX.apply_symm_apply, eX.map_smul]
        at h1
      exact congrArg Subtype.val h1
    let A₀ := Y - star μ • X
    have hA₀ne : A₀ ≠ 0 := fun h0 ↦ by
      have hsub : bK i1 - star μ • bK i0 = 0 := Subtype.ext h0
      have hr := congrArg (fun x ↦ bK.repr x i1) hsub
      simp only [map_sub, LinearEquiv.map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
        Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, bK.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, mul_zero, sub_zero] at hr
      exact one_ne_zero hr
    refine ⟨A₀, Ksub.sub_mem (bK i1).2 (Ksub.smul_mem _ (bK i0).2), Z, hZ, hA₀ne,
      fun h0 ↦ hZeig.2 (Subtype.ext h0), ?_⟩
    rw [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul, Matrix.smul_mul,
      hYZ, sub_self]
  · obtain ⟨⟨Z, hZ⟩, hXZ, hZne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨X, (bK i0).2, Z, hZ, hXne, fun h0 ↦ hZne (Subtype.ext h0),
      congrArg Subtype.val hXZ⟩

/-! ### Irreducibility and strict diagonal distinctness in \(M_4(\mathbb{C})\) -/

/-- **Irreducibility of \(4\)-dimensional rank-\(\ge 3\) self-adjoint subspaces of
\(M_4(\mathbb{C})\).** Every self-adjoint subspace \(T \subseteq M_4(\mathbb{C})\) of dimension at
least \(4\) whose nonzero elements all have rank at least \(3\) admits no proper nontrivial
invariant subspace in \(\mathbb{C}^4\). -/
theorem irreducible_of_four_dim_rank_ge_three_of_eq_four
    {T : Submodule ℂ Mat4} (hT4 : 4 ≤ Module.finrank ℂ T)
    (hTadj : ∀ X ∈ T, Xᴴ ∈ T) (hno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank)
    {S : Submodule ℂ (Fin 4 → ℂ)} (hSinv : ∀ X ∈ T, ∀ v ∈ S, X *ᵥ v ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_contra hnot; push Not at hnot
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ := exists_orthProj_onto_submodule S
  have hS_pos : 1 ≤ Module.finrank ℂ S := by
    by_contra h0; exact hnot.1 (Submodule.finrank_eq_zero.mp (by omega))
  have hS_lt4 : Module.finrank ℂ S < 4 := by
    by_contra h4
    have hle : Module.finrank ℂ S ≤ 4 := (Submodule.finrank_le S).trans_eq (by simp)
    exact hnot.2 (Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_pi, Fintype.card_fin]; omega))
  set Q : Mat4 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQrank : Q.rank = 4 - P.rank := rank_one_sub_idem hPidem
  have hQXP : ∀ X ∈ T, Q * X * P = 0 := fun X hX ↦ Matrix.ext fun i j ↦ by
    have hPv : P.col j ∈ S := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have hXPv : X *ᵥ P.col j ∈ S := hSinv X hX (P.col j) hPv
    obtain ⟨u, hu⟩ : X *ᵥ P.col j ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ hXPv
    have hQP : Q * P = 0 := by simp [Q, sub_mul, hPidem]
    have h0 : Q *ᵥ (X *ᵥ P.col j) = 0 := by
      rw [← hu, mulVecLin_apply, mulVec_mulVec, hQP, zero_mulVec]
    have h1 : (Q * X * P) i j = (Q *ᵥ (X *ᵥ P.col j)) i := by
      rw [← mulVec_single_one P j, mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
    rw [h1, h0]; rfl
  have hPXQ : ∀ X ∈ T, P * X * Q = 0 := fun X hX ↦ by
    simpa [conjTranspose_mul, hPh, hQh, mul_assoc] using
      congrArg conjTranspose (hQXP Xᴴ (hTadj X hX))
  have hdecomp : ∀ X ∈ T, X = P * X * P + Q * X * Q := fun X hX ↦ by
    have h1 : X = (P + Q) * X * (P + Q) := by simp [Q]
    conv_lhs => rw [h1]
    rw [add_mul, mul_add, add_mul, add_mul, hPXQ X hX, hQXP X hX, add_zero, zero_add]
  have hnot1 : ∀ R : Mat4, R * R = R → R.rank = 1 →
      (∀ X ∈ T, X = R * X * R + (1 - R) * X * (1 - R)) → False := fun R hRidem hR1 hdec ↦ by
    have hR'3 : (1 - R).rank = 3 := by rw [rank_one_sub_idem hRidem, hR1]
    have hrn := finrank_map_add_inf_ker T (rectTwoSidedMul R R)
    have hmap_le1 : Module.finrank ℂ (T.map (rectTwoSidedMul R R)) ≤ 1 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := R) (B := R) (t := 0)
        (U := T.map (rectTwoSidedMul R R)) (by rintro _ ⟨X, _, rfl⟩; exact ⟨X, rfl⟩)
        (fun _ _ hne ↦ by have := one_le_rank_of_ne_zero hne; omega)
      rw [hR1] at h; omega
    have hker_le1 : Module.finrank ℂ
        (T ⊓ LinearMap.ker (rectTwoSidedMul R R) : Submodule ℂ Mat4) ≤ 1 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := 1 - R) (B := 1 - R) (t := 2)
        (U := T ⊓ LinearMap.ker (rectTwoSidedMul R R))
        (fun X ⟨hXT, hRXR⟩ ↦ ⟨X, by
          change (1 - R) * X * (1 - R) = X
          have hd := hdec X hXT; rw [show R * X * R = 0 from hRXR, zero_add] at hd
          exact hd.symm⟩)
        (fun X hX hne ↦ by have := hno2 X hX.1 hne; omega)
      rw [hR'3] at h; omega
    omega
  have hP2 : P.rank = 2 := by
    by_contra hne2
    rcases show P.rank = 1 ∨ P.rank = 3 by omega with h1 | h3
    · exact hnot1 P hPidem h1 hdecomp
    · exact hnot1 Q hQidem (by omega) fun X hX ↦ by
        rw [show 1 - Q = P by simp [Q], add_comm]; exact hdecomp X hX
  have hQ2 : Q.rank = 2 := by omega
  have hfP_inj : Function.Injective ((rectTwoSidedMul P P).domRestrict T) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨X, hXT⟩ hPXP ↦ Subtype.ext <| by
      by_contra hXne
      have hXeq : X = Q * X * Q := by
        have hd := hdecomp X hXT; rw [show P * X * P = 0 from hPXP, zero_add] at hd; exact hd
      have hle2 : X.rank ≤ 2 := by
        rw [hXeq]
        exact (rank_mul_le_left (Q * X) Q).trans ((rank_mul_le_left Q X).trans (le_of_eq hQ2))
      have := hno2 X hXT hXne; omega
  have hfQ_inj : Function.Injective ((rectTwoSidedMul Q Q).domRestrict T) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨X, hXT⟩ hQXQ ↦ Subtype.ext <| by
      by_contra hXne
      have hXeq : X = P * X * P := by
        have hd := hdecomp X hXT; rw [show Q * X * Q = 0 from hQXQ, add_zero] at hd; exact hd
      have hle2 : X.rank ≤ 2 := by
        rw [hXeq]
        exact (rank_mul_le_left (P * X) P).trans ((rank_mul_le_left P X).trans (le_of_eq hP2))
      have := hno2 X hXT hXne; omega
  have hranP_le4 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul P P)) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 0)
      (U := LinearMap.range (rectTwoSidedMul P P)) le_rfl
      (fun _ _ hne ↦ by have := one_le_rank_of_ne_zero hne; omega)
    rw [hP2] at h; omega
  have hTmap_le : T.map (rectTwoSidedMul P P) ≤ LinearMap.range (rectTwoSidedMul P P) := by
    rintro _ ⟨X, _, rfl⟩; exact ⟨X, rfl⟩
  have hTmap_eq : T.map (rectTwoSidedMul P P) = LinearMap.range (rectTwoSidedMul P P) :=
    Submodule.eq_of_le_of_finrank_eq hTmap_le (by
      have h1 : Module.finrank ℂ (T.map (rectTwoSidedMul P P)) = Module.finrank ℂ T := by
        rw [show T.map (rectTwoSidedMul P P) =
              LinearMap.range ((rectTwoSidedMul P P).domRestrict T) by ext M; simp,
            LinearMap.finrank_range_of_inj hfP_inj]
      have hmono := Submodule.finrank_mono hTmap_le
      omega)
  obtain ⟨u, huS, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot.1
  let rk1Map : (Fin 4 → ℂ) →ₗ[ℂ] Mat4 :=
    { toFun := fun v ↦ vecMulVec v (star u)
      map_add' := fun v₁ v₂ ↦ Matrix.ext fun i j ↦ by simp [vecMulVec_apply, add_mul]
      map_smul' := fun c v ↦ Matrix.ext fun i j ↦ by simp [vecMulVec_apply, mul_assoc] }
  have hrk1_inj : Function.Injective rk1Map := (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hune
    funext i
    have h0 := congrFun (congrFun hv i) j₀
    simp only [rk1Map, LinearMap.coe_mk, AddHom.coe_mk, vecMulVec_apply, Pi.star_apply,
      Matrix.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hj₀)
  let L : Submodule ℂ Mat4 := S.map rk1Map
  have hL_dim : Module.finrank ℂ L = 2 := by
    rw [show L = LinearMap.range (rk1Map.domRestrict S) by ext M; simp [L],
      LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hrk1_inj h)]; omega
  have hL_le : L ≤ LinearMap.range (rectTwoSidedMul P P) := by
    rintro _ ⟨v, hvS, rfl⟩
    refine ⟨vecMulVec v (star u), Matrix.ext fun i j ↦ ?_⟩
    have hPv : P *ᵥ v = v := by
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ hvS
      rw [← hw, mulVecLin_apply, mulVec_mulVec, hPidem]
    have hPu : P *ᵥ u = u := by
      obtain ⟨w, hw⟩ : u ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ huS
      rw [← hw, mulVecLin_apply, mulVec_mulVec, hPidem]
    have hrow : star u ᵥ* P = star u := by
      rw [← hPh, ← star_mulVec, hPu]
    change (P * vecMulVec v (star u) * P) i j = (vecMulVec v (star u)) i j
    simp only [mul_apply, vecMulVec_apply]
    calc ∑ k, (∑ l, P i l * (v l * star (u k))) * P k j
        = (∑ l, P i l * v l) * (∑ k, star (u k) * P k j) := by
            rw [Finset.sum_mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (P *ᵥ v) i * (star u ᵥ* P) j := rfl
      _ = v i * star (u j) := by rw [hPv, hrow]; rfl
  set T₀ : Submodule ℂ Mat4 := T ⊓ L.comap (rectTwoSidedMul P P)
  have hT₀_dim : Module.finrank ℂ T₀ = 2 := by
    have hmap : T₀.map (rectTwoSidedMul P P) = L := by
      ext M; constructor
      · rintro ⟨X, ⟨_, hXL⟩, rfl⟩; exact hXL
      · intro hML
        obtain ⟨X, hXT, hXM⟩ : M ∈ T.map (rectTwoSidedMul P P) := hTmap_eq.symm ▸ hL_le hML
        exact ⟨X, ⟨hXT, show rectTwoSidedMul P P X ∈ L by rwa [hXM]⟩, hXM⟩
    have hfin : Module.finrank ℂ (T₀.map (rectTwoSidedMul P P)) = Module.finrank ℂ T₀ := by
      rw [show T₀.map (rectTwoSidedMul P P) =
            LinearMap.range ((rectTwoSidedMul P P).domRestrict T₀) by ext M; simp,
          LinearMap.finrank_range_of_inj (f := (rectTwoSidedMul P P).domRestrict T₀)
            fun x y h ↦ Subtype.ext <|
              congrArg (Subtype.val : ↥T → Mat4)
                (hfP_inj (a₁ := ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩)
                  (a₂ := ⟨y.1, (Submodule.mem_inf.mp y.2).1⟩) h)]
    rw [← hfin, hmap, hL_dim]
  have hT₀Q_dim : Module.finrank ℂ (T₀.map (rectTwoSidedMul Q Q)) = 2 := by
    rw [show T₀.map (rectTwoSidedMul Q Q) =
          LinearMap.range ((rectTwoSidedMul Q Q).domRestrict T₀) by ext M; simp,
        LinearMap.finrank_range_of_inj (f := (rectTwoSidedMul Q Q).domRestrict T₀)
          fun x y h ↦ Subtype.ext <|
            congrArg (Subtype.val : ↥T → Mat4)
              (hfQ_inj (a₁ := ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩)
                (a₂ := ⟨y.1, (Submodule.mem_inf.mp y.2).1⟩) h),
        hT₀_dim]
  have hex_rk1 : ∃ Y ∈ T₀.map (rectTwoSidedMul Q Q), Y ≠ 0 ∧ Y.rank ≤ 1 := by
    by_contra hno1; push Not at hno1
    have hle1 := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := Q) (t := 1)
      (U := T₀.map (rectTwoSidedMul Q Q)) (by rintro _ ⟨X, _, rfl⟩; exact ⟨X, rfl⟩)
      (fun Y hY hne ↦ by have := hno1 Y hY hne; omega)
    rw [hQ2, hT₀Q_dim] at hle1; omega
  obtain ⟨_, ⟨X, hXT₀, rfl⟩, hQXQne, hQXQ1⟩ := hex_rk1
  have hXne : X ≠ 0 := fun h0 ↦ hQXQne (by simp [h0])
  obtain ⟨v, _, hPXPeq⟩ := hXT₀.2
  have hPXP1 : (P * X * P).rank ≤ 1 := by
    change (rectTwoSidedMul P P X).rank ≤ 1; rw [← hPXPeq]
    exact Matrix.rank_vecMulVec_le v (star u)
  have hQXQ1' : (Q * X * Q).rank ≤ 1 := hQXQ1
  have hXle2 : X.rank ≤ 2 := by
    have hXsub : X = P * X * P - (-(Q * X * Q)) := by
      rw [sub_neg_eq_add]; exact hdecomp X hXT₀.1
    rw [hXsub]
    have hneg : (-(Q * X * Q)).rank = (Q * X * Q).rank := by
      have hle : LinearMap.range (-(Q * X * Q)).mulVecLin =
          LinearMap.range (Q * X * Q).mulVecLin := by
        ext y; exact ⟨by rintro ⟨w, rfl⟩; exact ⟨-w, by simp [mulVec_neg]⟩,
          by rintro ⟨w, rfl⟩; exact ⟨-w, by simp [mulVec_neg]⟩⟩
      change Module.finrank ℂ _ = Module.finrank ℂ _; rw [hle]
    exact (rank_sub_le_add _ _).trans (by omega)
  have := hno2 X hXT₀.1 hXne; omega

/-- **Strict diagonal distinctness in rank-\(\ge 3\) subspaces of \(M_4(\mathbb{C})\).** If a
complex subspace \(T \subseteq M_4(\mathbb{C})\) avoids ranks \(1\) and \(2\) and contains both
\(I_4\) and \(P^2 = \operatorname{diag}(p_0^2, p_1^2, p_2^2, p_3^2)\) for a non-scalar positive
vector \(p : \operatorname{Fin} 4 \to \mathbb{R}_{>0}\), then all four entries of \(p\) are
pairwise distinct. -/
theorem distinct_diag_of_nonscalar_gramSpan_rank_ge_three
    {T : Submodule ℂ Mat4} (hno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j) (hnon : ∃ i j : Fin 4, p i ≠ p j)
    (hI : (1 : Mat4) ∈ T) (hP2 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) ∈ T) :
    Function.Injective p := by
  intro a b hab
  by_contra hne
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let X : Mat4 := P2 - ((p a ^ 2 : ℝ) : ℂ) • (1 : Mat4)
  have hXT : X ∈ T := T.sub_mem hP2 (T.smul_mem _ hI)
  have hXne : X ≠ 0 := fun h0 ↦ by
    obtain ⟨i, j, hij⟩ := hnon
    have hpi : p i = p a := by
      have hi := congrFun (congrFun h0 i) i
      simp only [X, P2, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
        smul_eq_mul, mul_one, Matrix.zero_apply] at hi
      have hsq : p i ^ 2 = p a ^ 2 := by exact_mod_cast sub_eq_zero.mp hi
      nlinarith [hp i, hp a]
    have hpj : p j = p a := by
      have hj := congrFun (congrFun h0 j) j
      simp only [X, P2, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
        smul_eq_mul, mul_one, Matrix.zero_apply] at hj
      have hsq : p j ^ 2 = p a ^ 2 := by exact_mod_cast sub_eq_zero.mp hj
      nlinarith [hp j, hp a]
    exact hij (hpi.trans hpj.symm)
  have hker_e : ∀ c : Fin 4, p c = p a →
      (Pi.single c (1 : ℂ) : Fin 4 → ℂ) ∈ LinearMap.ker X.mulVecLin := fun c hc ↦ by
    change X *ᵥ Pi.single c (1 : ℂ) = 0
    ext k; simp only [X, P2, sub_mulVec, mulVec_diagonal, smul_mulVec, one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hkc : k = c
    · subst hkc; simp [hc]
    · simp [hkc]
  let S : Submodule ℂ (Fin 4 → ℂ) :=
    Submodule.span ℂ
      {(Pi.single a (1 : ℂ) : Fin 4 → ℂ), (Pi.single b (1 : ℂ) : Fin 4 → ℂ)}
  have hS_le : S ≤ LinearMap.ker X.mulVecLin := by
    rw [Submodule.span_le]; rintro v (rfl | rfl)
    · exact hker_e a rfl
    · exact hker_e b hab.symm
  have hli : LinearIndependent ℂ
      ![(Pi.single a (1 : ℂ) : Fin 4 → ℂ), (Pi.single b (1 : ℂ) : Fin 4 → ℂ)] := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hab_ne : a ≠ b := hne
    fin_cases t
    · simpa [Fin.sum_univ_two, hab_ne] using congrFun hc a
    · simpa [Fin.sum_univ_two, hab_ne.symm] using congrFun hc b
  have hS2 : Module.finrank ℂ S = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ
      ({(Pi.single a (1 : ℂ) : Fin 4 → ℂ),
        (Pi.single b (1 : ℂ) : Fin 4 → ℂ)} : Set (Fin 4 → ℂ))) = 2
    rw [show ({(Pi.single a (1 : ℂ) : Fin 4 → ℂ),
          (Pi.single b (1 : ℂ) : Fin 4 → ℂ)} : Set (Fin 4 → ℂ)) =
        Set.range
          ![(Pi.single a (1 : ℂ) : Fin 4 → ℂ), (Pi.single b (1 : ℂ) : Fin 4 → ℂ)] by
          ext x; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hker2 : 2 ≤ Module.finrank ℂ (LinearMap.ker X.mulVecLin) :=
    hS2 ▸ Submodule.finrank_mono hS_le
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hge3 := hno2 X hXT hXne
  change X.rank + _ = 4 at hrn; omega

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
      simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.ofReal_sum]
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
    exact hAne (eq_zero_of_trace_conjTranspose_mul_self h0)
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
