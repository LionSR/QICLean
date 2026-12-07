/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityHermitianInertia
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity

/-!
# \(D = 6, r = 12\) left-kernel rigidity and \(S_0\)-block filtration

Advances the trace-preservation-free \(D = 6\) zero-error structure theory beyond the exact
\(r = 12\) integer lock:
1. **General-\(D\) left-projected Kraus identity:** for any finite Kraus family \(K\) on
   \(M_D(\mathbb{C})\) and orthogonal projection \(P'\) onto \(\operatorname{ran}(B)\),
   \(\dim_{\mathbb{C}}((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(Z \mapsto B Z)) +
   \operatorname{krausRank}(K) = \operatorname{rank}(B) D +
   \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}\).
2. **Left-kernel rigidity at \(D = 6, r \ge 12\):** under \(C_0(E_K) > 0\), every nonzero
   \(C \in K_{Q'}^{\mathrm{left}}\) for any rank-\(3\) orthogonal projection \(Q'\) satisfies
   \(\operatorname{rank}(C) = 3\), \(\operatorname{ran}(C) = \operatorname{ran}(1 - Q')\),
   admits a rank-\(3\) annihilator \(Z_C \in K_C\), and inherits the full exact structural lock
   (\(\dim K_C = 3\), \(\dim(C W) = 8\), \(\dim K_{P_C}^{\mathrm{right}} = 3\),
   \(\dim(Q_C W Q_C) = 5\), \(\dim U'_C = 3\), \(W_0(C) = K_C \oplus K_{C^\dagger}\)).
3. **Pairwise kernel-intersection and annihilator disjointness at \(D = 6, r \ge 12\):** any
   linearly independent \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) obey
   \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\) and \(K_{C_1} \cap K_{C_2} = \{0\}\).
4. **Compressed-block vector-spread surjectivity at \(D = 6\) (all Kraus ranks):** under any
   \(k\)-shot zero-error bit and any idempotent \(Q \in M_6(\mathbb{C})\),
   \((Q W Q) \cdot v = \operatorname{ran}(Q)\) for all \(v \in \operatorname{ran}(Q) \setminus
   \{0\}\).
5. **\(S_0\)-block filtration and bilinear orthogonality at \(D = 6, r \ge 12\):** for
   \(S_0 = \{A \in S_1(K) : P' A P = 0\}\), \(B U' \perp P' S_1(K) P\),
   \(\dim_{\mathbb{C}}(P' S_1(K) P) \le 6\), \(\dim_{\mathbb{C}} S_0 \in \{6, 7\}\), the
   rank-\(1\)-avoiding images \(\mathcal{A}_{21} = Q' S_0 P\) and
   \(\mathcal{A}_{12} = P' S_0 Q\) obey \(\dim \mathcal{A}_{21} = \dim S_0 - 3 \in \{3, 4\}\)
   and \(\dim \mathcal{A}_{12} = \dim S_0 - d_- \le 4\) (locking \(\dim S_0 = 6\),
   \(\dim \mathcal{A}_{12} = 4\), \(\dim \mathcal{A}_{21} = 3\) when \(d_- = 2\)), and
   \(\operatorname{tr}((Q' C Q)^\dagger (Q' A P)(P Z Q)) = 0\) for all
   \(C \in K_P^{\mathrm{right}}\), \(A \in S_0\), \(Z \in K_B\), with
   \(\dim_{\mathbb{C}}\{Q' C Q : C \in K_P^{\mathrm{right}}\} = 2\) avoiding rank \(1\).

**Scope restriction (general dimension \(D \ge 6\)):** sharpens the rigid structural constraints
on the remaining \(D = 6, r = 12\) frontier; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Shared matrix norm, rank, and left-projected Kraus identities -/

/-- A rectangular complex matrix \(X\) with \(\operatorname{tr}(X^\dagger X) = 0\) is zero. -/
lemma eq_zero_of_trace_conjTranspose_mul_self {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ}
    (htr : (Xᴴ * X).trace = 0) : X = 0 := by
  have hsumR : ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2 = 0 := by
    have hC : ((∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← htr, trace]
      simp only [diag_apply, mul_apply, conjTranspose_apply, Complex.ofReal_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    exact_mod_cast hC
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsumR i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)))

/-- Subadditivity of matrix rank under subtraction. -/
lemma rank_sub_le_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    change (A - B) *ᵥ v ∈ _
    rw [sub_mulVec]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right ⟨v, rfl⟩)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  dsimp only [Matrix.rank]
  omega

/-- **General-\(D\) left-projected Kraus complement identity (without trace preservation).** For
every finite Kraus family \(K\) on \(M_D(\mathbb{C})\), matrix \(B \in M_D(\mathbb{C})\), and
orthogonal projection \(P'\) onto \(\operatorname{ran}(B)\),
\(\dim_{\mathbb{C}}((S_1(K)^\dagger)^\perp \cap \operatorname{ran}(Z \mapsto B Z)) +
\operatorname{krausRank}(K) = \operatorname{rank}(B) D +
\dim_{\mathbb{C}}\{A \in S_1(K) : P' A = 0\}\). -/
theorem finrank_orth_conjKrausSpan_inf_range_mulLeft_eq {ι : Type*} (K : ι → Mat)
    {B P' : Mat} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) + krausRank K =
      B.rank * D + Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat) := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) B (1 : Mat)
  dsimp only at hsum
  rw [show (LinearMap.mulLeft ℂ (1 : Mat)ᴴ).comp (LinearMap.mulRight ℂ B) =
        LinearMap.mulRight ℂ B by ext M i j; simp,
      show (LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (1 : Mat)ᴴ) =
        LinearMap.mulLeft ℂ B by ext M i j; simp,
      Matrix.rank_one, Fintype.card_fin] at hsum
  have hrn := finrank_map_add_inf_ker (conjKrausSpan K) (LinearMap.mulRight ℂ B)
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff
      (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
  have hker_eq :
      LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P') := by
    ext A; simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]; constructor
    · intro hBhA; ext i j
      obtain ⟨v, hv⟩ : P'.col i ∈ LinearMap.range B.mulVecLin :=
        hP'range ▸ ⟨Pi.single i 1, by ext a; simp⟩
      have h1 : (P' * A) i j = dotProduct (star (P'.col i)) (A.col j) := by
        simp [mul_apply, dotProduct, col_apply,
          fun k ↦ by simpa [conjTranspose_apply] using congrFun (congrFun hP'h.symm i) k]
      rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show Bᴴ *ᵥ A.col j = 0 by rw [← col_mul_eq_mulVec_col, hBhA]; rfl,
        dotProduct_zero]; rfl
    · intro hPA
      have hBhP : Bᴴ * P' = Bᴴ := by
        simpa only [conjTranspose_mul, hP'h] using congrArg conjTranspose
          (proj_mul_eq_self_of_col_mem_range hP'idem fun b ↦
            hP'range.symm ▸ ⟨Pi.single b 1, by ext c; simp⟩)
      rw [← hBhP, mul_assoc, hPA, mul_zero]
  have hKeq : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) : Submodule ℂ Mat) =
      Module.finrank ℂ
        (conjKrausSpan K ⊓ LinearMap.ker (LinearMap.mulRight ℂ B) : Submodule ℂ Mat) :=
    finrank_eq_of_conjTranspose_iff
      (fun M hM ↦ ⟨(mem_conjKrausSpan_iff K M).mp hM.1, by
        change Bᴴ * Mᴴ = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show M * B = 0 from hM.2)⟩)
      (fun A hA ↦ ⟨(mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA.1), by
        change Aᴴ * B = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show Bᴴ * A = 0 from hA.2)⟩)
  rw [hker_eq] at hKeq; rw [hfin_conj] at hrn; omega

private lemma one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six_lkr {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K)) :
    ∀ A ∈ confusabilitySpan K, A ≠ 0 → 1 < A.rank := by
  classical
  have hex : ∃ n : ℕ, HasKShotZeroErrorBit n (mapLM K) := ⟨k, hbit⟩
  cases h : Nat.find hex with
  | zero =>
      exfalso
      obtain ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩ := h ▸ Nat.find_spec hex
      have hmap : ∀ X : Matrix (Fin 0 → Fin 6) (Fin 0 → Fin 6) ℂ,
          tensorPowLinearMap (mapLM K) 0 X = X := fun X ↦ Matrix.ext fun x y ↦ by
        rw [Subsingleton.elim x default, Subsingleton.elim y default]
        simp only [tensorPowLinearMap, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
          Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
          mul_one]
        congr 1 <;> exact Subsingleton.elim _ _
      rw [hmap, hmap, show (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace by
        simp [trace, diag, mul_apply], h0t, h1t, mul_one] at horth
      exact one_ne_zero horth
  | succ m =>
      obtain ⟨X, Y, hXne, hYne, hno1⟩ := exists_reshaped_succShot_avoiding_rank_one
        K (Nat.find_min hex (by omega)) (h ▸ Nat.find_spec hex)
      obtain ⟨hX6, hY6⟩ := rank_eq_six_of_succShot_slice_of_eq_six K hPI hXne hYne hno1
      exact fun A hA hAne ↦
        one_lt_rank_of_mem_confusabilitySpan_of_fullRank_slice K hX6 hY6 hno1 hA hAne

/-! ### Left-kernel rigidity and pairwise kernel-intersection bounds at \(D = 6, r \ge 12\) -/

/-- **Left-kernel rigidity at \(D = 6, r \ge 12\) (without trace preservation).** Under
\(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), for any rank-\(3\) orthogonal
projection \(Q' \in M_6(\mathbb{C})\) and any nonzero \(C \in K_{Q'}^{\mathrm{left}} =
\{A \in S_1(K) : Q' A = 0\}\), one has \(\operatorname{rank}(C) = 3\),
\(\operatorname{ran}(C) = \operatorname{ran}(1 - Q')\), a rank-\(3\) annihilator
\(Z_C \in S(K)^\perp\) with \(C Z_C = 0\), and the complete exact structural lock for
\((Z_C, C, P_C, 1 - Q')\) (applying symmetrically to \(K_{P'}^{\mathrm{left}}\) by taking
\(Q' = P'\)). -/
theorem exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' C PC : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC : C ∈ wordSpan K 1) (hQ'C : Q' * C = 0) (hCne : C ≠ 0)
    (hPCh : PCᴴ = PC) (hPCidem : PC * PC = PC)
    (hPCrange : LinearMap.range PC.mulVecLin = LinearMap.ker C.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - PC) (1 - PC)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - PC))
    let KC : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C)
    let KCad : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Cᴴ)
    C.rank = 3 ∧
    LinearMap.range C.mulVecLin = LinearMap.range (1 - Q').mulVecLin ∧
    (∃ ZC ∈ W, ZC.rank = 3 ∧ C * ZC = 0) ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ PC) : Submodule ℂ Mat6) = 3 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - PC) (1 - PC))) = 5 ∧
    Module.finrank ℂ U' = 3 ∧
    Module.finrank ℂ KC = 3 ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) = 8 ∧
    W₀ = KC ⊔ KCad ∧ KC ⊓ KCad = ⊥ ∧
    2 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) : Submodule ℂ Mat6) ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) :
        Submodule ℂ Mat6) ≤ 4 ∧
    2 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat6) ∧
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') :
        Submodule ℂ Mat6) ≤ 4 := by
  intro W W₀ U' KC KCad
  have hr12 : krausRank K = 12 := by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank K hPI
      (by omega) hcap
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two K hPI hA hAne
      (by omega) hcap
  have hW11 : Module.finrank ℂ W = 11 := by
    have hge11 : 11 ≤ Module.finrank ℂ W := by
      by_contra h
      have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
      exact not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten (by omega) K hPI
        (by change Module.finrank ℂ W + _ = 6 * 6 at hadd; omega) hcap
    have hle11 : Module.finrank ℂ W ≤ 11 := by
      by_contra h
      exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_twelve_le_krausRank_of_twelve_le_codim
        K hPI hr (by change 12 ≤ Module.finrank ℂ W; omega) hcap
    omega
  set P' : Mat6 := 1 - Q'
  have hP'h : P'ᴴ = P' := by simp [P', hQ'h]
  have hP'idem : P' * P' = P' := by simp [P', mul_sub, sub_mul, hQ'idem]
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hP'C : P' * C = C := by simp [P', sub_mul, hQ'C]
  have hC3 : C.rank = 3 :=
    le_antisymm ((hP'C ▸ rank_mul_le_left P' C).trans_eq hP'3) (hno2 C hC hCne)
  have hCrange : LinearMap.range C.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C *ᵥ v, by
            change P' *ᵥ (C *ᵥ v) = C *ᵥ v; rw [mulVec_mulVec, hP'C]⟩)
      (by change C.rank = P'.rank; omega)
  have hleft_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q') (B := (1 : Mat6)) (t := 2)
      (U := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P'))
      (fun A hA ↦ ⟨A, by
        change Q' * A * 1 = A; rw [mul_one]
        have h1 : (1 - Q') * A = 0 := hA.2
        rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [hQ'3, Matrix.rank_one, Fintype.card_fin] at h; omega
  have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hCrange.symm
  have hCW_le : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ C)) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat6) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦
      hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hC hZW, Z, rfl⟩
  have hrnC := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ C)
  change Module.finrank ℂ _ + Module.finrank ℂ KC = Module.finrank ℂ W at hrnC
  have hKC_ne : KC ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hrnC; rw [hC3] at hident; omega
  obtain ⟨ZC, hZCKC, hZCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKC_ne
  have hZC3 : ZC.rank = 3 := by
    have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZCne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZCKC.1)
    have hle3 : ZC.rank ≤ 3 := by
      have hsub : LinearMap.range ZC.mulVecLin ≤ LinearMap.ker C.mulVecLin := by
        rintro _ ⟨v, rfl⟩; change C *ᵥ (ZC *ᵥ v) = 0
        rw [mulVec_mulVec, show C * ZC = 0 from hZCKC.2, zero_mulVec]
      have hker3 : Module.finrank ℂ (LinearMap.ker C.mulVecLin) = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn; change C.rank + _ = 6 at hrn; omega
      exact (Submodule.finrank_mono hsub).trans_eq hker3
    omega
  obtain ⟨_, _, _, _, _, hKP3, hQ5, hU'3, hKC3, hCW8, hW₀eq, hdisj, h1, h2, h3, h4⟩ :=
    exactStruct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZCKC.1 hZC3 hC hCne hZCKC.2 hPCh hPCidem hPCrange hP'h hP'idem hCrange.symm
  have h1P' : 1 - P' = Q' := by simp [P']
  rw [h1P'] at h3 h4
  exact ⟨hC3, hCrange, ⟨ZC, hZCKC.1, hZC3, hZCKC.2⟩, hKP3, hQ5, hU'3, hKC3, hCW8, hW₀eq,
    hdisj, h1, h2, h3, h4⟩

/-- **Pairwise kernel-intersection ceiling at \(D = 6, r \ge 12\) (without trace preservation).**
Under \(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), any two linearly
independent operators \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a rank-\(3\) orthogonal
projection \(Q'\) satisfy \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\). -/
theorem finrank_ker_inf_ker_le_one_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' C₁ C₂ : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 := by
  have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h
    exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two K hPI hA hAne
      (by omega) hcap
  have hC₁ne : C₁ ≠ 0 := hli.ne_zero 0
  have hC₂ne : C₂ ≠ 0 := hli.ne_zero 1
  obtain ⟨P₁, hP₁h, hP₁idem, hP₁rank, hP₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
  obtain ⟨P₂, hP₂h, hP₂idem, _, hP₂range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₂.mulVecLin)
  obtain ⟨hC₁3, hranC₁, _, _, _, _, hKC₁3, _, _, _, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hC₁ hQ'C₁ hC₁ne hP₁h hP₁idem hP₁range
  obtain ⟨_, hranC₂, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exactStruct_of_mem_leftKernel_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 hC₂ hQ'C₂ hC₂ne hP₂h hP₂idem hP₂range
  have hkerC₁3 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn; change C₁.rank + _ = 6 at hrn; omega
  have hP₁3 : P₁.rank = 3 := hP₁rank.trans hkerC₁3
  have hC₂P₁_ne : C₂ * P₁ ≠ 0 := fun h0 ↦ by
    set P' : Mat6 := 1 - Q'
    have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
    set Q₁ : Mat6 := 1 - P₁
    have hQ₁3 : Q₁.rank = 3 := by rw [rank_one_sub_idem hP₁idem, hP₁3]
    have hker_le : LinearMap.ker C₁.mulVecLin ≤ LinearMap.ker C₂.mulVecLin := fun v hv ↦ by
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      change C₂ *ᵥ v = 0; rw [← hw, mulVecLin_apply, mulVec_mulVec, h0, zero_mulVec]
    let f₁ : LinearMap.range Q₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      { toFun := fun v ↦ ⟨C₁ *ᵥ v.1, hranC₁ ▸ ⟨v.1, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
    let f₂ : LinearMap.range Q₁.mulVecLin →ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      { toFun := fun v ↦ ⟨C₂ *ᵥ v.1, hranC₂ ▸ ⟨v.1, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
    have hf₁_inj : Function.Injective f₁ :=
      (injective_iff_map_eq_zero _).mpr fun ⟨v, hvQ⟩ hfv ↦ Subtype.ext <| by
        have hCv : C₁ *ᵥ v = 0 := congrArg Subtype.val hfv
        have hPv : P₁ *ᵥ v = v := by
          obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hCv
          rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
        obtain ⟨u, hu⟩ := hvQ
        have hP₁Q₁ : P₁ * Q₁ = 0 := by simp [Q₁, mul_sub, hP₁idem]
        change v = 0; rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec, hP₁Q₁, zero_mulVec]
    let e₁ : LinearMap.range Q₁.mulVecLin ≃ₗ[ℂ] LinearMap.range P'.mulVecLin :=
      LinearEquiv.ofBijective f₁ ⟨hf₁_inj, LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hf₁_inj).trans
          (by change Q₁.rank = P'.rank; omega)))⟩
    have : Nontrivial (LinearMap.range Q₁.mulVecLin) :=
      Module.finrank_pos_iff.mp (by change 0 < Q₁.rank; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e₁.symm.toLinearMap.comp f₂)
    obtain ⟨⟨v, hvQ⟩, hveig⟩ := hμ.exists_hasEigenvector
    have hvne : v ≠ 0 := fun h0 ↦ hveig.2 (Subtype.ext h0)
    have hCcomb_v : (C₂ - μ • C₁) *ᵥ v = 0 := by
      have h1 := congrArg (fun x ↦ (e₁ x).1) hveig.apply_eq_smul
      have h2 : (e₁ ((e₁.symm.toLinearMap.comp f₂) ⟨v, hvQ⟩)).1 = C₂ *ᵥ v := by
        simp [LinearMap.comp_apply, e₁.apply_symm_apply, f₂]
      have h3 : (e₁ (μ • ⟨v, hvQ⟩)).1 = μ • (C₁ *ᵥ v) := by rw [e₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hcomb_ne : C₂ - μ • C₁ ≠ 0 := fun h0 ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp hli ![-μ, 1] (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using h0) 1
    have hv_notin : v ∉ LinearMap.ker C₁.mulVecLin := fun hvK ↦ hvne <| by
      have hPv : P₁ *ᵥ v = v := by
        obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hvK
        rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
      obtain ⟨u, hu⟩ := hvQ
      have hP₁Q₁ : P₁ * Q₁ = 0 := by simp [Q₁, mul_sub, hP₁idem]
      rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec, hP₁Q₁, zero_mulVec]
    have hlt_ker : LinearMap.ker C₁.mulVecLin < LinearMap.ker (C₂ - μ • C₁).mulVecLin :=
      lt_of_le_of_ne
        (fun w hw ↦ by
          change (C₂ - μ • C₁) *ᵥ w = 0
          rw [sub_mulVec, smul_mulVec, show C₂ *ᵥ w = 0 from hker_le hw,
            show C₁ *ᵥ w = 0 from hw, smul_zero, sub_self])
        (fun hEq ↦ hv_notin (hEq ▸ hCcomb_v))
    have hker4 : 4 ≤ Module.finrank ℂ (LinearMap.ker (C₂ - μ • C₁).mulVecLin) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt_ker; omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₂ - μ • C₁).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hge3 := hno2 (C₂ - μ • C₁)
      ((wordSpan K 1).sub_mem hC₂ ((wordSpan K 1).smul_mem μ hC₁)) hcomb_ne
    change (C₂ - μ • C₁).rank + _ = 6 at hrn; omega
  have hKC₁ne : ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ C₁) : Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hKC₁3; omega
  have hge2 := two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot
    K hPI hP₁idem hP₁3 hP₁range hKC₁ne hC₂ hC₂P₁_ne
  let g := C₂.mulVecLin.domRestrict (LinearMap.ker C₁.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range (C₂ * P₁).mulVecLin := by
    ext y; constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hv
      exact ⟨w, by change (C₂ * P₁) *ᵥ w = C₂ *ᵥ v
                   rw [← mulVec_mulVec, show P₁ *ᵥ w = v from hw]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨P₁ *ᵥ w, hP₁range ▸ ⟨w, rfl⟩⟩, by simp [g, mulVec_mulVec]⟩
  have hker_eq : (LinearMap.ker g).map (LinearMap.ker C₁.mulVecLin).subtype =
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, g]
    exact ⟨by rintro ⟨⟨v, hv1⟩, hv2, rfl⟩; exact ⟨hv1, hv2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.ker C₁.mulVecLin), hker_eq] at hrng
  change (C₂ * P₁).rank + _ = _ at hrng; omega

/-- **Pairwise left-annihilator disjointness at \(D = 6, r \ge 12\) (without trace preservation).**
Under \(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), any two linearly
independent operators \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a rank-\(3\) orthogonal
projection \(Q'\) have disjoint left annihilators \(K_{C_1} \cap K_{C_2} = \{0\}\) in
\(S(K)^\perp\). -/
theorem kerMulLeft_inf_eq_bot_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Q' C₁ C₂ : Mat6} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    ((W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C₁) : Submodule ℂ Mat6) ⊓
      (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C₂) : Submodule ℂ Mat6)) = ⊥ := by
  intro W
  have hle1 := finrank_ker_inf_ker_le_one_of_succShot_eq_six_of_twelve_le_krausRank
    K hPI hr hcap hQ'h hQ'idem hQ'3 hC₁ hQ'C₁ hC₂ hQ'C₂ hli
  rw [eq_bot_iff]; rintro Z ⟨⟨hZW, hC₁Z⟩, ⟨_, hC₂Z⟩⟩; rw [Submodule.mem_bot]
  by_contra hZne
  have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
  have hran_le : LinearMap.range Z.mulVecLin ≤
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨by change C₁ *ᵥ (Z *ᵥ v) = 0
              rw [mulVec_mulVec, show C₁ * Z = 0 from hC₁Z, zero_mulVec],
           by change C₂ *ᵥ (Z *ᵥ v) = 0
              rw [mulVec_mulVec, show C₂ * Z = 0 from hC₂Z, zero_mulVec]⟩
  have hle1' : Z.rank ≤ 1 := (Submodule.finrank_mono hran_le).trans hle1
  omega

/-! ### Compressed-block positivity improvement at \(D = 6\) (all Kraus ranks) -/

/-- **Compressed-block vector-spread surjectivity at \(D = 6\) (all Kraus ranks, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and admits a \(k\)-shot
zero-error bit, then for every idempotent \(Q \in M_6(\mathbb{C})\) (in particular every rank-\(3\)
orthogonal projection) and every nonzero \(v \in \operatorname{ran}(Q)\),
\((Q S(K)^\perp Q) \cdot v = \operatorname{ran}(Q)\). -/
theorem isPositivityImproving_projCompress_of_hasKShot_eq_six {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {k : ℕ} (hbit : HasKShotZeroErrorBit k (mapLM K))
    {Q : Mat6} (hQidem : Q * Q = Q)
    {v : Fin 6 → ℂ} (hvQ : v ∈ LinearMap.range Q.mulVecLin) (hvne : v ≠ 0) :
    Submodule.span ℂ {w : Fin 6 → ℂ |
      ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K),
        w = (Q * Z * Q) *ᵥ v} = LinearMap.range Q.mulVecLin := by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  have hS := one_lt_rank_of_mem_confusabilitySpan_of_hasKShot_eq_six_lkr K hPI hbit
  let bW := Module.finBasis ℂ W
  let L : Fin (Module.finrank ℂ W) → Mat6 := fun i ↦ (bW i).1
  have hL : wordSpan L 1 = W := by
    rw [wordSpan_one]; refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bW i).2
    · intro Z hZW
      have hrepr : Z = ∑ i, bW.repr ⟨Z, hZW⟩ i • L i := by
        simpa only [L, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          (congrArg Subtype.val (bW.sum_repr ⟨Z, hZW⟩)).symm
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspread := (isPositivityImproving_of_confusabilitySpan_rank_gt_one K hS L hL).2 v hvne
  have hQv : Q *ᵥ v = v := by
    obtain ⟨t, ht⟩ := hvQ; rw [← ht, mulVecLin_apply, mulVec_mulVec, hQidem]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨Z, _, rfl⟩
    exact ⟨(Z * Q) *ᵥ v, by simp [mulVec_mulVec, mul_assoc]⟩
  · rintro _ ⟨u, rfl⟩
    have hu : u ∈ Submodule.span ℂ {w : Fin 6 → ℂ | ∃ Z ∈ W, w = Z *ᵥ v} :=
      hspread ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨Z, hZW, rfl⟩ := hx
        exact Submodule.subset_span ⟨Z, hZW, by
          change Q *ᵥ (Z *ᵥ v) = (Q * Z * Q) *ᵥ v
          rw [mulVec_mulVec, ← mulVec_mulVec v (Q * Z) Q, hQv]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ c hx

/-! ### \(S_0\)-block filtration and bilinear orthogonality at \(D = 6, r \ge 12\) -/

/-- **\(S_0\)-block filtration bounds at \(D = 6, r \ge 12\) (without trace preservation).**
Under \(C_0(E_K) > 0\) at \(D = 6, \operatorname{krausRank}(K) \ge 12\), for a rank-\(3\) pair
\((Z_0, B)\) with \(B Z_0 = 0\), orthogonal projections \(P\) onto \(\ker B\) (\(Q = 1 - P\))
and \(P'\) onto \(\operatorname{ran} B\) (\(Q' = 1 - P'\)), and
\(S_0 = \{A \in S_1(K) : P' A P = 0\}\):
* \(B U' \perp P' S_1(K) P\) under the Hilbert--Schmidt pairing and
  \(\dim_{\mathbb{C}}(P' S_1(K) P) \le 6\), forcing \(\dim_{\mathbb{C}} S_0 \in \{6, 7\}\);
* \(\mathcal{A}_{21} = Q' S_0 P\) avoids rank \(1\) and has
  \(\dim_{\mathbb{C}} \mathcal{A}_{21} = \dim_{\mathbb{C}} S_0 - 3 \in \{3, 4\}\);
* \(\mathcal{A}_{12} = P' S_0 Q\) avoids rank \(1\) and has
  \(\dim_{\mathbb{C}} \mathcal{A}_{12} = \dim_{\mathbb{C}} S_0 - d_- \le 4\)
  (\(d_- = \dim_{\mathbb{C}} K_{P'}^{\mathrm{left}}\));
* when \(d_- = 2\), \(\dim_{\mathbb{C}} S_0 = 6\), \(\dim_{\mathbb{C}} \mathcal{A}_{12} = 4\),
  and \(\dim_{\mathbb{C}} \mathcal{A}_{21} = 3\). -/
theorem finrank_zeroDiagBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Z₀ B P P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let A₂₁ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul (1 - P') P)
    let A₁₂ : Submodule ℂ Mat6 := S₀.map (rectTwoSidedMul P' (1 - P))
    let dMinus := Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6)
    (∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0) ∧
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) ≤ 6 ∧
    6 ≤ Module.finrank ℂ S₀ ∧ Module.finrank ℂ S₀ ≤ 7 ∧
    (∀ X ∈ A₂₁, X ≠ 0 → 2 ≤ X.rank) ∧
    Module.finrank ℂ A₂₁ + 3 = Module.finrank ℂ S₀ ∧
    3 ≤ Module.finrank ℂ A₂₁ ∧ Module.finrank ℂ A₂₁ ≤ 4 ∧
    (∀ X ∈ A₁₂, X ≠ 0 → 2 ≤ X.rank) ∧
    Module.finrank ℂ A₁₂ + dMinus = Module.finrank ℂ S₀ ∧
    Module.finrank ℂ A₁₂ ≤ 4 ∧
    (dMinus = 2 →
      Module.finrank ℂ S₀ = 6 ∧ Module.finrank ℂ A₁₂ = 4 ∧
      Module.finrank ℂ A₂₁ = 3) := by
  intro W W₀ U' S₀ A₂₁ A₁₂ dMinus
  obtain ⟨hr12, _, _, _, hB3, hKP3, _, hU'3, hKB3, _, _, _, _, _, hKQ'2, _⟩ :=
    exactStruct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 6 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 3
    rw [hPrange]; omega
  have hP'3 : P'.rank = 3 := by
    change Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 3; rw [hP'range]; exact hB3
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hBP : B * P = 0 := by
    ext i j
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin :=
      hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by simp [mul_apply, mulVec, dotProduct]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  obtain ⟨_, hU'_le, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hMP_of_U' : ∀ M ∈ U', M * P = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU'_le hM; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]
  have horth : ∀ A ∈ wordSpan K 1, ∀ M ∈ U', ((P' * A * P)ᴴ * (B * M)).trace = 0 := by
    rintro A hA M hM
    have hMP : M * P = M := hMP_of_U' M hM
    rcases hM with ⟨Z, hZW₀, hMZ⟩
    have hMeq : M = Q * Z := hMZ.symm
    obtain ⟨⟨Z', hZ'W⟩, _, hZZ'⟩ := hZW₀
    have hZeq : Z = Z' := hZZ'.symm
    have hBM : B * M = B * Z := by rw [hMeq, ← mul_assoc, hBQ]
    calc ((P' * A * P)ᴴ * (B * M)).trace
        = (P * (Aᴴ * (P' * (B * M)))).trace := by
            simp only [conjTranspose_mul, hPh, hP'h, mul_assoc]
      _ = (Aᴴ * (P' * (B * (M * P)))).trace := by
            rw [trace_mul_comm P]; simp only [mul_assoc]
      _ = ((Aᴴ * B) * Z').trace := by
            rw [hMP, hBM, hZeq, ← mul_assoc P' B Z', hP'B, ← mul_assoc Aᴴ B Z']
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ'W (Aᴴ * B)
            (conjTranspose_mul_mem_confusabilitySpan K hA hB)
  set S₁₁ : Submodule ℂ Mat6 := (wordSpan K 1).map (rectTwoSidedMul P' P)
  set BU' : Submodule ℂ Mat6 := U'.map (LinearMap.mulLeft ℂ B)
  have hBU'_inj : Function.Injective ((LinearMap.mulLeft ℂ B).domRestrict U') :=
    (injective_iff_map_eq_zero _).mpr fun ⟨M, hMU'⟩ hBM ↦ Subtype.ext <| by
      obtain ⟨C, hC⟩ := hU'_le hMU'
      have hQM : Q * M = M := by
        rw [← hC]; change Q * (Q * C * P) = Q * C * P
        rw [← mul_assoc, ← mul_assoc, show Q * Q = Q by simp [Q, mul_sub, sub_mul, hPidem]]
      have hPM : P * M = M := proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
        rw [hPrange]; change B *ᵥ M.col j = 0
        rw [← col_mul_eq_mulVec_col, show B * M = 0 from hBM]; rfl
      calc M = Q * M := hQM.symm
        _ = (1 - P) * M := rfl
        _ = 0 := by rw [sub_mul, one_mul, hPM, sub_self]
  have hBU'_fin : Module.finrank ℂ BU' = 3 := by
    rw [show BU' = LinearMap.range ((LinearMap.mulLeft ℂ B).domRestrict U') by ext X; simp [BU'],
      LinearMap.finrank_range_of_inj hBU'_inj]; exact hU'3
  have hdisj : (S₁₁ ⊓ BU' : Submodule ℂ Mat6) = ⊥ := by
    rw [eq_bot_iff]; rintro X ⟨⟨A, hA, hXA⟩, ⟨M, hMU', hBM⟩⟩; rw [Submodule.mem_bot]
    refine eq_zero_of_trace_conjTranspose_mul_self ?_
    have h0 := horth A hA M hMU'
    have hX1 : P' * A * P = X := hXA
    have hX2 : B * M = X := hBM
    rwa [hX1, hX2] at h0
  have hsup_le : (S₁₁ ⊔ BU' : Submodule ℂ Mat6) ≤
      LinearMap.range (rectTwoSidedMul P' P) :=
    sup_le (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨M, hMU', rfl⟩; refine ⟨B * M, ?_⟩
          change P' * (B * M) * P = B * M
          rw [← mul_assoc, hP'B, mul_assoc, hMP_of_U' M hMU'])
  have hran9 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul P' P)) = 9 := by
    have hsum := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat6) P' P
    dsimp only at hsum
    have horthBot : (Matrix.traceBilinForm (Fin 6)).orthogonal (⊥ : Submodule ℂ Mat6) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun X hX ↦ by
        rw [(Submodule.mem_bot ℂ).mp hX, map_zero, LinearMap.zero_apply]
    rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, hPh,
      mulLeft_comp_mulRight_eq_rectTwoSidedMul P' P, hP'3, hP3] at hsum; exact hsum
  have hS₁₁_le6 : Module.finrank ℂ S₁₁ ≤ 6 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S₁₁ BU'
    rw [hdisj, finrank_bot, add_zero] at hgr
    have hle9 := (Submodule.finrank_mono hsup_le).trans_eq hran9; omega
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ S₁₁ + Module.finrank ℂ S₀ = krausRank K at hrnS₀
  have hS₀_ge6 : 6 ≤ Module.finrank ℂ S₀ := by omega
  have hker₂₁ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul Q' P) : Submodule ℂ Mat6) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulRight_apply, S₀]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hQ'AP⟩
      refine ⟨hA, ?_⟩
      calc A * P = (P' + Q') * (A * P) := by simp [Q']
        _ = P' * A * P + Q' * A * P := by simp [add_mul, mul_assoc]
        _ = 0 := by rw [hP'AP, hQ'AP, add_zero]
    · rintro ⟨hA, hAP⟩; exact ⟨⟨hA, by rw [mul_assoc, hAP, mul_zero]⟩,
        by rw [mul_assoc, hAP, mul_zero]⟩
  have hA₂₁_rn := finrank_map_add_inf_ker S₀ (rectTwoSidedMul Q' P)
  rw [hker₂₁] at hA₂₁_rn
  change Module.finrank ℂ A₂₁ + _ = Module.finrank ℂ S₀ at hA₂₁_rn
  have hKBne : ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hKB3; omega
  have hA₂₁_no1 : ∀ X ∈ A₂₁, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨A, ⟨hA, hP'AP⟩, rfl⟩ hne
    have hEq : Q' * A * P = A * P := by
      change (1 - P') * A * P = A * P
      rw [sub_mul, one_mul, sub_mul, show P' * A * P = 0 from hP'AP, sub_zero]
    change 2 ≤ (Q' * A * P).rank; rw [hEq]
    exact two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot K hPI hPidem hP3 hPrange hKBne hA
      (hEq ▸ hne)
  have hA₂₁_le4 : Module.finrank ℂ A₂₁ ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q') (B := P) (t := 1)
      (U := A₂₁) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (fun X hX hne ↦ by have := hA₂₁_no1 X hX hne; omega)
    rw [hQ'3, hP3] at h; omega
  have hS₀_le7 : Module.finrank ℂ S₀ ≤ 7 := by omega
  have hker₁₂ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul P' Q) : Submodule ℂ Mat6) =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat6) := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, S₀]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hP'AQ⟩
      refine ⟨hA, ?_⟩
      calc P' * A = (P' * A) * (P + Q) := by simp [Q]
        _ = P' * A * P + P' * A * Q := by simp [mul_add]
        _ = 0 := by rw [hP'AP, hP'AQ, add_zero]
    · rintro ⟨hA, hP'A⟩; exact ⟨⟨hA, by rw [hP'A, zero_mul]⟩, by rw [hP'A, zero_mul]⟩
  have hA₁₂_rn := finrank_map_add_inf_ker S₀ (rectTwoSidedMul P' Q)
  rw [hker₁₂] at hA₁₂_rn
  change Module.finrank ℂ A₁₂ + dMinus = Module.finrank ℂ S₀ at hA₁₂_rn
  obtain ⟨k₀, _, hbit₀⟩ := hcap
  have hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat6) ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hKQ'2; omega
  have hA₁₂_no1 : ∀ X ∈ A₁₂, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨A, ⟨hA, hP'AP⟩, rfl⟩ hne
    have hEq : P' * A * Q = P' * A := by
      change P' * A * (1 - P) = P' * A
      rw [mul_sub, mul_one, show P' * A * P = 0 from hP'AP, sub_zero]
    change 2 ≤ (P' * A * Q).rank; rw [hEq]
    exact two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six K hPI hbit₀ hP'h hP'idem hP'3 hKQ'ne hA
      (hEq ▸ hne)
  have hA₁₂_le4 : Module.finrank ℂ A₁₂ ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := Q) (t := 1)
      (U := A₁₂) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (fun X hX hne ↦ by have := hA₁₂_no1 X hX hne; omega)
    rw [hP'3, hQ3] at h; omega
  exact ⟨horth, hS₁₁_le6, hS₀_ge6, hS₀_le7, hA₂₁_no1, by omega, by omega,
    hA₂₁_le4, hA₁₂_no1, hA₁₂_rn, hA₁₂_le4,
    fun hd2 ↦ ⟨by omega, by omega, by omega⟩⟩

/-- **Exact bilinear orthogonality on the \(S_0\)-block at \(D = 6, r \ge 12\) (without trace
preservation).** Under the hypotheses of
`finrank_zeroDiagBlock_bounds_of_succShot_eq_six_of_twelve_le_krausRank`, for every
\(C \in K_P^{\mathrm{right}}\), \(A \in S_0\), and \(Z \in K_B\),
\(\operatorname{tr}((Q' C Q)^\dagger (Q' A P)(P Z Q)) = 0\), and the compressed subspace
\(\{Q' C Q : C \in K_P^{\mathrm{right}}\}\) has exact dimension \(2\) and avoids rank \(1\). -/
theorem bilinear_orth_zeroDiagBlock_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K))
    {Z₀ B P P' : Mat6}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) (hB : B ∈ wordSpan K 1) (hBne : B ≠ 0) (hBZ₀ : B * Z₀ = 0)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
    let S₀ : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
    let KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let C₂₂ : Submodule ℂ Mat6 := KP.map (rectTwoSidedMul (1 - P') (1 - P))
    (∀ C ∈ KP, ∀ A ∈ S₀, ∀ Z ∈ KB,
      (((1 - P') * C * (1 - P))ᴴ * ((1 - P') * A * P) * (P * Z * (1 - P))).trace = 0) ∧
    Module.finrank ℂ C₂₂ = 2 ∧
    (∀ X ∈ C₂₂, X ≠ 0 → 2 ≤ X.rank) := by
  intro W KP S₀ KB C₂₂
  obtain ⟨_, _, _, _, hB3, hKP3, _, _, _, _, _, _, hKP'2, _, _, _⟩ :=
    exactStruct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  change Module.finrank ℂ KP = 3 at hKP3
  set Q : Mat6 := 1 - P; set Q' : Mat6 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 6 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 3
    rw [hPrange]; omega
  have hP'3 : P'.rank = 3 := by
    change Module.finrank ℂ (LinearMap.range P'.mulVecLin) = 3; rw [hP'range]; exact hB3
  have hQ'3 : Q'.rank = 3 := by rw [rank_one_sub_idem hP'idem, hP'3]
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl
  have hCQ_of_KP : ∀ C ∈ KP, C * Q = C := fun C hC ↦ by
    simp [Q, mul_sub, show C * P = 0 from hC.2]
  have hbilin : ∀ C ∈ KP, ∀ A ∈ S₀, ∀ Z ∈ KB,
      ((Q' * C * Q)ᴴ * (Q' * A * P) * (P * Z * Q)).trace = 0 := fun C hC A hA Z hZ ↦ by
    have hQCh : Q * Cᴴ = Cᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose (hCQ_of_KP C hC)
    have hQ'AP : Q' * A * P = A * P := by
      change (1 - P') * A * P = A * P
      rw [sub_mul, one_mul, sub_mul, show P' * A * P = 0 from hA.2, sub_zero]
    have hPZ : P * Z = Z := hPZ_of_BZ Z hZ.2
    have hQ'2AP : Q' * (Q' * A * P) = A * P := by
      rw [← mul_assoc, ← mul_assoc, hQ'idem]; exact hQ'AP
    calc ((Q' * C * Q)ᴴ * (Q' * A * P) * (P * Z * Q)).trace
        = ((Q * Cᴴ) * (Q' * (Q' * A * P)) * ((P * Z) * Q)).trace := by
            simp only [conjTranspose_mul, hQh, hQ'h, mul_assoc]
      _ = ((Cᴴ * A * Z) * Q).trace := by
            rw [hQCh, hQ'2AP, hPZ, ← mul_assoc Cᴴ A P, mul_assoc (Cᴴ * A) P (Z * Q),
              ← mul_assoc P Z Q, hPZ, ← mul_assoc (Cᴴ * A) Z Q]
      _ = (Q * (Cᴴ * A * Z)).trace := trace_mul_comm _ Q
      _ = ((Cᴴ * A) * Z).trace := by rw [← mul_assoc Q, ← mul_assoc Q, hQCh]
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1 (Cᴴ * A)
            (conjTranspose_mul_mem_confusabilitySpan K hC.1 hA.1)
  have hBP : B * P = 0 := by
    ext i j
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin :=
      hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by simp [mul_apply, mulVec, dotProduct]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hQ'B : Q' * B = 0 := by simp [Q', sub_mul, hP'B]
  set Kker : Submodule ℂ Mat6 := KP ⊓ LinearMap.ker (rectTwoSidedMul Q' Q)
  have hBmem : B ∈ Kker := ⟨⟨hB, hBP⟩, by change Q' * B * Q = 0; rw [hQ'B, zero_mul]⟩
  have hKker_ge1 : 1 ≤ Module.finrank ℂ Kker := by
    have : Kker ≠ ⊥ := fun h0 ↦ hBne ((Submodule.mem_bot ℂ).mp (h0 ▸ hBmem))
    by_contra h0; exact this (Submodule.finrank_eq_zero.mp (by omega))
  have hKker_le1 : Module.finrank ℂ Kker ≤ 1 := by
    by_contra h2
    let bK := Module.finBasis ℂ Kker
    let i0 : Fin (Module.finrank ℂ Kker) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℂ Kker) := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    let C₁ : Mat6 := (bK i0).1; let C₂ : Mat6 := (bK i1).1
    have hli : LinearIndependent ℂ ![C₁, C₂] := by
      rw [Fintype.linearIndependent_iff]; intro a ha t
      have h0 : a 0 • bK i0 + a 1 • bK i1 = 0 := Subtype.ext <| by
        simpa [Fin.sum_univ_two, C₁, C₂] using ha
      have hr0 := congrArg (fun x ↦ bK.repr x i0) h0
      have hr1 := congrArg (fun x ↦ bK.repr x i1) h0
      simp only [map_add, LinearEquiv.map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bK.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
        mul_one, mul_zero, add_zero, zero_add] at hr0 hr1
      fin_cases t; exacts [hr0, hr1]
    have hQ'C : ∀ C ∈ Kker, Q' * C = 0 := fun C hC ↦ by
      have h1 : Q' * C * Q = 0 := hC.2; rwa [mul_assoc, hCQ_of_KP C hC.1] at h1
    have hle1 := finrank_ker_inf_ker_le_one_of_succShot_eq_six_of_twelve_le_krausRank
      K hPI hr hcap hQ'h hQ'idem hQ'3 (bK i0).2.1.1 (hQ'C C₁ (bK i0).2)
      (bK i1).2.1.1 (hQ'C C₂ (bK i1).2) hli
    have hPle : LinearMap.range P.mulVecLin ≤
        (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
          Submodule ℂ (Fin 6 → ℂ)) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨by change C₁ *ᵥ (P *ᵥ v) = 0
                rw [mulVec_mulVec, show C₁ * P = 0 from (bK i0).2.1.2, zero_mulVec],
             by change C₂ *ᵥ (P *ᵥ v) = 0
                rw [mulVec_mulVec, show C₂ * P = 0 from (bK i1).2.1.2, zero_mulVec]⟩
    have hP_le1 := Submodule.finrank_mono hPle
    change Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) ≤ 1 at hle1
    change P.rank ≤ _ at hP_le1; omega
  have hrn := finrank_map_add_inf_ker KP (rectTwoSidedMul Q' Q)
  change Module.finrank ℂ C₂₂ + Module.finrank ℂ Kker = Module.finrank ℂ KP at hrn
  obtain ⟨k₀, _, hbit₀⟩ := hcap
  have hKP'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - Q')) :
      Submodule ℂ Mat6) ≠ ⊥ := by
    rw [show 1 - Q' = P' by simp [Q']]; exact fun h0 ↦ by rw [h0, finrank_bot] at hKP'2; omega
  have hno1 : ∀ X ∈ C₂₂, X ≠ 0 → 2 ≤ X.rank := by
    rintro _ ⟨C, hC, rfl⟩ hne
    have hEq : Q' * C * Q = Q' * C := by rw [mul_assoc, hCQ_of_KP C hC]
    change 2 ≤ (Q' * C * Q).rank; rw [hEq]
    exact two_le_rank_mul_wordSpan_one_of_hasKShot_eq_six K hPI hbit₀ hQ'h hQ'idem hQ'3 hKP'ne
      hC.1 (hEq ▸ hne)
  exact ⟨hbilin, by omega, hno1⟩

end Kraus

end
