/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityTwoShotEightFifteenLock
public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDimThreeSubspace

/-!
# Bilinear rank-\(\le 3\) ceiling and universal \(D = 8\) two-shot compression lock

Establishes two foundational structural constraints for two-shot zero-error transmission in
dimension \(D = 8\) (without trace preservation):

1. **\(4 \times 4\) bilinear orthogonality ceiling
   (`Kraus.not_rank_three_bilinear_orth_of_finrank_ge_thirteen`):** for rank-\(4\) orthogonal
   projections \(P, P' \in M_8(\mathbb{C})\) with complements \(Q = I_8 - P\),
   \(Q' = I_8 - P'\), any rank-\(\le 2\)-avoiding subspace \(\mathcal{A}_{21} \le Q' M_8 P\),
   any rank-\(1\)-avoiding subspace \(\mathcal{B} \le P M_8 Q\), and any nonzero singular
   \(M_0 \in Q' M_8 Q\) (\(1 \le \operatorname{rank} M_0 \le 3\)) satisfying
   \(\operatorname{tr}(M_0^\dagger X Y) = 0\) for all \(X \in \mathcal{A}_{21},
   Y \in \mathcal{B}\) obey \(\dim_{\mathbb{C}} \mathcal{A}_{21} +
   \dim_{\mathbb{C}} \mathcal{B} \le 12\).
2. **Universal \(D = 8\) two-shot compression lock
   (`Kraus.universal_projCompress_eq_twelve_of_twoShot_eq_eight`):** for every
   positivity-improving channel \(E_K\) on \(M_8(\mathbb{C})\) transmitting a two-shot
   zero-error bit (across all \(\operatorname{krausRank}(K) \in \{15, 16\}\) and
   \(\dim_{\mathbb{C}} W \in \{32, 33\}\)) and every rank-\(4\) operator \(B \in S_1(K)\) with
   orthogonal projections \(P\) onto \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\),
   \(\operatorname{rank}(A P) \ge 3\) whenever \(A P \neq 0\),
   \(3 \le \dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 4\),
   \(\dim_{\mathbb{C}}(Q W Q) = 12\), \(\dim_{\mathbb{C}}(S(K) \cap Q M_8 Q) = 4\),
   \(\dim_{\mathbb{C}} U' + \dim_{\mathbb{C}} K_B = \dim_{\mathbb{C}} W - 12\), and
   \(\dim_{\mathbb{C}} U' = 9\) forces \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) with
   full output span \(K_P^{\mathrm{right}} \cdot \operatorname{ran} Q = \mathbb{C}^8\).
3. **Universal \(\dim K_P^{\mathrm{right}} \le 2\) two-shot closure
   (`Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two` and `_pow`):**
   removes the \(\dim_{\mathbb{C}} W \ge 33\) restriction from the
   \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 2\) obstruction at \(D = 8\).

**Scope restriction (general dimension \(D \ge 6\)):** establishes the \(4 \times 4\) bilinear
orthogonality ceiling and the universal \(D = 8\) two-shot compression and right-kernel locks;
see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_rank_three_bilinear_orth_of_finrank_ge_thirteen`
* `Kraus.finrank_s11_add_uprime_le_sixteen_of_eq_eight`
* `Kraus.universal_projCompress_eq_twelve_of_twoShot_eq_eight`
* `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two`
* `Kraus.not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_rightKernel_le_two`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### \(4 \times 4\) bilinear orthogonality ceiling -/

private lemma orthProj_sub_rank_add {Q E : Mat8} (hQidem : Q * Q = Q)
    (hEidem : E * E = E) (hQE : Q * E = E) (hEQ : E * Q = E) :
    (Q - E) * (Q - E) = Q - E ∧ (Q - E).rank + E.rank = Q.rank := by
  have hRidem : (Q - E) * (Q - E) = Q - E := by
    simp only [mul_sub, sub_mul, hQidem, hEidem, hQE, hEQ]; abel
  have hER : E * (Q - E) = 0 := by simp [mul_sub, hEQ, hEidem]
  have hsup : LinearMap.range (Q - E).mulVecLin ⊔ LinearMap.range E.mulVecLin =
      LinearMap.range Q.mulVecLin := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact ⟨(Q - E) *ᵥ v, by
          change Q *ᵥ ((Q - E) *ᵥ v) = (Q - E) *ᵥ v
          rw [mulVec_mulVec, mul_sub, hQidem, hQE]⟩
      · rintro _ ⟨v, rfl⟩
        exact ⟨E *ᵥ v, by
          change Q *ᵥ (E *ᵥ v) = E *ᵥ v; rw [mulVec_mulVec, hQE]⟩
    · rintro _ ⟨v, rfl⟩
      have hdecomp : Q *ᵥ v = (Q - E) *ᵥ v + E *ᵥ v := by
        rw [sub_mulVec, sub_add_cancel]
      rw [mulVecLin_apply, hdecomp]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hinf : LinearMap.range (Q - E).mulVecLin ⊓ LinearMap.range E.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; rw [Submodule.mem_bot]
    have hEw : E *ᵥ w = w := by rw [← hv, mulVecLin_apply, mulVec_mulVec, hEidem]
    have hEw0 : E *ᵥ w = 0 := by rw [← hu, mulVecLin_apply, mulVec_mulVec, hER, zero_mulVec]
    exact hEw.symm.trans hEw0
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Q - E).mulVecLin) (LinearMap.range E.mulVecLin)
  rw [hsup, hinf, finrank_bot, add_zero] at hgr
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin] at hgr
  exact ⟨hRidem, hgr.symm⟩

/-- **\(4 \times 4\) bilinear orthogonality ceiling at \(D = 8\).** Let
\(P, P' \in M_8(\mathbb{C})\) be rank-\(4\) orthogonal projections with complements \(Q = I_8 - P\),
\(Q' = I_8 - P'\), let \(\mathcal{A}_{21} \le Q' M_8 P\) avoid ranks \(1\) and \(2\), let
\(\mathcal{B} \le P M_8 Q\) avoid rank \(1\), and let \(M_0 \in Q' M_8 Q\) be nonzero with
\(\operatorname{rank} M_0 \le 3\). If \(\operatorname{tr}(M_0^\dagger X Y) = 0\) for all
\(X \in \mathcal{A}_{21}\) and \(Y \in \mathcal{B}\), then
\(\dim_{\mathbb{C}} \mathcal{A}_{21} + \dim_{\mathbb{C}} \mathcal{B} \le 12\). -/
theorem not_rank_three_bilinear_orth_of_finrank_ge_thirteen
    {P P' M₀ : Mat8} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'4 : P'.rank = 4)
    (hM₀_mem : M₀ ∈ LinearMap.range (rectTwoSidedMul (1 - P') (1 - P)))
    (hM₀_ne : M₀ ≠ 0) (hM₀_le3 : M₀.rank ≤ 3)
    {A₂₁ Bblk : Submodule ℂ Mat8}
    (hA₂₁_le : A₂₁ ≤ LinearMap.range (rectTwoSidedMul (1 - P') P))
    (hBblk_le : Bblk ≤ LinearMap.range (rectTwoSidedMul P (1 - P)))
    (hA₂₁_no2 : ∀ X ∈ A₂₁, X ≠ 0 → 3 ≤ X.rank)
    (hBblk_no1 : ∀ Y ∈ Bblk, Y ≠ 0 → 2 ≤ Y.rank)
    (horth : ∀ X ∈ A₂₁, ∀ Y ∈ Bblk, (M₀ᴴ * X * Y).trace = 0)
    (hsum : 13 ≤ Module.finrank ℂ A₂₁ + Module.finrank ℂ Bblk) : False := by
  set Q : Mat8 := 1 - P; set Q' : Mat8 := 1 - P'
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hQ'h : Q'ᴴ = Q' := by simp [Q', hP'h]
  have hQ'idem : Q' * Q' = Q' := by simp [Q', mul_sub, sub_mul, hP'idem]
  have hQ'4 : Q'.rank = 4 := by rw [rank_one_sub_idem hP'idem, hP'4]
  obtain ⟨Z₀, hZ₀⟩ := hM₀_mem
  have hQ'M₀ : Q' * M₀ = M₀ := by
    rw [← hZ₀]; change Q' * (Q' * Z₀ * Q) = Q' * Z₀ * Q
    rw [← mul_assoc, ← mul_assoc, hQ'idem]
  have hM₀Q : M₀ * Q = M₀ := by
    rw [← hZ₀]; change Q' * Z₀ * Q * Q = Q' * Z₀ * Q; rw [mul_assoc, hQidem]
  have hQM₀h : Q * M₀ᴴ = M₀ᴴ := by
    simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hM₀Q
  have hM₀_ge1 : 1 ≤ M₀.rank := one_le_rank_of_ne_zero hM₀_ne
  obtain ⟨PE, hPEh, hPEidem, hPErank, hPErange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range M₀.mulVecLin)
  obtain ⟨PF, hPFh, hPFidem, hPFrank, hPFrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range M₀ᴴ.mulVecLin)
  have hPE_rk : PE.rank = M₀.rank := hPErank.trans (Matrix.finrank_range_mulVecLin _)
  have hPF_rk : PF.rank = M₀.rank :=
    hPFrank.trans ((Matrix.finrank_range_mulVecLin _).trans (rank_conjTranspose M₀))
  have hQ'PE : Q' * PE = PE := proj_mul_eq_self_of_col_mem_range hQ'idem fun j ↦ by
    obtain ⟨v, hv⟩ : PE.col j ∈ LinearMap.range M₀.mulVecLin :=
      hPErange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    exact ⟨PE.col j, by
      change Q' *ᵥ PE.col j = PE.col j; rw [← hv, mulVecLin_apply, mulVec_mulVec, hQ'M₀]⟩
  have hPEQ' : PE * Q' = PE := by
    simpa [conjTranspose_mul, hPEh, hQ'h] using congrArg conjTranspose hQ'PE
  have hQPF : Q * PF = PF := proj_mul_eq_self_of_col_mem_range hQidem fun j ↦ by
    obtain ⟨v, hv⟩ : PF.col j ∈ LinearMap.range M₀ᴴ.mulVecLin :=
      hPFrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    exact ⟨PF.col j, by
      change Q *ᵥ PF.col j = PF.col j; rw [← hv, mulVecLin_apply, mulVec_mulVec, hQM₀h]⟩
  have hPFQ : PF * Q = PF := by
    simpa [conjTranspose_mul, hPFh, hQh] using congrArg conjTranspose hQPF
  have hPFM₀h : PF * M₀ᴴ = M₀ᴴ := proj_mul_eq_self_of_col_mem_range hPFidem fun j ↦
    hPFrange.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hM₀PF : M₀ * PF = M₀ := by
    simpa [conjTranspose_mul, hPFh] using congrArg conjTranspose hPFM₀h
  set R₁ : Mat8 := Q' - PE; set R₂ : Mat8 := Q - PF
  obtain ⟨_, hR₁_add⟩ := orthProj_sub_rank_add hQ'idem hPEidem hQ'PE hPEQ'
  obtain ⟨_, hR₂_add⟩ := orthProj_sub_rank_add hQidem hPFidem hQPF hPFQ
  change R₁.rank + PE.rank = Q'.rank at hR₁_add
  change R₂.rank + PF.rank = Q.rank at hR₂_add
  have hR₁_rk : R₁.rank = 4 - M₀.rank := by omega
  have hR₂_rk : R₂.rank = 4 - M₀.rank := by omega
  have hA_fix : ∀ X ∈ A₂₁, Q' * X * P = X := fun X hX ↦ by
    obtain ⟨Z, rfl⟩ := hA₂₁_le hX
    change Q' * (Q' * Z * P) * P = Q' * Z * P
    rw [← mul_assoc Q' (Q' * Z), ← mul_assoc Q' Q', hQ'idem, mul_assoc, hPidem]
  have hB_fix : ∀ Y ∈ Bblk, P * Y * Q = Y := fun Y hY ↦ by
    obtain ⟨Z, rfl⟩ := hBblk_le hY
    change P * (P * Z * Q) * Q = P * Z * Q
    rw [← mul_assoc P (P * Z), ← mul_assoc P P, hPidem, mul_assoc, hQidem]
  -- Kernel K₁ = A₂₁ ∩ ker(mulLeft M₀ᴴ) ≤ ran(rectTwoSidedMul R₁ P)
  set K₁ : Submodule ℂ Mat8 := A₂₁ ⊓ LinearMap.ker (LinearMap.mulLeft ℂ M₀ᴴ)
  have hK₁_le : K₁ ≤ LinearMap.range (rectTwoSidedMul R₁ P) := by
    intro X hX
    have hPEX : PE * X = 0 := by
      ext i j
      obtain ⟨v, hv⟩ : PE.col i ∈ LinearMap.range M₀.mulVecLin :=
        hPErange ▸ ⟨Pi.single i 1, by ext a; simp⟩
      have h1 : (PE * X) i j = dotProduct (star (PE.col i)) (X.col j) := by
        simp [Matrix.mul_apply, dotProduct, col_apply,
          fun k ↦ by simpa [conjTranspose_apply] using congrFun (congrFun hPEh.symm i) k]
      rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show M₀ᴴ *ᵥ X.col j = 0 by
          rw [← col_mul_eq_mulVec_col, show M₀ᴴ * X = 0 from hX.2]; rfl, dotProduct_zero]; rfl
    refine ⟨X, ?_⟩
    change (Q' - PE) * X * P = X
    rw [sub_mul, sub_mul, hPEX, zero_mul, sub_zero, hA_fix X hX.1]
  have hK₁_bd : Module.finrank ℂ K₁ ≤ if M₀.rank = 1 then 2 else 0 := by
    by_cases hk1 : M₀.rank = 1
    · simp only [hk1, ↓reduceIte]
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := R₁) (B := P) (t := 2)
        (U := K₁) hK₁_le (fun X hX hne ↦ by have := hA₂₁_no2 X hX.1 hne; omega)
      rw [hR₁_rk, hk1, hP4] at h; omega
    · simp only [hk1, ↓reduceIte]
      have hbot : K₁ = ⊥ := by
        rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
        by_contra hne
        obtain ⟨Z, rfl⟩ := hK₁_le hX
        have hle : (R₁ * Z * P).rank ≤ R₁.rank :=
          (rank_mul_le_left (R₁ * Z) P).trans (rank_mul_le_left R₁ Z)
        have hge := hA₂₁_no2 _ hX.1 hne
        change 3 ≤ (R₁ * Z * P).rank at hge; omega
      rw [hbot, finrank_bot]
  -- Kernel K₂ = Bblk ∩ ker(mulRight PF) ≤ ran(rectTwoSidedMul P R₂)
  set K₂ : Submodule ℂ Mat8 := Bblk ⊓ LinearMap.ker (LinearMap.mulRight ℂ PF)
  have hK₂_le : K₂ ≤ LinearMap.range (rectTwoSidedMul P R₂) := fun Y hY ↦ by
    refine ⟨Y, ?_⟩
    change P * Y * (Q - PF) = Y
    rw [mul_sub, mul_assoc P Y PF, show Y * PF = 0 from hY.2, mul_zero, sub_zero, hB_fix Y hY.1]
  have hK₂_bd : Module.finrank ℂ K₂ ≤ 3 * (3 - M₀.rank) := by
    by_cases hk3 : M₀.rank = 3
    · rw [hk3]
      have hbot : K₂ = ⊥ := by
        rw [eq_bot_iff]; intro Y hY; rw [Submodule.mem_bot]
        by_contra hne
        obtain ⟨Z, rfl⟩ := hK₂_le hY
        have hle : (P * Z * R₂).rank ≤ R₂.rank := rank_mul_le_right (P * Z) R₂
        have hge := hBblk_no1 _ hY.1 hne
        change 2 ≤ (P * Z * R₂).rank at hge; omega
      rw [hbot, finrank_bot]
    · have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := R₂) (t := 1)
        (U := K₂) hK₂_le (fun Y hY hne ↦ by have := hBblk_no1 Y hY.1 hne; omega)
      rw [hP4, hR₂_rk] at h; omega
  -- Orthogonal images M₁, M₂ inside ran(rectTwoSidedMul PF P) of dim 4 * M₀.rank
  set M₁ : Submodule ℂ Mat8 := A₂₁.map (LinearMap.mulLeft ℂ M₀ᴴ)
  set BPF : Submodule ℂ Mat8 := Bblk.map (LinearMap.mulRight ℂ PF)
  let M₂ : Submodule ℂ Mat8 :=
    { carrier := {W : Mat8 | Wᴴ ∈ BPF}
      add_mem' := fun ha hb ↦ by simpa [conjTranspose_add] using BPF.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c _ hx ↦ by simpa [conjTranspose_smul] using BPF.smul_mem (star c) hx }
  have hM₂_dim : Module.finrank ℂ M₂ = Module.finrank ℂ BPF :=
    finrank_eq_of_conjTranspose_iff
      (fun W hW ↦ by change Wᴴᴴ ∈ BPF; simpa using hW) (fun _ hW ↦ hW)
  have hM₁_le : M₁ ≤ LinearMap.range (rectTwoSidedMul PF P) := by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨M₀ᴴ * X, ?_⟩
    change PF * (M₀ᴴ * X) * P = M₀ᴴ * X
    rw [← mul_assoc PF M₀ᴴ, hPFM₀h, mul_assoc,
      show X * P = X by rw [← hA_fix X hX, mul_assoc, hPidem]]
  have hM₂_le : M₂ ≤ LinearMap.range (rectTwoSidedMul PF P) := by
    intro W hW
    obtain ⟨Y, hY, hYeq⟩ := hW
    have hW_eq : W = PF * Yᴴ * P := by
      have h := congrArg conjTranspose hYeq
      simp only [LinearMap.mulRight_apply, conjTranspose_mul, hPFh,
        conjTranspose_conjTranspose] at h
      rw [← h, mul_assoc PF Yᴴ P, show Yᴴ * P = Yᴴ by
        simpa [conjTranspose_mul, hPh] using congrArg conjTranspose
          (show P * Y = Y by rw [← hB_fix Y hY, ← mul_assoc, ← mul_assoc, hPidem])]
    exact ⟨Yᴴ, hW_eq.symm⟩
  have hdisj : M₁ ⊓ M₂ = ⊥ := by
    rw [eq_bot_iff]; rintro U ⟨⟨X, hX, hUX⟩, ⟨Y, hY, hUY⟩⟩; rw [Submodule.mem_bot]
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    have hUh : Uᴴ = Y * PF := hUY.symm
    have hU : U = M₀ᴴ * X := hUX.symm
    rw [hUh, hU, mul_assoc Y PF (M₀ᴴ * X), ← mul_assoc PF M₀ᴴ X, hPFM₀h,
      trace_mul_comm Y (M₀ᴴ * X)]
    exact horth X hX Y hY
  have hAmb_dim : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul PF P)) = M₀.rank * 4 := by
    have h := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat8) PF P
    have horthBot : (Matrix.traceBilinForm (Fin 8)).orthogonal (⊥ : Submodule ℂ Mat8) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun X hX ↦ by
        rw [(Submodule.mem_bot ℂ).mp hX, map_zero, LinearMap.zero_apply]
    dsimp only at h
    rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, hPh,
      mulLeft_comp_mulRight_eq_rectTwoSidedMul PF P, hPF_rk, hP4] at h
    exact h
  have hM_sum : Module.finrank ℂ M₁ + Module.finrank ℂ M₂ ≤ M₀.rank * 4 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
    rw [hdisj, finrank_bot, add_zero] at hgr
    have hle := Submodule.finrank_mono (sup_le hM₁_le hM₂_le)
    omega
  have hrn₁ := finrank_map_add_inf_ker A₂₁ (LinearMap.mulLeft ℂ M₀ᴴ)
  have hrn₂ := finrank_map_add_inf_ker Bblk (LinearMap.mulRight ℂ PF)
  change Module.finrank ℂ M₁ + Module.finrank ℂ K₁ = Module.finrank ℂ A₂₁ at hrn₁
  change Module.finrank ℂ BPF + Module.finrank ℂ K₂ = Module.finrank ℂ Bblk at hrn₂
  split_ifs at hK₁_bd <;> omega

/-! ### Universal \(D = 8\) two-shot compression and right-kernel locks -/

/-- A two-shot zero-error bit in dimension eight forces the confusability span to avoid ranks
one and two. -/
theorem two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∀ A ∈ confusabilitySpan K, A ≠ 0 → 2 < A.rank := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  have hne : ∀ f : (Fin 2 → Fin 8) → ℂ, f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]; exact congrFun (congrFun h0 _) _
  let X : Mat8 := Matrix.of fun c d ↦ ψ ![c, d]
  let Y : Mat8 := Matrix.of fun a b ↦ φ ![a, b]
  have hXY : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0 := fun A hA B hB ↦
    (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] fun j ↦ by fin_cases j <;> simpa)
  obtain ⟨hX8, hY8⟩ :=
    rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI (hne ψ hψ) (hne φ hφ) hXY
  exact fun A hA hAne ↦ Nat.lt_of_lt_of_le (by decide)
    (three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot K hPI hX8 hY8 hXY hA hAne)

/-- **\(P' M_8 P\) orthogonality ceiling at \(D = 8\).** For any rank-\(4\) operator
\(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\) onto
\(\operatorname{ran} B\), the subspaces \(P' S_1(K) P\) and \(B U'\) are Hilbert--Schmidt
orthogonal inside the \(16\)-dimensional block \(P' M_8 P\), giving
\(\dim_{\mathbb{C}}(P' S_1(K) P) + \dim_{\mathbb{C}} U' \le 16\). -/
theorem finrank_s11_add_uprime_le_sixteen_of_eq_eight {ι : Type*}
    (K : ι → Mat8) {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) + Module.finrank ℂ U' ≤ 16 := by
  intro W W₀ U'
  set Q : Mat8 := 1 - P
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'4 : P'.rank = 4 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB4]
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range hP'idem fun j ↦
    hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hBP : B * P = 0 := by
    ext i j
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : B *ᵥ P.col j = 0 := hcol
    simpa [← col_mul_eq_mulVec_col] using congrFun h1 i
  have hBQ : B * Q = B := by simp [Q, mul_sub, hBP]
  have hU'_le : U' ≤ LinearMap.range (rectTwoSidedMul Q P) := by
    rintro _ ⟨Z, ⟨⟨Z', hZ'W⟩, hQZ'Q, rfl⟩, rfl⟩
    refine ⟨Z', ?_⟩
    change Q * Z' * P = Q * Z'
    have h1 : Q * Z' * (1 - P) = 0 := hQZ'Q
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have hBU'_le : U'.map (LinearMap.mulLeft ℂ B) ≤ LinearMap.range (rectTwoSidedMul P' P) := by
    rintro _ ⟨M, hMU', rfl⟩
    obtain ⟨C, hC⟩ := hU'_le hMU'
    refine ⟨B * M, ?_⟩
    change P' * (B * M) * P = B * M
    rw [← mul_assoc P' B, hP'B, mul_assoc,
      show M * P = M by rw [← hC]; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]]
  have hBU'_inj : Function.Injective ((LinearMap.mulLeft ℂ B).domRestrict U') :=
    (injective_iff_map_eq_zero _).mpr fun ⟨M, hMU'⟩ hBM ↦ Subtype.ext <| by
      obtain ⟨C, hC⟩ := hU'_le hMU'
      have hQM : Q * M = M := by
        rw [← hC]; change Q * (Q * C * P) = Q * C * P
        rw [← mul_assoc, ← mul_assoc, show Q * Q = Q by simp [Q, mul_sub, sub_mul, hPidem]]
      have hPM : P * M = M := proj_mul_eq_self_of_col_mem_range hPidem fun j ↦ by
        rw [hPrange]; change B *ᵥ M.col j = 0
        rw [← col_mul_eq_mulVec_col, show B * M = 0 from hBM]; rfl
      calc M = (1 - P) * M := hQM.symm
        _ = 0 := by rw [sub_mul, one_mul, hPM, sub_self]
  set S₁₁ : Submodule ℂ Mat8 := (wordSpan K 1).map (rectTwoSidedMul P' P)
  set BU' : Submodule ℂ Mat8 := U'.map (LinearMap.mulLeft ℂ B)
  have hBU'_dim : Module.finrank ℂ BU' = Module.finrank ℂ U' := by
    rw [show BU' = LinearMap.range ((LinearMap.mulLeft ℂ B).domRestrict U') by ext X; simp [BU'],
      LinearMap.finrank_range_of_inj hBU'_inj]
  have hdisj : S₁₁ ⊓ BU' = ⊥ := by
    rw [eq_bot_iff]; rintro X ⟨⟨A, hA, hXA⟩, ⟨M, hMU', hBM⟩⟩; rw [Submodule.mem_bot]
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    obtain ⟨Z, ⟨⟨Z', hZ'W⟩, hQZ'Q, rfl⟩, hMZ'⟩ := hMU'
    have hQZ' : Q * Z' * P = Q * Z' := by
      have h1 : Q * Z' * (1 - P) = 0 := hQZ'Q
      rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
    have hPBM : P * (Aᴴ * (P' * (B * M))) = P * (Aᴴ * (B * Z')) := by
      rw [← mul_assoc P' B M, hP'B, ← hMZ']
      change P * (Aᴴ * (B * (Q * Z'))) = P * (Aᴴ * (B * Z'))
      rw [← mul_assoc B Q Z', hBQ]
    have htr : (Xᴴ * X).trace = (Aᴴ * B * Z').trace := by
      calc (Xᴴ * X).trace = ((P' * A * P)ᴴ * (B * M)).trace :=
            congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg conjTranspose hXA.symm) hBM.symm)
        _ = (P * Aᴴ * P' * (B * M)).trace := by simp [conjTranspose_mul, hPh, hP'h, mul_assoc]
        _ = (P * (Aᴴ * (P' * (B * M)))).trace := by simp only [mul_assoc]
        _ = (P * (Aᴴ * (B * Z'))).trace := by rw [hPBM]
        _ = (Aᴴ * (B * (Z' * P))).trace := by rw [trace_mul_comm P, mul_assoc, mul_assoc]
        _ = (Aᴴ * (B * (Q * Z' * P))).trace := by
            rw [mul_assoc Q Z' P, ← mul_assoc B Q (Z' * P), hBQ]
        _ = (Aᴴ * (B * (Q * Z'))).trace := by rw [hQZ']
        _ = (Aᴴ * B * Z').trace := by rw [← mul_assoc B Q, hBQ, mul_assoc]
    rw [htr]
    exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ'W (Aᴴ * B)
      (conjTranspose_mul_mem_confusabilitySpan K hA hB)
  have hAmb : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul P' P)) = 16 := by
    have h := finrank_map_add_finrank_inf_range_eq (⊥ : Submodule ℂ Mat8) P' P
    have horthBot : (Matrix.traceBilinForm (Fin 8)).orthogonal (⊥ : Submodule ℂ Mat8) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun X hX ↦ by
        rw [(Submodule.mem_bot ℂ).mp hX, map_zero, LinearMap.zero_apply]
    dsimp only at h
    rw [Submodule.map_bot, finrank_bot, zero_add, horthBot, top_inf_eq, hPh,
      mulLeft_comp_mulRight_eq_rectTwoSidedMul P' P, hP'4, hP4] at h
    exact h
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq S₁₁ BU'
  rw [hdisj, finrank_bot, add_zero] at hgr
  have hle := Submodule.finrank_mono
    (sup_le (show S₁₁ ≤ LinearMap.range (rectTwoSidedMul P' P) from
      fun _ ⟨A, _, hEq⟩ ↦ ⟨A, hEq⟩) hBU'_le)
  omega

/-- Compressing a supported matrix to a basis spanning the projection range preserves rank. -/
theorem rank_basis_compression_of_proj_supported {Q Y : Mat8} {VQ : Mat84}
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

/-- **Universal \(D = 8\) two-shot compression and right-kernel lock (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` on \(M_8(\mathbb{C})\) (for all
\(\operatorname{krausRank}(K) \in \{15, 16\}\) and \(\dim_{\mathbb{C}} W \in \{32, 33\}\)),
every rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and
\(P'\) onto \(\operatorname{ran} B\) satisfies \(\operatorname{rank}(A P) \ge 3\) whenever
\(A P \neq 0\), \(3 \le \dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 4\),
\(\dim_{\mathbb{C}}(Q W Q) = 12\), \(\dim_{\mathbb{C}}(S(K) \cap Q M_8 Q) = 4\),
\(\dim_{\mathbb{C}} U' + \dim_{\mathbb{C}} K_B = \dim_{\mathbb{C}} W - 12\), and if
\(\dim_{\mathbb{C}} U' = 9\) then \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) with full
output span \(K_P^{\mathrm{right}} \cdot \operatorname{ran} Q = \mathbb{C}^8\). -/
theorem universal_projCompress_eq_twelve_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
    (∀ A ∈ wordSpan K 1, A * P ≠ 0 → 3 ≤ (A * P).rank) ∧
    (3 ≤ Module.finrank ℂ KP ∧ Module.finrank ℂ KP ≤ 4) ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 12 ∧
    Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul (1 - P) (1 - P)) :
        Submodule ℂ Mat8) = 4 ∧
    Module.finrank ℂ U' + Module.finrank ℂ KB = Module.finrank ℂ W - 12 ∧
    (Module.finrank ℂ U' = 9 →
      Module.finrank ℂ KP = 4 ∧
      Submodule.span ℂ {w : Fin 8 → ℂ |
        ∃ A ∈ KP, ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤) := by
  intro W W₀ U' KB KP
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    rw [← Matrix.finrank_range_mulVecLin, hPrange]
    omega
  have hP'4 : P'.rank = 4 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin, hB4]
  set Q : Mat8 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hW_ge32 : 32 ≤ Module.finrank ℂ W := by
    by_contra hlt
    have hadd := finrank_orthogonal_confusabilitySpan_add_finrank K
    change Module.finrank ℂ W + Module.finrank ℂ (confusabilitySpan K) = 64 at hadd
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit
  have hr_ge15 : 15 ≤ krausRank K := by
    have := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI; omega
  -- Universal lower bound dim K_B ≥ 11 ⇒ rank(A P) ≥ 3 ⇒ 3 ≤ dim KP ≤ 4
  have hKB_ge11 : 11 ≤ Module.finrank ℂ KB := by
    have hKP'_le4 := finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hP'h hP'idem hP'4
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'idem hP'range
    rw [hB4] at hident
    have hBW_le : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤
        Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) :=
      Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦
        ⟨hEq ▸ mul_mem_orth_conjKrausSpan K hB hZW, Z, hEq⟩
    have hrn := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
    change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
      Module.finrank ℂ W at hrn
    omega
  have hAP_ge3 : ∀ A ∈ wordSpan K 1, A * P ≠ 0 → 3 ≤ (A * P).rank := fun A hA hAPne ↦ by
    by_contra hlt
    have hpos := one_le_rank_of_ne_zero hAPne
    have hle := finrank_kerMulLeft_le_of_mulRight_rank K hPI hPidem hPrange hA
    change Module.finrank ℂ KB ≤ _ at hle; rw [hP4] at hle
    rcases (show (A * P).rank = 1 ∨ (A * P).rank = 2 by omega) with h1 | h2
    · rw [h1] at hle; omega
    · rw [h2] at hle; omega
  have hKP_le4 : Module.finrank ℂ KP ≤ 4 :=
    finrank_rightKernel_le_four_of_twoShot_eq_eight K hPI hbit hPh hPidem hP4
  have hKP_ge3 : 3 ≤ Module.finrank ℂ KP := by
    have hrn := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ P)
    have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) ≤ 12 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat8)) (B := P) (t := 2)
        (U := (wordSpan K 1).map (LinearMap.mulRight ℂ P))
        (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, by simp [rectTwoSidedMul]⟩)
        (by rintro _ ⟨A, hA, rfl⟩ hne
            change 2 < (A * P).rank; have := hAP_ge3 A hA hne; omega)
      rw [Matrix.rank_one, Fintype.card_fin, hP4] at h; omega
    change Module.finrank ℂ _ + Module.finrank ℂ KP = krausRank K at hrn; omega
  -- Strengthened (8, 4) dim K ≥ 3 Gram-span bound ⇒ dim(S(K) ∩ Q M₈ Q) = 4, dim(Q W Q) = 12
  have hKPrank : ∀ A ∈ KP, A ≠ 0 → A.rank = Q.rank := fun A hA hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hge4 : 4 ≤ A.rank := by
      by_contra h3
      exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
        (le_refl 8) K hPI hA.1 hAne (by omega) hbit
    have hle4 : A.rank ≤ 4 := (hAQ ▸ rank_mul_le_right A Q).trans_eq hQ4
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin)
    ((Matrix.finrank_range_mulVecLin _).trans hQ4)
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
  have hKrect_dim : 3 ≤ Module.finrank ℂ Krect := by
    rw [show Krect = LinearMap.range (rVQ.domRestrict KP) by ext M; simp [Krect],
      LinearMap.finrank_range_of_inj hrVQ_inj]; exact hKP_ge3
  have hKrect_rank : ∀ A ∈ Krect, A ≠ 0 → A.rank = 4 := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rVQ, h0])
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2 (hKPrank A hA hAne) bQ
  set S_Q : Submodule ℂ Mat8 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
  set T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C}
  have hT_le : T ≤ S_Q.map (rectTwoSidedMul VQᴴ VQ) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨C, hC, rfl⟩, rfl⟩
    have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
    have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
    have hQAh : Q * Aᴴ = Aᴴ := by simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hAQ
    refine ⟨Aᴴ * C, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hC.1, Aᴴ * C, by
      change Q * (Aᴴ * C) * Q = Aᴴ * C; rw [← mul_assoc, hQAh, mul_assoc, hCQ]⟩, ?_⟩
    change VQᴴ * (Aᴴ * C) * VQ = (A * VQ)ᴴ * (C * VQ); simp [conjTranspose_mul, Matrix.mul_assoc]
  have hS2 := two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight K hPI hbit
  have hTno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank := fun X hXT hXne ↦ by
    obtain ⟨Y, ⟨hYS, Z, hZY⟩, rfl⟩ := hT_le hXT
    have hQYQ : Q * Y * Q = Y := by
      have h1 : Q * Z * Q = Y := hZY
      rw [← h1, ← Matrix.mul_assoc Q (Q * Z), ← Matrix.mul_assoc Q Q, hQidem, Matrix.mul_assoc,
        hQidem]
    have hYne : Y ≠ 0 := fun h0 ↦ hXne (by simp [rectTwoSidedMul, h0])
    have hY_ge3 : 3 ≤ Y.rank := hS2 Y hYS hYne
    change 3 ≤ (VQᴴ * Y * VQ).rank
    rw [rank_basis_compression_of_proj_supported hQidem hVQ_ran hQYQ]
    exact hY_ge3
  have hT_ge4 : 4 ≤ Module.finrank ℂ T :=
    four_le_finrank_gramSpan_of_three_le_finrank_of_eq_eight_four hKrect_dim hKrect_rank hTno2
  have hSQ_ge4 : 4 ≤ Module.finrank ℂ S_Q :=
    hT_ge4.trans ((Submodule.finrank_mono hT_le).trans (Submodule.finrank_map_le _ _))
  have hQ_ge12 : 12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) := by
    have h := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS2 hQh
    change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - 2) ^ 2 at h
    rw [hQ4] at h; omega
  have hsum := finrank_map_add_finrank_inf_range_eq W Q Q; dsimp only at hsum
  have horthW : (Matrix.traceBilinForm (Fin 8)).orthogonal W = confusabilitySpan K :=
    LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
      (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h)
      (confusabilitySpan K)
  rw [hQh, horthW, mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q, hQ4] at hsum
  change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ S_Q = 4 * 4 at hsum
  have hQ12 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 12 := by omega
  have hSQ4 : Module.finrank ℂ S_Q = 4 := by omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  refine ⟨hAP_ge3, ⟨hKP_ge3, hKP_le4⟩, hQ12, hSQ4, by omega, fun hU'9 ↦ ?_⟩
  -- When dim U' = 9: dim S₁₁ ≤ 7 and dim A₂₁ ≤ 4 force dim KP = 4 and full span
  have hle16 := finrank_s11_add_uprime_le_sixteen_of_eq_eight K hB hB4 hPh hPidem hPrange
    hP'h hP'idem hP'range
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) +
    Module.finrank ℂ U' ≤ 16 at hle16
  set S₀ : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (rectTwoSidedMul P' P)
  have hrnS₀ := finrank_map_add_inf_ker (wordSpan K 1) (rectTwoSidedMul P' P)
  change Module.finrank ℂ ((wordSpan K 1).map (rectTwoSidedMul P' P)) +
    Module.finrank ℂ S₀ = krausRank K at hrnS₀
  set Q' : Mat8 := 1 - P'
  have hQ'4 : Q'.rank = 4 := by rw [rank_one_sub_idem hP'idem, hP'4]
  have hA₂₁_le4 : Module.finrank ℂ (S₀.map (rectTwoSidedMul Q' P)) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q') (B := P) (t := 2)
      (U := S₀.map (rectTwoSidedMul Q' P))
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by
        rintro _ ⟨A, hA, rfl⟩ hne
        have hEq : Q' * A * P = A * P := by
          simp [Q', sub_mul, show P' * A * P = 0 from hA.2]
        change 2 < (Q' * A * P).rank
        rw [hEq]; have := hAP_ge3 A hA.1 (hEq ▸ hne); omega)
    rw [hQ'4, hP4] at h; omega
  have hker₂₁ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul Q' P) : Submodule ℂ Mat8) = KP := by
    ext A; simp only [Submodule.mem_inf, LinearMap.mem_ker, rectTwoSidedMul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulRight_apply, S₀, KP]; constructor
    · rintro ⟨⟨hA, hP'AP⟩, hQ'AP⟩; refine ⟨hA, ?_⟩
      calc A * P = P' * A * P + Q' * A * P := by simp [Q', sub_mul]
        _ = 0 := by rw [hP'AP, hQ'AP, add_zero]
    · rintro ⟨hA, hAP⟩; exact ⟨⟨hA, by rw [mul_assoc, hAP, mul_zero]⟩,
        by rw [mul_assoc, hAP, mul_zero]⟩
  have hrn₂₁ := finrank_map_add_inf_ker S₀ (rectTwoSidedMul Q' P)
  rw [hker₂₁] at hrn₂₁
  have hKP4 : Module.finrank ℂ KP = 4 := by omega
  refine ⟨hKP4, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [Module.finrank_pi, Fintype.card_fin]
  set E := Submodule.span ℂ {w : Fin 8 → ℂ |
    ∃ A ∈ KP, ∃ v ∈ LinearMap.range Q.mulVecLin, w = A *ᵥ v}
  have hEle8 : Module.finrank ℂ E ≤ 8 := by
    have := Submodule.finrank_le E; rwa [Module.finrank_pi, Fintype.card_fin] at this
  by_contra hne
  have hElt : Module.finrank ℂ E < 2 * Module.finrank ℂ KP := by omega
  have hq9 := finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem
    (fun A hA hAP hAne ↦ hKPrank A ⟨hA, hAP⟩ hAne) hElt
  rw [hQ4] at hq9
  change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) ≤ (4 - 1) ^ 2 at hq9
  omega

/-! ### Universal \(D = 8\) two-shot closure for \(\dim K_P^{\mathrm{right}} \le 2\) -/

/-- **Universal \(D = 8\) two-shot closure for \(\dim K_P^{\mathrm{right}} \le 2\) (without
trace preservation).** If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\) and
\(B \in S_1(K)\) has rank \(4\) with orthogonal projection \(P\) onto \(\ker B\) satisfying
\(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \le 2\), then \(E_K\) transmits no two-shot
zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hKP3 := (universal_projCompress_eq_twelve_of_twoShot_eq_eight K hPI hbit
    hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.1.1
  omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_rightKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {B P : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker (B.mulVecLin))
    (hKP2 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two
    (block K n) hPI hB hB4 hPh hPidem hPrange hKP2

end Kraus

end
