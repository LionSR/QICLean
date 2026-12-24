/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityGramThreeDim
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import QICLean.Kraus.Wielandt.ConfusabilityFullRankForcing
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilityOutputSupportCompression
import QICLean.Kraus.Wielandt.ConfusabilityRightProjectionRigidity
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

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
   (`Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two`):**
   removes the \(\dim_{\mathbb{C}} W \ge 33\) restriction from the
   \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \le 2\) obstruction at \(D = 8\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_rank_three_bilinear_orth_of_finrank_ge_thirteen`
* `Kraus.universal_projCompress_eq_twelve_of_twoShot_eq_eight`
* `Kraus.not_hasKShotZeroErrorBit_two_of_eq_eight_of_rightKernel_le_two`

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
  have hQ'PE : Q' * PE = PE := (mul_eq_self_iff_of_range_eq hPErange Q').2 hQ'M₀
  have hPEQ' : PE * Q' = PE := by
    simpa [conjTranspose_mul, hPEh, hQ'h] using congrArg conjTranspose hQ'PE
  have hQPF : Q * PF = PF := (mul_eq_self_iff_of_range_eq hPFrange Q).2 hQM₀h
  have hPFQ : PF * Q = PF := by
    simpa [conjTranspose_mul, hPFh, hQh] using congrArg conjTranspose hQPF
  have hPFM₀h : PF * M₀ᴴ = M₀ᴴ := proj_mul_eq_self_of_range_eq hPFidem hPFrange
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
    have hPEX : PE * X = 0 := (ker_mulLeft_conjTranspose_eq_of_range_eq hPEh hPErange).le hX.2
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
      smul_mem' := fun c W hW ↦ by
        change (c • W)ᴴ ∈ BPF; rw [conjTranspose_smul]; exact BPF.smul_mem (star c) hW }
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
    let W₀ := W ⊓ LinearMap.ker (rectTwoSidedMul (1 - P) (1 - P))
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
  have hP4 : P.rank = 4 := by have := rank_add_rank_of_range_eq_ker hPrange; omega
  have hP'4 : P'.rank = 4 := (rank_eq_of_range_eq hP'range).trans hB4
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
    have hident := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'range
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
    have h := finrank_le_finrank_inf_ker_mulRight_add (P := P) (t := 2) (wordSpan K 1) hAP_ge3
    rw [hP4] at h
    change krausRank K ≤ Module.finrank ℂ KP + _ at h
    omega
  -- Strengthened (8, 4) dim K ≥ 3 Gram-span bound ⇒ dim(S(K) ∩ Q M₈ Q) = 4, dim(Q W Q) = 12
  have hS2 := two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight K hPI hbit
  obtain ⟨VQ, -, hdim, hrank, hT_le, hTno2⟩ := exists_basisColMatrix_rightKernel K hPh hPidem hQ4
    (fun A hA _ hAne ↦
      four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit A hA hAne) hS2
  set S_Q : Submodule ℂ Mat8 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
  have hSQ_ge4 : 4 ≤ Module.finrank ℂ S_Q :=
    (four_le_finrank_gramSpan_of_three_le_finrank (by simp) (.inr ⟨rfl, hTno2⟩)
      (hKP_ge3.trans_eq hdim.symm) hrank).trans
        ((Submodule.finrank_mono hT_le).trans (Submodule.finrank_map_le _ _))
  have hQ_ge12 : 12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) := by
    have h := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS2 hQh
    change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - 2) ^ 2 at h
    rw [hQ4] at h; omega
  have hsum : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ S_Q = Q.rank ^ 2 :=
    finrank_projCompress_add_finrank_confusabilitySpan_inf K hQh
  rw [hQ4] at hsum
  have hQ12 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 12 := by omega
  have hSQ4 : Module.finrank ℂ S_Q = 4 := by omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  refine ⟨hAP_ge3, ⟨hKP_ge3, hKP_le4⟩, hQ12, hSQ4, by omega, fun hU'9 ↦ ?_⟩
  -- When dim U' = 9: dim S₁₁ ≤ 7 and dim A₂₁ ≤ 4 force dim KP = 4 and full span
  obtain ⟨-, -, -, -, hle16⟩ := rangeCompress_orthogonal_offDiagonal K hB hPh hPidem hPrange
    hP'h hP'idem hP'range
  rw [hB4] at hle16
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
  have hker₂₁ : (S₀ ⊓ LinearMap.ker (rectTwoSidedMul Q' P) : Submodule ℂ Mat8) = KP :=
    inf_ker_rectTwoSidedMul_compl_left _ _ _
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
    (fun A hA _ hAne ↦ hQ4.trans_le
      (four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit A hA hAne)) hElt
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

end Kraus

end
