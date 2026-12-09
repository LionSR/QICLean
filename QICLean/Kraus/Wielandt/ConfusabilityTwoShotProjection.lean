/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityOutputSupportCompression
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag

/-!
# Two-shot codimension-31 upgrades (\(D \le 15\) and general \(D\)) and \(D = 8\) projection locks

Develops **Engine H** (without trace preservation) for a positivity-improving Kraus family \(K\):
1. \(\dim_{\mathbb{C}} W_P \le 24\) (rank-\(7\)) and two-shot codimension-\(31\) closure for
   \(D \le 15\) and arbitrary \(D\) when \(S_1(K)\) avoids rank \(\le D - 7\).
2. At \(D = 8\) two-shot: \(31 \le \dim W_X, \dim W_Y \le 33\), \(\operatorname{rank}(P' C) \ge 3\)
   when \(K_{P'} \neq \{0\}\), \(r - 12 \le \dim K_{P'}\), the \(r \ge 16\) lock
   \(\dim K_{P'} = \dim K_{1 - P'} = 4\), closures for \(1 \le \dim K_{Q'} \le 2\) (all \(r\)) and
   \(\le 3\) (\(r \ge 16\)), and \(\dim(R_F W_X Q_F) \le 12\) when \(\dim K_F \ge 4\).

**Scope restriction (general dimension \(D \ge 6\)):** upgrades two-shot codimension-\(31\)
vanishing and locks \(D = 8\) projections; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ

/-! ### Two-shot support and kernel preliminaries -/

private lemma one_le_rank_of_ne_zero_tp {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot := Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin M).trans (by omega))
  exact hM <| Matrix.ext fun a j ↦ by
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    simpa [mulVec_single_one] using congrFun hz a

private lemma rank_one_sub_idem_tp {P : Mat} (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  simp only [← Matrix.finrank_range_mulVecLin]
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

private lemma finrank_orth_add_confSpan_tp {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have h2 : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have h3 := Submodule.finrank_le (confusabilitySpan K); omega

private lemma finrank_eq_of_conjLinearEquiv_tp {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (e : E ≃ₗ⋆[ℂ] F) : Module.finrank ℂ E = Module.finrank ℂ F := by
  let eR : E ≃ₗ[ℝ] F :=
    { toAddHom := e.toAddEquiv.toAddHom, invFun := e.invFun, left_inv := e.left_inv,
      right_inv := e.right_inv, map_smul' := fun r x ↦ by
        change e ((r : ℂ) • x) = (r : ℂ) • e x; rw [e.map_smulₛₗ]; simp }
  have h1 := Module.finrank_mul_finrank ℝ ℂ E; have h2 := Module.finrank_mul_finrank ℝ ℂ F
  have h3 := eR.finrank_eq; rw [Complex.finrank_real_complex] at h1 h2; omega

private def conjSubmodule_tp (S : Submodule ℂ Mat) : Submodule ℂ Mat where
  carrier := {N | Nᴴ ∈ S}; zero_mem' := by simp
  add_mem' h1 h2 := by change (_ + _)ᴴ ∈ S; rw [conjTranspose_add]; exact S.add_mem h1 h2
  smul_mem' _ _ h := by change (_ • _)ᴴ ∈ S; rw [conjTranspose_smul]; exact S.smul_mem _ h

private lemma finrank_conjSubmodule_tp (S : Submodule ℂ Mat) :
    Module.finrank ℂ (conjSubmodule_tp S) = Module.finrank ℂ S :=
  finrank_eq_of_conjLinearEquiv_tp
    { toFun := fun x ↦ ⟨x.valᴴ, x.property⟩
      invFun := fun y ↦ ⟨y.valᴴ, by
        change y.valᴴᴴ ∈ S; rw [conjTranspose_conjTranspose]; exact y.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (conjTranspose_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [conjTranspose_smul])
      left_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _)
      right_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _) }

private lemma finrank_map_add_inf_ker_tp (S : Submodule ℂ Mat) (f : Mat →ₗ[ℂ] Mat) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ Mat) =
      Module.finrank ℂ S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext M; simp,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule ℂ Mat) by ext M; simp [and_comm]] at hrn

private lemma finrank_map_of_inj_tp {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (f : E →ₗ[ℂ] F) (hf : Function.Injective f) (S : Submodule ℂ E) :
    Module.finrank ℂ (S.map f) = Module.finrank ℂ S := by
  rw [show S.map f = LinearMap.range (f.domRestrict S) by ext y; simp [Submodule.mem_map],
    LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext (hf h))]

private lemma proj_mul_eq_self_of_col_mem_range_tp {P Z : Mat} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

private lemma rank_mul_eq_of_range_eq_tp {B P X : Mat}
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.range X.mulVecLin) :
    (B * X).rank = (B * P).rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  exact congrArg (fun S : Submodule ℂ (Fin D → ℂ) ↦ Module.finrank ℂ S) <| by
    ext y; constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ : X *ᵥ v ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ ⟨v, rfl⟩
      exact ⟨w, by simp [mulVec_mulVec, show P *ᵥ w = X *ᵥ v from hw]⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ : P *ᵥ v ∈ LinearMap.range X.mulVecLin := hPrange ▸ ⟨v, rfl⟩
      exact ⟨w, by simp [mulVec_mulVec, show X *ᵥ w = P *ᵥ v from hw]⟩

private lemma exists_reshaped_twoShot_ortho_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  have hne : ∀ f : (Fin 2 → Fin D) → ℂ, f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]; exact congrFun (congrFun h0 _) _
  exact ⟨Matrix.of fun c d ↦ ψ ![c, d], Matrix.of fun a b ↦ φ ![a, b], hne ψ hψ, hne φ hφ,
    fun A hA B hB ↦ (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] fun j ↦ by
      fin_cases j <;> simpa)⟩

private lemma hasKShotZeroErrorBit_two_of_ortho_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat) {X Y : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    HasKShotZeroErrorBit 2 (mapLM K) := by
  rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
  refine ⟨fun x ↦ Y (x 0) (x 1), fun x ↦ X (x 0) (x 1),
    fun h0 ↦ hYne (by ext a b; exact congrFun h0 ![a, b]),
    fun h0 ↦ hXne (by ext a b; exact congrFun h0 ![a, b]), fun M hM ↦ ?_⟩
  rw [show M = ![M 0, M 1] by ext j; fin_cases j <;> rfl]
  exact (twoShot_trace_eq (fun x ↦ Y (x 0) (x 1)) (fun x ↦ X (x 0) (x 1)) (M 0) (M 1)).symm.trans
    (horth (M 0) (hM 0) (M 1) (hM 1))

private lemma twoShot_ortho_swap_tp {ι : Type*} (K : ι → Mat) {X Y : Mat}
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Xᴴ * A * Y * Bᵀ).trace = 0 := by
  intro A hA B hB
  have h0 := horth Aᴴ (conjTranspose_mem_confusabilitySpan K hA)
    Bᴴ (conjTranspose_mem_confusabilitySpan K hB)
  have hBt : ((Bᴴ)ᵀ)ᴴ = Bᵀ := by ext a b; simp
  rw [show (Xᴴ * A * Y * Bᵀ).trace = star ((Yᴴ * Aᴴ * X * (Bᴴ)ᵀ).trace) by
    rw [← trace_conjTranspose, trace_mul_comm (Xᴴ * A * Y) Bᵀ]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hBt, mul_assoc], h0, star_zero]

private lemma twoShot_dim_sum_slices_tp {ι : Type*} (K : ι → Mat) {X Y : Mat}
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    X.rank * Y.rank ≤
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) +
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) := by
  intro W; set S := confusabilitySpan K
  let Φ := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  have hsum := finrank_map_add_finrank_inf_range_eq S X Y; dsimp only at hsum
  let transEquiv := Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hW₁_le : (S.map Φ).map transEquiv.toLinearMap ≤
      (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩; refine ⟨?_, Aᵀ, ?_⟩
    · change (Φ A)ᵀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S
      rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB; rw [Matrix.traceBilinForm_apply]
      rw [show (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace by
        rw [← trace_transpose, transpose_mul, transpose_transpose]]
      change (Yᴴ * (A * X) * Bᵀ).trace = 0; rw [← mul_assoc Yᴴ A X]; exact horth A hA B hB
    · change Xᵀ * Aᵀ * (Yᵀ)ᴴ = (Yᴴ * (A * X))ᵀ
      rw [show (Yᵀ)ᴴ = (Yᴴ)ᵀ by ext a b; simp, ← transpose_mul, ← transpose_mul]
  have hW₁_fin := (LinearEquiv.finrank_map_eq transEquiv (S.map Φ)).symm.trans_le
    (Submodule.finrank_mono hW₁_le)
  rw [mulLeft_comp_mulRight_eq_rectTwoSidedMul X Yᴴ] at hsum
  change Module.finrank ℂ (S.map Φ) +
    Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
    X.rank * Y.rank at hsum; omega

private lemma mem_orth_twoCopyOutputSupport_iff_tp {ι : Type*} (K : ι → Mat) (X M : Mat) :
    M ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K X) ↔
      ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1, (M * (A * X * Bᵀ)).trace = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; constructor
  · intro h A hA B hB; rw [trace_mul_comm]
    exact h (A * X * Bᵀ) (Submodule.subset_span ⟨A, hA, B, hB, rfl⟩)
  · intro h N hN; induction hN using Submodule.span_induction with
    | mem _ hx => obtain ⟨A, hA, B, hB, rfl⟩ := hx
                  rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h A hA B hB
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul _ _ _ hx => rw [LinearMap.map_smul, LinearMap.smul_apply, hx, smul_zero]

private def mulVecEquiv_of_rank_eq_dim_tp {X : Mat} (hXD : X.rank = D) :
    (Fin D → ℂ) ≃ₗ[ℂ] (Fin D → ℂ) :=
  LinearEquiv.ofBijective X.mulVecLin
    ⟨by rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
        have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn; omega,
     LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
       rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin]; exact hXD))⟩

private lemma mulVec_eq_zero_of_rank_eq_dim_tp {X : Mat} (hXD : X.rank = D) {v : Fin D → ℂ}
    (hv : X *ᵥ v = 0) : v = 0 :=
  (mulVecEquiv_of_rank_eq_dim_tp hXD).injective (by change X *ᵥ v = X *ᵥ 0; rw [hv, mulVec_zero])

private lemma mul_eq_zero_of_left_rank_eq_dim_tp {X M : Mat} (hXD : X.rank = D)
    (hXM : X * M = 0) : M = 0 :=
  Matrix.ext fun i j ↦ congrFun (mulVec_eq_zero_of_rank_eq_dim_tp hXD (v := M.col j) (by
    rw [← col_mul_eq_mulVec_col, hXM]; rfl)) i

private lemma rank_mul_of_left_rank_eq_dim_tp {X M : Mat} (hXD : X.rank = D) :
    (X * M).rank = M.rank := by
  let eX := mulVecEquiv_of_rank_eq_dim_tp hXD
  have hran : LinearMap.range (X * M).mulVecLin =
      (LinearMap.range M.mulVecLin).map eX.toLinearMap := by
    ext y; exact ⟨by rintro ⟨v, rfl⟩; exact ⟨M *ᵥ v, ⟨v, rfl⟩, by
        change X *ᵥ (M *ᵥ v) = (X * M) *ᵥ v; rw [mulVec_mulVec]⟩,
      by rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, by
        change (X * M) *ᵥ v = X *ᵥ (M *ᵥ v); rw [mulVec_mulVec]⟩⟩
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hran,
    LinearEquiv.finrank_map_eq]

private lemma inj_on_range_of_mul_proj_zero_rank_tp {P A : Mat}
    (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  set Q : Mat := 1 - P; have hAQ : A * Q = A := by simp [Q, mul_sub, hAP]
  let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, mulVec_mulVec, hAQ]⟩⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
  have hker_bot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
    simp only [Matrix.finrank_range_mulVecLin] at hgrn
    change A.rank + Module.finrank ℂ (LinearMap.ker g) = Q.rank at hgrn; omega)
  intro v hv hAv; have hm : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
  rw [hker_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm

private lemma star_mulVec_trans_tp (M : Mat) (u : Fin D → ℂ) :
    star (Mᵀ *ᵥ u) = Mᴴ *ᵥ star u := by
  funext i; simp [mulVec, dotProduct, conjTranspose_apply, transpose_apply]

private lemma compl_transpose_proj_props_tp {P : Mat8} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hP4 : P.rank = 4) :
    (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P ∧ (1 - P).rank = 4 ∧
      (1 - P)ᵀᴴ = (1 - P)ᵀ ∧ (1 - P)ᵀ * (1 - P)ᵀ = (1 - P)ᵀ ∧ (1 - P)ᵀ.rank = 4 := by
  have hQFh : (1 - P)ᴴ = 1 - P := by simp [hPh]
  have hQFidem : (1 - P) * (1 - P) = 1 - P := by simp [mul_sub, sub_mul, hPidem]
  have hQF4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem_tp hPidem, hP4]
  exact ⟨hQFh, hQFidem, hQF4,
    Matrix.ext fun i j ↦ by
      simpa only [conjTranspose_apply, transpose_apply] using congrFun (congrFun hQFh j) i,
    by rw [← transpose_mul, hQFidem], rank_transpose (1 - P) ▸ hQF4⟩

private lemma adj_inj_on_compl_range_tp {P A : Mat8} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hP4 : P.rank = 4) (hPA : P * A = 0) (hA4 : 4 ≤ A.rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, Aᴴ *ᵥ v = 0 → v = 0 :=
  inj_on_range_of_mul_proj_zero_rank_tp (by
    simpa only [conjTranspose_mul, hPh, conjTranspose_zero] using congrArg conjTranspose hPA) (by
    have hQA : (1 - P) * A = A := by simp [sub_mul, hPA]
    have := hQA ▸ rank_mul_le_left (1 - P) A
    rw [rank_conjTranspose]; rw [rank_one_sub_idem_tp hPidem, hP4] at this ⊢; omega)

private lemma finrank_sub_twoCopyOrth_le_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K)) (S : Submodule ℂ Mat8)
    {X P C : Mat8} (hX8 : X.rank = 8) (hSP : ∀ Z ∈ S, P * Z = Z) (hCP : C * P = C)
    (hS3 : ∀ Z ∈ S, Z ≠ 0 → 3 ≤ Z.rank)
    (horth : ∀ Z ∈ S, ∀ A ∈ wordSpan K 1, (Z * (A * X * C)).trace = 0) :
    Module.finrank ℂ S ≤ 7 * (C.rank - 1) + (P.rank - C.rank - 2) * 6 := by
  set Sh := conjSubmodule_tp S
  have hSh_fin : Module.finrank ℂ Sh = Module.finrank ℂ S := finrank_conjSubmodule_tp S
  have hrn := finrank_map_add_inf_ker_tp Sh (LinearMap.mulRight ℂ (X * C)ᴴ)
  have hran : Module.finrank ℂ (Sh.map (LinearMap.mulRight ℂ (X * C)ᴴ)) ≤ 7 * (C.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat8)) (B := (X * C)ᴴ)
      (t := 1) (U := Sh.map (LinearMap.mulRight ℂ (X * C)ᴴ))
      (by rintro _ ⟨N, _, rfl⟩; exact ⟨N, by change 1 * N * (X * C)ᴴ = N * (X * C)ᴴ; rw [one_mul]⟩)
      (by rintro _ ⟨N, hN, rfl⟩ hne; refine one_lt_rank_of_mem_orth_conjKrausSpan K hPI ?_ hne
          rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro M hM; rw [Matrix.traceBilinForm_apply]
          have hcyc : (M * (N * (X * C)ᴴ)).trace = star ((Nᴴ * (Mᴴ * X * C)).trace) := by
            symm; rw [← trace_conjTranspose, conjTranspose_mul, mul_assoc Mᴴ X C, conjTranspose_mul,
              conjTranspose_conjTranspose, conjTranspose_conjTranspose, mul_assoc (X * C)ᴴ M N,
              trace_mul_comm (X * C)ᴴ (M * N), mul_assoc]
          change (M * (N * (X * C)ᴴ)).trace = 0
          rw [hcyc, horth Nᴴ hN Mᴴ ((mem_conjKrausSpan_iff K M).mp hM), star_zero])
    rwa [Matrix.rank_one, Fintype.card_fin, rank_conjTranspose,
      rank_mul_of_left_rank_eq_dim_tp hX8] at h
  let rC := C.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
  have hrCrn := LinearMap.finrank_range_add_finrank_ker rC
  have hrCran : LinearMap.range rC = LinearMap.range C.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by simp [rC, mulVec_mulVec, hCP]⟩⟩
  let E := (LinearMap.ker rC).map (LinearMap.range P.mulVecLin).subtype
  have hEfin : Module.finrank ℂ E = P.rank - C.rank := by
    rw [Submodule.finrank_map_subtype_eq]; rw [hrCran] at hrCrn
    simp only [Matrix.finrank_range_mulVecLin] at hrCrn
    change C.rank + Module.finrank ℂ (LinearMap.ker rC) = P.rank at hrCrn; omega
  obtain ⟨PE, _, hPEidem, hPErank, hPErange⟩ := exists_orthProj_onto_submodule E
  set Khh := conjSubmodule_tp (Sh ⊓ LinearMap.ker (LinearMap.mulRight ℂ (X * C)ᴴ))
  have hKhh_fin : Module.finrank ℂ Khh =
      Module.finrank ℂ (Sh ⊓ LinearMap.ker (LinearMap.mulRight ℂ (X * C)ᴴ) : Submodule ℂ Mat8) :=
    finrank_conjSubmodule_tp _
  have hhker : Module.finrank ℂ Khh ≤ (P.rank - C.rank - 2) * 6 := by
    have hb := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PE) (B := (1 : Mat8)) (t := 2)
      (U := Khh)
      (by rintro M ⟨hMS, hNC⟩; refine ⟨M, ?_⟩; change PE * M * 1 = M; rw [mul_one]
          have hMS' : M ∈ S := by simpa [Sh, conjSubmodule_tp] using hMS
          have hCM := mul_eq_zero_of_left_rank_eq_dim_tp hX8 (by
            simpa [conjTranspose_mul, mul_assoc] using
              congrArg conjTranspose (show Mᴴ * (X * C)ᴴ = 0 from hNC))
          exact proj_mul_eq_self_of_col_mem_range_tp hPEidem fun j ↦ by
            rw [hPErange]; refine ⟨⟨M.col j, ⟨M.col j, by
              rw [mulVecLin_apply, ← col_mul_eq_mulVec_col, hSP M hMS']⟩⟩,
              by change C *ᵥ M.col j = 0; rw [← col_mul_eq_mulVec_col, hCM]; rfl, rfl⟩)
      (by rintro M ⟨hMS, _⟩ hne
          have := hS3 M (by simpa [Sh, conjSubmodule_tp] using hMS) hne; omega)
    rwa [hPErank, hEfin, Matrix.rank_one, Fintype.card_fin] at hb
  omega

/-! ### Two-shot codimension-31 upgrades (\(D \le 15\) and arbitrary \(D\)) -/

/-- **Rank-\(7\) slice ceiling for \(D \le 15\) (Engine H1, without trace preservation).** -/
theorem finrank_projSupportedSubmodule_le_twentyFour_of_le_fifteen_of_rank_eq_seven (hD : D ≤ 15)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat} (hP7 : P.rank = 7) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤ 24 := by
  have h7D : 7 ≤ D := hP7 ▸ rank_le_height P
  obtain ⟨B, hB, hBPne, hBPle⟩ := exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 5)
    (by omega) (by rw [hP7]; omega)
  have hBPpos := one_le_rank_of_ne_zero_tp hBPne
  have hle := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
  rw [hP7] at hle; omega

private lemma not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank7_sel {ι : Type*}
    [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31)
    (hsel : ∀ P : Mat, Pᴴ = P → P * P = P → P.rank = 7 →
      ∃ B ∈ wordSpan K 1, B * P ≠ 0 ∧ (B * P).rank ≤ 5) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  have hadd := finrank_orth_add_confSpan_tp K
  have hW31 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 31 := by omega
  have hcore : ∀ X Y : Mat, X ≠ 0 → Y ≠ 0 → X.rank ≤ Y.rank →
      (∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) →
      False := fun X Y hXne hYne hXY horth ↦ by
    obtain ⟨hX5, hY5⟩ := five_le_rank_of_twoShot_ortho K hPI hXne hYne horth
    obtain ⟨_, _, _, h48⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
    have hsum := twoShot_dim_sum_slices_tp K horth; dsimp only at hsum
    have h1le : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) ≤ 31 :=
      (Submodule.finrank_mono inf_le_left).trans hW31
    have h2le : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 31 :=
      (Submodule.finrank_mono inf_le_left).trans hW31
    have hXle7 : X.rank ≤ 7 := by by_contra h; nlinarith
    have hnot56 : ¬ X.rank ≤ 6 := fun hX6 ↦ by
      have hg1 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI Xᵀ Yᵀ
      have hg2 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI X Y
      dsimp only at hg1 hg2; rw [rank_transpose] at hg1
      have := Nat.pow_le_pow_left (show X.rank - 2 ≤ 4 by omega) 2; omega
    have hX7 : X.rank = 7 := by omega
    have hslice : ∀ A B : Mat, A.rank = 7 →
        (B.rank = 7 → Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal
          (confusabilitySpan K) ⊓ LinearMap.range (rectTwoSidedMul A Bᴴ) : Submodule ℂ Mat) ≤ 24) ∧
        2 * Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul A Bᴴ) : Submodule ℂ Mat) ≤ 55 := fun A B hA7 ↦ by
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.range A.mulVecLin)
      obtain ⟨C, hC, hCPne, hCPle⟩ :=
        hsel P hPh hPidem (hPrank.trans ((Matrix.finrank_range_mulVecLin _).trans hA7))
      have hCPpos := one_le_rank_of_ne_zero_tp hCPne
      refine ⟨fun hB7 ↦ ?_, ?_⟩
      · have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI A B hC
        rw [hA7, hB7, rank_mul_eq_of_range_eq_tp hPrange] at hle; omega
      · have hWP := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hC
        rw [hPrank.trans ((Matrix.finrank_range_mulVecLin _).trans hA7)] at hWP
        have hg := two_mul_finrank_inf_range_rectTwoSidedMul_le K A B hPh hPidem hPrange
        dsimp only at hg; omega
    have h1 := hslice Xᵀ Yᵀ (by rwa [rank_transpose]); have h2 := hslice X Y hX7
    by_cases hY7 : Y.rank = 7
    · have := h1.1 (by rwa [rank_transpose]); have := h2.1 hY7; rw [hX7, hY7] at hsum; omega
    · have := h1.2; have := h2.2; rw [hX7] at hsum; omega
  intro hbit; obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_tp K hbit
  rcases le_total X.rank Y.rank with hXY | hYX
  · exact hcore X Y hXne hYne hXY horth
  · exact hcore Y X hYne hXne hYX (twoShot_ortho_swap_tp K horth)

/-- **Two-shot codimension-\(31\) closure for \(D \le 15\) (Engine H1, without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_le_fifteen_of_codim_le_thirtyOne (hD : D ≤ 15)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) :=
  not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank7_sel K hPI hcodim fun P _ _ hP7 ↦
    exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 5)
      (by have : 7 ≤ D := hP7 ▸ rank_le_height P; omega) (by rw [hP7]; omega)

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_fifteen_of_codim_le_thirtyOne`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_fifteen_of_codim_le_thirtyOne (hD : D ≤ 15)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 31) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_fifteen_of_codim_le_thirtyOne hD (block K n) hPI hcodim

/-- **Arbitrary-\(D\) two-shot codimension-\(31\) closure avoiding rank \(\le D - 7\) (Engine H2,
without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank_gt_sub_seven
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno : ∀ A ∈ wordSpan K 1, A ≠ 0 → D - 7 < A.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) :=
  not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank7_sel K hPI hcodim
    fun P _ hPidem hP7 ↦ by
      have h7D : 7 ≤ D := hP7 ▸ rank_le_height P
      let g := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
      have hg_inj : Function.Injective g := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ hAP ↦ by
        apply Subtype.ext; dsimp only; by_contra hAne
        have hle : A.rank ≤ D - 7 :=
          (congrArg Matrix.rank (by simp [mul_sub, show A * P = 0 from hAP]) :
            A.rank = (A * (1 - P)).rank).trans_le
            ((rank_mul_le_right A (1 - P)).trans_eq (by rw [rank_one_sub_idem_tp hPidem, hP7]))
        have := hno A hA hAne; omega
      have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
      by_contra hall; push Not at hall
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := P) (t := 5)
        (U := LinearMap.range g)
        (by rintro _ ⟨⟨A, _⟩, rfl⟩; exact ⟨A, by simp [g, rectTwoSidedMul]⟩)
        (by rintro _ ⟨⟨A, hA⟩, rfl⟩ hne; exact hall A hA hne)
      rw [LinearMap.finrank_range_of_inj hg_inj, Matrix.rank_one, Fintype.card_fin, hP7] at h
      change krausRank K ≤ _ at h; omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank_gt_sub_seven`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_codim_le_thirtyOne_of_rank_gt_sub_seven
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hno : ∀ A ∈ wordSpan (block K n) 1, A ≠ 0 → D - 7 < A.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 31) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_codim_le_thirtyOne_of_rank_gt_sub_seven
    (block K n) hPI hno hcodim

/-! ### \(D = 8\) two-shot output-support bounds and left-projection rigidity -/

private lemma exists_rank_four_mem_wordSpan_one_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) : ∃ B ∈ wordSpan K 1, B.rank = 4 := by
  have hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K), Z.rank = 3 := by
    by_contra hall; push Not at hall
    exact not_hasKShotZeroErrorBit_two_of_rank_ge_four_of_le_ten (by omega) K (fun Z hZ hZne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ); have := hall Z hZ; omega) hbit
  obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
  obtain ⟨B, hB, hBne, _, hBle⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  have hgt3 : 4 ≤ B.rank := by
    by_contra h; exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hB hBne (by omega) hbit
  have hne5 : B.rank ≠ 5 := fun h5 ↦
    not_hasKShotZeroErrorBit_two_of_eq_eight_of_exists_rank_five K hPI hB h5 hbit
  exact ⟨B, hB, by omega⟩

private lemma finrank_orth_twoCopyOutputSupport_le_thirtyThree_tp {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat8} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ≤ 33 := by
  have hbit := hasKShotZeroErrorBit_two_of_ortho_tp K hXne hYne horth
  obtain ⟨hX8, _⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  obtain ⟨B, hB, hB4⟩ := exists_rank_four_mem_wordSpan_one_tp K hPI hbit
  have hWX3 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.2.1
  have h := finrank_sub_twoCopyOrth_le_tp K hPI
    ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X))
    (P := (1 : Mat8)) (C := Bᵀ) hX8 (fun _ _ ↦ one_mul _) (mul_one _) hWX3
    (fun Z hZ A hA ↦ (mem_orth_twoCopyOutputSupport_iff_tp K X Z).mp hZ A hA B hB)
  rw [Matrix.rank_one, Fintype.card_fin, rank_transpose, hB4] at h; exact h

/-- **Universal \(D = 8\) two-shot output-support dimension bounds (Engine H3, without trace
preservation).** -/
theorem finrank_orth_twoCopyOutputSupport_bounds_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat8} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0) :
    31 ≤ Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ∧
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ≤ 33 ∧
    31 ≤ Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K Y)) ∧
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K Y)) ≤
      33 := by
  have hX33 := finrank_orth_twoCopyOutputSupport_le_thirtyThree_tp K hPI hXne hYne horth
  have hY33 := finrank_orth_twoCopyOutputSupport_le_thirtyThree_tp K hPI hYne hXne
    (twoShot_ortho_swap_tp K horth)
  have h64 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.1
  omega

/-- **No-rank-\(\le 2\) left-projection theorem at \(D = 8\) two-shot (Engine H4, without trace
preservation).** -/
theorem two_lt_rank_mul_wordSpan_one_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K)) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {P' : Mat8} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'4 : P'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≠ ⊥)
    {C : Mat8} (hC : C ∈ wordSpan K 1) (hP'Cne : P' * C ≠ 0) : 2 < (P' * C).rank := by
  by_contra hle; have hP'Cpos := one_le_rank_of_ne_zero_tp hP'Cne
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_tp K hbit
  obtain ⟨hX8, _⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  have hWX31 :=
    (finrank_orth_twoCopyOutputSupport_bounds_of_twoShot_eq_eight K hPI hXne hYne horth).1
  have hWX3 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.2.1
  have hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h; exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hA hAne (by omega) hbit
  set QF : Mat8 := 1 - P'; set RF : Mat8 := QFᵀ; set PFt : Mat8 := P'ᵀ
  obtain ⟨hQFh, _, _, _, hRFidem, hRF4⟩ :
      QFᴴ = QF ∧ QF * QF = QF ∧ QF.rank = 4 ∧ RFᴴ = RF ∧ RF * RF = RF ∧ RF.rank = 4 :=
    compl_transpose_proj_props_tp hP'h hP'idem hP'4
  have hPFt4 : PFt.rank = 4 := rank_transpose P' ▸ hP'4
  have hRF_sub : 1 - RF = PFt := (eq_sub_of_add_eq' (show RF + PFt = 1 by simp [RF, PFt, QF])).symm
  obtain ⟨B₀, ⟨hB₀, hP'B₀⟩, hB₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hQFB₀ : QF * B₀ = B₀ := by simp [QF, sub_mul, show P' * B₀ = 0 from hP'B₀]
  have hB₀tRF : B₀ᵀ * RF = B₀ᵀ := by simpa only [transpose_mul, RF] using congrArg transpose hQFB₀
  have hB₀h_inj : ∀ v ∈ LinearMap.range QF.mulVecLin, B₀ᴴ *ᵥ v = 0 → v = 0 :=
    adj_inj_on_compl_range_tp hP'h hP'idem hP'4 hP'B₀ (hno3 B₀ hB₀ hB₀ne)
  set WX := (Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)
  have hgrn := finrank_map_add_inf_ker_tp WX (LinearMap.mulLeft ℂ RF)
  have hran_le : Module.finrank ℂ (WX.map (LinearMap.mulLeft ℂ RF)) ≤ 21 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := RF) (B := (1 : Mat8)) (t := 1)
      (U := WX.map (LinearMap.mulLeft ℂ RF))
      (by rintro _ ⟨M, _, rfl⟩; exact ⟨M, by simp [rectTwoSidedMul]⟩)
      (by rintro _ ⟨M, hMW, rfl⟩ hne; by_contra hle1
          have hpos : 1 ≤ (RF * M).rank := one_le_rank_of_ne_zero_tp hne
          change ¬ 1 < (RF * M).rank at hle1
          obtain ⟨u, w, hu, hw, hEq⟩ :=
            Matrix.exists_eq_vecMulVec_of_rank_eq_one (RF * M) (by omega)
          have huRF : RF *ᵥ u = u := by
            obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw; funext i
            have hent := congrFun (congrFun (show RF * vecMulVec u w = vecMulVec u w by
              rw [← hEq, ← mul_assoc, hRFidem]) i) j₀
            rw [mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
            exact mul_right_cancel₀ hj₀ hent
          have hB₀u : B₀ᵀ *ᵥ u ≠ 0 := fun h0 ↦ (star_ne_zero.mpr hu) <|
            hB₀h_inj (star u) ⟨star u, by
              rw [mulVecLin_apply, ← hQFh, ← star_mulVec_trans_tp QF u, huRF]⟩
              (by rw [← star_mulVec_trans_tp B₀ u, h0, star_zero])
          let z : Fin 8 → ℂ := X *ᵥ (B₀ᵀ *ᵥ u)
          have horth_i : ∀ i : ι, dotProduct (K i *ᵥ z) w = 0 := fun i ↦ by
            have htr0 := (mem_orth_twoCopyOutputSupport_iff_tp K X M).mp hMW (K i)
              (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) B₀ hB₀
            have hcyc : (M * (K i * X * B₀ᵀ)).trace = ((RF * M) * (K i * X * B₀ᵀ)).trace := by
              conv_lhs => rw [← hB₀tRF]
              rw [mul_assoc RF, trace_mul_comm RF]; simp only [mul_assoc]
            rw [hcyc, hEq, trace_mul_comm, mul_vecMulVec, trace_vecMulVec,
              ← mulVec_mulVec, ← mulVec_mulVec] at htr0; exact htr0
          have hspread : vectorSpreadSpan K z 1 = ⊤ :=
            (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
              (by simpa only [pow_one] using hPI) z
              (fun h0 ↦ hB₀u (mulVec_eq_zero_of_rank_eq_dim_tp hX8 h0))
          have hw0 : ∀ y ∈ vectorSpreadSpan K z 1, dotProduct y w = 0 := fun y hy ↦ by
            induction hy using Submodule.span_induction with
            | mem _ hx =>
                obtain ⟨σ, rfl⟩ := hx; simpa [evalWord, List.ofFn_succ] using horth_i (σ 0)
            | zero => simp
            | add _ _ _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
            | smul _ _ _ hx => rw [smul_dotProduct, hx, smul_zero]
          let eLp : EuclideanSpace ℂ (Fin 8) ≃ₗ[ℂ] (Fin 8 → ℂ) := WithLp.linearEquiv 2 ℂ (Fin 8 → ℂ)
          have hinner : inner ℂ (eLp.symm w) (eLp.symm w) = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            exact hw0 (star w) (hspread ▸ Submodule.mem_top)
          exact hw (by simpa [eLp] using congrArg eLp (inner_self_eq_zero.mp hinner)))
    rw [hRF4, Matrix.rank_one, Fintype.card_fin] at h; omega
  set Kg : Submodule ℂ Mat8 := WX ⊓ LinearMap.ker (LinearMap.mulLeft ℂ RF)
  have hKg_PFt : ∀ M ∈ Kg, PFt * M = M := fun M hM ↦ by
    rw [← hRF_sub, sub_mul, one_mul, show RF * M = 0 from hM.2, sub_zero]
  have hKg_le := finrank_sub_twoCopyOrth_le_tp K hPI Kg (P := PFt) (C := (P' * C)ᵀ) hX8 hKg_PFt
    (by rw [← transpose_mul, ← mul_assoc, hP'idem]) (fun Z hZ hne ↦ hWX3 Z hZ.1 hne)
    (fun Z hZ A hA ↦ by
      have hCM : (P' * C)ᵀ * Z = Cᵀ * Z := by rw [transpose_mul, mul_assoc, hKg_PFt Z hZ]
      rw [trace_mul_comm Z, mul_assoc (A * X), hCM, ← mul_assoc (A * X), trace_mul_comm]
      exact (mem_orth_twoCopyOutputSupport_iff_tp K X Z).mp hZ.1 A hA C hC)
  rw [hPFt4, rank_transpose] at hKg_le; omega

/-- **Left-kernel lower bound \(r - 12 \le \dim K_{P'}\) at \(D = 8\) two-shot (Engine H5,
without trace preservation).** -/
theorem sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K)) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {P' : Mat8} (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P') (hP'4 : P'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) ≠ ⊥) :
    krausRank K - 12 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
  have hrn := finrank_map_add_inf_ker_tp (wordSpan K 1) (LinearMap.mulLeft ℂ P')
  have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulLeft ℂ P')) ≤ 12 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P') (B := (1 : Mat8)) (t := 2)
      (U := (wordSpan K 1).map (LinearMap.mulLeft ℂ P'))
      (by rintro _ ⟨C, _, rfl⟩; exact ⟨C, by simp [rectTwoSidedMul]⟩)
      (by rintro _ ⟨C, hC, rfl⟩ hne; exact two_lt_rank_mul_wordSpan_one_of_twoShot_eq_eight
            K hPI hbit hP'h hP'idem hP'4 hKne hC hne)
    rw [hP'4, Matrix.rank_one, Fintype.card_fin] at h; omega
  change Module.finrank ℂ _ + _ = krausRank K at hrn; omega

/-- **Range/complement left-kernel lock at \(D = 8, r \ge 16\) two-shot (Engine H6, without trace
preservation).** -/
theorem finrank_rangeKernel_eq_four_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8)
        = 4 ∧
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) : Submodule ℂ Mat8) = 4 := by
  have hP'4 : P'.rank = 4 := by
    rw [← Matrix.finrank_range_mulVecLin, hP'range, Matrix.finrank_range_mulVecLin]; exact hB4
  obtain ⟨hQ'h, hQ'idem, hQ'4, _⟩ := compl_transpose_proj_props_tp hP'h hP'idem hP'4
  have hP'B : P' * B = B := proj_mul_eq_self_of_col_mem_range_tp hP'idem
    fun j ↦ hP'range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
  have hKQ'ne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) :
      Submodule ℂ Mat8) ≠ ⊥ := fun h0 ↦ (fun hB0 ↦ by rw [hB0, rank_zero] at hB4; omega)
    ((Submodule.mem_bot ℂ).mp (h0 ▸ show B ∈ wordSpan K 1 ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ (1 - P')) from ⟨hB, by simp [sub_mul, hP'B]⟩))
  have hKQ'_ge := sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight
    K hPI hbit hQ'h hQ'idem hQ'4 hKQ'ne
  have hKQ'_le := finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hQ'h hQ'idem hQ'4
  have hKP'_le := finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hP'h hP'idem hP'4
  have hker_eq : LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P') :=
    Submodule.ext fun A ↦ ⟨fun hBhA ↦ by
      change P' * A = 0; ext i j
      obtain ⟨v, hv⟩ : P'.col i ∈ LinearMap.range B.mulVecLin :=
        hP'range ▸ ⟨Pi.single i 1, by ext a; simp⟩
      have h1 : (P' * A) i j = dotProduct (star (P'.col i)) (A.col j) := by
        simp [Matrix.mul_apply, dotProduct, col_apply,
          fun k ↦ by simpa [conjTranspose_apply] using congrFun (congrFun hP'h.symm i) k]
      rw [h1, ← hv, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
        show Bᴴ *ᵥ A.col j = 0 by rw [← col_mul_eq_mulVec_col, show Bᴴ * A = 0 from hBhA]; rfl,
        dotProduct_zero]; rfl,
    fun hPA ↦ by
      have hBhP : Bᴴ * P' = Bᴴ := by
        simpa only [conjTranspose_mul, hP'h] using congrArg conjTranspose hP'B
      change Bᴴ * A = 0; rw [← hBhP, mul_assoc, show P' * A = 0 from hPA, mul_zero]⟩
  have hKP'_ge : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
    by_contra hlt
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_leftKernel_le_three
      K hPI hr hB hB4 (by rw [hker_eq]; omega) hbit
  omega

/-- **Unconditional \(D = 8\) two-shot closure for \(1 \le \dim K_{Q'} \le 2\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_pos_leftKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {Q' : Mat8} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≠ ⊥)
    (hK2 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have := sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight K hPI hbit hQ'h hQ'idem hQ'4 hKne
  have := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI; omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_eq_eight_of_pos_leftKernel_le_two`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_pos_leftKernel_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {Q' : Mat8} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hKne : (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') :
      Submodule ℂ Mat8) ≠ ⊥)
    (hK2 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_pos_leftKernel_le_two
    (block K n) hPI hQ'h hQ'idem hQ'4 hKne hK2

/-- **\(D = 8, r \ge 16\) two-shot closure for \(1 \le \dim K_{Q'} \le 3\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_pos_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K)
    {Q' : Mat8} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hKne : (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≠ ⊥)
    (hK3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have := sub_twelve_le_finrank_leftKernel_of_twoShot_eq_eight K hPI hbit hQ'h hQ'idem hQ'4 hKne
  omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_pos_leftKernel_le_three`. -/
theorem
    not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_sixteen_le_krausRank_of_pos_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 16 ≤ krausRank (block K n))
    {Q' : Mat8} (hQ'h : Q'ᴴ = Q') (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hKne : (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') :
      Submodule ℂ Mat8) ≠ ⊥)
    (hK3 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q') : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact
    not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_pos_leftKernel_le_three
      (block K n) hPI hr hQ'h hQ'idem hQ'4 hKne hK3

/-! ### Bilinear output-compression ceiling at \(\dim_{\mathbb{C}} K_F \ge 4\) -/

/-- **Bilinear output-compression ceiling at \(D = 8\) for \(\dim K_F \ge 4\) (Engine H7, without
trace preservation).** -/
theorem finrank_outputCompression_le_twelve_of_four_le_leftKernel {ι : Type*}
    (K : ι → Mat8) {X P : Mat8} (hX8 : X.rank = 8)
    (hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank)
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hKF4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ Mat8)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)).map
        (rectTwoSidedMul (1 - P)ᵀ (1 - P))) ≤ 12 := by
  by_contra hlt
  set QF : Mat8 := 1 - P; set RF : Mat8 := QFᵀ
  obtain ⟨hQFh, hQFidem, hQF4, hRFh, hRFidem, hRF4⟩ :
      QFᴴ = QF ∧ QF * QF = QF ∧ QF.rank = 4 ∧ RFᴴ = RF ∧ RF * RF = RF ∧ RF.rank = 4 :=
    compl_transpose_proj_props_tp hPh hPidem hP4
  set WX := (Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)
  set U := WX.map (rectTwoSidedMul RF QF); set R := LinearMap.range (rectTwoSidedMul RF QF)
  set T : Submodule ℂ Mat8 :=
    (Matrix.traceBilinForm (Fin 8)).orthogonal U ⊓ LinearMap.range (rectTwoSidedMul QF RF)
  have hfix : ∀ {A B : Mat8}, A * A = A → B * B = B → ∀ M ∈ LinearMap.range (rectTwoSidedMul A B),
      rectTwoSidedMul A B M = M := by
    rintro A B hA hB _ ⟨M, rfl⟩; change A * (A * M * B) * B = A * M * B
    rw [← mul_assoc A, ← mul_assoc A, hA, mul_assoc (A * M), hB]
  have hfixMap : ∀ {A B : Mat8} (S : Submodule ℂ Mat8), A * A = A → B * B = B →
      S ≤ LinearMap.range (rectTwoSidedMul A B) → S.map (rectTwoSidedMul A B) = S :=
    fun S hA hB hS ↦ le_antisymm (by rintro _ ⟨M, hM, rfl⟩; rwa [hfix hA hB M (hS hM)])
      fun M hM ↦ ⟨M, hM, hfix hA hB M (hS hM)⟩
  have hU_sum : Module.finrank ℂ U + Module.finrank ℂ T = 16 := by
    have h := finrank_map_add_finrank_inf_range_rect_eq U QF RF; dsimp only at h
    rwa [hRFh, hQF4, hRF4, hfixMap U hRFidem hQFidem (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩)] at h
  have hU_eq : U = ((Matrix.traceBilinForm (Fin 8)).orthogonal T ⊓ R : Submodule ℂ Mat8) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (fun M hM ↦ ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun H hH ↦ by
        rw [Matrix.traceBilinForm_apply, trace_mul_comm]
        exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hH.1 M hM,
        by rcases hM with ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩⟩) ?_
    have h := finrank_map_add_finrank_inf_range_rect_eq T RF QF; dsimp only at h
    rw [hQFh, hRF4, hQF4, hfixMap T hQFidem hRFidem inf_le_right] at h
    change Module.finrank ℂ T + Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal T ⊓ R : Submodule ℂ Mat8) = 16 at h; omega
  let bT := Module.finBasis ℂ T; set k := Module.finrank ℂ T; have hk3 : k ≤ 3 := by omega
  let H : Fin 3 → Mat8 := fun i ↦ if h : i.val < k then (bT ⟨i.val, h⟩).val else 0
  have hHT : ∀ i, H i ∈ T := fun i ↦ by
    dsimp only [H]; split_ifs with h; exacts [(bT ⟨i.val, h⟩).property, T.zero_mem]
  have hT_le : T ≤ Submodule.span ℂ (Set.range H) := fun M hM ↦ by
    rw [show M = ∑ j : Fin k, bT.repr ⟨M, hM⟩ j • (bT j).val by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (bT.sum_repr ⟨M, hM⟩)).symm]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨j.val, by omega⟩, by simp [H, j.isLt]⟩)
  let mkH : ∀ M ∈ T, LinearMap.range QF.mulVecLin →ₗ[ℂ] LinearMap.range RF.mulVecLin := fun M hMT ↦
    { toFun := fun v ↦ ⟨Mᴴ *ᵥ v.val, ⟨Mᴴ *ᵥ (QF *ᵥ v.val), by
        have hMh : RF * Mᴴ * QF = Mᴴ := by
          simpa only [conjTranspose_mul, hQFh, hRFh, mul_assoc] using
            congrArg conjTranspose (show QF * M * RF = M from hfix hQFidem hRFidem M hMT.2)
        rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, hMh]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
  have hex_eig : ∃ b₈ w₁ : Fin 8 → ℂ, b₈ ≠ 0 ∧ QF *ᵥ b₈ = b₈ ∧
      (∃ α₁ : ℂ, (H 0)ᴴ *ᵥ b₈ = α₁ • w₁) ∧ (∃ α₂ : ℂ, (H 1)ᴴ *ᵥ b₈ = α₂ • w₁) := by
    let h₁ := mkH (H 0) (hHT 0); let h₂ := mkH (H 1) (hHT 1)
    have hfixQ : ∀ v : LinearMap.range QF.mulVecLin, QF *ᵥ v.val = v.val := fun v ↦ by
      obtain ⟨w, hw⟩ := v.property; rw [← hw, mulVecLin_apply, mulVec_mulVec, hQFidem]
    by_cases hker : LinearMap.ker h₁ = ⊥
    · have hinj1 := LinearMap.ker_eq_bot.mp hker
      let e₁ := LinearEquiv.ofBijective h₁ ⟨hinj1, LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj1).trans
          (by simp only [Matrix.finrank_range_mulVecLin]; omega)))⟩
      have : Nontrivial (LinearMap.range QF.mulVecLin) :=
        (Module.finrank_pos_iff (R := ℂ)).mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e₁.symm.toLinearMap.comp h₂)
      obtain ⟨b, hbeig⟩ := hμ.exists_hasEigenvector
      have hH2b : (H 1)ᴴ *ᵥ b.val = μ • ((H 0)ᴴ *ᵥ b.val) := by
        have h1 := congrArg e₁ hbeig.apply_eq_smul
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e₁.apply_symm_apply, e₁.map_smul]
          at h1
        exact congrArg Subtype.val h1
      exact ⟨b.val, (H 0)ᴴ *ᵥ b.val, fun h0 ↦ hbeig.2 (Subtype.ext h0), hfixQ b, ⟨1, by simp⟩,
        ⟨μ, hH2b⟩⟩
    · obtain ⟨b, hkerb, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      exact ⟨b.val, (H 1)ᴴ *ᵥ b.val, fun h0 ↦ hbne (Subtype.ext h0), hfixQ b,
        ⟨0, by simp [show (H 0)ᴴ *ᵥ b.val = 0 from congrArg Subtype.val hkerb]⟩, ⟨1, by simp⟩⟩
  obtain ⟨b₈, w₁, hb₈ne, hb₈Q, ⟨α₁, hH1b⟩, ⟨α₂, hH2b⟩⟩ := hex_eig
  let w₂ : Fin 8 → ℂ := (H 2)ᴴ *ᵥ b₈
  let ℓ : LinearMap.range RF.mulVecLin →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun a ↦ ![dotProduct (star w₁) a.val, dotProduct (star w₂) a.val]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [dotProduct_smul] }
  set F := (LinearMap.ker ℓ).map (LinearMap.range RF.mulVecLin).subtype
  have hF_ge2 : 2 ≤ Module.finrank ℂ F := by
    rw [Submodule.finrank_map_subtype_eq]; have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
    have := (Submodule.finrank_le (LinearMap.range ℓ)).trans_eq (by
      rw [Module.finrank_pi, Fintype.card_fin] : Module.finrank ℂ (Fin 2 → ℂ) = 2)
    rw [Matrix.finrank_range_mulVecLin] at hrn; omega
  have hF_RF : ∀ u ∈ F, RF *ᵥ u = u := by
    rintro _ ⟨v, _, rfl⟩; obtain ⟨w, hw⟩ := v.property
    change RF *ᵥ v.val = v.val; rw [← hw, mulVecLin_apply, mulVec_mulVec, hRFidem]
  have hrank1_U : ∀ a₈ ∈ F, vecMulVec a₈ (star b₈) ∈ U := fun a₈ ⟨⟨a, haR⟩, hℓ0, haEq⟩ ↦ by
    subst haEq
    have ha1 : dotProduct (star w₁) a = 0 := by simpa [ℓ] using congrFun hℓ0 0
    have ha2 : dotProduct (star w₂) a = 0 := by simpa [ℓ] using congrFun hℓ0 1
    rw [hU_eq]; refine ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun M hM ↦ ?_,
      ⟨vecMulVec a (star b₈), ?_⟩⟩
    · have htr : ∀ (H' : Mat8) (w : Fin 8 → ℂ) (α : ℂ),
          H'ᴴ *ᵥ b₈ = α • w → dotProduct (star w) a = 0 → (H' * vecMulVec a (star b₈)).trace = 0 :=
        fun H' w α hH' hwa ↦ by
          rw [trace_mul_comm, trace_vecMulVec_mul, dotProduct_mulVec,
            show star b₈ ᵥ* H' = star (H'ᴴ *ᵥ b₈) by rw [star_mulVec, conjTranspose_conjTranspose],
            hH', star_smul, smul_dotProduct, hwa, smul_zero]
      have hsp := hT_le hM; clear hM
      induction hsp using Submodule.span_induction with
      | mem _ hx => obtain ⟨i, rfl⟩ := hx; fin_cases i
                    · exact htr (H 0) w₁ α₁ hH1b ha1
                    · exact htr (H 1) w₁ α₂ hH2b ha1
                    · exact htr (H 2) w₂ 1 (by simp [w₂]) ha2
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul _ _ _ hx => rw [LinearMap.map_smul, LinearMap.smul_apply, hx, smul_zero]
    · change RF * vecMulVec a (star b₈) * QF = vecMulVec a (star b₈)
      have hbQF : star b₈ ᵥ* QF = star b₈ := by
        rw [show star b₈ ᵥ* QF = star (QFᴴ *ᵥ b₈) by rw [star_mulVec, conjTranspose_conjTranspose],
          hQFh, hb₈Q]
      rw [mul_vecMulVec, hF_RF a ⟨⟨a, haR⟩, hℓ0, rfl⟩, vecMulVec_mul, hbQF]
  set KF : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P)
  have hKF_QF : ∀ A ∈ KF, QF * A = A := fun A hA ↦ by simp [QF, sub_mul, show P * A = 0 from hA.2]
  have hKF_RF : ∀ B ∈ KF, Bᵀ * RF = Bᵀ := fun B hB ↦ by
    simpa only [transpose_mul, RF] using congrArg transpose (hKF_QF B hB)
  have hKF_inj : ∀ A ∈ KF, A ≠ 0 → ∀ v ∈ LinearMap.range QF.mulVecLin, Aᴴ *ᵥ v = 0 → v = 0 :=
    fun A hA hAne ↦ adj_inj_on_compl_range_tp hPh hPidem hP4 hA.2 (hno3 A hA.1 hAne)
  have horth_AB : ∀ A ∈ KF, ∀ B ∈ KF, ∀ a₈ ∈ F,
      dotProduct (star (Aᴴ *ᵥ b₈)) (X *ᵥ (Bᵀ *ᵥ a₈)) = 0 := fun A hA B hB a₈ ha₈ ↦ by
    obtain ⟨M, hMW, hEq⟩ := hrank1_U a₈ ha₈
    have htr0 := (mem_orth_twoCopyOutputSupport_iff_tp K X M).mp hMW A hA.1 B hB.1
    have hcyc : (M * (A * X * Bᵀ)).trace = ((RF * M * QF) * (A * X * Bᵀ)).trace := by
      conv_lhs => rw [← hKF_QF A hA, ← hKF_RF B hB]
      rw [mul_assoc RF, mul_assoc RF, trace_mul_comm RF]; simp only [mul_assoc]
    rw [hcyc, show RF * M * QF = vecMulVec a₈ (star b₈) from hEq, trace_vecMulVec_mul,
      ← mulVec_mulVec, ← mulVec_mulVec] at htr0
    have hAb : star (Aᴴ *ᵥ b₈) = Aᵀ *ᵥ star b₈ := by
      simpa [star_star] using (congrArg star (star_mulVec_trans_tp A (star b₈))).symm
    rw [hAb, ← vecMul_transpose, ← dotProduct_mulVec]; exact htr0
  let ψ : Mat8 →ₗ[ℂ] Mat8 :=
    (LinearMap.mulLeft ℂ X).comp (Matrix.transposeLinearEquiv (Fin 8) (Fin 8) ℂ ℂ).toLinearMap
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero _).mpr fun B h0 ↦ by
    simpa only [transpose_transpose, transpose_zero] using
      congrArg transpose (mul_eq_zero_of_left_rank_eq_dim_tp hX8 (show X * Bᵀ = 0 from h0))
  set Ubil := KF.map ψ
  have hUbil_fin : Module.finrank ℂ Ubil = Module.finrank ℂ KF := finrank_map_of_inj_tp ψ hψ_inj KF
  set S_vec : Submodule ℂ (Fin 8 → ℂ) :=
    Submodule.span ℂ {w : Fin 8 → ℂ | ∃ M ∈ Ubil, ∃ u ∈ F, w = M *ᵥ u}
  have hS_ge5 : 5 ≤ Module.finrank ℂ S_vec := by
    have h := finrank_bilinear_mulVec_span_ge (U := Ubil) (F := F) (by omega) (by omega)
      (by rintro _ ⟨B, hB, rfl⟩ hne u hu h0
          have hBu : Bᵀ *ᵥ u = 0 := mulVec_eq_zero_of_rank_eq_dim_tp hX8 (v := Bᵀ *ᵥ u) (by
            rw [mulVec_mulVec]; exact h0)
          have hsu0 := hKF_inj B hB (fun hB0 ↦ hne (by simp [ψ, hB0])) (star u)
            ⟨star u, by rw [mulVecLin_apply, ← hQFh, ← star_mulVec_trans_tp QF u, hF_RF u hu]⟩
            (by rw [← star_mulVec_trans_tp B u, hBu, star_zero])
          funext j; exact star_eq_zero.mp (congrFun hsu0 j))
    change _ ≤ Module.finrank ℂ S_vec at h; omega
  let eLp : EuclideanSpace ℂ (Fin 8) ≃ₗ[ℂ] (Fin 8 → ℂ) := WithLp.linearEquiv 2 ℂ (Fin 8 → ℂ)
  let Φ₁ : KF →ₛₗ[starRingEnd ℂ] EuclideanSpace ℂ (Fin 8) :=
    { toFun := fun A ↦ eLp.symm (A.valᴴ *ᵥ b₈)
      map_add' := fun _ _ ↦ by simp [conjTranspose_add, add_mulVec]
      map_smul' := fun _ _ ↦ by simp [conjTranspose_smul, smul_mulVec] }
  have hΦ₁_inj : Function.Injective Φ₁ := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ by
    apply Subtype.ext; dsimp only; by_contra hAne
    exact hb₈ne (hKF_inj A hA hAne b₈ ⟨b₈, hb₈Q⟩ (by simpa [Φ₁] using congrArg eLp h0))
  have hle_orth : S_vec.map eLp.symm.toLinearMap ≤ (LinearMap.range Φ₁)ᗮ := by
    rintro _ ⟨w, hw, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨⟨A, hA⟩, rfl⟩
    induction hw using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨_, ⟨B, hB, rfl⟩, a₈, ha₈, rfl⟩ := hx
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simpa [Φ₁, eLp, ψ, mulVec_mulVec] using horth_AB A hA B hB a₈ ha₈
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, inner_add_right, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [LinearMap.map_smul, inner_smul_right, h1, mul_zero]
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range Φ₁)
  rw [finrank_euclideanSpace_fin] at hsum
  have hdim₁ := (finrank_eq_of_conjLinearEquiv_tp (LinearEquiv.ofInjective Φ₁ hΦ₁_inj)).symm
  have hS_map := finrank_map_of_inj_tp eLp.symm.toLinearMap eLp.symm.injective S_vec
  have := Submodule.finrank_mono hle_orth; omega

end Kraus

end
