/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# Grassmann-adjoint slice ceilings, \(D \le 9\) codimension-10 closure, and two-shot bounds

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file develops **Engine A** (the
Grassmann-adjoint slice ceiling) and derives all-shot and two-shot zero-error capacity closures:

1. **Grassmann-adjoint slice ceiling:** for any rectangular matrices
   \(X, Y \in M_{D \times N}(\mathbb{C})\) and the orthogonal projection \(P_X\) onto
   \(\operatorname{ran} X\), applying Grassmann's identity to the conjugate-transpose pair
   \(W_2 = W \cap \operatorname{ran}(C \mapsto X C Y^\dagger)\) and \(W_2^\dagger\) inside the
   adjoint-closed complement \(W = S(K)^\perp\) places \(W_2 \cap W_2^\dagger \subseteq W_{P_X}\),
   yielding
   \(2 \dim_{\mathbb{C}} W_2 \le \dim_{\mathbb{C}} W + \dim_{\mathbb{C}} W_{P_X}\) (and
   symmetrically with \(P_Y\)).
2. **Determinantal and slice corollaries:** universally
   \(2 \dim_{\mathbb{C}} W_2 \le \dim_{\mathbb{C}} W + (\operatorname{rank}(X) - 2)_+^2\); for
   \(D \le 9\) and \(\operatorname{rank}(X) = 5\), \(2 \dim_{\mathbb{C}} W_2 \le
   \dim_{\mathbb{C}} W + 8\); and for \(D \le 12\) and \(\operatorname{rank}(P) = 7\),
   \(\dim_{\mathbb{C}} W_P \le 24\) gives \(2 \dim_{\mathbb{C}} W_2 \le \dim_{\mathbb{C}} W + 24\).
3. **All-shot codimension-10 closure and codimension-11 \((6, 6)\) forcing (\(D \le 9\)):**
   for every \(D \le 9\), \(\dim_{\mathbb{C}} W \le 10\) excludes all \(k\)-shot zero-error bits
   and forces \(C_0(E_K) = 0\), while at \(\dim_{\mathbb{C}} W = 11\) every minimal
   \((k + 1)\)-shot slice \((X, Y)\) obeys \(\operatorname{rank}(X) = \operatorname{rank}(Y) = 6\).
4. **Two-shot codimension-24 (all \(D\)) and codimension-31 (\(D \le 12\)) closures:**
   applying Engine A to both two-shot summands closes two-shot zero-error transmission whenever
   \(\dim_{\mathbb{C}} W \le 24\) in arbitrary dimension \(D\), and whenever
   \(\dim_{\mathbb{C}} W \le 31\) for all \(D \le 12\), together with their blocked-power forms.

**Scope restriction (general dimension \(D \ge 6\)):** the results here advance all-shot
codimension vanishing to \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \le 10\) for \(D \le 9\)
and two-shot vanishing to \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \le 24\) in all dimensions
and \(\le 31\) for \(D \le 12\); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.two_mul_finrank_inf_range_rectTwoSidedMul_le` (and `_right`),
  `Kraus.two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq` (and `_right`),
  `Kraus.finrank_projSupportedSubmodule_le_twentyFour_of_le_twelve_of_rank_eq_seven`,
  `Kraus.two_mul_finrank_inf_range_rectTwoSidedMul_le_add_eight_of_le_nine_of_rank_eq_five`,
  `Kraus.two_mul_finrank_inf_range_rectTwoSidedMul_le_add_twentyFour_of_le_twelve_of_rank_eq_seven`.
* `Kraus.exists_reshaped_succShot_avoiding_rank_one`,
  `Kraus.not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten` (and `_pow`),
  `Kraus.rank_eq_six_of_succShot_slice_of_le_nine_of_codim_eq_eleven`.
* `Kraus.not_hasKShotZeroErrorBit_two_of_codim_le_twentyFour` (and `_pow`),
  `Kraus.not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_thirtyOne` (and `_pow`).

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Local helpers -/

private lemma one_le_rank_of_ne_zero_gs {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma finrank_orth_add_confSpan_gs {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma conjTranspose_mem_orth_confSpan_gs {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢
  intro X hX
  have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply] at hXh ⊢
  have hstar : (X * Zᴴ).trace = star ((Xᴴ * Z).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [hstar, hXh, star_zero]

private lemma finrank_eq_of_conjTranspose_iff_gs {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let b := Module.finBasis ℂ U
  let f : Fin (Module.finrank ℂ U) → V := fun t ↦ ⟨(b t : Mat)ᴴ, hUV _ (b t).property⟩
  have hf_li : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hval : (∑ s, c s • (b s : Mat)ᴴ) = 0 := by
      simpa [f, Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hc
    have hconj : ∑ s, star (c s) • (b s : Mat) = 0 := by
      simpa [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hval
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun s ↦ star (c s)) (Subtype.ext (by simpa using hconj)) t)
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rintro ⟨M, hM⟩ _
    let w : U := ⟨Mᴴ, hVU M hM⟩
    have hrepr : Mᴴ = ∑ s, b.repr w s • (b s : Mat) := by
      simpa only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (b.sum_repr w)).symm
    have hMeq : (⟨M, hM⟩ : V) = ∑ s, star (b.repr w s) • f s := Subtype.ext <| by
      simpa [f, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hrepr
    rw [hMeq]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hf_li hf_span), Fintype.card_fin]

private lemma mul_eq_self_of_idem_range_gs {P : Mat} (hPidem : P * P = P) {N : ℕ}
    {Z : Matrix (Fin D) (Fin N) ℂ}
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) :
    P * Z = Z := by
  ext i j
  obtain ⟨v, hv⟩ := hcol j
  have hfix : P *ᵥ Z.col j = Z.col j := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
  have h2 : (P * Z) i j = (P *ᵥ Z.col j) i := by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  rw [h2, congrFun hfix i]; rfl

private lemma slice_swap_finrank_gs {ι : Type*} (K : ι → Mat) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul Y Xᴴ) : Submodule ℂ Mat) :=
  finrank_eq_of_conjTranspose_iff_gs
    (fun _ ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_gs K hMW, Cᴴ, by
      rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
    (fun _ ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_gs K hMW, Cᴴ, by
      rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)

/-! ### Engine A: Grassmann-adjoint slice ceiling and determinantal corollaries -/

/-- **Grassmann-adjoint slice ceiling (left projection form).** For any Kraus family \(K\) on
\(M_D(\mathbb{C})\), any rectangular matrices \(X, Y \in M_{D \times N}(\mathbb{C})\), and any
orthogonal projection \(P\) onto \(\operatorname{ran} X\),
\(2 \dim_{\mathbb{C}}(W \cap \operatorname{ran}(C \mapsto X C Y^\dagger)) \le
\dim_{\mathbb{C}} W + \dim_{\mathbb{C}} W_P\), where \(W = S(K)^\perp\). -/
theorem two_mul_finrank_inf_range_rectTwoSidedMul_le {ι : Type*} (K : ι → Mat)
    {N : ℕ} (X Y : Matrix (Fin D) (Fin N) ℂ)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.range X.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      Module.finrank ℂ W + Module.finrank ℂ (projSupportedSubmodule W P) := by
  intro W
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ)
  let W₂adj : Submodule ℂ Mat := W ⊓ LinearMap.range (rectTwoSidedMul Y Xᴴ)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₂ W₂adj
  have hfin_adj : Module.finrank ℂ W₂adj = Module.finrank ℂ W₂ :=
    (slice_swap_finrank_gs K X Y).symm
  have hsup_le : W₂ ⊔ W₂adj ≤ W := sup_le inf_le_left inf_le_left
  have hinf_le : W₂ ⊓ W₂adj ≤ projSupportedSubmodule W P := by
    rintro Z ⟨⟨hZW, C₁, hC₁⟩, ⟨_, C₂, hC₂⟩⟩
    change X * C₁ * Yᴴ = Z at hC₁
    change Y * C₂ * Xᴴ = Z at hC₂
    have hPZ : P * Z = Z := mul_eq_self_of_idem_range_gs hPidem fun j ↦ by
      rw [hPrange]; refine ⟨(C₁ * Yᴴ) *ᵥ Pi.single j (1 : ℂ), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hC₁,
        Matrix.mulVec_single_one]
    have hPZh : P * Zᴴ = Zᴴ := mul_eq_self_of_idem_range_gs hPidem fun j ↦ by
      rw [hPrange]; refine ⟨(C₂ᴴ * Yᴴ) *ᵥ Pi.single j (1 : ℂ), ?_⟩
      have hZh : Zᴴ = X * C₂ᴴ * Yᴴ := by
        rw [← hC₂]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hZh,
        Matrix.mulVec_single_one]
    have hZP : Z * P = Z := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using
        congrArg Matrix.conjTranspose hPZh
    exact ⟨hZW, hPZ, hZP⟩
  have h1 := Submodule.finrank_mono hsup_le
  have h2 := Submodule.finrank_mono hinf_le
  change 2 * Module.finrank ℂ W₂ ≤ _
  omega

/-- **Grassmann-adjoint slice ceiling (right projection form).** Symmetric companion of
`two_mul_finrank_inf_range_rectTwoSidedMul_le` using the orthogonal projection onto
\(\operatorname{ran} Y\). -/
theorem two_mul_finrank_inf_range_rectTwoSidedMul_le_right {ι : Type*} (K : ι → Mat)
    {N : ℕ} (X Y : Matrix (Fin D) (Fin N) ℂ)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.range Y.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      Module.finrank ℂ W + Module.finrank ℂ (projSupportedSubmodule W P) := by
  intro W
  rw [slice_swap_finrank_gs K X Y]
  exact two_mul_finrank_inf_range_rectTwoSidedMul_le K Y X hPh hPidem hPrange

/-- **Universal determinantal Grassmann-adjoint slice ceiling (left form, without trace
preservation).** For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(X, Y \in M_{D \times N}(\mathbb{C})\),
\(2 \dim_{\mathbb{C}}(W \cap \operatorname{ran}(C \mapsto X C Y^\dagger)) \le
\dim_{\mathbb{C}} W + (\operatorname{rank}(X) - 2)_+^2\). -/
theorem two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {N : ℕ} (X Y : Matrix (Fin D) (Fin N) ℂ) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      Module.finrank ℂ W + (X.rank - 2) ^ 2 := by
  intro W
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
  have hgrass := two_mul_finrank_inf_range_rectTwoSidedMul_le K X Y hPh hPidem hPrange
  change 2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
    Module.finrank ℂ W + Module.finrank ℂ (projSupportedSubmodule W P) at hgrass
  have hWP : Module.finrank ℂ (projSupportedSubmodule W P) ≤ (X.rank - 2) ^ 2 := by
    rw [sq]
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 2)
      (U := projSupportedSubmodule W P)
      (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩)
      (fun Z hZ hne ↦ by
        have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1)
        omega)
    rwa [hPrank, Matrix.finrank_range_mulVecLin] at h
  omega

/-- **Universal determinantal Grassmann-adjoint slice ceiling (right form, without trace
preservation).** -/
theorem two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {N : ℕ} (X Y : Matrix (Fin D) (Fin N) ℂ) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      Module.finrank ℂ W + (Y.rank - 2) ^ 2 := by
  intro W
  rw [slice_swap_finrank_gs K X Y]
  exact two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI Y X

/-- **Seven-block codimension ceiling for \(D \le 12\) (without trace preservation).**
For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 12\) and any
matrix \(P \in M_D(\mathbb{C})\) of rank \(7\), \(\dim_{\mathbb{C}} W_P \le 24\). -/
theorem finrank_projSupportedSubmodule_le_twentyFour_of_le_twelve_of_rank_eq_seven (hD : D ≤ 12)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat} (hP7 : P.rank = 7) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤ 24 := by
  have h7D : 7 ≤ D := hP7 ▸ Matrix.rank_le_height P
  obtain ⟨B, hB, hBPne, hBPle⟩ :=
    exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 5)
      (by omega) (by rw [hP7]; omega)
  have hBPpos := one_le_rank_of_ne_zero_gs hBPne
  have hle := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
  rw [hP7] at hle; omega

/-- **Rank-five Grassmann-adjoint slice ceiling for \(D \le 9\) (without trace preservation).**
For \(D \le 9\) and \(\operatorname{rank}(X) = 5\),
\(2 \dim_{\mathbb{C}}(W \cap \operatorname{ran}(C \mapsto X C Y^\dagger)) \le
\dim_{\mathbb{C}} W + 8\). -/
theorem two_mul_finrank_inf_range_rectTwoSidedMul_le_add_eight_of_le_nine_of_rank_eq_five
    (hD : D ≤ 9) {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {N : ℕ} {X Y : Matrix (Fin D) (Fin N) ℂ} (hX5 : X.rank = 5) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      Module.finrank ℂ W + 8 := by
  intro W
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
  have hgrass := two_mul_finrank_inf_range_rectTwoSidedMul_le K X Y hPh hPidem hPrange
  change 2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
    Module.finrank ℂ W + Module.finrank ℂ (projSupportedSubmodule W P) at hgrass
  have hWP : Module.finrank ℂ (projSupportedSubmodule W P) ≤ 8 :=
    finrank_projSupportedSubmodule_le_eight_of_rank_eq_five hD K hPI
      (hPrank.trans ((Matrix.finrank_range_mulVecLin X).trans hX5))
  omega

/-- **Rank-seven Grassmann-adjoint slice ceiling for \(D \le 12\) (without trace preservation).**
For \(D \le 12\) and \(\operatorname{rank}(X) = 7\),
\(2 \dim_{\mathbb{C}}(W \cap \operatorname{ran}(C \mapsto X C Y^\dagger)) \le
\dim_{\mathbb{C}} W + 24\). -/
theorem two_mul_finrank_inf_range_rectTwoSidedMul_le_add_twentyFour_of_le_twelve_of_rank_eq_seven
    (hD : D ≤ 12) {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {N : ℕ} {X Y : Matrix (Fin D) (Fin N) ℂ} (hX7 : X.rank = 7) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      Module.finrank ℂ W + 24 := by
  intro W
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
  have hgrass := two_mul_finrank_inf_range_rectTwoSidedMul_le K X Y hPh hPidem hPrange
  change 2 * Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
    Module.finrank ℂ W + Module.finrank ℂ (projSupportedSubmodule W P) at hgrass
  have hWP : Module.finrank ℂ (projSupportedSubmodule W P) ≤ 24 :=
    finrank_projSupportedSubmodule_le_twentyFour_of_le_twelve_of_rank_eq_seven
      hD K hPI (hPrank.trans ((Matrix.finrank_range_mulVecLin X).trans hX7))
  omega

/-! ### Minimal multi-shot witness reshaping and Theorem A3 / A4 (\(D \le 9\)) -/

private lemma not_hasKShotZeroErrorBit_zero_gs (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ, tensorPowLinearMap E 0 X = X :=
    fun X ↦ by
      ext x y; rw [Subsingleton.elim x default, Subsingleton.elim y default]
      change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default; simp
  rw [hmap, hmap, show (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply], h0t, h1t, mul_one] at horth
  exact one_ne_zero horth

private lemma succShot_trace_eq_gs {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (φ ψ : (Fin (k + 1) → Fin D) → ℂ) (A : Mat) (M : Fin k → Mat) :
    let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
    let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (Yᴴ * A * X * Bᵀ).trace =
      dotProduct (star φ) (tensorPowMatrix (Fin.cons A M) *ᵥ ψ) := by
  intro Y X B
  let eProd : Fin D × Fin (D ^ k) ≃ (Fin (k + 1) → Fin D) :=
    { toFun := fun p ↦ Fin.cons p.1 (e.symm p.2)
      invFun := fun x ↦ (x 0, e (Fin.tail x))
      left_inv := fun ⟨a, t⟩ ↦ by simp [Fin.tail_cons]
      right_inv := fun x ↦ by simp [Fin.cons_self_tail] }
  rw [dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.of_apply, eProd, Equiv.coe_fn_mk, tensorPowMatrix_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Y, X, B]
  conv_rhs =>
    rw [Finset.sum_comm]; arg 2; ext t; rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma vecMulVec_trace_transpose_eq_gs {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (u w : Fin (D ^ k) → ℂ) (M : Fin k → Mat) :
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (vecMulVec u w * Bᵀ).trace =
      dotProduct (star fun b ↦ star (u (e b))) (tensorPowMatrix M *ᵥ fun d ↦ w (e d)) := by
  intro B
  rw [dotProduct, ← e.symm.sum_comp]
  simp_rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_star, Equiv.apply_symm_apply,
    Finset.mul_sum, B]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Minimal multi-shot slice extraction avoiding rank one.** If \(E_K\) admits a
\((k + 1)\)-shot zero-error bit while admitting no \(k\)-shot zero-error bit, then reshaping the
\((k + 1)\)-copy orthogonal pure states along the first tensor factor yields nonzero rectangular
matrices \(X, Y \in M_{D \times D^k}(\mathbb{C})\) such that every nonzero matrix of the form
\(Y^\dagger A X\) with \(A \in S(K)\) has rank at least two. -/
theorem exists_reshaped_succShot_avoiding_rank_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) {k : ℕ}
    (hprev : ¬ HasKShotZeroErrorBit k (mapLM K))
    (hbit : HasKShotZeroErrorBit (k + 1) (mapLM K)) :
    ∃ X Y : Matrix (Fin D) (Fin (D ^ k)) ℂ,
      X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K (k + 1)).mp hbit
  let e : (Fin k → Fin D) ≃ Fin (D ^ k) := Fintype.equivFinOfCardEq (by simp)
  let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
  let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
  have hne_of : ∀ f : (Fin (k + 1) → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a t ↦ f (Fin.cons a (e.symm t))) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      simpa [Fin.cons_self_tail] using congrFun (congrFun h0 (x 0)) (e (Fin.tail x))
  refine ⟨X, Y, hne_of ψ hψ, hne_of φ hφ, fun A hA hne ↦ ?_⟩
  by_contra hle
  have hpos := one_le_rank_of_ne_zero_gs hne
  obtain ⟨u, w, hu, hw, hQeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (Yᴴ * A * X) (by omega)
  apply hprev; rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
  refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d),
    fun h0 ↦ hu <| funext fun t ↦ by simpa using congrFun h0 (e.symm t),
    fun h0 ↦ hw <| funext fun s ↦ by simpa using congrFun h0 (e.symm s),
    fun M hM ↦ ?_⟩
  rw [← vecMulVec_trace_transpose_eq_gs e u w M, ← hQeq]
  rw [succShot_trace_eq_gs e φ ψ A M]; exact horth (Fin.cons A M) (Fin.cases hA hM)

private lemma succShot_slice_rank_stats {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    {X Y : Matrix (Fin D) (Fin N) ℂ} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (hno1 : ∀ A ∈ confusabilitySpan K, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    let w₂ := Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat)
    4 ≤ X.rank ∧ 4 ≤ Y.rank ∧ 10 ≤ X.rank + Y.rank ∧ 25 ≤ X.rank * Y.rank ∧
      X.rank + Y.rank - 1 ≤ w₂ ∧ w₂ ≤ Module.finrank ℂ W := by
  intro W w₂
  have hXpos := one_le_rank_of_ne_zero_gs hXne
  have hYpos := one_le_rank_of_ne_zero_gs hYne
  set S := confusabilitySpan K
  let W₁ : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) := S.map (rectTwoSidedMul Yᴴ X)
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ)
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_rect_eq S X Y
  have hW₁_le : Module.finrank ℂ W₁ ≤ (X.rank - 1) * (Y.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Yᴴ) (B := X) (t := 1)
      (U := W₁) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨A, hA, rfl⟩ hne; exact hno1 A hA hne)
    rwa [Matrix.rank_conjTranspose, mul_comm] at h
  have hW₂_det : Module.finrank ℂ W₂ ≤ (X.rank - 2) * (Y.rank - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := Yᴴ) (t := 2)
      (U := W₂) inf_le_right fun Z hZ hne ↦ by
        have hZW : Z ∈ W := hZ.1
        have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
        omega
    rwa [Matrix.rank_conjTranspose] at h
  have hineq : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 2) * (Y.rank - 2) := by
    omega
  have hx3 : 3 ≤ X.rank := by
    by_contra hlt; rw [show X.rank - 2 = 0 by omega, zero_mul, add_zero] at hineq
    zify [hXpos, hYpos] at hineq; nlinarith
  have hy3 : 3 ≤ Y.rank := by
    by_contra hlt; rw [show Y.rank - 2 = 0 by omega, mul_zero, add_zero] at hineq
    zify [hXpos, hYpos] at hineq; nlinarith
  have hquad : (4 : ℤ) ≤ ((X.rank : ℤ) - 3) * ((Y.rank : ℤ) - 3) := by
    zify [hXpos, hYpos, show 2 ≤ X.rank by omega, show 2 ≤ Y.rank by omega] at hineq; nlinarith
  have hx4 : 4 ≤ X.rank := by by_contra hlt; nlinarith
  have hy4 : 4 ≤ Y.rank := by by_contra hlt; nlinarith
  have hsum : 10 ≤ X.rank + Y.rank := by
    by_contra hlt; nlinarith [sq_nonneg ((X.rank : ℤ) - (Y.rank : ℤ))]
  have hprod : 25 ≤ X.rank * Y.rank := by zify; nlinarith
  have hlin : X.rank + Y.rank - 1 ≤ Module.finrank ℂ W₂ := by
    have hcod : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + Module.finrank ℂ W₂ := by omega
    zify [hXpos, hYpos, show 1 ≤ X.rank + Y.rank by omega] at hcod ⊢; nlinarith
  exact ⟨hx4, hy4, hsum, hprod, hlin, Submodule.finrank_mono inf_le_left⟩

private lemma not_slice_five_five_gs (hD : D ≤ 9) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    {X Y : Matrix (Fin D) (Fin N) ℂ} (hX5 : X.rank = 5) (hY5 : Y.rank = 5)
    (h9 : 9 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat)) : False := by
  have h5D : 5 ≤ D := hX5 ▸ Matrix.rank_le_height X
  obtain ⟨B, hB, hBXne, hBXle⟩ :=
    exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 3) X (by omega) (by rw [hX5]; omega)
  have hBXpos := one_le_rank_of_ne_zero_gs hBXne
  have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
  rw [hX5, hY5] at hle; omega

/-- **Full-rank \((6, 6)\) forcing at codimension \(11\) for \(D \le 9\) (without trace
preservation).** If \(D \le 9\), \(E_K\) is positivity-improving,
\(D^2 \le \dim_{\mathbb{C}} S(K) + 11\), and nonzero matrices
\(X, Y \in M_{D \times N}(\mathbb{C})\) satisfy \(\operatorname{rank}(Y^\dagger A X) > 1\)
whenever \(A \in S(K)\) has \(Y^\dagger A X \neq 0\), then
\(\operatorname{rank}(X) = 6\) and \(\operatorname{rank}(Y) = 6\). -/
theorem rank_eq_six_of_succShot_slice_of_le_nine_of_codim_eq_eleven (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 11)
    {N : ℕ} {X Y : Matrix (Fin D) (Fin N) ℂ} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (hno1 : ∀ A ∈ confusabilitySpan K, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank) :
    X.rank = 6 ∧ Y.rank = 6 := by
  obtain ⟨hX4, hY4, hsum, _, hlin, hwle⟩ := succShot_slice_rank_stats K hPI hXne hYne hno1
  have hadd := finrank_orth_add_confSpan_gs K
  have hW11 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 11 := by omega
  have hnot4X : X.rank ≠ 4 := fun h4 ↦ by
    have hg := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI X Y
    dsimp only at hg; rw [h4] at hg; omega
  have hnot4Y : Y.rank ≠ 4 := fun h4 ↦ by
    have hg := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right K hPI X Y
    dsimp only at hg; rw [h4] at hg; omega
  have hnot5X : X.rank ≠ 5 := fun h5 ↦ by
    by_cases hY5 : Y.rank = 5
    · exact not_slice_five_five_gs hD K hPI h5 hY5 (by omega)
    · have hg :=
        two_mul_finrank_inf_range_rectTwoSidedMul_le_add_eight_of_le_nine_of_rank_eq_five
          hD K hPI (Y := Y) h5
      dsimp only at hg; omega
  have hnot5Y : Y.rank ≠ 5 := fun h5 ↦ by
    have hg :=
      two_mul_finrank_inf_range_rectTwoSidedMul_le_add_eight_of_le_nine_of_rank_eq_five
        hD K hPI (X := Y) (Y := X) h5
    dsimp only at hg
    rw [slice_swap_finrank_gs K Y X] at hg; omega
  omega

/-- **All-shot zero-error vanishing through codimension \(10\) for \(D \le 9\) (without trace
preservation).** If \(D \le 9\), \(E_K\) is positivity-improving, and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 10\), then \(E_K\) transmits no \(k\)-shot zero-error bit
for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero_gs (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨X, Y, hXne, hYne, hno1⟩ := exists_reshaped_succShot_avoiding_rank_one K ih hbit
      obtain ⟨hX6, hY6⟩ := rank_eq_six_of_succShot_slice_of_le_nine_of_codim_eq_eleven
        hD K hPI (by omega) hXne hYne hno1
      obtain ⟨_, _, _, _, hlin, hwle⟩ := succShot_slice_rank_stats K hPI hXne hYne hno1
      have hadd := finrank_orth_add_confSpan_gs K
      rw [hX6, hY6] at hlin; omega

/-- **Regularized zero-error vanishing through codimension \(10\) for \(D \le 9\) (without trace
preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten hD K hPI hcodim k hbit

/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_le_nine_of_codim_le_ten (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 10) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten hD (block K n) hPI hcodim

/-! ### Theorem A5: Two-shot codimension-24 (all \(D\)) and codimension-31 (\(D \le 12\)) -/

private lemma exists_reshaped_twoShot_ortho_gs {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
        (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  let Y : Mat := Matrix.of fun a b ↦ φ ![a, b]
  let X : Mat := Matrix.of fun c d ↦ ψ ![c, d]
  have hne_of : ∀ f : (Fin 2 → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
      exact congrFun (congrFun h0 (x 0)) (x 1)
  refine ⟨X, Y, hne_of ψ hψ, hne_of φ hφ, fun A hA B hB ↦ ?_⟩
  exact (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] (fun j ↦ by fin_cases j <;> simpa))

private lemma twoShot_dim_sum_slices_gs {ι : Type*} (K : ι → Mat) {X Y : Mat}
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    X.rank * Y.rank ≤
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) +
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) := by
  intro W
  set S := confusabilitySpan K
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
  have hsum := finrank_map_add_finrank_inf_range_eq S X Y
  dsimp only at hsum
  let transEquiv := Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hW₁_le : (S.map Φ).map transEquiv.toLinearMap ≤
      (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨?_, Aᵀ, ?_⟩
    · change (Φ A)ᵀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S
      rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB; rw [Matrix.traceBilinForm_apply]
      have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [ht]; change (Yᴴ * (A * X) * Bᵀ).trace = 0
      rw [← Matrix.mul_assoc Yᴴ A X]; exact horth A hA B hB
    · change Xᵀ * Aᵀ * (Yᵀ)ᴴ = (Yᴴ * (A * X))ᵀ
      have hYt : (Yᵀ)ᴴ = (Yᴴ)ᵀ := by ext a b; simp
      rw [hYt, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  have hW₁_fin : Module.finrank ℂ (S.map Φ) ≤
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) := by
    rw [← LinearEquiv.finrank_map_eq transEquiv (S.map Φ)]
    exact Submodule.finrank_mono hW₁_le
  have hΨeq : LinearMap.range Ψ = LinearMap.range (rectTwoSidedMul X Yᴴ) := by
    rw [show Ψ = rectTwoSidedMul X Yᴴ from mulLeft_comp_mulRight_eq_rectTwoSidedMul X Yᴴ]
  rw [hΨeq] at hsum
  change Module.finrank ℂ (S.map Φ) +
    Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
    X.rank * Y.rank at hsum
  omega

/-- **Two-shot zero-error vanishing through codimension \(24\) in all dimensions (without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 24\), then \(E_K\) transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_codim_le_twentyFour {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 24) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_gs K hbit
  obtain ⟨hX5, hY5⟩ := five_le_rank_of_twoShot_ortho K hPI hXne hYne horth
  obtain ⟨hineq, _, _, h48⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
  have hsum := twoShot_dim_sum_slices_gs K horth
  dsimp only at hsum
  have hadd := finrank_orth_add_confSpan_gs K
  have hW24 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 24 := by omega
  have h1 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) ≤ 24 :=
    (Submodule.finrank_mono inf_le_left).trans hW24
  have h2 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 24 :=
    (Submodule.finrank_mono inf_le_left).trans hW24
  have hxy48 : X.rank * Y.rank = 48 := by omega
  have hnot5X : X.rank ≠ 5 := fun h5 ↦ by rw [h5] at hineq hxy48; omega
  have hnot5Y : Y.rank ≠ 5 := fun h5 ↦ by rw [h5] at hineq hxy48; omega
  have h6 : X.rank = 6 ∨ Y.rank = 6 := by
    by_contra h; push Not at h
    have hx7 : 7 ≤ X.rank := by omega
    have hy7 : 7 ≤ Y.rank := by omega
    nlinarith
  rcases h6 with hX6 | hY6
  · have hg1 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI Xᵀ Yᵀ
    have hg2 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI X Y
    dsimp only at hg1 hg2
    rw [Matrix.rank_transpose, hX6] at hg1; rw [hX6] at hg2; omega
  · have hg1 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right K hPI Xᵀ Yᵀ
    have hg2 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right K hPI X Y
    dsimp only at hg1 hg2
    rw [Matrix.rank_transpose, hY6] at hg1; rw [hY6] at hg2; omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_codim_le_twentyFour`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_codim_le_twentyFour {ι : Type*} [Fintype ι]
    (K : ι → Mat) {n : ℕ} (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 24) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_codim_le_twentyFour (block K n) hPI hcodim

private lemma slice_bound_seven_seven_gs (hD : D ≤ 12) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {X Y : Mat}
    (hX7 : X.rank = 7) (hY7 : Y.rank = 7) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 24 := by
  have h7D : 7 ≤ D := hX7 ▸ Matrix.rank_le_height X
  obtain ⟨B, hB, hBXne, hBXle⟩ :=
    exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 5) X (by omega) (by rw [hX7]; omega)
  have hBXpos := one_le_rank_of_ne_zero_gs hBXne
  have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
  rw [hX7, hY7] at hle; omega

/-- **Two-shot zero-error vanishing through codimension \(31\) for \(D \le 12\) (without trace
preservation).** If \(D \le 12\), \(E_K\) is positivity-improving, and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 31\), then \(E_K\) transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_thirtyOne (hD : D ≤ 12)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 31) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_gs K hbit
  obtain ⟨hX5, hY5⟩ := five_le_rank_of_twoShot_ortho K hPI hXne hYne horth
  obtain ⟨_, _, _, h48⟩ := rank_bounds_of_twoShot_ortho K hPI hXne hYne horth
  have hsum := twoShot_dim_sum_slices_gs K horth
  dsimp only at hsum
  have hadd := finrank_orth_add_confSpan_gs K
  have hW31 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 31 := by omega
  have h1le : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul Xᵀ (Yᵀ)ᴴ) : Submodule ℂ Mat) ≤ 31 :=
    (Submodule.finrank_mono inf_le_left).trans hW31
  have h2le : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ 31 :=
    (Submodule.finrank_mono inf_le_left).trans hW31
  have h62 : X.rank * Y.rank ≤ 62 := by omega
  have hle7 : X.rank ≤ 7 ∨ Y.rank ≤ 7 := by by_contra h; push Not at h; nlinarith
  have hnot56X : ¬ X.rank ≤ 6 := fun hX6 ↦ by
    have hg1 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI Xᵀ Yᵀ
    have hg2 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq K hPI X Y
    dsimp only at hg1 hg2
    rw [Matrix.rank_transpose] at hg1
    have hsq : (X.rank - 2) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hnot56Y : ¬ Y.rank ≤ 6 := fun hY6 ↦ by
    have hg1 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right K hPI Xᵀ Yᵀ
    have hg2 := two_mul_finrank_inf_range_rectTwoSidedMul_le_add_sub_two_sq_right K hPI X Y
    dsimp only at hg1 hg2
    rw [Matrix.rank_transpose] at hg1
    have hsq : (Y.rank - 2) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases hle7 with hX7' | hY7'
  · have hX7 : X.rank = 7 := by omega
    by_cases hY7 : Y.rank = 7
    · have hb1 := slice_bound_seven_seven_gs hD K hPI (X := Xᵀ) (Y := Yᵀ)
        (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
      have hb2 := slice_bound_seven_seven_gs hD K hPI hX7 hY7
      rw [hX7, hY7] at hsum; omega
    · have hg1 :=
        two_mul_finrank_inf_range_rectTwoSidedMul_le_add_twentyFour_of_le_twelve_of_rank_eq_seven
          hD K hPI (X := Xᵀ) (Y := Yᵀ) (by rwa [Matrix.rank_transpose])
      have hg2 :=
        two_mul_finrank_inf_range_rectTwoSidedMul_le_add_twentyFour_of_le_twelve_of_rank_eq_seven
          hD K hPI (Y := Y) hX7
      dsimp only at hg1 hg2
      have hY8 : 8 ≤ Y.rank := by omega
      rw [hX7] at hsum; omega
  · have hY7 : Y.rank = 7 := by omega
    by_cases hX7 : X.rank = 7
    · have hb1 := slice_bound_seven_seven_gs hD K hPI (X := Xᵀ) (Y := Yᵀ)
        (by rwa [Matrix.rank_transpose]) (by rwa [Matrix.rank_transpose])
      have hb2 := slice_bound_seven_seven_gs hD K hPI hX7 hY7
      rw [hX7, hY7] at hsum; omega
    · have hg1 :=
        two_mul_finrank_inf_range_rectTwoSidedMul_le_add_twentyFour_of_le_twelve_of_rank_eq_seven
          hD K hPI (X := Yᵀ) (Y := Xᵀ) (by rwa [Matrix.rank_transpose])
      have hg2 :=
        two_mul_finrank_inf_range_rectTwoSidedMul_le_add_twentyFour_of_le_twelve_of_rank_eq_seven
          hD K hPI (X := Y) (Y := X) hY7
      dsimp only at hg1 hg2
      rw [slice_swap_finrank_gs K Yᵀ Xᵀ] at hg1
      rw [slice_swap_finrank_gs K Y X] at hg2
      have hX8 : 8 ≤ X.rank := by omega
      rw [hY7] at hsum; omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_thirtyOne`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_twelve_of_codim_le_thirtyOne (hD : D ≤ 12)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 31) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_twelve_of_codim_le_thirtyOne hD (block K n) hPI hcodim

end Kraus

end
