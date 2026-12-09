/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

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

**Scope restriction (general dimension \(D \ge 6\)):** together with
`ConfusabilityBilinearProduct.lean`, this module closes all-shot and regularized zero-error
capacity at \(D = 6\) whenever \(\operatorname{krausRank}(K^{[n]}) \ge 14\); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.one_lt_rank_of_projCompress_of_two_mul_finrank_gt`,
  `Kraus.finrank_range_projCompress_le`,
  `Kraus.finrank_orth_conjKrausSpan_inf_range_mulRight_eq`,
  `Kraus.finrank_projSupportedSubmodule_le_one_of_eq_six_of_rank_eq_four_of_eleven_le_finrank`,
  `Kraus.finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration`,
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

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Shared local helpers -/

private lemma one_le_rank_of_ne_zero_kc {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_kc : (1 : Mat).rank = D := by
  rw [← Matrix.finrank_range_mulVecLin]
  have htop : LinearMap.range (1 : Mat).mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma conjTranspose_mul_mem_confSpan_kc {ι : Type*} (K : ι → Mat)
    {A B : Mat} (hA : A ∈ wordSpan K 1) (hB : B ∈ wordSpan K 1) :
    Aᴴ * B ∈ confusabilitySpan K := by
  rw [wordSpan_one] at hA hB
  induction hA using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hB using Submodule.span_induction with
      | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul _ _ _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h1
  | zero => simp
  | add _ _ _ _ h1 h2 =>
      rw [Matrix.conjTranspose_add, Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 =>
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1

private lemma conjTranspose_mem_orth_confSpan_kc {ι : Type*} (K : ι → Mat)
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

private lemma finrank_eq_of_conjTranspose_iff_kc {U V : Submodule ℂ Mat}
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

private lemma rank_one_sub_idem_kc {P : Mat} (hPidem : P * P = P) :
    (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; constructor
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self, Matrix.zero_mulVec]
    · intro hv; refine ⟨v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        show P *ᵥ v = 0 from hv, sub_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  rw [← Matrix.finrank_range_mulVecLin (1 - P), ← Matrix.finrank_range_mulVecLin P]
  rw [hrange]; omega

private lemma inj_on_range_of_mul_proj_zero_rank_kc {P A : Mat}
    (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  set Q : Mat := 1 - P
  have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
  let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
    ext y; constructor
    · rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, Matrix.mulVec_mulVec, hAQ]⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hgran] at hgrn
  have hker0 : Module.finrank ℂ (LinearMap.ker g) = 0 := by
    rw [Matrix.finrank_range_mulVecLin A, Matrix.finrank_range_mulVecLin Q] at hgrn; omega
  have hker_bot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp hker0
  intro v hv hAv
  have hmem : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
  rw [hker_bot, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-! ### Engine 4: Kernel-block compression \(q(Z) = Q Z Q\) -/

/-- **Kernel-block compression rank-two obstruction (all dimensions, without trace preservation).**
For an orthogonal projection \(P\) with complement \(Q = 1 - P\), if every nonzero matrix in
\(K_P = \{A \in S_1(K) : A P = 0\}\) has rank \(\operatorname{rank}(Q)\) and
\(2 \dim_{\mathbb{C}} K_P > D\), then \(Q Z Q\) has rank at least \(2\) whenever
\(Z \in S(K)^\perp\) satisfies \(Q Z Q \neq 0\). -/
theorem one_lt_rank_of_projCompress_of_two_mul_finrank_gt {ι : Type*} (K : ι → Mat)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hdim : D < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat))
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hQZne : (1 - P) * Z * (1 - P) ≠ 0) :
    1 < ((1 - P) * Z * (1 - P)).rank := by
  set Q : Mat := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  by_contra hle
  have hpos := one_le_rank_of_ne_zero_kc hQZne
  obtain ⟨a, w, ha, hw, hQeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (Q * Z * Q) (by omega)
  let b : Fin D → ℂ := star w
  have hb : b ≠ 0 := fun h0 ↦ hw (by simpa [b] using congrArg star h0)
  have hQeq' : Q * Z * Q = vecMulVec a (star b) := by rw [hQeq, star_star]
  have haQ : Q *ᵥ a = a := by
    have h1 : Q * vecMulVec a (star b) = vecMulVec a (star b) := by
      rw [← hQeq', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
    funext i
    have hent := congrFun (congrFun h1 i) j₀
    rw [Matrix.mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
    exact mul_right_cancel₀ (star_ne_zero.mpr hj₀) hent
  have hbQ : Q *ᵥ b = b := by
    have h1 : Q * vecMulVec b (star a) = vecMulVec b (star a) := by
      have hconj := congrArg Matrix.conjTranspose
        (show vecMulVec a (star b) * Q = vecMulVec a (star b) by
          rw [← hQeq', Matrix.mul_assoc (Q * Z), hQidem])
      have hv : (vecMulVec a (star b))ᴴ = vecMulVec b (star a) := by
        ext i j; simp [vecMulVec_apply, mul_comm]
      simpa only [Matrix.conjTranspose_mul, hQh, hv] using hconj
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
    funext i
    have hent := congrFun (congrFun h1 i) j₀
    rw [Matrix.mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
    exact mul_right_cancel₀ (star_ne_zero.mpr hj₀) hent
  set KP : Submodule ℂ Mat := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKP_orth : ∀ A₁ ∈ KP, ∀ A₂ ∈ KP, dotProduct (star (A₁ *ᵥ b)) (A₂ *ᵥ a) = 0 := by
    intro A₁ hA₁ A₂ hA₂
    have hA₁Q : A₁ * Q = A₁ := by simp [Q, Matrix.mul_sub, show A₁ * P = 0 from hA₁.2]
    have hA₂Q : A₂ * Q = A₂ := by simp [Q, Matrix.mul_sub, show A₂ * P = 0 from hA₂.2]
    have hQA₁h : Q * A₁ᴴ = A₁ᴴ := by
      simpa only [Matrix.conjTranspose_mul, hQh] using congrArg Matrix.conjTranspose hA₁Q
    have htr0 : (A₁ᴴ * A₂ * Z).trace = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ (A₁ᴴ * A₂)
        (conjTranspose_mul_mem_confSpan_kc K hA₁.1 hA₂.1)
    have hcyc : (A₁ᴴ * A₂ * Z).trace = (A₁ᴴ * A₂ * (Q * Z * Q)).trace := by
      calc (A₁ᴴ * A₂ * Z).trace
          = ((Q * A₁ᴴ) * (A₂ * Q) * Z).trace := by rw [hQA₁h, hA₂Q]
        _ = (Q * (A₁ᴴ * A₂ * (Q * Z))).trace := by simp only [Matrix.mul_assoc]
        _ = (A₁ᴴ * A₂ * (Q * Z) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (A₁ᴴ * A₂ * (Q * Z * Q)).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc, hQeq', Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at htr0
    exact htr0
  let eLp : EuclideanSpace ℂ (Fin D) ≃ₗ[ℂ] (Fin D → ℂ) := WithLp.linearEquiv 2 ℂ (Fin D → ℂ)
  let Φb : KP →ₗ[ℂ] EuclideanSpace ℂ (Fin D) :=
    { toFun := fun A ↦ eLp.symm (A.val *ᵥ b)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  let Φa : KP →ₗ[ℂ] EuclideanSpace ℂ (Fin D) :=
    { toFun := fun A ↦ eLp.symm (A.val *ᵥ a)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  have hinj_v : ∀ v : Fin D → ℂ, Q *ᵥ v = v → v ≠ 0 →
      ∀ A ∈ KP, A *ᵥ v = 0 → A = 0 := fun v hvQ hvne A hA hAv ↦ by
    by_contra hAne
    exact hvne (inj_on_range_of_mul_proj_zero_rank_kc hA.2
      (hKPrank A hA.1 hA.2 hAne) v ⟨v, hvQ⟩ hAv)
  have hΦb_inj : Function.Injective Φb := by
    rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
    have hAv : A *ᵥ b = 0 := by simpa [Φb] using congrArg eLp h0
    exact Subtype.ext (hinj_v b hbQ hb A hA hAv)
  have hΦa_inj : Function.Injective Φa := by
    rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
    have hAv : A *ᵥ a = 0 := by simpa [Φa] using congrArg eLp h0
    exact Subtype.ext (hinj_v a haQ ha A hA hAv)
  have hle_orth : LinearMap.range Φa ≤ (LinearMap.range Φb)ᗮ := by
    rintro _ ⟨⟨A₂, hA₂⟩, rfl⟩
    rw [Submodule.mem_orthogonal]; rintro _ ⟨⟨A₁, hA₁⟩, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hKP_orth A₁ hA₁ A₂ hA₂
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range Φb)
  rw [finrank_euclideanSpace_fin] at hsum
  have hdim_b : Module.finrank ℂ (LinearMap.range Φb) = Module.finrank ℂ KP :=
    LinearMap.finrank_range_of_inj hΦb_inj
  have hdim_a : Module.finrank ℂ (LinearMap.range Φa) = Module.finrank ℂ KP :=
    LinearMap.finrank_range_of_inj hΦa_inj
  have hle_dim := Submodule.finrank_mono hle_orth
  omega

/-- **Kernel-block compression dimension bound (all dimensions, without trace preservation).**
Under the hypotheses of `one_lt_rank_of_projCompress_of_two_mul_finrank_gt`, the compressed block
\(\{Q Z Q : Z \in S(K)^\perp\}\) has dimension at most \((\operatorname{rank}(Q) - 1)^2\). -/
theorem finrank_range_projCompress_le {ι : Type*} (K : ι → Mat)
    {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hdim : D < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ ((1 - P).rank - 1) ^ 2 := by
  rw [sq]
  refine finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := 1 - P) (B := 1 - P) (t := 1)
    (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩) ?_
  rintro _ ⟨Z, hZ, rfl⟩ hne
  exact one_lt_rank_of_projCompress_of_two_mul_finrank_gt K hPh hPidem hKPrank hdim hZ hne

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
  rw [hΦ, hΨ, rank_one_mat_kc, Matrix.rank_conjTranspose] at hsum
  have heq : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Pᴴ)) =
      Module.finrank ℂ ((conjKrausSpan K).map (LinearMap.mulLeft ℂ P)) :=
    finrank_eq_of_conjTranspose_iff_kc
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
    let g : LP →ₗ[ℂ] Matrix (Fin 6) (Fin 6) ℂ := (LinearMap.mulRight ℂ Z).domRestrict LP
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hran_le : Module.finrank ℂ (LinearMap.range g) ≤ 10 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
        (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Z) (t := 1) (U := LinearMap.range g)
        (by rintro _ ⟨⟨M, _⟩, rfl⟩; exact ⟨M, by simp [g, rectTwoSidedMul]⟩)
        (by
          rintro _ ⟨⟨_, A, hA, rfl⟩, rfl⟩ hne
          have hAZ : g ⟨LinearMap.mulRight ℂ P A, A, hA, rfl⟩ = A * Z := by
            change A * P * Z = A * Z; rw [Matrix.mul_assoc, hZ.2.1]
          exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
            (hAZ.symm ▸ mul_mem_orth_conjKrausSpan K hA hZ.1) hne)
      rw [rank_one_mat_kc, hZ3] at h; omega
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker g) := by omega
    have hker_ne : LinearMap.ker g ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hker_pos; omega
    obtain ⟨⟨M, A, hA, rfl⟩, hMZ, hMne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hMne : A * P ≠ 0 := fun h0 ↦ hMne_sub (Subtype.ext h0)
    have hMpos := one_le_rank_of_ne_zero_kc hMne
    have hAZ0 : A * Z = 0 := by simpa [g, Matrix.mul_assoc, hZ.2.1] using hMZ
    let rA := A.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
    have hrArn := LinearMap.finrank_range_add_finrank_ker rA
    have hrAran : LinearMap.range rA = LinearMap.range (A * P).mulVecLin := by
      ext y; constructor
      · rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by simp [rA, Matrix.mulVec_mulVec]⟩
      · rintro ⟨v, rfl⟩; exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by simp [rA, Matrix.mulVec_mulVec]⟩
    have hZle_ker : LinearMap.range Z.mulVecLin ≤
        (LinearMap.ker rA).map (LinearMap.range P.mulVecLin).subtype := by
      rintro _ ⟨v, rfl⟩
      have hvP : Z *ᵥ v ∈ LinearMap.range P.mulVecLin :=
        ⟨Z *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hZ.2.1]⟩
      refine ⟨⟨Z *ᵥ v, hvP⟩, ?_, rfl⟩
      change A *ᵥ (Z *ᵥ v) = 0; rw [Matrix.mulVec_mulVec, hAZ0, Matrix.zero_mulVec]
    have hker_ge3 : 3 ≤ Module.finrank ℂ (LinearMap.ker rA) := by
      rw [← Submodule.finrank_map_subtype_eq (LinearMap.range P.mulVecLin) (LinearMap.ker rA)]
      rw [← hZ3, ← Matrix.finrank_range_mulVecLin]
      exact Submodule.finrank_mono hZle_ker
    have hM1 : (A * P).rank = 1 := by
      rw [hrAran] at hrArn
      rw [Matrix.finrank_range_mulVecLin (A * P), Matrix.finrank_range_mulVecLin P] at hrArn; omega
    have hAZ'_zero : ∀ Z' ∈ WP, A * Z' = 0 := fun Z' hZ' ↦ by
      by_contra hne
      have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI
        (mul_mem_orth_conjKrausSpan K hA hZ'.1) hne
      have hle' : (A * Z').rank ≤ 1 := by
        rw [← hZ'.2.1, ← Matrix.mul_assoc]; exact (Matrix.rank_mul_le_left (A * P) Z').trans_eq hM1
      omega
    have hZh : Zᴴ ∈ WP := ⟨conjTranspose_mem_orth_confSpan_kc K hZ.1,
      by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hZ.2.2,
      by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hZ.2.1⟩
    let H₁ : Matrix (Fin 6) (Fin 6) ℂ := Z + Zᴴ
    let H₂ : Matrix (Fin 6) (Fin 6) ℂ := Complex.I • (Z - Zᴴ)
    have hH : ∃ H ∈ WP, H.IsHermitian ∧ H ≠ 0 := by
      by_cases h10 : H₁ = 0
      · refine ⟨H₂, WP.smul_mem _ (WP.sub_mem hZ hZh),
          by simp [Matrix.IsHermitian, H₂, Complex.conj_I, neg_smul, ← smul_neg], fun h20 ↦ ?_⟩
        apply hZne
        have hsub : Z - Zᴴ = 0 := (smul_eq_zero.mp h20).resolve_left Complex.I_ne_zero
        have h2 : (2 : ℂ) • Z = 0 := by
          have : (2 : ℂ) • Z = H₁ + (Z - Zᴴ) := by simp only [H₁, two_smul]; abel
          rw [this, h10, hsub, add_zero]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      · exact ⟨H₁, WP.add_mem hZ hZh, by simp [Matrix.IsHermitian, H₁, add_comm], h10⟩
    obtain ⟨H, hHWP, hHH, hHne⟩ := hH
    have hH4 :=
      four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
        K hPI hHH hHne ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHWP.1)
    have hHle_ker : LinearMap.range H.mulVecLin ≤
        (LinearMap.ker rA).map (LinearMap.range P.mulVecLin).subtype := by
      rintro _ ⟨v, rfl⟩
      have hvP : H *ᵥ v ∈ LinearMap.range P.mulVecLin :=
        ⟨H *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hHWP.2.1]⟩
      refine ⟨⟨H *ᵥ v, hvP⟩, ?_, rfl⟩
      change A *ᵥ (H *ᵥ v) = 0; rw [Matrix.mulVec_mulVec, hAZ'_zero H hHWP, Matrix.zero_mulVec]
    have hHle3 : H.rank ≤ 3 := by
      have h1 := Submodule.finrank_mono hHle_ker
      rw [Submodule.finrank_map_subtype_eq] at h1
      rw [hrAran] at hrArn
      rw [Matrix.finrank_range_mulVecLin (A * P), Matrix.finrank_range_mulVecLin P] at hrArn
      rw [Matrix.finrank_range_mulVecLin] at h1; omega
    omega
  have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 3)
    (U := WP) (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩) hno3
  rw [hP4] at hle; exact hle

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
    let f₁ : W →ₗ[ℂ] Mat := (rectTwoSidedMul Q Q).domRestrict W
    let W₀ : Submodule ℂ Mat := (LinearMap.ker f₁).map W.subtype
    let U' : Submodule ℂ Mat := W₀.map (LinearMap.mulLeft ℂ Q)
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
  intro W V Q f₁ W₀ U' KB
  have hBP : B * P = 0 := by
    ext i j
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h2 : (B * P) i j = (B *ᵥ P.col j) i := by
      rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    rw [h2, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hBQ : B * Q = B := by simp [Q, Matrix.mul_sub, hBP]
  have hQB_iff : ∀ Z : Mat, Q * Z = 0 ↔ B * Z = 0 := fun Z ↦ by
    constructor
    · intro hQZ; rw [← hBQ, Matrix.mul_assoc, hQZ, Matrix.mul_zero]
    · intro hBZ
      have hPZ : P * Z = Z := by
        ext i j
        have hcol : Z.col j ∈ LinearMap.range P.mulVecLin := by
          rw [hPrange]; change B *ᵥ Z.col j = 0
          rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, hBZ, Matrix.zero_mulVec]
        obtain ⟨v, hv⟩ := hcol
        have hfix : P *ᵥ Z.col j = Z.col j := by
          rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
        have h2 : (P * Z) i j = (P *ᵥ Z.col j) i := by
          rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
        rw [h2, congrFun hfix i]; rfl
      simp [Q, Matrix.sub_mul, hPZ]
  have hW₀_mem : ∀ Z, Z ∈ W₀ ↔ Z ∈ W ∧ Q * Z * Q = 0 := fun Z ↦ by
    simp only [W₀, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f₁, rectTwoSidedMul, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨by rintro ⟨⟨Z, hZW⟩, hQZQ, rfl⟩; exact ⟨hZW, hQZQ⟩,
      fun ⟨hZW, hQZQ⟩ ↦ ⟨⟨Z, hZW⟩, hQZQ, rfl⟩⟩
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker f₁
  have hran₁ : LinearMap.range f₁ = W.map (rectTwoSidedMul Q Q) := by ext M; simp [f₁]
  have hW₀_fin : Module.finrank ℂ W₀ = Module.finrank ℂ (LinearMap.ker f₁) :=
    Submodule.finrank_map_subtype_eq W (LinearMap.ker f₁)
  let f₂ : W₀ →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Q).domRestrict W₀
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker f₂
  have hran₂ : LinearMap.range f₂ = U' := by ext M; simp [f₂, U']
  have hker₂ : (LinearMap.ker f₂).map W₀.subtype = KB := by
    ext Z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f₂, LinearMap.mulLeft_apply, KB, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨Z, hZ₀⟩, hQZ, rfl⟩; exact ⟨((hW₀_mem Z).mp hZ₀).1, (hQB_iff Z).mp hQZ⟩
    · rintro ⟨hZW, hBZ⟩
      have hQZ : Q * Z = 0 := (hQB_iff Z).mpr hBZ
      exact ⟨⟨Z, (hW₀_mem Z).mpr ⟨hZW, by rw [hQZ, Matrix.zero_mul]⟩⟩, hQZ, rfl⟩
  have hker₂_fin : Module.finrank ℂ (LinearMap.ker f₂) = Module.finrank ℂ KB := by
    rw [← Submodule.finrank_map_subtype_eq W₀ (LinearMap.ker f₂), hker₂]
  have hsum_dim : Module.finrank ℂ W =
      Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
        Module.finrank ℂ U' + Module.finrank ℂ KB := by
    rw [hran₁] at hrn₁; rw [hran₂] at hrn₂; omega
  have hQZ_eq_QZP : ∀ Z ∈ W₀, Q * Z = Q * Z * P := fun Z hZ ↦ by
    have hQZQ : Q * Z * Q = 0 := ((hW₀_mem Z).mp hZ).2
    have h1 : Q * Z * (Q + P) = Q * Z := by simp [Q]
    rw [Matrix.mul_add, hQZQ, zero_add] at h1; exact h1.symm
  have hU'_le : U' ≤ LinearMap.range (rectTwoSidedMul Q P) := by
    rintro _ ⟨Z, hZ, rfl⟩; exact ⟨Z, (hQZ_eq_QZP Z hZ).symm⟩
  have hU'_rank : ∀ M ∈ U', M ≠ 0 → 2 ≤ M.rank := by
    rintro _ ⟨Z, hZ, rfl⟩ hne
    have hBZne : B * Z ≠ 0 := fun h0 ↦ hne ((hQB_iff Z).mpr h0)
    have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI
      (mul_mem_orth_conjKrausSpan K hB ((hW₀_mem Z).mp hZ).1) hBZne
    have hle : (B * Z).rank ≤ (Q * Z).rank := by
      rw [← hBQ, Matrix.mul_assoc]; exact Matrix.rank_mul_le_right B (Q * Z)
    change 2 ≤ (Q * Z).rank; omega
  have hU'_bound : Module.finrank ℂ U' ≤ (B.rank - 1) * (P.rank - 1) := by
    let gB : W₀ →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict W₀
    have hgBrn := LinearMap.finrank_range_add_finrank_ker gB
    have hker_eq : LinearMap.ker gB = LinearMap.ker f₂ := by
      ext ⟨Z, hZ⟩; simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, gB, f₂,
        LinearMap.mulLeft_apply]; exact (hQB_iff Z).symm
    have hU'_eq : Module.finrank ℂ U' = Module.finrank ℂ (LinearMap.range gB) := by
      rw [hker_eq] at hgBrn; rw [hran₂] at hrn₂; omega
    rw [hU'_eq]
    refine finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := P) (t := 1) ?_ ?_
    · rintro _ ⟨⟨Z, hZ⟩, rfl⟩
      refine ⟨Z, ?_⟩; change B * Z * P = B * Z
      rw [← hBQ, Matrix.mul_assoc B Q Z, Matrix.mul_assoc B (Q * Z) P, ← hQZ_eq_QZP Z hZ]
    · rintro _ ⟨⟨Z, hZ⟩, rfl⟩ hne
      exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
        (mul_mem_orth_conjKrausSpan K hB ((hW₀_mem Z).mp hZ).1) hne
  let KBadj : Submodule ℂ Mat :=
    { carrier := {Z | Z ∈ W ∧ Z * Bᴴ = 0}
      add_mem' := fun h1 h2 ↦ ⟨W.add_mem h1.1 h2.1, by rw [Matrix.add_mul, h1.2, h2.2, add_zero]⟩
      zero_mem' := ⟨W.zero_mem, by simp⟩
      smul_mem' := fun c _ hZ ↦ ⟨W.smul_mem c hZ.1, by rw [Matrix.smul_mul, hZ.2, smul_zero]⟩ }
  have hKBadj_fin : Module.finrank ℂ KBadj = Module.finrank ℂ KB :=
    finrank_eq_of_conjTranspose_iff_kc
      (fun M hM ↦ ⟨conjTranspose_mem_orth_confSpan_kc K hM.1, by
        rw [← Matrix.conjTranspose_mul, show B * M = 0 from hM.2, Matrix.conjTranspose_zero]⟩)
      (fun M hM ↦ ⟨conjTranspose_mem_orth_confSpan_kc K hM.1, by
        change B * Mᴴ = 0
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hM.2⟩)
  have hZP : ∀ Z ∈ KBadj, Z * P = Z := fun Z hZ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hZ.2
    have hQZh : Q * Zᴴ = 0 := (hQB_iff Zᴴ).mpr hBZh
    have hPZh : P * Zᴴ = Zᴴ := (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQZh)).symm
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using
      congrArg Matrix.conjTranspose hPZh
  have hKB_bound :
      Module.finrank ℂ KB ≤ (B.rank - 1) * (P.rank - 1) +
        Module.finrank ℂ (projSupportedSubmodule W P) := by
    let f' : KBadj →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict KBadj
    have hrn' := LinearMap.finrank_range_add_finrank_ker f'
    have hran' : Module.finrank ℂ (LinearMap.range f') ≤ (B.rank - 1) * (P.rank - 1) :=
      finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := P) (t := 1)
        (by
          rintro _ ⟨⟨Z, hZ⟩, rfl⟩
          exact ⟨Z, by simp [f', rectTwoSidedMul, Matrix.mul_assoc, hZP Z hZ]⟩)
        (by
          rintro _ ⟨⟨Z, hZ⟩, rfl⟩ hne
          exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
            (mul_mem_orth_conjKrausSpan K hB hZ.1) hne)
    have hker' : Module.finrank ℂ (LinearMap.ker f') ≤
        Module.finrank ℂ (projSupportedSubmodule W P) := by
      rw [← Submodule.finrank_map_subtype_eq KBadj (LinearMap.ker f')]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨⟨Z, hZ⟩, hBZ, rfl⟩
      have hQZ : Q * Z = 0 := (hQB_iff Z).mpr hBZ
      have hPZ : P * Z = Z := (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQZ)).symm
      exact ⟨hZ.1, hPZ, hZP Z hZ⟩
    omega
  have hKB_le_U' : P.rank ≤ 3 → Module.finrank ℂ KB ≤ Module.finrank ℂ U' := fun hP3 ↦ by
    have hWP0 := finrank_projSupportedSubmodule_eq_zero_of_rank_le_three K hPI hPh hP3
    let gQ : KBadj →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Q).domRestrict KBadj
    have hgQ_inj : Function.Injective gQ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨Z, hZ⟩ hQZ
      apply Subtype.ext; dsimp only
      have hQZ' : Q * Z = 0 := hQZ
      have hPZ : P * Z = Z := (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQZ')).symm
      have hmem : Z ∈ projSupportedSubmodule W P := ⟨hZ.1, hPZ, hZP Z hZ⟩
      have hbot : projSupportedSubmodule W P = ⊥ := Submodule.finrank_eq_zero.mp hWP0
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
    have hgQ_le : LinearMap.range gQ ≤ U' := by
      rintro _ ⟨⟨Z, hZ⟩, rfl⟩
      have hZQ : Z * Q = 0 := by simp [Q, Matrix.mul_sub, hZP Z hZ]
      exact ⟨Z, (hW₀_mem Z).mpr ⟨hZ.1, by rw [Matrix.mul_assoc, hZQ, Matrix.mul_zero]⟩, rfl⟩
    rw [← hKBadj_fin, ← LinearMap.finrank_range_of_inj hgQ_inj]
    exact Submodule.finrank_mono hgQ_le
  have hprod_mem : ∀ A ∈ wordSpan K 1, A * P = 0 → ∀ M ∈ U',
      A * M ∈ (V ⊓ LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) := by
    rintro A hA hAP _ ⟨Z, hZ, rfl⟩
    have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
    have hAM : A * (Q * Z) = A * Z := by rw [← Matrix.mul_assoc, hAQ]
    have hAM_P : A * (Q * Z) = (A * Z) * P := by
      rw [hQZ_eq_QZP Z hZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAQ]
    exact ⟨hAM.symm ▸ mul_mem_orth_conjKrausSpan K hA ((hW₀_mem Z).mp hZ).1, A * Z, hAM_P.symm⟩
  exact ⟨hsum_dim, hU'_le, hU'_rank, hU'_bound, hKB_bound, hKB_le_U', hprod_mem⟩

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
      have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      rw [← Matrix.finrank_range_mulVecLin B] at hB2; omega
    have hQ2 : (1 - P).rank = 2 := by rw [rank_one_sub_idem_kc hPidem, hP4]
    let gP := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
    have hrnP := LinearMap.finrank_range_add_finrank_ker gP
    have hranP : LinearMap.range gP = (wordSpan K 1).map (LinearMap.mulRight ℂ P) := by
      ext M; simp [gP]
    have hkerP : (LinearMap.ker gP).map (wordSpan K 1).subtype =
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
      ext A; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, gP, LinearMap.mulRight_apply, Submodule.mem_inf]
      exact ⟨by rintro ⟨⟨A, hA⟩, hAP, rfl⟩; exact ⟨hA, hAP⟩,
        fun ⟨hA, hAP⟩ ↦ ⟨⟨A, hA⟩, hAP, rfl⟩⟩
    have hsumP : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) +
        Module.finrank ℂ
          (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _) =
        krausRank K := by
      rw [← hranP, ← hkerP, Submodule.finrank_map_subtype_eq]; exact hrnP
    by_cases hKP4 : 4 ≤ Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _)
    · have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
        fun A hA hAP hAne ↦ by
          have hApos := one_le_rank_of_ne_zero_kc hAne
          have hAQ : A * (1 - P) = A := by simp [Matrix.mul_sub, hAP]
          have hAle : A.rank ≤ (1 - P).rank := hAQ ▸ Matrix.rank_mul_le_right A (1 - P)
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
  have hBPpos := one_le_rank_of_ne_zero_kc hBPne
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
      have hBpos := one_le_rank_of_ne_zero_kc hBne
      have hB2 : B.rank = 2 := by have := h1 B hB; omega
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
      have hP3 : P.rank = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        rw [← Matrix.finrank_range_mulVecLin B] at hB2; omega
      have hQ2 : (1 - P).rank = 2 := by rw [rank_one_sub_idem_kc hPidem, hP3]
      have hZ₀range : LinearMap.range Z₀.mulVecLin = LinearMap.range P.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [hPrange]
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, hBZ₀, Matrix.zero_mulVec]
        · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
          omega
      set KP : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
        wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
      have hKP_ge3 : 3 ≤ Module.finrank ℂ KP := by
        have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ₀
        rw [hZ₀3] at hker
        have hkeq : (LinearMap.ker ((LinearMap.mulRight ℂ Z₀).domRestrict (wordSpan K 1))).map
            (wordSpan K 1).subtype = KP := by
          ext A; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
            Submodule.coe_subtype, LinearMap.mulRight_apply, KP, Submodule.mem_inf]
          have hiff : A * Z₀ = 0 ↔ A * P = 0 := by
            constructor <;> intro h0 <;> ext i j
            · obtain ⟨w, hw⟩ : P.col j ∈ LinearMap.range Z₀.mulVecLin :=
                hZ₀range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
              have h2 : (A * P) i j = (A *ᵥ P.col j) i := by
                rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec,
                  Matrix.mulVec_single_one]; rfl
              rw [h2, ← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0,
                Matrix.zero_mulVec]; rfl
            · obtain ⟨w, hw⟩ : Z₀.col j ∈ LinearMap.range P.mulVecLin :=
                hZ₀range ▸ ⟨Pi.single j 1, by ext a; simp⟩
              have h2 : (A * Z₀) i j = (A *ᵥ Z₀.col j) i := by
                rw [← Matrix.mulVec_single_one Z₀ j, Matrix.mulVec_mulVec,
                  Matrix.mulVec_single_one]; rfl
              rw [h2, ← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0,
                Matrix.zero_mulVec]; rfl
          exact ⟨by rintro ⟨⟨A, hA⟩, h0, rfl⟩; exact ⟨hA, hiff.mp h0⟩,
            fun ⟨hA, h0⟩ ↦ ⟨⟨A, hA⟩, hiff.mpr h0, rfl⟩⟩
        rw [← hkeq, Submodule.finrank_map_subtype_eq]; omega
      have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
        fun A hA hAP hAne ↦ by
          have hApos := one_le_rank_of_ne_zero_kc hAne
          have hAQ : A * (1 - P) = A := by simp [Matrix.mul_sub, hAP]
          have hAle : A.rank ≤ (1 - P).rank := hAQ ▸ Matrix.rank_mul_le_right A (1 - P)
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
