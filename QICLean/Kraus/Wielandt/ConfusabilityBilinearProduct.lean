/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression

/-!
# Eigenvalue bilinear product bound and complete \(D = 6, r \ge 14\) zero-error closure

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file develops **Engine 5** (the
eigenvalue bilinear product lower bound) and uses it to close all-shot and regularized zero-error
capacity unconditionally at \(D = 6\) for every \(\operatorname{krausRank}(K) \ge 14\), together
with a sharpened \(D = 5, \operatorname{krausRank}(K) \ge 12\) codimension bound:

1. **Eigenvalue bilinear vector-span bound:** if \(K_{\mathrm{sub}} \subseteq M_D(\mathbb{C})\)
   has dimension \(k \ge 1\) and every nonzero \(A \in K_{\mathrm{sub}}\) is injective on a
   subspace \(R \supseteq F\) with \(\dim_{\mathbb{C}} F \ge 2\), then an eigenvalue of
   \(e_1^{-1} \circ e_2\) forces
   \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A v : A \in K_{\mathrm{sub}},
   v \in F\} \ge k + 1\).
2. **Rank-three bilinear matrix-product bound:** for complementary orthogonal projections
   \(P + Q = 1\) of rank \(3\) each, a subspace \(K_P\) of dimension \(k \ge 1\) whose nonzero
   elements are injective on \(\operatorname{ran} Q\), and a subspace
   \(U \subseteq \operatorname{ran}(C \mapsto Q C P)\) of dimension at least \(3\) whose nonzero
   elements have rank at least \(2\),
   \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in K_P, M \in U\} \ge 2k + 1\).
3. **Complete \(D = 6, \operatorname{krausRank}(K) \ge 14\) closure:** coupling Engine 5 with
   Engine 4 proves \(\dim_{\mathbb{C}} S(K)^\perp \le 8\) in the rank-\(\ge 3\) Kraus branch when
   \(S(K)^\perp\) contains a rank-\(3\) element, hence unconditionally
   \(\dim_{\mathbb{C}} S(K)^\perp \le 10\), \(\dim_{\mathbb{C}} S(K) \ge 26\), and
   \(C_0(E_K) = 0\) (and likewise for every positivity-improving power \(E_K^n\) with
   \(\operatorname{krausRank}(K^{[n]}) \ge 14\)).
4. **Sharpened \(D = 5, \operatorname{krausRank}(K) \ge 12\) bound:** the same rank-\(2\)
   bilinear argument gives \(\dim_{\mathbb{C}} S(K)^\perp \le 4\).

**Scope restriction (general dimension \(D \ge 6\)):** this module closes \(D = 6\) completely for
\(\operatorname{krausRank}(K^{[n]}) \ge 14\), leaving only
\(11 \le \operatorname{krausRank}(K^{[n]}) \le 13\) open at \(D = 6\); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_mulVec_span_ge_add_one`,
  `Kraus.finrank_mulSpan_ge_two_mul_add_one_of_rank_three`.
* In `Kraus`:
`finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_fourteen_le_krausRank_of_rank_ge_three`
  (rank-\(\ge 3\) Kraus branch),
  `Kraus.finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_fourteen_le_krausRank`,
  `Kraus.twentySix_le_finrank_confusabilitySpan_of_eq_six_of_fourteen_le_krausRank`,
  `Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_fourteen_le_krausRank`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_krausRank` (and `_pow`).
* `Kraus.finrank_orthogonal_confusabilitySpan_le_four_of_eq_five_of_twelve_le_krausRank`.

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

private lemma one_le_rank_of_ne_zero_bp {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_bp : (1 : Mat).rank = D := by
  rw [← Matrix.finrank_range_mulVecLin]
  have htop : LinearMap.range (1 : Mat).mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma finrank_orth_add_confSpan_bp {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma rank_one_sub_idem_bp {P : Mat} (hPidem : P * P = P) :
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

private lemma inj_on_range_of_mul_proj_zero_rank_bp {P A : Mat}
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

private lemma rank_sub_vecMulVec_le_bp {P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    {x : Fin D → ℂ} (hxP : x ∈ LinearMap.range P.mulVecLin) (hxne : x ≠ 0) :
    ∃ P' : Mat, P'.rank ≤ P.rank - 1 ∧
      ∀ M : Mat, M * P = M → M *ᵥ x = 0 → M * P' = M := by
  have hPx : P *ᵥ x = x := by
    obtain ⟨w, rfl⟩ := hxP
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
  have hnorm_pos : (0 : ℝ) < ∑ a : Fin D, ‖x a‖ ^ 2 := by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hxne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩
  let c : ℂ := ((∑ a : Fin D, ‖x a‖ ^ 2 : ℝ) : ℂ)⁻¹
  have hdot_x : dotProduct (star x) x = ((∑ a : Fin D, ‖x a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc_dot : c * dotProduct (star x) x = 1 := by
    rw [hdot_x]; exact inv_mul_cancel₀ (by exact_mod_cast hnorm_pos.ne')
  let P' : Mat := P - c • vecMulVec x (star x)
  have hPP' : P * P' = P' := by
    simp only [P', Matrix.mul_sub, hPidem, Matrix.mul_smul, Matrix.mul_vecMulVec, hPx]
  have hP'h : P'ᴴ = P' := by
    simp only [P', Matrix.conjTranspose_sub, hPh, Matrix.conjTranspose_smul]
    congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
      star_mul', c, RCLike.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_conj, smul_eq_mul]
    ring
  have hP'x : P' *ᵥ x = 0 := by
    funext i
    simp only [P', Matrix.sub_mulVec, hPx, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul]
    calc x i - c * (x i * dotProduct (star x) x)
        = x i - (c * dotProduct (star x) x) * x i := by ring
      _ = 0 := by rw [hc_dot]; ring
  have hlt : LinearMap.range P'.mulVecLin < LinearMap.range P.mulVecLin := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rintro _ ⟨v, rfl⟩; refine ⟨P' *ᵥ v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP']; rfl
    · obtain ⟨v, hv⟩ := heq.symm ▸ hxP
      have h0 : dotProduct (star x) (P' *ᵥ v) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← hP'h, ← Matrix.star_mulVec, hP'x, star_zero,
          zero_dotProduct]
      rw [show P' *ᵥ v = x from hv, hdot_x] at h0
      exact hnorm_pos.ne' (by exact_mod_cast h0)
  have hrank_lt : P'.rank < P.rank := by
    simpa only [Matrix.finrank_range_mulVecLin] using Submodule.finrank_lt_finrank_of_lt hlt
  refine ⟨P', by omega, fun M hMP hMx ↦ ?_⟩
  ext i j; simp [P', Matrix.mul_sub, hMP, Matrix.mul_vecMulVec, hMx]

private lemma finrank_ker_mulRight_proj_ge_and_orth_eq {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B Z₀ P : Mat} (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hBZ₀ : B * Z₀ = 0) (hPh : Pᴴ = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hZ₀P : Z₀.rank = P.rank) :
    krausRank K - (D - 1) * (Z₀.rank - 1) ≤
      Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) ∧
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) +
      krausRank K =
    D * P.rank + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) := by
  have hZ₀range : LinearMap.range Z₀.mulVecLin = LinearMap.range P.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [hPrange]
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hBZ₀, Matrix.zero_mulVec]
    · simpa only [Matrix.finrank_range_mulVecLin] using hZ₀P
  set KP : Submodule ℂ Mat := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hge : krausRank K - (D - 1) * (Z₀.rank - 1) ≤ Module.finrank ℂ KP := by
    have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ₀
    have hkeq : (LinearMap.ker ((LinearMap.mulRight ℂ Z₀).domRestrict (wordSpan K 1))).map
        (wordSpan K 1).subtype = KP := by
      ext A; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, LinearMap.mulRight_apply, KP, Submodule.mem_inf]
      have hiff : A * Z₀ = 0 ↔ A * P = 0 := by
        constructor <;> intro h0 <;> ext i j
        · obtain ⟨w, hw⟩ : P.col j ∈ LinearMap.range Z₀.mulVecLin :=
            hZ₀range.symm ▸ ⟨Pi.single j 1, by ext a; simp⟩
          have h2 : (A * P) i j = (A *ᵥ P.col j) i := by
            rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
          rw [h2, ← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]; rfl
        · obtain ⟨w, hw⟩ : Z₀.col j ∈ LinearMap.range P.mulVecLin :=
            hZ₀range ▸ ⟨Pi.single j 1, by ext a; simp⟩
          have h2 : (A * Z₀) i j = (A *ᵥ Z₀.col j) i := by
            rw [← Matrix.mulVec_single_one Z₀ j, Matrix.mulVec_mulVec,
              Matrix.mulVec_single_one]; rfl
          rw [h2, ← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]; rfl
      exact ⟨by rintro ⟨⟨A, hA⟩, h0, rfl⟩; exact ⟨hA, hiff.mp h0⟩,
        fun ⟨hA, h0⟩ ↦ ⟨⟨A, hA⟩, hiff.mpr h0, rfl⟩⟩
    rw [← hkeq, Submodule.finrank_map_subtype_eq]; exact hker
  have heq : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) + krausRank K =
      D * P.rank + Module.finrank ℂ KP := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
    rw [hPh] at hident
    let gP := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
    have hrnP := LinearMap.finrank_range_add_finrank_ker gP
    have hranP : LinearMap.range gP = (wordSpan K 1).map (LinearMap.mulRight ℂ P) := by
      ext M; simp [gP]
    have hkerP : (LinearMap.ker gP).map (wordSpan K 1).subtype = KP := by
      ext A; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, gP, LinearMap.mulRight_apply, KP, Submodule.mem_inf]
      exact ⟨by rintro ⟨⟨A, hA⟩, hAP, rfl⟩; exact ⟨hA, hAP⟩,
        fun ⟨hA, hAP⟩ ↦ ⟨⟨A, hA⟩, hAP, rfl⟩⟩
    rw [hranP, ← Submodule.finrank_map_subtype_eq (wordSpan K 1) (LinearMap.ker gP), hkerP] at hrnP
    change Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) +
      Module.finrank ℂ KP = krausRank K at hrnP
    omega
  exact ⟨hge, heq⟩

/-! ### Engine 5: Eigenvalue bilinear product bounds -/

/-- **Eigenvalue bilinear vector-span lower bound over \(\mathbb{C}\).** If
\(K_{\mathrm{sub}} \subseteq M_D(\mathbb{C})\) has dimension \(k \ge 1\) and every nonzero
\(A \in K_{\mathrm{sub}}\) is injective on \(R \supseteq F\) with \(\dim_{\mathbb{C}} F \ge 2\),
then \(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A v : A \in K_{\mathrm{sub}},
v \in F\} \ge k + 1\). -/
theorem finrank_mulVec_span_ge_add_one {Ksub : Submodule ℂ Mat}
    {R F : Submodule ℂ (Fin D → ℂ)} (hFR : F ≤ R)
    (hKpos : 1 ≤ Module.finrank ℂ Ksub) (hF2 : 2 ≤ Module.finrank ℂ F)
    (hinj : ∀ A ∈ Ksub, A ≠ 0 → ∀ v ∈ R, A *ᵥ v = 0 → v = 0) :
    Module.finrank ℂ Ksub + 1 ≤
      Module.finrank ℂ (Submodule.span ℂ {w : Fin D → ℂ | ∃ A ∈ Ksub, ∃ v ∈ F, w = A *ᵥ v}) := by
  set S_out := Submodule.span ℂ {w : Fin D → ℂ | ∃ A ∈ Ksub, ∃ v ∈ F, w = A *ᵥ v}
  let bF := Module.finBasis ℂ F
  let v₁ : Fin D → ℂ := (bF ⟨0, by omega⟩ : Fin D → ℂ)
  let v₂ : Fin D → ℂ := (bF ⟨1, by omega⟩ : Fin D → ℂ)
  have hv₁F : v₁ ∈ F := (bF ⟨0, by omega⟩).property
  have hv₂F : v₂ ∈ F := (bF ⟨1, by omega⟩).property
  have hv₁ne : v₁ ≠ 0 := fun h0 ↦ bF.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
  have hv₂_ind : ∀ μ : ℂ, v₂ - μ • v₁ ≠ 0 := fun μ h0 ↦ by
    have hsub : bF ⟨1, by omega⟩ - μ • bF ⟨0, by omega⟩ = 0 := Subtype.ext h0
    have h1 := congrArg (fun z ↦ bF.repr z ⟨1, by omega⟩) hsub
    simp [bF.repr_self] at h1
  let e₁ : Ksub →ₗ[ℂ] S_out :=
    { toFun := fun A ↦ ⟨A.val *ᵥ v₁, Submodule.subset_span ⟨A.val, A.property, v₁, hv₁F, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mulVec])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
  let e₂ : Ksub →ₗ[ℂ] S_out :=
    { toFun := fun A ↦ ⟨A.val *ᵥ v₂, Submodule.subset_span ⟨A.val, A.property, v₂, hv₂F, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mulVec])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
  have he₁_inj : Function.Injective e₁ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
    apply Subtype.ext; dsimp only; by_contra hAne
    exact hv₁ne (hinj A hA hAne v₁ (hFR hv₁F) (congrArg Subtype.val h0))
  have hge : Module.finrank ℂ Ksub ≤ Module.finrank ℂ S_out := by
    rw [← LinearMap.finrank_range_of_inj he₁_inj]; exact Submodule.finrank_le _
  by_contra hlt
  have heq : Module.finrank ℂ (LinearMap.range e₁) = Module.finrank ℂ S_out := by
    rw [LinearMap.finrank_range_of_inj he₁_inj]; omega
  have he₁_surj : Function.Surjective e₁ :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq heq)
  let eqv : Ksub ≃ₗ[ℂ] S_out := LinearEquiv.ofBijective e₁ ⟨he₁_inj, he₁_surj⟩
  let T : Module.End ℂ Ksub := eqv.symm.toLinearMap.comp e₂
  have : Nontrivial Ksub := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨⟨A, hA⟩, hAeig⟩ := hμ.exists_hasEigenvector
  have hAne : A ≠ 0 := fun h0 ↦ hAeig.2 (Subtype.ext h0)
  have hvec : A *ᵥ v₂ = μ • (A *ᵥ v₁) := by
    have h1 : eqv (T ⟨A, hA⟩) = μ • eqv ⟨A, hA⟩ := by rw [hAeig.apply_eq_smul, eqv.map_smul]
    have h2 : eqv (T ⟨A, hA⟩) = e₂ ⟨A, hA⟩ := eqv.apply_symm_apply (e₂ ⟨A, hA⟩)
    have h3 : eqv ⟨A, hA⟩ = e₁ ⟨A, hA⟩ := rfl
    rw [h2, h3] at h1
    exact congrArg Subtype.val h1
  have hzero : A *ᵥ (v₂ - μ • v₁) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hvec, sub_self]
  exact hv₂_ind μ (hinj A hA hAne (v₂ - μ • v₁) (hFR (F.sub_mem hv₂F (F.smul_mem μ hv₁F))) hzero)

/-- **Eigenvalue bilinear matrix-product lower bound for rank-three complementary projections.**
For orthogonal projections \(P + Q = 1\) of rank \(3\) each, a subspace
\(K_P \subseteq M_D(\mathbb{C})\) of dimension \(k \ge 1\) whose nonzero elements are injective on
\(\operatorname{ran} Q\), and a subspace \(U \subseteq \operatorname{ran}(C \mapsto Q C P)\) of
dimension at least \(3\) whose nonzero elements have rank at least \(2\),
\(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in K_P, M \in U\} \ge 2k + 1\). -/
theorem finrank_mulSpan_ge_two_mul_add_one_of_rank_three
    {P Q : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P) (hQ : Q = 1 - P)
    (hP3 : P.rank = 3) (hQ3 : Q.rank = 3)
    {KP U : Submodule ℂ Mat}
    (hKP_pos : 1 ≤ Module.finrank ℂ KP)
    (hKP_inj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin, A *ᵥ v = 0 → v = 0)
    (hU_le : U ≤ LinearMap.range (rectTwoSidedMul Q P))
    (hU_dim : 3 ≤ Module.finrank ℂ U)
    (hU_rank : ∀ M ∈ U, M ≠ 0 → 2 ≤ M.rank) :
    2 * Module.finrank ℂ KP + 1 ≤
      Module.finrank ℂ (Submodule.span ℂ {X : Mat | ∃ A ∈ KP, ∃ M ∈ U, X = A * M}) := by
  set ProdSpan := Submodule.span ℂ {X : Mat | ∃ A ∈ KP, ∃ M ∈ U, X = A * M}
  let RP := LinearMap.range P.mulVecLin
  let RQ := LinearMap.range Q.mulVecLin
  have hQidem : Q * Q = Q := by simp [hQ, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hU_QM : ∀ M ∈ U, Q * M = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU_le hM
    change Q * (Q * C * P) = Q * C * P; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem]
  have hU_MP : ∀ M ∈ U, M * P = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU_le hM
    change Q * C * P * P = Q * C * P; rw [Matrix.mul_assoc (Q * C), hPidem]
  have hU_mem_RQ : ∀ M ∈ U, ∀ v : Fin D → ℂ, M *ᵥ v ∈ RQ := fun M hM v ↦
    ⟨M *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU_QM M hM]⟩
  have hex_x : ∃ x ∈ RP, x ≠ 0 ∧ ∃ M₀ ∈ U, M₀ ≠ 0 ∧ M₀ *ᵥ x = 0 := by
    have hRP3 : Module.finrank ℂ RP = 3 := by
      simpa only [RP, Matrix.finrank_range_mulVecLin] using hP3
    let bP := Module.finBasisOfFinrankEq ℂ RP hRP3
    let p₀ : Fin D → ℂ := (bP ⟨0, by omega⟩ : Fin D → ℂ)
    let p₁ : Fin D → ℂ := (bP ⟨1, by omega⟩ : Fin D → ℂ)
    let e₀ : U →ₗ[ℂ] RQ :=
      { toFun := fun M ↦ ⟨M.val *ᵥ p₀, hU_mem_RQ M.val M.property p₀⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mulVec])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
    let e₁ : U →ₗ[ℂ] RQ :=
      { toFun := fun M ↦ ⟨M.val *ᵥ p₁, hU_mem_RQ M.val M.property p₁⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mulVec])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
    by_cases hker : LinearMap.ker e₀ = ⊥
    · have he₀_inj : Function.Injective e₀ := LinearMap.ker_eq_bot.mp hker
      have he₀_surj : Function.Surjective e₀ := by
        rw [← LinearMap.range_eq_top]
        refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
        rw [LinearMap.finrank_range_of_inj he₀_inj]
        simp only [RQ, Matrix.finrank_range_mulVecLin]
        omega
      let eqv : U ≃ₗ[ℂ] RQ := LinearEquiv.ofBijective e₀ ⟨he₀_inj, he₀_surj⟩
      let T : Module.End ℂ U := eqv.symm.toLinearMap.comp e₁
      have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨⟨M₀, hM₀⟩, hMeig⟩ := hμ.exists_hasEigenvector
      have hM₀ne : M₀ ≠ 0 := fun h0 ↦ hMeig.2 (Subtype.ext h0)
      have hval : M₀ *ᵥ p₁ = μ • (M₀ *ᵥ p₀) := by
        have h1 : eqv (T ⟨M₀, hM₀⟩) = μ • eqv ⟨M₀, hM₀⟩ := by
          rw [hMeig.apply_eq_smul, eqv.map_smul]
        have h2 : eqv (T ⟨M₀, hM₀⟩) = e₁ ⟨M₀, hM₀⟩ := eqv.apply_symm_apply (e₁ ⟨M₀, hM₀⟩)
        have h3 : eqv ⟨M₀, hM₀⟩ = e₀ ⟨M₀, hM₀⟩ := rfl
        rw [h2, h3] at h1
        exact congrArg Subtype.val h1
      refine ⟨p₁ - μ • p₀,
        RP.sub_mem (bP ⟨1, by omega⟩).property (RP.smul_mem μ (bP ⟨0, by omega⟩).property),
        fun h0 ↦ ?_, M₀, hM₀, hM₀ne, by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hval, sub_self]⟩
      have hsub : bP ⟨1, by omega⟩ - μ • bP ⟨0, by omega⟩ = 0 := Subtype.ext h0
      have h1 := congrArg (fun z ↦ bP.repr z ⟨1, by omega⟩) hsub
      simp [bP.repr_self] at h1
    · obtain ⟨⟨M₀, hM₀⟩, hM₀ker, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      exact ⟨p₀, (bP ⟨0, by omega⟩).property, fun h0 ↦ bP.ne_zero ⟨0, by omega⟩ (Subtype.ext h0),
        M₀, hM₀, fun h0 ↦ hM₀ne (Subtype.ext h0), congrArg Subtype.val hM₀ker⟩
  obtain ⟨x, hxRP, hxne, M₀, hM₀U, hM₀ne, hM₀x⟩ := hex_x
  let evU : U →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun M ↦ M.val *ᵥ x
      map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
      map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
  set Fx : Submodule ℂ (Fin D → ℂ) := LinearMap.range evU
  have hFx_le : Fx ≤ RQ := by rintro _ ⟨⟨M, hM⟩, rfl⟩; exact hU_mem_RQ M hM x
  have hFx_pos : 1 ≤ Module.finrank ℂ Fx := by
    by_contra h0
    have hbot : Fx = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨P', hP'le, hP'fix⟩ := rank_sub_vecMulVec_le_bp hPh hPidem hxRP hxne
    have hUle' : U ≤ LinearMap.range (rectTwoSidedMul Q P') := fun M hM ↦ by
      have hMx : M *ᵥ x = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨⟨M, hM⟩, rfl⟩)
      exact ⟨M, by change Q * M * P' = M; rw [hU_QM M hM, hP'fix M (hU_MP M hM) hMx]⟩
    have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := P') (t := 1)
      hUle' (fun M hM hne ↦ by have := hU_rank M hM hne; omega)
    rw [hQ3] at hle; rw [hP3] at hP'le; omega
  let evP : ProdSpan →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun X ↦ X.val *ᵥ x
      map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
      map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
  have hrnP := LinearMap.finrank_range_add_finrank_ker evP
  by_cases hFx2 : 2 ≤ Module.finrank ℂ Fx
  · have hspan_le : Submodule.span ℂ {w : Fin D → ℂ | ∃ A ∈ KP, ∃ v ∈ Fx, w = A *ᵥ v} ≤
        LinearMap.range evP := by
      rw [Submodule.span_le]; rintro _ ⟨A, hA, _, ⟨⟨M, hM⟩, rfl⟩, rfl⟩
      exact ⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hM, rfl⟩⟩, by
        simp [evP, evU, Matrix.mulVec_mulVec]⟩
    have hran_ge : Module.finrank ℂ KP + 1 ≤ Module.finrank ℂ (LinearMap.range evP) :=
      (finrank_mulVec_span_ge_add_one hFx_le hKP_pos hFx2 hKP_inj).trans
        (Submodule.finrank_mono hspan_le)
    obtain ⟨y, hy⟩ : ∃ y : Fin D → ℂ, M₀ *ᵥ y ≠ 0 := by
      by_contra hall; push Not at hall; apply hM₀ne; ext i j
      simpa [Matrix.mulVec_single_one] using congrFun (hall (Pi.single j 1)) i
    let ιM₀ : KP →ₗ[ℂ] LinearMap.ker evP :=
      { toFun := fun A ↦ ⟨⟨A.val * M₀, Submodule.subset_span ⟨A.val, A.property, M₀, hM₀U, rfl⟩⟩,
          by change (A.val * M₀) *ᵥ x = 0; rw [← Matrix.mulVec_mulVec, hM₀x, Matrix.mulVec_zero]⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (Matrix.add_mul _ _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (Matrix.smul_mul _ _ _)) }
    have hι_inj : Function.Injective ιM₀ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
      apply Subtype.ext; dsimp only; by_contra hAne
      have hAM0 : A * M₀ = 0 := congrArg (Subtype.val ∘ Subtype.val) h0
      have hAy : A *ᵥ (M₀ *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, hAM0, Matrix.zero_mulVec]
      exact hy (hKP_inj A hA hAne (M₀ *ᵥ y) (hU_mem_RQ M₀ hM₀U y) hAy)
    have := LinearMap.finrank_le_finrank_of_injective hι_inj
    omega
  · have hUx_dim : 2 ≤ Module.finrank ℂ (LinearMap.ker evU) := by
      have hrnU := LinearMap.finrank_range_add_finrank_ker evU
      change Module.finrank ℂ Fx + _ = _ at hrnU; omega
    obtain ⟨y, hyRP, hy_not⟩ : ∃ y ∈ RP, y ∉ Submodule.span ℂ {x} := by
      by_contra hall; push Not at hall
      have hle : RP ≤ Submodule.span ℂ {x} := fun v hv ↦ hall v hv
      have h1 := (Submodule.finrank_mono hle).trans (finrank_span_singleton hxne).le
      simp only [RP, Matrix.finrank_range_mulVecLin] at h1
      omega
    let evUy : LinearMap.ker evU →ₗ[ℂ] (Fin D → ℂ) :=
      { toFun := fun M ↦ M.val.val *ᵥ y
        map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
        map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
    set Fy : Submodule ℂ (Fin D → ℂ) := LinearMap.range evUy
    have hFy_le : Fy ≤ RQ := by rintro _ ⟨⟨⟨M, hM⟩, _⟩, rfl⟩; exact hU_mem_RQ M hM y
    have hFy2 : 2 ≤ Module.finrank ℂ Fy := by
      by_contra hlt
      have hrny := LinearMap.finrank_range_add_finrank_ker evUy
      change Module.finrank ℂ Fy + _ = _ at hrny
      have hky_ne : LinearMap.ker evUy ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hrny; omega
      obtain ⟨⟨⟨M₁, hM₁U⟩, hM₁x⟩, hM₁y, hM₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hky_ne
      let rM₁ := M₁.mulVecLin.domRestrict RP
      have hrM₁rn := LinearMap.finrank_range_add_finrank_ker rM₁
      have hrM₁ran : LinearMap.range rM₁ = LinearMap.range M₁.mulVecLin := by
        ext v; constructor
        · rintro ⟨⟨w, _⟩, rfl⟩; exact ⟨w, rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨⟨P *ᵥ w, ⟨w, rfl⟩⟩, by simp [rM₁, Matrix.mulVec_mulVec, hU_MP M₁ hM₁U]⟩
      have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker rM₁) := by
        let f2 : Fin 2 → LinearMap.ker rM₁ := ![⟨⟨x, hxRP⟩, hM₁x⟩, ⟨⟨y, hyRP⟩, hM₁y⟩]
        have hf2_li : LinearIndependent ℂ f2 := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hvec : c 0 • x + c 1 • y = 0 := by
            have := congrArg (fun z : LinearMap.ker rM₁ ↦ z.val.val) hc
            simpa [f2, Fin.sum_univ_two] using this
          have hc1 : c 1 = 0 := by
            by_contra h1ne
            apply hy_not; rw [Submodule.mem_span_singleton]
            refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
            have h1 : c 1 • y = -(c 0 • x) := eq_neg_of_add_eq_zero_right hvec
            calc (-((c 1)⁻¹ * c 0)) • x = (c 1)⁻¹ • (-(c 0 • x)) := by
                  rw [neg_smul, smul_neg, smul_smul]
              _ = (c 1)⁻¹ • (c 1 • y) := by rw [← h1]
              _ = y := by rw [smul_smul, inv_mul_cancel₀ h1ne, one_smul]
          have hc0 : c 0 = 0 := by
            rw [hc1, zero_smul, add_zero] at hvec
            exact (smul_eq_zero.mp hvec).resolve_right hxne
          intro j; fin_cases j <;> assumption
        simpa using hf2_li.fintype_card_le_finrank
      rw [hrM₁ran] at hrM₁rn
      have hM₁2 := hU_rank M₁ hM₁U fun h0 ↦ hM₁ne (Subtype.ext (Subtype.ext h0))
      rw [Matrix.finrank_range_mulVecLin M₁] at hrM₁rn
      change M₁.rank + Module.finrank ℂ (LinearMap.ker rM₁) =
        Module.finrank ℂ (LinearMap.range P.mulVecLin) at hrM₁rn
      rw [Matrix.finrank_range_mulVecLin P] at hrM₁rn
      omega
    have hne_bot : Fx ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hFx_pos; omega
    obtain ⟨_, ⟨⟨M₁, hM₁U⟩, rfl⟩, hM₁xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let ιM₁ : KP →ₗ[ℂ] LinearMap.range evP :=
      { toFun := fun A ↦ ⟨(A.val * M₁) *ᵥ x,
          ⟨⟨A.val * M₁, Submodule.subset_span ⟨A.val, A.property, M₁, hM₁U, rfl⟩⟩, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mul, Matrix.add_mulVec])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
    have hι₁_inj : Function.Injective ιM₁ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
      apply Subtype.ext; dsimp only; by_contra hAne
      have hAx : A *ᵥ (M₁ *ᵥ x) = 0 := by
        simpa [ιM₁, Matrix.mulVec_mulVec] using congrArg Subtype.val h0
      exact hM₁xne (hKP_inj A hA hAne (M₁ *ᵥ x) (hU_mem_RQ M₁ hM₁U x) hAx)
    have := LinearMap.finrank_le_finrank_of_injective hι₁_inj
    let evPy : LinearMap.ker evP →ₗ[ℂ] (Fin D → ℂ) :=
      { toFun := fun X ↦ X.val.val *ᵥ y
        map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
        map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
    have hspan_le : Submodule.span ℂ {w : Fin D → ℂ | ∃ A ∈ KP, ∃ v ∈ Fy, w = A *ᵥ v} ≤
        LinearMap.range evPy := by
      rw [Submodule.span_le]; rintro _ ⟨A, hA, _, ⟨⟨⟨M, hM⟩, hMx⟩, rfl⟩, rfl⟩
      refine ⟨⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hM, rfl⟩⟩, ?_⟩, ?_⟩
      · change (A * M) *ᵥ x = 0; rw [← Matrix.mulVec_mulVec, show M *ᵥ x = 0 from hMx,
          Matrix.mulVec_zero]
      · change (A * M) *ᵥ y = A *ᵥ (M *ᵥ y); rw [← Matrix.mulVec_mulVec]
    have hker_ge : Module.finrank ℂ KP + 1 ≤ Module.finrank ℂ (LinearMap.ker evP) :=
      ((finrank_mulVec_span_ge_add_one hFy_le hKP_pos hFy2 hKP_inj).trans
        (Submodule.finrank_mono hspan_le)).trans (LinearMap.finrank_range_le evPy)
    omega

/-! ### Complete \(D = 6, r \ge 14\) zero-error closure -/

/-- **Codimension at most \(8\) at \(D = 6\) when \(\operatorname{krausRank}(K) \ge 14\),
\(S_1(K)\) avoids rank \(\le 2\), and \(S(K)^\perp\) contains a rank-three element (without trace
preservation).** -/
theorem
  finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_fourteen_le_krausRank_of_rank_ge_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {Z₀ : Matrix (Fin 6) (Fin 6) ℂ}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 8 := by
  obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  have hB3 : B.rank = 3 := by have := hno2 B hB hBne; omega
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [← Matrix.finrank_range_mulVecLin B] at hB3; omega
  set Q : Matrix (Fin 6) (Fin 6) ℂ := 1 - P
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem_bp hPidem, hP3]
  set KP : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  obtain ⟨hKP_ge, hVeq⟩ := finrank_ker_mulRight_proj_ge_and_orth_eq K hPI hZ₀ hBZ₀ hPh hPrange
    (by omega)
  rw [hZ₀3] at hKP_ge; rw [hP3] at hVeq
  change _ ≤ Module.finrank ℂ KP at hKP_ge
  change _ + _ = _ + Module.finrank ℂ KP at hVeq
  have hKP_le4 : Module.finrank ℂ KP ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Q) (t := 2) (U := KP)
      (fun A hA ↦ ⟨A, by
        change 1 * A * (1 - P) = A; simp [Matrix.mul_sub, show A * P = 0 from hA.2]⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [rank_one_mat_bp, hQ3] at h; omega
  have hKP4 : Module.finrank ℂ KP = 4 := by omega
  have hr14 : krausRank K = 14 := by omega
  have hV8 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) = 8 := by omega
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank := fun A hA hAP hAne ↦ by
    have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
    have hAle : A.rank ≤ Q.rank := hAQ ▸ Matrix.rank_mul_le_right A Q
    have hAge := hno2 A hA hAne; omega
  have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank
    (show 6 < 2 * Module.finrank ℂ KP by omega)
  rw [show (1 - P).rank = 3 from hQ3] at hq4
  obtain ⟨hdimW, hU'_le, hU'_rank, _, _, hKB_le, hprod_mem⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set f₁ : W →ₗ[ℂ] Matrix (Fin 6) (Fin 6) ℂ := (rectTwoSidedMul Q Q).domRestrict W
  set W₀ : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) := (LinearMap.ker f₁).map W.subtype
  set U' : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) := W₀.map (LinearMap.mulLeft ℂ Q)
  have hU'_le2 : Module.finrank ℂ U' ≤ 2 := by
    by_contra hlt
    have hProd := finrank_mulSpan_ge_two_mul_add_one_of_rank_three hPh hPidem rfl hP3 hQ3
      (KP := KP) (U := U') (by omega)
      (fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank_bp hA.2 (hKPrank A hA.1 hA.2 hAne))
      hU'_le (by omega) hU'_rank
    have hle_V : Submodule.span ℂ {X : Matrix (Fin 6) (Fin 6) ℂ | ∃ A ∈ KP, ∃ M ∈ U', X = A * M} ≤
        ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
      rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hM, rfl⟩; exact hprod_mem A hA.1 hA.2 M hM
    have hle8 := (Submodule.finrank_mono hle_V).trans_eq hV8
    omega
  have hKB2 := hKB_le (by omega)
  omega

/-- **Codimension at most \(10\) at \(D = 6\) for all \(\operatorname{krausRank}(K) \ge 14\)
(without trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  have hbranch2 : ∀ {B}, B ∈ wordSpan K 1 → B.rank = 2 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 :=
   fun {_} hB hB2 ↦
   finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_rank_eq_two_of_fourteen_le_krausRank
     K hPI hr hB hB2
  have hbranch3 : (∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) →
      ∀ {Z}, Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) → Z.rank = 3 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 8 :=
   fun hno2 {_} hZ hZ3 ↦
   finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_fourteen_le_krausRank_of_rank_ge_three
     K hPI hr hno2 hZ hZ3
  by_cases h1 : ∃ A ∈ wordSpan K 1, A.rank = 1
  · obtain ⟨A, hA, hA1⟩ := h1
    exact (finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
      K hPI hA hA1).trans (by omega)
  · push Not at h1
    by_cases h2 : ∃ B ∈ wordSpan K 1, B.rank = 2
    · obtain ⟨B, hB, hB2⟩ := h2
      exact hbranch2 hB hB2
    · push Not at h2
      have hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank := fun A hA hAne ↦ by
        have hpos := one_le_rank_of_ne_zero_bp hAne
        have hn1 := h1 A hA; have hn2 := h2 A hA; omega
      by_cases hex3 :
          ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K), Z.rank = 3
      · obtain ⟨Z, hZ, hZ3⟩ := hex3
        exact (hbranch3 hno2 hZ hZ3).trans (by omega)
      · push Not at hex3
        have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3)
          ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
            have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
              ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
            have hne := hex3 Z hZ; omega
        omega

/-- **Confusability span at least \(26\) at \(D = 6\) for all \(\operatorname{krausRank}(K) \ge
14\) (without trace preservation).** -/
theorem twentySix_le_finrank_confusabilitySpan_of_eq_six_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K) :
    26 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have h10 := finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_fourteen_le_krausRank
    K hPI hr
  have hadd := finrank_orth_add_confSpan_bp K; omega

/-- **Unconditional all-shot zero-error closure at \(D = 6\) for all
\(\operatorname{krausRank}(K) \ge 14\) (without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  have h26 := twentySix_le_finrank_confusabilitySpan_of_eq_six_of_fourteen_le_krausRank K hPI hr
  exact not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank
    K hPI (by omega) (by omega) k

/-- **Unconditional regularized zero-error closure at \(D = 6\) for all
\(\operatorname{krausRank}(K) \ge 14\) (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 14 ≤ krausRank K) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_eq_six_of_fourteen_le_krausRank K hPI hr k hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_krausRank`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_fourteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 14 ≤ krausRank (block K n)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_fourteen_le_krausRank (block K n) hPI hr

/-! ### Sharpened \(D = 5, r \ge 12\) bound -/

/-- **Codimension at most \(4\) at \(D = 5\) for \(\operatorname{krausRank}(K) \ge 12\) (without
trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_four_of_eq_five_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 12 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) ≤ 4 := by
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
      have hBpos := one_le_rank_of_ne_zero_bp hBne
      have hB2 : B.rank = 2 := by have := h1 B hB; omega
      obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
        exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
      have hP3 : P.rank = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        rw [← Matrix.finrank_range_mulVecLin B] at hB2; omega
      set Q : Matrix (Fin 5) (Fin 5) ℂ := 1 - P
      have hQ2 : Q.rank = 2 := by rw [rank_one_sub_idem_bp hPidem, hP3]
      set KP : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
        wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
      obtain ⟨hKP_ge, hVeq⟩ := finrank_ker_mulRight_proj_ge_and_orth_eq K hPI hZ₀ hBZ₀ hPh hPrange
        (by omega)
      rw [hZ₀3] at hKP_ge; rw [hP3] at hVeq
      change _ ≤ Module.finrank ℂ KP at hKP_ge
      change _ + _ = _ + Module.finrank ℂ KP at hVeq
      have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank :=
        fun A hA hAP hAne ↦ by
          have hApos := one_le_rank_of_ne_zero_bp hAne
          have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
          have hAle : A.rank ≤ Q.rank := hAQ ▸ Matrix.rank_mul_le_right A Q
          have hn1 := h1 A hA; omega
      have hKP_le4 : Module.finrank ℂ KP ≤ 4 := by
        have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
          (A := (1 : Matrix (Fin 5) (Fin 5) ℂ)) (B := Q) (t := 1) (U := KP)
          (fun A hA ↦ ⟨A, by
        change 1 * A * (1 - P) = A; simp [Matrix.mul_sub, show A * P = 0 from hA.2]⟩)
          (fun A hA hne ↦ by have := hKPrank A hA.1 hA.2 hne; omega)
        rw [rank_one_mat_bp, hQ2] at h; omega
      have hKP4 : Module.finrank ℂ KP = 4 := by omega
      have hr12 : krausRank K = 12 := by omega
      have hV7 : Module.finrank ℂ
          ((Matrix.traceBilinForm (Fin 5)).orthogonal (conjKrausSpan K) ⊓
            LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) = 7 := by omega
      have hq1 := finrank_range_projCompress_le K hPh hPidem hKPrank
        (show 5 < 2 * Module.finrank ℂ KP by omega)
      rw [show (1 - P).rank = 2 from hQ2] at hq1
      obtain ⟨hdimW, hU'_le, hU'_rank, _, _, hKB_le, hprod_mem⟩ :=
        finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
      set W := (Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)
      set f₁ : W →ₗ[ℂ] Matrix (Fin 5) (Fin 5) ℂ := (rectTwoSidedMul Q Q).domRestrict W
      set W₀ : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) := (LinearMap.ker f₁).map W.subtype
      set U' : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) := W₀.map (LinearMap.mulLeft ℂ Q)
      have hU'_le1 : Module.finrank ℂ U' ≤ 1 := by
        by_contra hlt
        have hU'_ne : U' ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hlt; omega
        obtain ⟨M₀, hM₀U, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'_ne
        have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
        have hU_QM : ∀ M ∈ U', Q * M = M := fun M hM ↦ by
          obtain ⟨C, rfl⟩ := hU'_le hM
          change Q * (Q * C * P) = Q * C * P; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem]
        have hU_MP : ∀ M ∈ U', M * P = M := fun M hM ↦ by
          obtain ⟨C, rfl⟩ := hU'_le hM
          change Q * C * P * P = Q * C * P; rw [Matrix.mul_assoc (Q * C), hPidem]
        let rM₀ := M₀.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
        have hrM₀rn := LinearMap.finrank_range_add_finrank_ker rM₀
        have hrM₀ran : LinearMap.range rM₀ = LinearMap.range M₀.mulVecLin := by
          ext v; constructor
          · rintro ⟨⟨w, _⟩, rfl⟩; exact ⟨w, rfl⟩
          · rintro ⟨w, rfl⟩
            exact ⟨⟨P *ᵥ w, ⟨w, rfl⟩⟩, by simp [rM₀, Matrix.mulVec_mulVec, hU_MP M₀ hM₀U]⟩
        have hM₀le2 : M₀.rank ≤ 2 := by
          rw [← hU_QM M₀ hM₀U]; exact (Matrix.rank_mul_le_left Q M₀).trans_eq hQ2
        have hker_ne : LinearMap.ker rM₀ ≠ ⊥ := fun h0 ↦ by
          rw [hrM₀ran, h0, finrank_bot] at hrM₀rn
          rw [Matrix.finrank_range_mulVecLin M₀, Matrix.finrank_range_mulVecLin P] at hrM₀rn; omega
        obtain ⟨⟨x, hxRP⟩, hM₀x, hxne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hxne : x ≠ 0 := fun h0 ↦ hxne_sub (Subtype.ext h0)
        by_cases hex1 : ∃ M₁ ∈ U', M₁ *ᵥ x ≠ 0
        · obtain ⟨M₁, hM₁U, hM₁x⟩ := hex1
          let ProdSpan := Submodule.span ℂ
            {X : Matrix (Fin 5) (Fin 5) ℂ | ∃ A ∈ KP, ∃ M ∈ U', X = A * M}
          let ev : ProdSpan →ₗ[ℂ] (Fin 5 → ℂ) :=
            { toFun := fun X ↦ X.val *ᵥ x
              map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
              map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
          have hrnE := LinearMap.finrank_range_add_finrank_ker ev
          have hKP_inj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin,
              A *ᵥ v = 0 → v = 0 :=
            fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank_bp hA.2 (hKPrank A hA.1 hA.2 hAne)
          have hmemRQ : ∀ M ∈ U', ∀ v, M *ᵥ v ∈ LinearMap.range Q.mulVecLin := fun M hM v ↦
            ⟨M *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU_QM M hM]⟩
          let ι₁ : KP →ₗ[ℂ] LinearMap.range ev :=
            { toFun := fun A ↦ ⟨(A.val * M₁) *ᵥ x,
                ⟨⟨A.val * M₁, Submodule.subset_span ⟨A.val, A.property, M₁, hM₁U, rfl⟩⟩, rfl⟩⟩
              map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mul, Matrix.add_mulVec])
              map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
          have hι₁_inj : Function.Injective ι₁ := by
            rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
            apply Subtype.ext; dsimp only; by_contra hAne
            exact hM₁x (hKP_inj A hA hAne (M₁ *ᵥ x) (hmemRQ M₁ hM₁U x)
              (by simpa [ι₁, Matrix.mulVec_mulVec] using congrArg Subtype.val h0))
          obtain ⟨y, hy⟩ : ∃ y : Fin 5 → ℂ, M₀ *ᵥ y ≠ 0 := by
            by_contra hall; push Not at hall; apply hM₀ne; ext i j
            simpa [Matrix.mulVec_single_one] using congrFun (hall (Pi.single j 1)) i
          let ι₀ : KP →ₗ[ℂ] LinearMap.ker ev :=
            { toFun := fun A ↦
                ⟨⟨A.val * M₀, Submodule.subset_span ⟨A.val, A.property, M₀, hM₀U, rfl⟩⟩,
                by
                  change (A.val * M₀) *ᵥ x = 0
                  rw [← Matrix.mulVec_mulVec, show M₀ *ᵥ x = 0 from hM₀x, Matrix.mulVec_zero]⟩
              map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (Matrix.add_mul _ _ _))
              map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (Matrix.smul_mul _ _ _)) }
          have hι₀_inj : Function.Injective ι₀ := by
            rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0
            apply Subtype.ext; dsimp only; by_contra hAne
            have hAM0 : A * M₀ = 0 := congrArg (Subtype.val ∘ Subtype.val) h0
            exact hy (hKP_inj A hA hAne (M₀ *ᵥ y) (hmemRQ M₀ hM₀U y)
              (by rw [Matrix.mulVec_mulVec, hAM0, Matrix.zero_mulVec]))
          have hle_V : ProdSpan ≤ ((Matrix.traceBilinForm (Fin 5)).orthogonal (conjKrausSpan K) ⊓
              LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
            rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hM, rfl⟩; exact hprod_mem A hA.1 hA.2 M hM
          have h1 := LinearMap.finrank_le_finrank_of_injective hι₁_inj
          have h0 := LinearMap.finrank_le_finrank_of_injective hι₀_inj
          have hle7 := (Submodule.finrank_mono hle_V).trans_eq hV7
          omega
        · push Not at hex1
          obtain ⟨P', hP'le, hP'fix⟩ := rank_sub_vecMulVec_le_bp hPh hPidem hxRP hxne
          have hUle' : U' ≤ LinearMap.range (rectTwoSidedMul Q P') := fun M hM ↦
            ⟨M, by change Q * M * P' = M; rw [hU_QM M hM, hP'fix M (hU_MP M hM) (hex1 M hM)]⟩
          have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := P') (t := 1)
            hUle' (fun M hM hne ↦ by have := hU'_rank M hM hne; omega)
          rw [hQ2] at hle; rw [hP3] at hP'le; omega
      have hKB1 := hKB_le (by omega)
      omega
    · push Not at hex3
      have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 5) (n := 5) (r := 3)
        ((Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
          have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
          have hne := hex3 Z hZ; omega
      omega

end Kraus

end
