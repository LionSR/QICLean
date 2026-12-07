/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityFullRankForcing

/-!
# Full-span bilinear matrix-product ceiling and off-diagonal compression at \(D = 6\)

Develops **Engine I2** (without trace preservation):
1. **Rank-two pair bilinear lower bound:** if \(K_{\mathrm{sub}} \subseteq
   M_{6 \times 3}(\mathbb{C})\) is \(3\)-dimensional, constant rank \(3\) on nonzero
   elements, and full-span \(K_{\mathrm{sub}} \cdot \mathbb{C}^3 = \mathbb{C}^6\), and
   \(L_1 \subseteq M_{3 \times 3}(\mathbb{C})\) is \(2\)-dimensional with every nonzero element
   of rank \(2\), then \(\dim_{\mathbb{C}}(K_{\mathrm{sub}} \cdot L_1) \ge 5\).
2. **Full-span \((6, 3)\) bilinear matrix-product lower bound:** under the same hypotheses on
   \(K_{\mathrm{sub}}\) (with \(\dim_{\mathbb{C}} K_{\mathrm{sub}} \ge 3\)) and any
   rank-\(1\)-avoiding subspace \(U' \subseteq M_{3 \times 3}(\mathbb{C})\) of dimension at
   least \(4\), \(\dim_{\mathbb{C}}(K_{\mathrm{sub}} \cdot U') \ge 10\).
3. **Off-diagonal compression ceiling at \(D = 6, r \ge 12\):** combining Engine I1
   (\(\dim_{\mathbb{C}}(Q W Q) \le 5\)), Lemma B1 (full span of \(K_P\) when
   \(\dim_{\mathbb{C}}(Q W Q) \ge 5\)), and Engine I2 forces \(\dim_{\mathbb{C}}(Q W Q) = 5\),
   \(\dim_{\mathbb{C}} U' \le 3\), \(\dim_{\mathbb{C}} K_B \le 3\), and
   \(\dim_{\mathbb{C}} W \le 11\) whenever \(\dim_{\mathbb{C}} K_P = 3\) and
   \(\dim_{\mathbb{C}}(Q W Q) \ge 5\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the full-span bilinear product
engine used to collapse \(\dim_{\mathbb{C}} S(K^{[n]})^\perp \ge 12\) at
\(D = 6, \operatorname{krausRank}(K^{[n]}) \ge 12\); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ
local notation "Mat63" => Matrix (Fin 6) (Fin 3) ℂ

/-! ### Local rank and submodule helpers -/

private lemma one_le_rank_of_ne_zero_fsp {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot := Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  exact hM <| Matrix.ext fun a j ↦ by
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    simpa [mulVec_single_one] using congrFun hz a

private lemma exists_mulVec_ne_zero_fsp {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : ∃ x : Fin n → ℂ, M *ᵥ x ≠ 0 := by
  by_contra hall; push Not at hall; exact hM <| Matrix.ext fun i j ↦ by
    simpa [mulVec_single_one] using congrFun (hall (Pi.single j 1)) i

private lemma rank_one_sub_idem_fsp {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

private lemma finrank_map_add_inf_ker_fsp {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [Module.Finite ℂ E] (S : Submodule ℂ E) (f : E →ₗ[ℂ] F) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ E) =
      Module.finrank ℂ S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext M; simp,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule ℂ E) by ext M; simp [and_comm]] at hrn

private lemma inj_of_rank_eq_three_fsp {A : Mat63} (hA : A.rank = 3) :
    Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot]; refine Submodule.finrank_eq_zero.mp ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change A.rank + _ = 3 at hrn; omega

private lemma proj_mul_eq_self_of_col_mem_range_fsp {D : ℕ} {P Z : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

/-! ### Engine I2: Full-span \((6, 3)\) bilinear matrix-product lower bounds -/

/-- **Rank-two pair bilinear lower bound for full-span \((6, 3)\) subspaces.** If
\(K_{\mathrm{sub}} \subseteq M_{6 \times 3}(\mathbb{C})\) is \(3\)-dimensional, constant
rank \(3\) on nonzero elements, and full-span
\(K_{\mathrm{sub}} \cdot \mathbb{C}^3 = \mathbb{C}^6\), and
\(L_1 \subseteq M_{3 \times 3}(\mathbb{C})\) is \(2\)-dimensional with every nonzero element
of rank \(2\), then
\(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in K_{\mathrm{sub}},\,
M \in L_1\} \ge 5\). -/
theorem five_le_finrank_mul_rankTwo_pair_of_fullSpan_six_three
    {Ksub : Submodule ℂ Mat63} (hK3 : Module.finrank ℂ Ksub = 3)
    (hKrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 3)
    (hKfull : Submodule.span ℂ {w : Fin 6 → ℂ | ∃ A ∈ Ksub, ∃ v : Fin 3 → ℂ, w = A *ᵥ v} = ⊤)
    {L₁ : Submodule ℂ Mat3} (hL2 : Module.finrank ℂ L₁ = 2)
    (hLrank : ∀ M ∈ L₁, M ≠ 0 → M.rank = 2) :
    5 ≤ Module.finrank ℂ (Submodule.span ℂ {X : Mat63 | ∃ A ∈ Ksub, ∃ M ∈ L₁, X = A * M}) := by
  set P₁ := Submodule.span ℂ {X : Mat63 | ∃ A ∈ Ksub, ∃ M ∈ L₁, X = A * M}
  let bL := Module.finBasisOfFinrankEq ℂ L₁ hL2
  let M₀ : Mat3 := (bL 0).1; let M₁ : Mat3 := (bL 1).1
  have hM₀L : M₀ ∈ L₁ := (bL 0).2; have hM₁L : M₁ ∈ L₁ := (bL 1).2
  have hM₀ne : M₀ ≠ 0 := fun h0 ↦ bL.ne_zero 0 (Subtype.ext h0)
  have hM₁ne : M₁ ≠ 0 := fun h0 ↦ bL.ne_zero 1 (Subtype.ext h0)
  have hM_comb_ne : ∀ μ : ℂ, M₀ + μ • M₁ ≠ 0 := fun μ h0 ↦ by
    have hsub : bL 0 + μ • bL 1 = 0 := Subtype.ext h0
    have h1 := congrArg (fun z ↦ bL.repr z 0) hsub
    simp [bL.repr_self] at h1
  let Ψ : (Ksub × Ksub) →ₗ[ℂ] P₁ :=
    { toFun := fun p ↦ ⟨p.1.1 * M₀ + p.2.1 * M₁, P₁.add_mem
        (Submodule.subset_span ⟨p.1.1, p.1.2, M₀, hM₀L, rfl⟩)
        (Submodule.subset_span ⟨p.2.1, p.2.2, M₁, hM₁L, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Matrix.add_mul]; abel)
      map_smul' := fun c _ ↦ Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
          Matrix.smul_mul, smul_add]) }
  have hrnΨ := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_prod, hK3] at hrnΨ
  have hker_le1 : Module.finrank ℂ (LinearMap.ker Ψ) ≤ 1 := by
    by_contra hker2
    let π₁ : LinearMap.ker Ψ →ₗ[ℂ] Ksub :=
      (LinearMap.fst ℂ Ksub Ksub).comp (LinearMap.ker Ψ).subtype
    let π₂ : LinearMap.ker Ψ →ₗ[ℂ] Ksub :=
      (LinearMap.snd ℂ Ksub Ksub).comp (LinearMap.ker Ψ).subtype
    have hmul_zero : ∀ (A : Mat63) (M : Mat3), A ∈ Ksub → M ≠ 0 → A * M = 0 → A = 0 :=
      fun A M hA hMne hAM ↦ by
        by_contra hAne; obtain ⟨v, hv⟩ := exists_mulVec_ne_zero_fsp hMne
        exact hv (inj_of_rank_eq_three_fsp (hKrank A hA hAne) (by
          rw [LinearMap.map_zero, mulVecLin_apply, mulVec_mulVec, hAM, zero_mulVec]))
    have hπ₁_inj : Function.Injective π₁ :=
      (injective_iff_map_eq_zero _).mpr fun ⟨⟨A, B⟩, hAB⟩ hA0 ↦ by
        have hAeq : A = 0 := hA0
        have hBM : B.1 * M₁ = 0 := by
          have h0 : A.1 * M₀ + B.1 * M₁ = 0 := congrArg Subtype.val hAB
          simpa [hAeq] using h0
        exact Subtype.ext (Prod.ext hAeq (Subtype.ext (hmul_zero B.1 M₁ B.2 hM₁ne hBM)))
    have hπ₂_inj : Function.Injective π₂ :=
      (injective_iff_map_eq_zero _).mpr fun ⟨⟨A, B⟩, hAB⟩ hB0 ↦ by
        have hBeq : B = 0 := hB0
        have hAM : A.1 * M₀ = 0 := by
          have h0 : A.1 * M₀ + B.1 * M₁ = 0 := congrArg Subtype.val hAB
          simpa [hBeq] using h0
        exact Subtype.ext (Prod.ext (Subtype.ext (hmul_zero A.1 M₀ A.2 hM₀ne hAM)) hBeq)
    set S₁ : Submodule ℂ Ksub := LinearMap.range π₁
    set S₂ : Submodule ℂ Ksub := LinearMap.range π₂
    have hS₁_fin : Module.finrank ℂ S₁ = Module.finrank ℂ (LinearMap.ker Ψ) :=
      LinearMap.finrank_range_of_inj hπ₁_inj
    have hS₂_fin : Module.finrank ℂ S₂ = Module.finrank ℂ (LinearMap.ker Ψ) :=
      LinearMap.finrank_range_of_inj hπ₂_inj
    let φ : S₁ ≃ₗ[ℂ] S₂ :=
      (LinearEquiv.ofInjective π₁ hπ₁_inj).symm.trans (LinearEquiv.ofInjective π₂ hπ₂_inj)
    have hφ_rel : ∀ a : S₁, a.1.1 * M₀ + (φ a).1.1 * M₁ = 0 := fun a ↦ by
      set k := (LinearEquiv.ofInjective π₁ hπ₁_inj).symm a
      have hk1 : k.1.1 = a.1 :=
        congrArg Subtype.val ((LinearEquiv.ofInjective π₁ hπ₁_inj).apply_symm_apply a)
      have hk2 : k.1.2 = (φ a).1 := rfl
      have h0 : k.1.1.1 * M₀ + k.1.2.1 * M₁ = 0 := congrArg Subtype.val k.2
      rwa [hk1, hk2] at h0
    have hno_eig : ∀ (a : S₁) (μ : ℂ), (φ a).1 = μ • a.1 → a = 0 := fun a μ hμ ↦ by
      have hrel := hφ_rel a
      rw [hμ, Submodule.coe_smul_of_tower, Matrix.smul_mul] at hrel
      have hcomb : a.1.1 * (M₀ + μ • M₁) = 0 := by
        rw [Matrix.mul_add, Matrix.mul_smul]; exact hrel
      exact Subtype.ext (Subtype.ext (hmul_zero a.1.1 (M₀ + μ • M₁) a.1.2 (hM_comb_ne μ) hcomb))
    have hS_ne : S₁ ≠ S₂ := fun hEq ↦ by
      let T : Module.End ℂ S₁ :=
        { toFun := fun a ↦ ⟨(φ a).1, Eq.mp (congrArg (fun S : Submodule ℂ Ksub ↦
            (φ a).1 ∈ S) hEq.symm) (φ a).2⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
      have : Nontrivial S₁ := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨a, ha⟩ := hμ.exists_hasEigenvector
      exact ha.2 (hno_eig a μ (congrArg Subtype.val ha.apply_eq_smul))
    have hsup_le3 : Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ Ksub) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq hK3
    have hS₁_le_sup : Module.finrank ℂ S₁ ≤ Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ Ksub) :=
      Submodule.finrank_mono le_sup_left
    have hS₂_le_sup : Module.finrank ℂ S₂ ≤ Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ Ksub) :=
      Submodule.finrank_mono le_sup_right
    have hS₁_lt3 : Module.finrank ℂ S₁ < 3 := by
      by_contra hge
      have htop1 : S₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have htop2 : S₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      exact hS_ne (htop1.trans htop2.symm)
    have hsup_gt2 : 2 < Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ Ksub) := by
      by_contra hle
      have h1 : S₁ = S₁ ⊔ S₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
      have h2 : S₂ = S₁ ⊔ S₂ := Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)
      exact hS_ne (h1.trans h2.symm)
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hinf1 : Module.finrank ℂ (S₁ ⊓ S₂ : Submodule ℂ Ksub) = 1 := by omega
    obtain ⟨B₁, hB₁inf, hB₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show (S₁ ⊓ S₂ : Submodule ℂ Ksub) ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hinf1; omega)
    let A₁ : S₁ := φ.symm ⟨B₁, hB₁inf.2⟩
    let B₂ : S₂ := φ ⟨B₁, hB₁inf.1⟩
    have hA₁_rel : A₁.1.1 * M₀ + B₁.1 * M₁ = 0 := by
      have h := hφ_rel A₁; rwa [φ.apply_symm_apply] at h
    have hB₁_rel : B₁.1 * M₀ + B₂.1.1 * M₁ = 0 := hφ_rel ⟨B₁, hB₁inf.1⟩
    have hspan_inf : ∀ x : Ksub, x ∈ (S₁ ⊓ S₂ : Submodule ℂ Ksub) → ∃ μ : ℂ, x = μ • B₁ := by
      intro x hx
      have h1 : Submodule.span ℂ ({B₁} : Set Ksub) = (S₁ ⊓ S₂ : Submodule ℂ Ksub) :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hB₁inf))
          (by rw [finrank_span_singleton hB₁ne, hinf1])
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (h1.symm ▸ hx)
      exact ⟨μ, hμ.symm⟩
    have hA₁_ne_zero : A₁ ≠ 0 := fun h0 ↦ by
      have hB10 : (⟨B₁, hB₁inf.2⟩ : S₂) = 0 := by
        rw [← φ.apply_symm_apply ⟨B₁, hB₁inf.2⟩]; change φ A₁ = 0
        rw [h0, LinearEquiv.map_zero]
      exact hB₁ne (congrArg Subtype.val hB10)
    have hli : LinearIndependent ℂ ![A₁.1, B₁, B₂.1] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsum : c 0 • A₁.1 + c 1 • B₁ + c 2 • B₂.1 = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have hc2 : c 2 = 0 := by
        by_contra hne
        have hB2_in1 : B₂.1 ∈ S₁ := by
          have heq : B₂.1 = (-(c 2)⁻¹ * c 0) • A₁.1 + (-(c 2)⁻¹ * c 1) • B₁ := by
            have h1 : c 2 • B₂.1 = -(c 0 • A₁.1 + c 1 • B₁) := eq_neg_of_add_eq_zero_right hsum
            calc B₂.1 = (c 2)⁻¹ • (c 2 • B₂.1) := by rw [inv_smul_smul₀ hne]
              _ = (c 2)⁻¹ • (-(c 0 • A₁.1 + c 1 • B₁)) := by rw [h1]
              _ = _ := by rw [smul_neg, smul_add, neg_add, ← neg_smul, ← neg_smul, smul_smul,
                    smul_smul]
          rw [heq]; exact S₁.add_mem (S₁.smul_mem _ A₁.2) (S₁.smul_mem _ hB₁inf.1)
        obtain ⟨μ, hμ⟩ := hspan_inf B₂.1 ⟨hB2_in1, B₂.2⟩
        exact hB₁ne (congrArg Subtype.val (hno_eig ⟨B₁, hB₁inf.1⟩ μ hμ))
      have hsum01 : c 0 • A₁.1 + c 1 • B₁ = 0 := by simpa [hc2] using hsum
      have hc0 : c 0 = 0 := by
        by_contra hne
        by_cases hc1 : c 1 = 0
        · have hA₁0 : A₁.1 = 0 :=
            (smul_eq_zero.mp (by simpa [hc1] using hsum01)).resolve_left hne
          exact hA₁_ne_zero (Subtype.ext hA₁0)
        · have hB1eq : B₁ = (-(c 1)⁻¹ * c 0) • A₁.1 := by
            have h1 : c 1 • B₁ = -(c 0 • A₁.1) := eq_neg_of_add_eq_zero_right hsum01
            calc B₁ = (c 1)⁻¹ • (c 1 • B₁) := by rw [inv_smul_smul₀ hc1]
              _ = (c 1)⁻¹ • (-(c 0 • A₁.1)) := by rw [h1]
              _ = _ := by rw [smul_neg, ← neg_smul, smul_smul]
          have hφA1 : (φ A₁).1 = (-(c 1)⁻¹ * c 0) • A₁.1 := by
            rw [show (φ A₁).1 = B₁ from congrArg Subtype.val (φ.apply_symm_apply ⟨B₁, hB₁inf.2⟩)]
            exact hB1eq
          exact hA₁_ne_zero (hno_eig A₁ _ hφA1)
      have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0] using hsum01)).resolve_right hB₁ne
      intro i; fin_cases i <;> assumption
    have hspan_K : Submodule.span ℂ ({A₁.1, B₁, B₂.1} : Set Ksub) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        have hrg : Set.range ![A₁.1, B₁, B₂.1] = ({A₁.1, B₁, B₂.1} : Set Ksub) := by
          ext x; simp; tauto
        rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin, hK3])
    have hA₁ne : A₁.1.1 ≠ 0 := fun h0 ↦ hA₁_ne_zero (Subtype.ext (Subtype.ext h0))
    have hB₁ne' : B₁.1 ≠ 0 := fun h0 ↦ hB₁ne (Subtype.ext h0)
    have hB₂ne : B₂.1.1 ≠ 0 := fun h0 ↦ by
      have h0' : B₂ = 0 := Subtype.ext (Subtype.ext h0)
      have := φ.injective (h0'.trans (LinearEquiv.map_zero φ).symm)
      exact hB₁ne (congrArg Subtype.val this)
    have hA₁3 := hKrank A₁.1.1 A₁.1.2 hA₁ne
    have hB₁3 := hKrank B₁.1 B₁.2 hB₁ne'
    have hB₂3 := hKrank B₂.1.1 B₂.1.2 hB₂ne
    have hM₀2 := hLrank M₀ hM₀L hM₀ne
    have hmul_inf : ∀ (X Y : Mat63), X.rank = 3 → X * M₀ + Y * M₁ = 0 →
        2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin ⊓ LinearMap.range Y.mulVecLin :
          Submodule ℂ (Fin 6 → ℂ)) := fun X Y hX3 hrel ↦ by
      have hle : LinearMap.range (X * M₀).mulVecLin ≤
          (LinearMap.range X.mulVecLin ⊓ LinearMap.range Y.mulVecLin :
            Submodule ℂ (Fin 6 → ℂ)) := by
        rintro _ ⟨v, rfl⟩
        refine ⟨⟨M₀ *ᵥ v, by simp [mulVec_mulVec]⟩, ⟨-(M₁ *ᵥ v), ?_⟩⟩
        have hXY : X * M₀ = -(Y * M₁) := eq_neg_of_add_eq_zero_left hrel
        change Y *ᵥ -(M₁ *ᵥ v) = (X * M₀) *ᵥ v
        rw [mulVec_neg, mulVec_mulVec, hXY, neg_mulVec]
      have hXM : (X * M₀).rank = 2 := by
        have hcomp : (X * M₀).mulVecLin = X.mulVecLin.comp M₀.mulVecLin := by ext v; simp
        change Module.finrank ℂ (LinearMap.range (X * M₀).mulVecLin) = 2
        rw [hcomp, LinearMap.range_comp]
        have hinjX := inj_of_rank_eq_three_fsp hX3
        have : Module.finrank ℂ ((LinearMap.range M₀.mulVecLin).map X.mulVecLin) =
            Module.finrank ℂ (LinearMap.range M₀.mulVecLin) := by
          rw [show (LinearMap.range M₀.mulVecLin).map X.mulVecLin =
                LinearMap.range (X.mulVecLin.domRestrict (LinearMap.range M₀.mulVecLin)) by
                  ext y; simp,
              LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hinjX h)]
        rw [this]; exact hM₀2
      exact hXM ▸ Submodule.finrank_mono hle
    have hinf12 := hmul_inf A₁.1.1 B₁.1 hA₁3 hA₁_rel
    have hinf23 := hmul_inf B₁.1 B₂.1.1 hB₁3 hB₁_rel
    have hgr1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A₁.1.1.mulVecLin) (LinearMap.range B₁.1.mulVecLin)
    have hgr2 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A₁.1.1.mulVecLin ⊔ LinearMap.range B₁.1.mulVecLin)
      (LinearMap.range B₂.1.1.mulVecLin)
    have hinf_mono : Module.finrank ℂ (LinearMap.range B₁.1.mulVecLin ⊓
        LinearMap.range B₂.1.1.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) ≤
        Module.finrank ℂ ((LinearMap.range A₁.1.1.mulVecLin ⊔ LinearMap.range B₁.1.mulVecLin) ⊓
          LinearMap.range B₂.1.1.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) :=
      Submodule.finrank_mono (inf_le_inf_right _ le_sup_right)
    have htop_le : (⊤ : Submodule ℂ (Fin 6 → ℂ)) ≤
        (LinearMap.range A₁.1.1.mulVecLin ⊔ LinearMap.range B₁.1.mulVecLin) ⊔
          LinearMap.range B₂.1.1.mulVecLin := by
      rw [← hKfull, Submodule.span_le]; rintro _ ⟨A, hA, v, rfl⟩
      have hstep : ∀ x : Ksub, x ∈ Submodule.span ℂ ({A₁.1, B₁, B₂.1} : Set Ksub) →
          x.1 *ᵥ v ∈ (LinearMap.range A₁.1.1.mulVecLin ⊔ LinearMap.range B₁.1.mulVecLin) ⊔
            LinearMap.range B₂.1.1.mulVecLin := fun x hx ↦ by
        induction hx using Submodule.span_induction with
        | mem y hy =>
            rcases hy with rfl | rfl | rfl
            · exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v, rfl⟩)
            · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, rfl⟩)
            · exact Submodule.mem_sup_right ⟨v, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
            change (x.1 + y.1) *ᵥ v ∈ _; rw [add_mulVec]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
            change (c • x.1) *ᵥ v ∈ _; rw [smul_mulVec]; exact Submodule.smul_mem _ c hx
      exact hstep ⟨A, hA⟩ (hspan_K ▸ Submodule.mem_top)
    have h6 := Submodule.finrank_mono htop_le
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at h6
    change Module.finrank ℂ (LinearMap.range A₁.1.1.mulVecLin) = 3 at hA₁3
    change Module.finrank ℂ (LinearMap.range B₁.1.mulVecLin) = 3 at hB₁3
    change Module.finrank ℂ (LinearMap.range B₂.1.1.mulVecLin) = 3 at hB₂3
    omega
  have := Submodule.finrank_le (LinearMap.range Ψ); omega

/-- **Full-span \((6, 3)\) bilinear matrix-product lower bound (Engine I2).** If
\(K_{\mathrm{sub}} \subseteq M_{6 \times 3}(\mathbb{C})\) has dimension at least \(3\),
every nonzero \(A \in K_{\mathrm{sub}}\) has rank \(3\),
\(K_{\mathrm{sub}} \cdot \mathbb{C}^3 = \mathbb{C}^6\), and
\(U' \subseteq M_{3 \times 3}(\mathbb{C})\) has dimension at least \(4\) and avoids rank \(1\),
then \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in K_{\mathrm{sub}},\,
M \in U'\} \ge 10\). -/
theorem ten_le_finrank_bilinear_matrix_span_of_fullSpan_six_three
    {Ksub : Submodule ℂ Mat63} (hK3 : 3 ≤ Module.finrank ℂ Ksub)
    (hKrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 3)
    (hKfull : Submodule.span ℂ {w : Fin 6 → ℂ | ∃ A ∈ Ksub, ∃ v : Fin 3 → ℂ, w = A *ᵥ v} = ⊤)
    {U' : Submodule ℂ Mat3} (hU4 : 4 ≤ Module.finrank ℂ U')
    (hUno1 : ∀ M ∈ U', M ≠ 0 → 1 < M.rank) :
    10 ≤ Module.finrank ℂ (Submodule.span ℂ {X : Mat63 | ∃ A ∈ Ksub, ∃ M ∈ U', X = A * M}) := by
  set P := Submodule.span ℂ {X : Mat63 | ∃ A ∈ Ksub, ∃ M ∈ U', X = A * M}
  have hKinj : ∀ A ∈ Ksub, A ≠ 0 → ∀ v : Fin 3 → ℂ, A *ᵥ v = 0 → v = 0 := fun A hA hAne v hv ↦
    inj_of_rank_eq_three_fsp (hKrank A hA hAne) (by rw [LinearMap.map_zero]; exact hv)
  by_cases hK4 : 4 ≤ Module.finrank ℂ Ksub
  · obtain ⟨M₀, hM₀U, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show U' ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hU4; omega)
    obtain ⟨x₀, hM₀x₀⟩ := exists_mulVec_ne_zero_fsp hM₀ne
    let ev₀ : U' →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun M ↦ M.1 *ᵥ x₀, map_add' := fun _ _ ↦ add_mulVec _ _ _,
        map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }
    have hker₀_ne : LinearMap.ker ev₀ ≠ ⊥ := fun h0 ↦ by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev₀
      have hle := (Submodule.finrank_le (LinearMap.range ev₀)).trans_eq
        (by rw [Module.finrank_pi, Fintype.card_fin])
      rw [h0, finrank_bot, add_zero] at hrn; omega
    obtain ⟨⟨M₁, hM₁U⟩, hM₁x₀, hM₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker₀_ne
    obtain ⟨x₁, hM₁x₁⟩ := exists_mulVec_ne_zero_fsp (fun h0 ↦ hM₁ne (Subtype.ext h0))
    have hfl := finrank_bilinear_matrix_span_ge_of_flag (U := Ksub) (L := U') (R := ⊤) (by omega)
      (fun _ _ _ ↦ trivial) (fun A hA hAne v _ ↦ hKinj A hA hAne v) (x := ![x₀, x₁]) fun i ↦ by
      fin_cases i
      · exact ⟨M₀, hM₀U, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hM₀x₀⟩
      · exact ⟨M₁, hM₁U, fun j hj ↦ by
          fin_cases j <;> first | exact hM₁x₀ | exact absurd hj (by decide), hM₁x₁⟩
    change 2 * (Module.finrank ℂ Ksub - 1) + Module.finrank ℂ U' ≤ Module.finrank ℂ P at hfl; omega
  · have hKeq3 : Module.finrank ℂ Ksub = 3 := by omega
    have hUeq4 : Module.finrank ℂ U' = 4 := by
      have := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 3) (r := 1) U' hUno1; omega
    set U'orth := (Matrix.traceBilinForm (Fin 3)).orthogonal U'
    have hUorth5 : Module.finrank ℂ U'orth = 5 := by
      have h1 := LinearMap.BilinForm.finrank_orthogonal
        (Matrix.traceBilinForm_nondegenerate (n := Fin 3)) U'
      have h2 : Module.finrank ℂ Mat3 = 9 := by rw [Module.finrank_matrix]; simp
      change Module.finrank ℂ U'orth = _ at h1; omega
    have hexC : ∃ C ∈ U'orth, C ≠ 0 ∧ C.rank ≤ 1 := by
      by_contra hall; push Not at hall
      have := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 3) (r := 1) U'orth hall; omega
    obtain ⟨C, hCorth, hCne, hCle1⟩ := hexC
    obtain ⟨y₀, w₀, hy₀, hw₀, hCeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one C
      (le_antisymm hCle1 (one_le_rank_of_ne_zero_fsp hCne))
    have horth_dot : ∀ M ∈ U', dotProduct w₀ (M *ᵥ y₀) = 0 := fun M hM ↦ by
      have h0 : (M * C).trace = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hCorth M hM
      rw [hCeq, trace_mul_comm, ← star_star w₀, trace_vecMulVec_mul, star_star] at h0; exact h0
    let q : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ dotProduct w₀ v, map_add' := fun _ _ ↦ dotProduct_add _ _ _,
        map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw₀
    let e₃ : Fin 3 → ℂ := (w₀ j₀)⁻¹ • Pi.single j₀ (1 : ℂ)
    have hqe₃ : q e₃ = 1 := by
      change dotProduct w₀ ((w₀ j₀)⁻¹ • Pi.single j₀ (1 : ℂ)) = 1
      rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hj₀]
    have hkerq2 : Module.finrank ℂ (LinearMap.ker q) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker q
      have htop : LinearMap.range q = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • e₃, by simp [hqe₃]⟩
      rw [htop, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn; omega
    let ev : U' →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun M ↦ M.1 *ᵥ y₀, map_add' := fun _ _ ↦ add_mulVec _ _ _,
        map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }
    set F₀ : Submodule ℂ (Fin 3 → ℂ) := LinearMap.range ev
    set L₁ : Submodule ℂ Mat3 := (LinearMap.ker ev).map U'.subtype
    have hF₀_le : F₀ ≤ LinearMap.ker q := by rintro _ ⟨⟨M, hM⟩, rfl⟩; exact horth_dot M hM
    have hF₀_le2 : Module.finrank ℂ F₀ ≤ 2 := hkerq2 ▸ Submodule.finrank_mono hF₀_le
    have hL₁_le2 : Module.finrank ℂ L₁ ≤ 2 := by
      obtain ⟨Py, _, hPyidem, hPyrank, hPyrange⟩ :=
        exists_orthProj_onto_submodule (Submodule.span ℂ ({y₀} : Set (Fin 3 → ℂ)))
      have hPy1 : Py.rank = 1 := hPyrank.trans (finrank_span_singleton hy₀)
      have hQy2 : (1 - Py).rank = 2 := by rw [rank_one_sub_idem_fsp hPyidem, hPy1]
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat3)) (B := 1 - Py)
        (t := 1) (U := L₁) (by
          rintro _ ⟨⟨M, _⟩, hMy0, rfl⟩; refine ⟨M, ?_⟩
          change (1 : Mat3) * M * (1 - Py) = M; rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
          suffices hMPy : M * Py = 0 by rw [hMPy, sub_zero]
          ext i j
          have hcol : Py.col j ∈ Submodule.span ℂ ({y₀} : Set (Fin 3 → ℂ)) :=
            hPyrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcol
          exact congrFun (show M *ᵥ Py.col j = 0 by
            rw [← hc, mulVec_smul, show M *ᵥ y₀ = 0 from hMy0, smul_zero]) i)
        (by rintro _ ⟨⟨M, hM⟩, _, rfl⟩ hne; exact hUno1 M hM hne)
      rw [Matrix.rank_one, Fintype.card_fin, hQy2] at h; omega
    have hev_rn := LinearMap.finrank_range_add_finrank_ker ev
    change Module.finrank ℂ F₀ + Module.finrank ℂ (LinearMap.ker ev) = Module.finrank ℂ U' at hev_rn
    have hL₁_fin : Module.finrank ℂ L₁ = Module.finrank ℂ (LinearMap.ker ev) :=
      Submodule.finrank_map_subtype_eq U' (LinearMap.ker ev)
    have hF₀2 : Module.finrank ℂ F₀ = 2 := by omega
    have hL₁2 : Module.finrank ℂ L₁ = 2 := by omega
    have hF₀_eq : F₀ = LinearMap.ker q := Submodule.eq_of_le_of_finrank_eq hF₀_le (by omega)
    set H₄ : Submodule ℂ (Fin 6 → ℂ) :=
      Submodule.span ℂ {w : Fin 6 → ℂ | ∃ A ∈ Ksub, ∃ v ∈ F₀, w = A *ᵥ v}
    have hH₄_ge4 : 4 ≤ Module.finrank ℂ H₄ := by
      have h := finrank_bilinear_mulVec_span_ge (U := Ksub) (F := F₀) (by omega) (by omega)
        (fun A hA hAne v _ ↦ hKinj A hA hAne v)
      change _ ≤ Module.finrank ℂ H₄ at h; omega
    by_cases hH₄5 : 5 ≤ Module.finrank ℂ H₄
    · let evP : P →ₗ[ℂ] (Fin 6 → ℂ) :=
        { toFun := fun X ↦ X.1 *ᵥ y₀, map_add' := fun _ _ ↦ add_mulVec _ _ _,
          map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }
      have hrnP := LinearMap.finrank_range_add_finrank_ker evP
      have hran_ge5 : 5 ≤ Module.finrank ℂ (LinearMap.range evP) := hH₄5.trans <|
        Submodule.finrank_mono <| Submodule.span_le.mpr (by
          rintro _ ⟨A, hA, _, ⟨⟨M, hM⟩, rfl⟩, rfl⟩
          exact ⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hM, rfl⟩⟩, by
            simp [evP, ev, mulVec_mulVec]⟩)
      have hL₁_rank : ∀ M ∈ L₁, M ≠ 0 → M.rank = 2 := by
        rintro _ ⟨⟨M, hM⟩, hMy0, rfl⟩ hMne
        dsimp only [Submodule.coe_subtype] at hMne ⊢
        have hgt1 := hUno1 M hM hMne
        have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
          have : LinearMap.ker M.mulVecLin ≠ ⊥ := fun h0 ↦
            hy₀ ((Submodule.mem_bot ℂ).mp (h0 ▸ hMy0))
          by_contra hlt; exact this (Submodule.finrank_eq_zero.mp (by omega))
        change M.rank + _ = 3 at hrn; omega
      have hP₁_ge5 := five_le_finrank_mul_rankTwo_pair_of_fullSpan_six_three hKeq3 hKrank hKfull
        hL₁2 hL₁_rank
      have hP₁_le_ker : Submodule.span ℂ {X : Mat63 | ∃ A ∈ Ksub, ∃ M ∈ L₁, X = A * M} ≤
          (LinearMap.ker evP).map P.subtype := by
        rw [Submodule.span_le]; rintro _ ⟨A, hA, _, ⟨⟨M, hM⟩, hMy0, rfl⟩, rfl⟩
        exact ⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hM, rfl⟩⟩, by
          change (A * M) *ᵥ y₀ = 0; rw [← mulVec_mulVec, show M *ᵥ y₀ = 0 from hMy0, mulVec_zero],
          rfl⟩
      have hker_ge5 : 5 ≤ Module.finrank ℂ (LinearMap.ker evP) :=
        hP₁_ge5.trans ((Submodule.finrank_mono hP₁_le_ker).trans_eq
          (Submodule.finrank_map_subtype_eq P (LinearMap.ker evP)))
      omega
    · have hH₄eq4 : Module.finrank ℂ H₄ = 4 := by omega
      let π := H₄.mkQ
      have hQdim : Module.finrank ℂ ((Fin 6 → ℂ) ⧸ H₄) = 2 := by
        have h := Submodule.finrank_quotient_add_finrank H₄
        rw [Module.finrank_pi, Fintype.card_fin, hH₄eq4] at h; omega
      let πStar : P →ₗ[ℂ] ((Fin 3 → ℂ) →ₗ[ℂ] ((Fin 6 → ℂ) ⧸ H₄)) :=
        { toFun := fun X ↦ π.comp X.1.mulVecLin
          map_add' := fun X Y ↦ LinearMap.ext fun v ↦ by simp [map_add]
          map_smul' := fun c X ↦ LinearMap.ext fun v ↦ by simp }
      have hπ_decomp : ∀ A ∈ Ksub, ∀ v : Fin 3 → ℂ, π (A *ᵥ v) = q v • π (A *ᵥ e₃) :=
        fun A hA v ↦ by
          have hvF : v - q v • e₃ ∈ F₀ := by
            rw [hF₀_eq, LinearMap.mem_ker, map_sub, LinearMap.map_smul, hqe₃, smul_eq_mul,
              mul_one, sub_self]
          have hmem : A *ᵥ (v - q v • e₃) ∈ H₄ := Submodule.subset_span ⟨A, hA, _, hvF, rfl⟩
          have h0 : π (A *ᵥ (v - q v • e₃)) = 0 := (Submodule.Quotient.mk_eq_zero H₄).mpr hmem
          rw [mulVec_sub, mulVec_smul, map_sub, LinearMap.map_smul, sub_eq_zero] at h0; exact h0
      let α : U' →ₗ[ℂ] Module.Dual ℂ (Fin 3 → ℂ) :=
        { toFun := fun M ↦ q.comp M.1.mulVecLin
          map_add' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp }
      set U'₀ : Submodule ℂ Mat3 := (LinearMap.ker α).map U'.subtype
      have hU'₀_fin : Module.finrank ℂ U'₀ = Module.finrank ℂ (LinearMap.ker α) :=
        Submodule.finrank_map_subtype_eq U' (LinearMap.ker α)
      have hα_ran_le2 : Module.finrank ℂ (LinearMap.range α) ≤ 2 := by
        let evy : Module.Dual ℂ (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
          { toFun := fun ℓ ↦ ℓ y₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hle : LinearMap.range α ≤ LinearMap.ker evy := by
          rintro _ ⟨⟨M, hM⟩, rfl⟩; exact horth_dot M hM
        have hrn := LinearMap.finrank_range_add_finrank_ker evy
        have hsurj : LinearMap.range evy = ⊤ := eq_top_iff.mpr fun c _ ↦ by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy₀
          refine ⟨(c * (y₀ i₀)⁻¹) • LinearMap.proj i₀, ?_⟩
          simp [evy, mul_assoc, inv_mul_cancel₀ hi₀]
        have hdual3 : Module.finrank ℂ (Module.Dual ℂ (Fin 3 → ℂ)) = 3 := by
          rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin]
        rw [hsurj, finrank_top, Module.finrank_self, hdual3] at hrn
        exact (Submodule.finrank_mono hle).trans (by omega)
      obtain ⟨PF, _, hPFidem, hPFrank, hPFrange⟩ := exists_orthProj_onto_submodule F₀
      have hPF2 : PF.rank = 2 := hPFrank.trans hF₀2
      have hU'₀_le2 : Module.finrank ℂ U'₀ ≤ 2 := by
        have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PF) (B := (1 : Mat3))
          (t := 1) (U := U'₀) (by
            rintro _ ⟨⟨M, _⟩, hα0, rfl⟩; refine ⟨M, ?_⟩
            change PF * M * (1 : Mat3) = M; rw [Matrix.mul_one]
            exact proj_mul_eq_self_of_col_mem_range_fsp hPFidem fun j ↦ by
              rw [hPFrange, hF₀_eq, LinearMap.mem_ker]
              have h0 := LinearMap.congr_fun hα0 (Pi.single j 1)
              simpa [α, mulVec_single_one] using h0)
          (by rintro _ ⟨⟨M, hM⟩, _, rfl⟩ hne; exact hUno1 M hM hne)
        rw [hPF2, Matrix.rank_one, Fintype.card_fin] at h; omega
      have hα_rn := LinearMap.finrank_range_add_finrank_ker α
      have hα_ran2 : Module.finrank ℂ (LinearMap.range α) = 2 := by omega
      have hU'₀2 : Module.finrank ℂ U'₀ = 2 := by omega
      let β : Ksub →ₗ[ℂ] ((Fin 6 → ℂ) ⧸ H₄) :=
        { toFun := fun A ↦ π (A.1 *ᵥ e₃)
          map_add' := fun _ _ ↦ by simp [add_mulVec, map_add]
          map_smul' := fun _ _ ↦ by simp [smul_mulVec] }
      have hβ_surj : Function.Surjective β := fun y ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective H₄ y
        have hmem : ∀ w' ∈ Submodule.span ℂ
            {z : Fin 6 → ℂ | ∃ A ∈ Ksub, ∃ v : Fin 3 → ℂ, z = A *ᵥ v},
            π w' ∈ LinearMap.range β := fun w' hw' ↦ by
          induction hw' using Submodule.span_induction with
          | mem _ hx =>
              obtain ⟨A, hA, v, rfl⟩ := hx
              refine ⟨q v • ⟨A, hA⟩, ?_⟩
              change π ((q v • A) *ᵥ e₃) = π (A *ᵥ v)
              rw [smul_mulVec, LinearMap.map_smul, hπ_decomp A hA v]
          | zero => exact ⟨0, by simp⟩
          | add _ _ _ _ h1 h2 =>
              obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
              exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
          | smul c _ _ h1 =>
              obtain ⟨a, ha⟩ := h1
              exact ⟨c • a, by rw [LinearMap.map_smul, ha, LinearMap.map_smul]⟩
        exact hmem w (hKfull ▸ Submodule.mem_top)
      let bQ := Module.finBasisOfFinrankEq ℂ ((Fin 6 → ℂ) ⧸ H₄) hQdim
      let bA := Module.finBasisOfFinrankEq ℂ (LinearMap.range α) hα_ran2
      have hA_pick : ∀ i : Fin 2, ∃ A : Ksub, β A = bQ i := fun i ↦ hβ_surj (bQ i)
      have hN_pick : ∀ j : Fin 2, ∃ N : U', α N = (bA j).1 := fun j ↦ (bA j).2
      choose A_b hA_b using hA_pick; choose N_b hN_b using hN_pick
      let f_b : Fin 2 × Fin 2 → LinearMap.range πStar := fun p ↦
        ⟨πStar ⟨(A_b p.1).1 * (N_b p.2).1,
          Submodule.subset_span ⟨(A_b p.1).1, (A_b p.1).2, (N_b p.2).1, (N_b p.2).2, rfl⟩⟩,
          ⟨_, rfl⟩⟩
      have hf_li : LinearIndependent ℂ f_b := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hval : ∀ v : Fin 3 → ℂ,
            ∑ i : Fin 2, (∑ j : Fin 2, c (i, j) * (bA j).1 v) • bQ i = 0 := fun v ↦ by
          have h0 := LinearMap.congr_fun (congrArg Subtype.val hc) v
          rw [Submodule.coe_sum, LinearMap.sum_apply, ZeroMemClass.coe_zero,
            LinearMap.zero_apply] at h0
          rw [← h0, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Submodule.coe_smul_of_tower, LinearMap.smul_apply]
          change (c (i, j) * (bA j).1 v) • bQ i = c (i, j) • π (((A_b i).1 * (N_b j).1) *ᵥ v)
          rw [← mulVec_mulVec, hπ_decomp (A_b i).1 (A_b i).2, mul_smul,
            show π ((A_b i).1 *ᵥ e₃) = bQ i from hA_b i,
            show q ((N_b j).1 *ᵥ v) = (bA j).1 v from LinearMap.congr_fun (hN_b j) v]
        intro ⟨i, j⟩
        have hi : ∀ v : Fin 3 → ℂ, ∑ j' : Fin 2, c (i, j') * (bA j').1 v = 0 := fun v ↦
          Fintype.linearIndependent_iff.mp bQ.linearIndependent _ (hval v) i
        have hlin : ∑ j' : Fin 2, c (i, j') • bA j' = 0 := Subtype.ext <| LinearMap.ext fun v ↦ by
          simpa [smul_eq_mul] using hi v
        exact Fintype.linearIndependent_iff.mp bA.linearIndependent (fun j' ↦ c (i, j')) hlin j
      have hran_ge4 : 4 ≤ Module.finrank ℂ (LinearMap.range πStar) := by
        have := hf_li.fintype_card_le_finrank
        simp only [Fintype.card_prod, Fintype.card_fin] at this; omega
      have hU'₀_F₀ : ∀ M ∈ U'₀, ∀ v : Fin 3 → ℂ, M *ᵥ v ∈ F₀ := by
        rintro _ ⟨⟨M, _⟩, hα0, rfl⟩ v
        rw [hF₀_eq, LinearMap.mem_ker]; exact LinearMap.congr_fun hα0 v
      obtain ⟨N₁, hN₁U, hN₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show U'₀ ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hU'₀2; omega)
      have hN₁le2 : N₁.rank ≤ 2 := hF₀2 ▸ Submodule.finrank_mono (by
        rintro _ ⟨v, rfl⟩; exact hU'₀_F₀ N₁ hN₁U v)
      have hkerN₁_ne : LinearMap.ker N₁.mulVecLin ≠ ⊥ := fun h0 ↦ by
        have hrn := LinearMap.finrank_range_add_finrank_ker N₁.mulVecLin
        rw [h0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
        change N₁.rank = 3 at hrn; omega
      obtain ⟨x₀, hx₀ker, hx₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerN₁_ne
      have hexN₀ : ∃ N₀ ∈ U'₀, N₀ *ᵥ x₀ ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨Px, _, hPxidem, hPxrank, hPxrange⟩ :=
          exists_orthProj_onto_submodule (Submodule.span ℂ ({x₀} : Set (Fin 3 → ℂ)))
        have hQx2 : (1 - Px).rank = 2 := by
          rw [rank_one_sub_idem_fsp hPxidem, hPxrank, finrank_span_singleton hx₀ne]
        have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PF) (B := 1 - Px) (t := 1)
          (U := U'₀) (fun M hM ↦ ⟨M, by
            change PF * M * (1 - Px) = M
            rw [proj_mul_eq_self_of_col_mem_range_fsp hPFidem fun j ↦ by
                  rw [hPFrange]; simpa [mulVec_single_one] using hU'₀_F₀ M hM (Pi.single j 1),
              Matrix.mul_sub, Matrix.mul_one]
            suffices hMPx : M * Px = 0 by rw [hMPx, sub_zero]
            ext i j
            have hcol : Px.col j ∈ Submodule.span ℂ ({x₀} : Set (Fin 3 → ℂ)) :=
              hPxrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcol
            exact congrFun (show M *ᵥ Px.col j = 0 by
              rw [← hc, mulVec_smul, hall M hM, smul_zero]) i⟩)
          (by rintro _ ⟨⟨M, hM⟩, _, rfl⟩ hne; exact hUno1 M hM hne)
        rw [hPF2, hQx2] at h; omega
      obtain ⟨N₀, hN₀U, hN₀x₀⟩ := hexN₀
      obtain ⟨x₁, hN₁x₁⟩ := exists_mulVec_ne_zero_fsp hN₁ne
      have hP₀_ge6 := finrank_bilinear_matrix_span_ge_of_flag (U := Ksub) (L := U'₀) (R := ⊤)
        (by omega) (fun _ _ _ ↦ trivial) (fun A hA hAne v _ ↦ hKinj A hA hAne v) (x := ![x₀, x₁])
        fun i ↦ by
          fin_cases i
          · exact ⟨N₀, hN₀U, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hN₀x₀⟩
          · exact ⟨N₁, hN₁U, fun j hj ↦ by
              fin_cases j <;> first | exact hx₀ker | exact absurd hj (by decide), hN₁x₁⟩
      have hP₀_le_ker : Submodule.span ℂ {X : Mat63 | ∃ A ∈ Ksub, ∃ M ∈ U'₀, X = A * M} ≤
          (LinearMap.ker πStar).map P.subtype := by
        rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hMU₀, rfl⟩
        obtain ⟨⟨M', hM'U⟩, hα0, rfl⟩ := hMU₀
        refine ⟨⟨A * M', Submodule.subset_span ⟨A, hA, M', hM'U, rfl⟩⟩, ?_, rfl⟩
        refine LinearMap.ext fun v ↦ ?_
        change π ((A * M') *ᵥ v) = 0; rw [← mulVec_mulVec]
        refine (Submodule.Quotient.mk_eq_zero H₄).mpr
          (Submodule.subset_span ⟨A, hA, M' *ᵥ v, ?_, rfl⟩)
        rw [hF₀_eq, LinearMap.mem_ker]; exact LinearMap.congr_fun hα0 v
      have hker_ge6 : 6 ≤ Module.finrank ℂ (LinearMap.ker πStar) := by
        have := (Submodule.finrank_mono hP₀_le_ker).trans_eq
          (Submodule.finrank_map_subtype_eq P (LinearMap.ker πStar))
        omega
      have hrnπ := LinearMap.finrank_range_add_finrank_ker πStar; omega

/-! ### Off-diagonal compression ceiling at \(D = 6, r \ge 12\) -/

/-- **Off-diagonal and codimension ceiling at \(D = 6, r \ge 12\) when \(\dim(Q W Q) \ge 5\)
(without trace preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) with
\(\operatorname{krausRank}(K) \ge 12\), \(S_1(K)\) avoids rank \(\le 2\), \(B \in S_1(K)\) has
rank \(3\) with \(P\) the orthogonal projection onto \(\ker B\), \(\dim_{\mathbb{C}} K_P = 3\),
and \(\dim_{\mathbb{C}}(Q W Q) \ge 5\) (\(Q = 1 - P\)), then \(\dim_{\mathbb{C}}(Q W Q) = 5\),
\(\dim_{\mathbb{C}} U' \le 3\), \(\dim_{\mathbb{C}} K_B \le 3\), and
\(\dim_{\mathbb{C}} W \le 11\). -/
theorem finrank_offDiag_le_three_of_eq_six_of_five_le_projCompress {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K)) (hr : 12 ≤ krausRank K)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {B P : Mat6} (hB : B ∈ wordSpan K 1) (hB3 : B.rank = 3)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) = 3)
    (hQ5 : 5 ≤ Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P)))) :
    let W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 5 ∧
      Module.finrank ℂ U' ≤ 3 ∧
      Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≤ 3 ∧
      Module.finrank ℂ W ≤ 11 := by
  intro W W₀ U'
  set Q : Mat6 := 1 - P
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 6 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 3
    rw [hPrange]; omega
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem_fsp hPidem, hP3]
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKP3' : Module.finrank ℂ KP = 3 := hKP3
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
    fun A hA hAP hAne ↦ by
      have := (show A * Q = A by simp [Q, Matrix.mul_sub, hAP]) ▸ rank_mul_le_right A Q
      have := hno2 A hA hAne; change A.rank = Q.rank; omega
  have hQle5 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) ≤ 5 :=
    finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel
      K hPh hPidem hP3 hKPrank (le_of_eq hKP3.symm)
  have hQ5' : 5 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) := hQ5
  have hQeq5 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 5 := by omega
  have hfull := span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress
    K hPh hPidem hP3 hKPrank (le_of_eq hKP3.symm) hQ5
  obtain ⟨hdimW, hU'_le, hU'_rank, _, _, hKB_le, hprod_mem⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hVP_le9 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
      LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6) ≤ 9 := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P; rw [hPh, hP3] at hident
    have hrnP := finrank_map_add_inf_ker_fsp (wordSpan K 1) (LinearMap.mulRight ℂ P)
    change Module.finrank ℂ _ + Module.finrank ℂ KP = krausRank K at hrnP; omega
  have hU'_le3 : Module.finrank ℂ U' ≤ 3 := by
    by_contra hU'4
    let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin) hQ3
    let bP := Module.finBasisOfFinrankEq ℂ (LinearMap.range P.mulVecLin) hP3
    let VQ : Mat63 := Matrix.of fun i j ↦ (bQ j).1 i
    let VP : Mat63 := Matrix.of fun i j ↦ (bP j).1 i
    have hVQ_mv : ∀ c : Fin 3 → ℂ, VQ *ᵥ c = ∑ j : Fin 3, c j • (bQ j).1 := fun c ↦ by
      funext i; simp only [mulVec, dotProduct, VQ, of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    have hVP_mv : ∀ c : Fin 3 → ℂ, VP *ᵥ c = ∑ j : Fin 3, c j • (bP j).1 := fun c ↦ by
      funext i; simp only [mulVec, dotProduct, VP, of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    have hVQ_inj : Function.Injective VQ.mulVecLin :=
      (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
        funext j; exact Fintype.linearIndependent_iff.mp bQ.linearIndependent c (Subtype.ext (by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hVQ_mv c,
            ZeroMemClass.coe_zero] using (show VQ *ᵥ c = 0 from hc))) j
    have hVP_inj : Function.Injective VP.mulVecLin :=
      (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
        funext j; exact Fintype.linearIndependent_iff.mp bP.linearIndependent c (Subtype.ext (by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hVP_mv c,
            ZeroMemClass.coe_zero] using (show VP *ᵥ c = 0 from hc))) j
    have hVQ_ran : LinearMap.range VQ.mulVecLin = LinearMap.range Q.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, hVQ_mv]
            exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bQ j).2)
        (by rw [LinearMap.finrank_range_of_inj hVQ_inj, Module.finrank_pi, Fintype.card_fin]
            exact hQ3.symm)
    have hVP_ran : LinearMap.range VP.mulVecLin = LinearMap.range P.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, hVP_mv]
            exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bP j).2)
        (by rw [LinearMap.finrank_range_of_inj hVP_inj, Module.finrank_pi, Fintype.card_fin]
            exact hP3.symm)
    let rVQ : Mat6 →ₗ[ℂ] Mat63 :=
      { toFun := fun A ↦ A * VQ, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
        map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
    let rVP : Mat6 →ₗ[ℂ] Mat63 :=
      { toFun := fun X ↦ X * VP, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
        map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
    have hKP_inj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin, A *ᵥ v = 0 → v = 0 :=
      fun A hA hAne ↦ by
        have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]
        let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
        have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
          ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
            by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, mulVec_mulVec, hAQ]⟩⟩
        have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
        have hbot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
          have hAr := hKPrank A hA.1 hA.2 hAne
          change A.rank = Q.rank at hAr; change A.rank + _ = Q.rank at hgrn; omega)
        intro v hv hAv
        have hmem : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
        rw [hbot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
    have hrVQ_inj : Function.Injective (rVQ.domRestrict KP) :=
      (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ Subtype.ext <| by
        dsimp only; by_contra hAne
        have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]
        exact hAne <| Matrix.ext fun i j ↦ by
          have hcol : Q.col j ∈ LinearMap.range Q.mulVecLin := ⟨Pi.single j 1, by ext a; simp⟩
          obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hcol
          have h1 : (A * Q) i j = (A *ᵥ Q.col j) i := by simp [mul_apply, mulVec, dotProduct]
          rw [← hAQ, h1, ← hc, mulVecLin_apply, mulVec_mulVec, show A * VQ = 0 from h0,
            zero_mulVec]; rfl
    set Krect : Submodule ℂ Mat63 := KP.map rVQ
    have hKrect_dim : 3 ≤ Module.finrank ℂ Krect := by
      rw [show Krect = LinearMap.range (rVQ.domRestrict KP) by ext M; simp [Krect],
        LinearMap.finrank_range_of_inj hrVQ_inj]; omega
    have hKrect_rank : ∀ M ∈ Krect, M ≠ 0 → M.rank = 3 := by
      rintro _ ⟨A, hA, rfl⟩ hne
      have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rVQ, h0])
      have hinj : Function.Injective (A * VQ).mulVecLin :=
        (injective_iff_map_eq_zero _).mpr fun c hc ↦ hVQ_inj (by
          rw [LinearMap.map_zero]; exact hKP_inj A hA hAne (VQ *ᵥ c) (hVQ_ran ▸ ⟨c, rfl⟩)
            (by rw [mulVec_mulVec]; exact hc))
      have hrn := LinearMap.finrank_range_add_finrank_ker (A * VQ).mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
        Fintype.card_fin] at hrn; exact hrn
    have hKrect_full : Submodule.span ℂ {w : Fin 6 → ℂ |
        ∃ A ∈ Krect, ∃ v : Fin 3 → ℂ, w = A *ᵥ v} = ⊤ := by
      rw [eq_top_iff, ← hfull, Submodule.span_le]
      rintro _ ⟨A, hA, v, hvQ, rfl⟩
      obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hvQ
      exact Submodule.subset_span ⟨A * VQ, ⟨A, hA, rfl⟩, c, by
        rw [← hc, mulVecLin_apply, mulVec_mulVec]⟩
    have hU'_RQ : ∀ M ∈ U', ∀ v, M *ᵥ v ∈ LinearMap.range Q.mulVecLin := fun M hM v ↦ by
      obtain ⟨C, rfl⟩ := hU'_le hM; refine ⟨(Q * C * P) *ᵥ v, ?_⟩
      change Q *ᵥ ((Q * C * P) *ᵥ v) = (Q * C * P) *ᵥ v
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, hQidem]
    let ΦU : U' →ₗ[ℂ] Mat3 :=
      { toFun := fun M ↦ Matrix.of fun i j ↦ bQ.repr ⟨M.1 *ᵥ (bP j).1, hU'_RQ M.1 M.2 _⟩ i
        map_add' := fun M N ↦ by
          ext i j; dsimp only [of_apply, Matrix.add_apply]
          rw [show (⟨(M + N).1 *ᵥ (bP j).1, _⟩ : LinearMap.range Q.mulVecLin) =
            ⟨M.1 *ᵥ (bP j).1, hU'_RQ M.1 M.2 _⟩ + ⟨N.1 *ᵥ (bP j).1, hU'_RQ N.1 N.2 _⟩ from
              Subtype.ext (by simp [add_mulVec]), map_add]; rfl
        map_smul' := fun c M ↦ by
          ext i j; dsimp only [of_apply, Matrix.smul_apply, RingHom.id_apply]
          rw [show (⟨(c • M).1 *ᵥ (bP j).1, _⟩ : LinearMap.range Q.mulVecLin) =
            c • ⟨M.1 *ᵥ (bP j).1, hU'_RQ M.1 M.2 _⟩ from Subtype.ext (by simp [smul_mulVec]),
            LinearEquiv.map_smul]; rfl }
    have hVQ_ΦU : ∀ M : U', VQ * ΦU M = M.1 * VP := fun M ↦ Matrix.ext fun i j ↦ by
      have h1 : (VQ * ΦU M) i j = (VQ *ᵥ (ΦU M).col j) i := by simp [mul_apply, mulVec, dotProduct]
      have h2 : (M.1 * VP) i j = (M.1 *ᵥ (bP j).1) i := by simp [mul_apply, mulVec, dotProduct, VP]
      rw [h1, h2, hVQ_mv]
      have hsum := congrArg Subtype.val (bQ.sum_repr ⟨M.1 *ᵥ (bP j).1, hU'_RQ M.1 M.2 _⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ΦU, LinearMap.coe_mk,
        AddHom.coe_mk, col_apply, of_apply] using congrFun hsum i
    have hΦU_inj : Function.Injective ΦU := (injective_iff_map_eq_zero _).mpr fun M h0 ↦
      Subtype.ext <| by
        obtain ⟨C, hC⟩ := hU'_le M.2
        have hMP : M.1 * P = M.1 := by
          rw [← hC]; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]
        have hMVP : M.1 * VP = 0 := by rw [← hVQ_ΦU M, h0, Matrix.mul_zero]
        exact Matrix.ext fun i j ↦ by
          have hcol : P.col j ∈ LinearMap.range P.mulVecLin := ⟨Pi.single j 1, by ext a; simp⟩
          obtain ⟨c, hc⟩ := hVP_ran.symm ▸ hcol
          have h1 : (M.1 * P) i j = (M.1 *ᵥ P.col j) i := by simp [mul_apply, mulVec, dotProduct]
          rw [← hMP, h1, ← hc, mulVecLin_apply, mulVec_mulVec, hMVP, zero_mulVec]; rfl
    set Urect : Submodule ℂ Mat3 := LinearMap.range ΦU
    have hUrect_dim : 4 ≤ Module.finrank ℂ Urect := by
      rw [LinearMap.finrank_range_of_inj hΦU_inj]; omega
    have hUrect_no1 : ∀ N ∈ Urect, N ≠ 0 → 1 < N.rank := by
      rintro _ ⟨M, rfl⟩ hne
      have hMne : M.1 ≠ 0 := fun h0 ↦ hne (by rw [show M = 0 from Subtype.ext h0, map_zero])
      have hMge2 := hU'_rank M.1 M.2 hMne
      obtain ⟨C, hC⟩ := hU'_le M.2
      have hMP : M.1 * P = M.1 := by
        rw [← hC]; change Q * C * P * P = Q * C * P; rw [mul_assoc, hPidem]
      have hran_eq : LinearMap.range (M.1 * VP).mulVecLin = LinearMap.range M.1.mulVecLin := by
        ext y; constructor
        · rintro ⟨c, rfl⟩; exact ⟨VP *ᵥ c, by simp [mulVec_mulVec]⟩
        · rintro ⟨v, rfl⟩
          have hPv : P *ᵥ v ∈ LinearMap.range P.mulVecLin := ⟨v, rfl⟩
          obtain ⟨c, hc⟩ := hVP_ran.symm ▸ hPv
          exact ⟨c, by rw [mulVecLin_apply, ← mulVec_mulVec,
            show VP *ᵥ c = P *ᵥ v from hc, mulVec_mulVec, hMP]; rfl⟩
      have hrk : (ΦU M).rank = M.1.rank := by
        have hcomp : (VQ * ΦU M).mulVecLin = VQ.mulVecLin.comp (ΦU M).mulVecLin := by ext v; simp
        have h1 : (VQ * ΦU M).rank = (ΦU M).rank := by
          change Module.finrank ℂ (LinearMap.range (VQ * ΦU M).mulVecLin) = _
          rw [hcomp, LinearMap.range_comp,
            show (LinearMap.range (ΦU M).mulVecLin).map VQ.mulVecLin =
              LinearMap.range (VQ.mulVecLin.domRestrict (LinearMap.range (ΦU M).mulVecLin)) by
                ext y; simp,
            LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hVQ_inj h)]; rfl
        rw [← h1, hVQ_ΦU M]
        exact congrArg (fun S : Submodule ℂ (Fin 6 → ℂ) ↦ Module.finrank ℂ S) hran_eq
      omega
    have hten := ten_le_finrank_bilinear_matrix_span_of_fullSpan_six_three
      hKrect_dim hKrect_rank hKrect_full hUrect_dim hUrect_no1
    have hle_map : Submodule.span ℂ {X : Mat63 | ∃ A ∈ Krect, ∃ N ∈ Urect, X = A * N} ≤
        ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6).map rVP := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨M, rfl⟩, rfl⟩
      refine ⟨A * M.1, hprod_mem A hA.1 hA.2 M.1 M.2, ?_⟩
      change (A * M.1) * VP = (A * VQ) * ΦU M
      rw [Matrix.mul_assoc A VQ, hVQ_ΦU M, Matrix.mul_assoc]
    have hle9 :=
      ((Submodule.finrank_mono hle_map).trans (Submodule.finrank_map_le _ _)).trans hVP_le9
    omega
  have hKB_le3 : Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≤
      3 := by
    change P.rank ≤ 3 → Module.finrank ℂ
      (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≤ Module.finrank ℂ U' at hKB_le
    have := hKB_le (by omega); omega
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' +
    Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) at hdimW
  exact ⟨hQeq5, hU'_le3, hKB_le3, by omega⟩

end Kraus

end
