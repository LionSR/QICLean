/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import QICLean.Kraus.Wielandt.ConfusabilityBilinearProduct

/-!
# Bilinear flag bounds, eigenvector compression, and complete \(D = 6, r \ge 13\) closure

For complex matrix subspaces and positivity-improving finite Kraus families \(K\) on
\(M_D(\mathbb{C})\) (without trace preservation), this file develops **Engine D**:
1. **Bilinear vector-span and flag bounds (Theorems D1, D2):**
   \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A v : A \in U, v \in F\}
   \ge \dim_{\mathbb{C}} U + \dim_{\mathbb{C}} F - 1\), and every \(t\)-drop flag on \(L\)
   forces \(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in U, M \in L\}
   \ge t(\dim_{\mathbb{C}} U - 1) + \dim_{\mathbb{C}} L\).
2. **Five-drop flag in \(M_{3 \times 6}(\mathbb{C})\) (Theorem D3):** every rank-\(1\)-avoiding
   subspace \(L \subseteq M_{3 \times 6}(\mathbb{C})\) with \(\dim_{\mathbb{C}} L \ge 9\)
   admits a \(5\)-drop flag.
3. **Eigenvector compression ceiling at \(D = 6\) (Theorem D4):** for a rank-\(3\) orthogonal
   projection \(P\) with \(Q = 1 - P\) and \(\dim_{\mathbb{C}} K_P \ge 3\),
   \(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 6\).
4. **Complete \(D = 6, \operatorname{krausRank}(K) \ge 13\) closure (Theorem D5):** proves
   \(\dim_{\mathbb{C}} S(K)^\perp \le 11\), \(\dim_{\mathbb{C}} S(K) \ge 25\), and
   \(C_0(E_K) = 0\) (and for \(E_K^n\)) unconditionally at \(D = 6, r \ge 13\).

**Scope restriction (general dimension \(D \ge 6\)):** closes \(D = 6\) for
\(\operatorname{krausRank}(K^{[n]}) \ge 13\), slashing the remaining \(D = 6\) window to
\(\operatorname{krausRank}(K^{[n]}) \in \{11, 12\}\), \(S_1(K^{[n]})\) avoiding ranks \(1, 2\),
and \(11 \le \dim_{\mathbb{C}} S(K^{[n]})^\perp \le 14\); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

/-! ### Shared local helpers -/

private lemma one_le_rank_of_ne_zero_bf {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_bf {D : ℕ} : (1 : Matrix (Fin D) (Fin D) ℂ).rank = D := by
  rw [← Matrix.finrank_range_mulVecLin]
  rw [show LinearMap.range (1 : Matrix (Fin D) (Fin D) ℂ).mulVecLin = ⊤ from
    eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma rank_one_sub_idem_bf {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPidem,
        sub_self, Matrix.zero_mulVec],
      fun hv ↦ ⟨v, by rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        show P *ᵥ v = 0 from hv, sub_zero]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  rw [← Matrix.finrank_range_mulVecLin (1 - P), ← Matrix.finrank_range_mulVecLin P, hrange]
  omega

private lemma finrank_orth_add_confSpan_bf {D : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
    rw [Module.finrank_matrix]; simp [sq]
  have := htot ▸ Submodule.finrank_le (confusabilitySpan K); omega

private def evalVecLM {m n : ℕ} (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (x : Fin n → ℂ) :
    S →ₗ[ℂ] (Fin m → ℂ) :=
  { toFun := fun M ↦ M.val *ᵥ x
    map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
    map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }

private lemma conjTranspose_mul_mem_confSpan_bf {D : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A ∈ wordSpan K 1) (hB : B ∈ wordSpan K 1) : Aᴴ * B ∈ confusabilitySpan K := by
  rw [wordSpan_one] at hA hB
  induction hA using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; induction hB using Submodule.span_induction with
      | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul _ _ _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [conjTranspose_add, Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [conjTranspose_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1

private lemma conjTranspose_mem_orth_confSpan_bf {D : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {Z : Matrix (Fin D) (Fin D) ℂ}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢
  intro X hX; have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply] at hXh ⊢
  rw [show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm], hXh, star_zero]

private lemma inj_on_range_of_mul_proj_zero_rank_bf {D : ℕ}
    {P A : Matrix (Fin D) (Fin D) ℂ} (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  set Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
  have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
  let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, Matrix.mulVec_mulVec, hAQ]⟩⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
  have hker_bot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [Matrix.finrank_range_mulVecLin A, Matrix.finrank_range_mulVecLin Q] at hgrn
    omega)
  intro v hv hAv
  have hmem : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
  rw [hker_bot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem

private lemma exists_mulVec_ne_zero_bf {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} (hM : M ≠ 0) :
    ∃ x : Fin n → ℂ, M *ᵥ x ≠ 0 := by
  by_contra hall; push Not at hall; apply hM; ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hall (Pi.single j 1)) i

private lemma proj_mul_eq_self_of_col_mem_range_bf {D : ℕ} {P Z : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  have hfix : P *ᵥ Z.col j = Z.col j := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
  exact (show (P * Z) i j = (P *ᵥ Z.col j) i by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl).trans
    (congrFun hfix i)

private lemma finrank_map_of_inj_bf {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (f : E →ₗ[ℂ] F) (hf : Function.Injective f) (S : Submodule ℂ E) :
    Module.finrank ℂ (S.map f) = Module.finrank ℂ S := by
  have hran : LinearMap.range (f.domRestrict S) = S.map f := by ext y; simp [Submodule.mem_map]
  rw [← hran, LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext (hf h))]

/-! ### Theorem D1: General Hopf/determinantal bilinear vector-span bound -/

/-- **General Hopf/determinantal bilinear vector-span bound over \(\mathbb{C}\) (Theorem D1).**
If \(U \subseteq M_{m \times n}(\mathbb{C})\) and \(F \subseteq \mathbb{C}^n\) are nonzero
subspaces such that every nonzero \(A \in U\) is injective on \(F\), then
\(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A v : A \in U, v \in F\}
\ge \dim_{\mathbb{C}} U + \dim_{\mathbb{C}} F - 1\). -/
theorem finrank_bilinear_mulVec_span_ge {m n : ℕ}
    {U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {F : Submodule ℂ (Fin n → ℂ)}
    (hUpos : 1 ≤ Module.finrank ℂ U) (hFpos : 1 ≤ Module.finrank ℂ F)
    (hinj : ∀ A ∈ U, A ≠ 0 → ∀ v ∈ F, A *ᵥ v = 0 → v = 0) :
    Module.finrank ℂ U + Module.finrank ℂ F - 1 ≤
      Module.finrank ℂ
        (Submodule.span ℂ {w : Fin m → ℂ | ∃ A ∈ U, ∃ v ∈ F, w = A *ᵥ v}) := by
  set S_out : Submodule ℂ (Fin m → ℂ) :=
    Submodule.span ℂ {w : Fin m → ℂ | ∃ A ∈ U, ∃ v ∈ F, w = A *ᵥ v}
  set f := Module.finrank ℂ F; set s := Module.finrank ℂ S_out
  let bF := Module.finBasis ℂ F; let bS := Module.finBasis ℂ S_out
  let Φ : U →ₗ[ℂ] Matrix (Fin s) (Fin f) ℂ :=
    { toFun := fun A ↦ Matrix.of fun i j ↦
        bS.equivFun ⟨A.val *ᵥ (bF j).val,
            Submodule.subset_span ⟨A.val, A.property, (bF j).val, (bF j).property, rfl⟩⟩ i
      map_add' := fun A B ↦ by
        ext i j; dsimp only [Matrix.of_apply, Matrix.add_apply]
        rw [show (⟨(A + B).val *ᵥ (bF j).val, _⟩ : S_out) =
          ⟨A.val *ᵥ (bF j).val,
            Submodule.subset_span ⟨A.val, A.property, (bF j).val, (bF j).property, rfl⟩⟩ +
          ⟨B.val *ᵥ (bF j).val,
            Submodule.subset_span ⟨B.val, B.property, (bF j).val, (bF j).property, rfl⟩⟩ from
            Subtype.ext (by simp [Matrix.add_mulVec]), map_add]; rfl
      map_smul' := fun c A ↦ by
        ext i j; dsimp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
        rw [show (⟨(c • A).val *ᵥ (bF j).val, _⟩ : S_out) =
          c • ⟨A.val *ᵥ (bF j).val,
            Submodule.subset_span ⟨A.val, A.property, (bF j).val, (bF j).property, rfl⟩⟩ from
            Subtype.ext (by simp [Matrix.smul_mulVec]), LinearEquiv.map_smul]; rfl }
  have hΦ_rank : ∀ A : U, A ≠ 0 → (Φ A).rank = f := fun A hAne ↦ by
    have hker : LinearMap.ker (Φ A).mulVecLin = ⊥ := by
      rw [eq_bot_iff]; intro c hc
      have hsum_mem : ∑ j : Fin f, c j • (bF j).val ∈ F :=
        Submodule.sum_mem _ fun j _ ↦ F.smul_mem _ (bF j).property
      have hsum_eq : (⟨A.val *ᵥ (∑ j : Fin f, c j • (bF j).val),
            Submodule.subset_span ⟨A.val, A.property, _, hsum_mem, rfl⟩⟩ : S_out) =
          ∑ j : Fin f, c j • (⟨A.val *ᵥ (bF j).val,
            Submodule.subset_span ⟨A.val, A.property, (bF j).val, (bF j).property, rfl⟩⟩ : S_out) :=
        Subtype.ext (by simp [Matrix.mulVec_sum, Matrix.mulVec_smul])
      have hrepr0 : bS.equivFun ⟨A.val *ᵥ (∑ j : Fin f, c j • (bF j).val),
          Submodule.subset_span ⟨A.val, A.property, _, hsum_mem, rfl⟩⟩ = 0 := by
        funext i; rw [hsum_eq, map_sum, Finset.sum_apply]
        simpa only [Matrix.mulVec, dotProduct, Φ, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.of_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
          Pi.zero_apply] using congrFun (show (Φ A) *ᵥ c = 0 from hc) i
      have hv0 : ∑ j : Fin f, c j • (bF j).val = 0 :=
        hinj A.val A.property (fun h0 ↦ hAne (Subtype.ext h0)) _ hsum_mem
          (congrArg Subtype.val (bS.equivFun.injective (hrepr0.trans (map_zero bS.equivFun).symm)))
      rw [Submodule.mem_bot]; funext j
      exact Fintype.linearIndependent_iff.mp bF.linearIndependent c
        (Subtype.ext (by simpa using hv0)) j
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ A).mulVecLin
    rwa [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin,
      Matrix.finrank_range_mulVecLin] at hrn
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro A h0; by_contra hAne
    have hr := hΦ_rank A hAne; rw [h0, Matrix.rank_zero] at hr; omega
  obtain ⟨A₀, hA₀U, hA₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (U : Submodule ℂ _) ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hUpos; omega)
  have hf_le_s : f ≤ s := by
    have hr := hΦ_rank ⟨A₀, hA₀U⟩ (fun h0 ↦ hA₀ne (congrArg Subtype.val h0))
    have hle : (Φ ⟨A₀, hA₀U⟩).rank ≤ Module.finrank ℂ (Fin s → ℂ) := Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_fin] at hle; omega
  have hdet := finrank_le_mul_sub_of_forall_rank_gt (m := s) (n := f) (r := f - 1)
    (LinearMap.range Φ) (by
      rintro _ ⟨A, rfl⟩ hne; rw [hΦ_rank A (fun h0 ↦ hne (by simp [h0]))]; omega)
  rw [LinearMap.finrank_range_of_inj hΦ_inj, show f - (f - 1) = 1 by omega, mul_one] at hdet
  omega

/-! ### Theorem D2: Bilinear matrix-product flag lower bound -/

/-- **Bilinear matrix-product flag lower bound (Theorem D2).** For subspaces
\(U \subseteq M_{m \times n}(\mathbb{C})\) (\(\dim_{\mathbb{C}} U \ge 1\)),
\(L \subseteq M_{n \times p}(\mathbb{C})\), and \(R \subseteq \mathbb{C}^n\) such that every
\(M \in L\) maps into \(R\) and every nonzero \(A \in U\) is injective on \(R\), any
\(t\)-drop flag \((x_0, \dots, x_{t-1})\) in \(\mathbb{C}^p\) forces
\(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A M : A \in U, M \in L\}
\ge t(\dim_{\mathbb{C}} U - 1) + \dim_{\mathbb{C}} L\). -/
theorem finrank_bilinear_matrix_span_ge_of_flag {m n p t : ℕ}
    {U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {L : Submodule ℂ (Matrix (Fin n) (Fin p) ℂ)}
    {R : Submodule ℂ (Fin n → ℂ)}
    (hUpos : 1 ≤ Module.finrank ℂ U)
    (hLR : ∀ M ∈ L, ∀ v : Fin p → ℂ, M *ᵥ v ∈ R)
    (hinj : ∀ A ∈ U, A ≠ 0 → ∀ v ∈ R, A *ᵥ v = 0 → v = 0)
    {x : Fin t → (Fin p → ℂ)}
    (hflag : ∀ i : Fin t, ∃ M ∈ L, (∀ j : Fin t, j < i → M *ᵥ x j = 0) ∧ M *ᵥ x i ≠ 0) :
    t * (Module.finrank ℂ U - 1) + Module.finrank ℂ L ≤
      Module.finrank ℂ
        (Submodule.span ℂ {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M}) := by
  induction t generalizing L with
  | zero =>
      simp only [zero_mul, zero_add]
      obtain ⟨A₀, hA₀U, hA₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show (U : Submodule ℂ _) ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hUpos; omega)
      let ι₀ : L →ₗ[ℂ]
          Submodule.span ℂ {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M} :=
        { toFun := fun M ↦ ⟨A₀ * M.val, Submodule.subset_span ⟨A₀, hA₀U, M.val, M.property, rfl⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
      refine LinearMap.finrank_le_finrank_of_injective (f := ι₀) ?_
      rw [injective_iff_map_eq_zero]; rintro ⟨M, hM⟩ h0; apply Subtype.ext; dsimp only; ext i j
      have hcol : M *ᵥ Pi.single j (1 : ℂ) = 0 := hinj A₀ hA₀U hA₀ne _ (hLR M hM _)
        (by rw [Matrix.mulVec_mulVec, show A₀ * M = 0 from congrArg Subtype.val h0,
          Matrix.zero_mulVec])
      simpa [Matrix.mulVec_single_one] using congrFun hcol i
  | succ t ih =>
      set S_prod : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ) :=
        Submodule.span ℂ {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M}
      let evL := evalVecLM L (x 0); let evP := evalVecLM S_prod (x 0)
      have hrnL := LinearMap.finrank_range_add_finrank_ker evL
      have hrnP := LinearMap.finrank_range_add_finrank_ker evP
      set F₀ : Submodule ℂ (Fin n → ℂ) := LinearMap.range evL
      have hF₀pos : 1 ≤ Module.finrank ℂ F₀ := by
        obtain ⟨M₀, hM₀L, _, hM₀x⟩ := hflag 0
        have hne : F₀ ≠ ⊥ := fun h0 ↦ hM₀x ((Submodule.mem_bot ℂ).mp (h0 ▸ ⟨⟨M₀, hM₀L⟩, rfl⟩))
        by_contra hlt; exact hne (Submodule.finrank_eq_zero.mp (by omega))
      have hran_ge : Module.finrank ℂ U + Module.finrank ℂ F₀ - 1 ≤
          Module.finrank ℂ (LinearMap.range evP) :=
        (finrank_bilinear_mulVec_span_ge hUpos hF₀pos (fun A hA hAne v hv ↦ by
          obtain ⟨⟨M, hM⟩, rfl⟩ := hv; exact hinj A hA hAne _ (hLR M hM _))).trans
          (Submodule.finrank_mono <| Submodule.span_le.mpr (by
            rintro _ ⟨A, hA, _, ⟨⟨M, hM⟩, rfl⟩, rfl⟩
            exact ⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hM, rfl⟩⟩, by
              simp [evP, evL, evalVecLM, Matrix.mulVec_mulVec]⟩))
      let L₁ := (LinearMap.ker evL).map L.subtype
      have hL₁_fin : Module.finrank ℂ L₁ = Module.finrank ℂ (LinearMap.ker evL) :=
        Submodule.finrank_map_subtype_eq L (LinearMap.ker evL)
      have hih := ih (L := L₁) (fun _ ⟨⟨M, hM⟩, _, hEq⟩ ↦ hEq ▸ hLR M hM)
        (x := fun i ↦ x i.succ) fun i ↦ by
        obtain ⟨M, hML, hprev, hne⟩ := hflag i.succ
        exact ⟨M, ⟨⟨M, hML⟩, hprev 0 (Fin.succ_pos i), rfl⟩,
          fun j hj ↦ hprev j.succ (Fin.succ_lt_succ_iff.mpr hj), hne⟩
      have hker_ge : t * (Module.finrank ℂ U - 1) + Module.finrank ℂ L₁ ≤
          Module.finrank ℂ (LinearMap.ker evP) :=
        (hih.trans (Submodule.finrank_mono <| Submodule.span_le.mpr (by
          rintro _ ⟨A, hA, _, ⟨⟨M, hML⟩, hMx0, rfl⟩, rfl⟩
          exact ⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hML, rfl⟩⟩, by
            change (A * M) *ᵥ x 0 = 0
            rw [← Matrix.mulVec_mulVec, show M *ᵥ x 0 = 0 from hMx0, Matrix.mulVec_zero],
            rfl⟩))).trans_eq
          (Submodule.finrank_map_subtype_eq S_prod (LinearMap.ker evP))
      rw [Nat.succ_mul]; omega

/-! ### Theorem D3: Five-drop flag in \(M_{3 \times 6}(\mathbb{C})\) -/

private lemma exists_rank_one_step_three_six
    {L : Submodule ℂ (Matrix (Fin 3) (Fin 6) ℂ)}
    (hL9 : 9 ≤ Module.finrank ℂ L) (hno1 : ∀ M ∈ L, M ≠ 0 → 1 < M.rank)
    {W : Submodule ℂ (Fin 6 → ℂ)}
    (hW1 : 1 ≤ Module.finrank ℂ W) (hW4 : Module.finrank ℂ W ≤ 4) :
    ∃ M ∈ L, ∃ x ∈ W, M *ᵥ x ≠ 0 ∧
      Module.finrank ℂ (W ⊓ LinearMap.ker M.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) =
        Module.finrank ℂ W - 1 := by
  set d := Module.finrank ℂ W
  let bW := Module.finBasis ℂ W
  let res : L →ₗ[ℂ] Matrix (Fin 3) (Fin d) ℂ :=
    { toFun := fun M ↦ Matrix.of fun i j ↦ (M.val *ᵥ (bW j).val) i
      map_add' := fun _ _ ↦ by ext i j; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext i j; simp [Matrix.smul_mulVec] }
  have hres_mulVec : ∀ (M : L) (c : Fin d → ℂ),
      (res M) *ᵥ c = M.val *ᵥ (∑ j : Fin d, c j • (bW j).val) := fun M c ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, res, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hker_le : Module.finrank ℂ (LinearMap.ker res) ≤ 2 * (5 - d) := by
    obtain ⟨PW, _, hPWidem, hPWrank, hPWrange⟩ := exists_orthProj_onto_submodule W
    have hQW_rank : (1 - PW).rank = 6 - d := by rw [rank_one_sub_idem_bf hPWidem, hPWrank]
    let Ksub := (LinearMap.ker res).map L.subtype
    have hKfin := Submodule.finrank_map_subtype_eq L (LinearMap.ker res)
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 3) (Fin 3) ℂ)) (B := 1 - PW) (t := 1) (U := Ksub)
      (by rintro _ ⟨⟨M, hML⟩, hres0, rfl⟩; refine ⟨M, ?_⟩
          change (1 : Matrix (Fin 3) (Fin 3) ℂ) * M * (1 - PW) = M
          rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
          suffices hMP : M * PW = 0 by rw [hMP, sub_zero]
          ext i j
          have hcolW : PW.col j ∈ W := hPWrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
          have hrepr : PW.col j = ∑ k : Fin d, bW.repr ⟨PW.col j, hcolW⟩ k • (bW k).val := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
              (congrArg Subtype.val (bW.sum_repr ⟨PW.col j, hcolW⟩)).symm
          have hMz : M *ᵥ PW.col j = 0 := by
            rw [hrepr, ← hres_mulVec ⟨M, hML⟩ (bW.repr ⟨PW.col j, hcolW⟩),
              show res ⟨M, hML⟩ = 0 from hres0, Matrix.zero_mulVec]
          exact (show (M * PW) i j = (M *ᵥ PW.col j) i by
            rw [← Matrix.mulVec_single_one PW j, Matrix.mulVec_mulVec,
              Matrix.mulVec_single_one]; rfl).trans (congrFun hMz i))
      (by rintro _ ⟨⟨M, hML⟩, _, rfl⟩ hne; exact hno1 M hML hne)
    rw [hKfin, rank_one_mat_bf, hQW_rank] at h; omega
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  have hex : ∃ M : L, res M ≠ 0 ∧ (res M).rank ≤ 1 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := d) (r := 1)
      (LinearMap.range res) (by rintro _ ⟨M, rfl⟩ hne; exact hall M hne); omega
  obtain ⟨⟨M, hML⟩, hres_ne, hres_le1⟩ := hex
  have hres_eq1 : (res ⟨M, hML⟩).rank = 1 :=
    le_antisymm hres_le1 (one_le_rank_of_ne_zero_bf hres_ne)
  let g := M.mulVecLin.domRestrict W
  have hgran : LinearMap.range g = LinearMap.range (res ⟨M, hML⟩).mulVecLin := by
    ext y; constructor
    · rintro ⟨w, rfl⟩; refine ⟨bW.repr w, ?_⟩; rw [Matrix.mulVecLin_apply, hres_mulVec ⟨M, hML⟩]
      have hrepr : (w : Fin 6 → ℂ) = ∑ j : Fin d, bW.repr w j • (bW j).val := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          (congrArg Subtype.val (bW.sum_repr w)).symm
      simpa [g] using congrArg M.mulVec hrepr.symm
    · rintro ⟨c, rfl⟩; exact ⟨⟨∑ j : Fin d, c j • (bW j).val,
        Submodule.sum_mem _ fun j _ ↦ W.smul_mem _ (bW j).property⟩, (hres_mulVec ⟨M, hML⟩ c).symm⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g
  have hgran_dim : Module.finrank ℂ (LinearMap.range g) = 1 := by
    rwa [hgran, Matrix.finrank_range_mulVecLin]
  obtain ⟨_, ⟨⟨x, hxW⟩, rfl⟩, hMxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.range g ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hgran_dim; omega)
  have hker_eq : (LinearMap.ker g).map W.subtype =
      (W ⊓ LinearMap.ker M.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, g]
    exact ⟨by rintro ⟨⟨v, hvW⟩, hMv, rfl⟩; exact ⟨hvW, hMv⟩, fun ⟨hvW, hMv⟩ ↦ ⟨⟨v, hvW⟩, hMv, rfl⟩⟩
  refine ⟨M, hML, x, hxW, hMxne, ?_⟩; rw [← hker_eq, Submodule.finrank_map_subtype_eq]; omega

/-- **Five-drop flag in \(M_{3 \times 6}(\mathbb{C})\) (Theorem D3).** Every subspace
\(L \subseteq M_{3 \times 6}(\mathbb{C})\) of dimension at least \(9\) avoiding rank \(1\)
admits a \(5\)-drop flag \((x_0, x_1, x_2, x_3, x_4)\) in \(\mathbb{C}^6\). -/
theorem exists_five_drop_flag_of_three_six_ge_nine
    {L : Submodule ℂ (Matrix (Fin 3) (Fin 6) ℂ)}
    (hL9 : 9 ≤ Module.finrank ℂ L) (hno1 : ∀ M ∈ L, M ≠ 0 → 1 < M.rank) :
    ∃ x : Fin 5 → (Fin 6 → ℂ),
      ∀ i : Fin 5, ∃ M ∈ L, (∀ j : Fin 5, j < i → M *ᵥ x j = 0) ∧ M *ᵥ x i ≠ 0 := by
  have hex4 : ∃ M₄ ∈ L, M₄ ≠ 0 ∧ M₄.rank ≤ 2 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 6) (r := 2) L hall; omega
  obtain ⟨M₄, hM₄L, hM₄ne, hM₄le2⟩ := hex4
  have hM₄eq2 : M₄.rank = 2 := by have := hno1 M₄ hM₄L hM₄ne; omega
  let W₄ : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker M₄.mulVecLin
  have hW₄ : Module.finrank ℂ W₄ = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M₄.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    change M₄.rank + Module.finrank ℂ W₄ = 6 at hrn
    omega
  obtain ⟨M₃, hM₃L, x₃, hx₃, hM₃x₃, hW₃⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₄) (by omega) (by omega)
  let W₃ := (W₄ ⊓ LinearMap.ker M₃.mulVecLin : Submodule ℂ (Fin 6 → ℂ))
  have hW₃' : Module.finrank ℂ W₃ = 3 := by rw [hW₃, hW₄]
  obtain ⟨M₂, hM₂L, x₂, hx₂, hM₂x₂, hW₂⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₃) (by omega) (by omega)
  let W₂ := (W₃ ⊓ LinearMap.ker M₂.mulVecLin : Submodule ℂ (Fin 6 → ℂ))
  have hW₂' : Module.finrank ℂ W₂ = 2 := by rw [hW₂, hW₃']
  obtain ⟨M₁, hM₁L, x₁, hx₁, hM₁x₁, hW₁⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₂) (by omega) (by omega)
  let W₁ := (W₂ ⊓ LinearMap.ker M₁.mulVecLin : Submodule ℂ (Fin 6 → ℂ))
  have hW₁' : Module.finrank ℂ W₁ = 1 := by rw [hW₁, hW₂']
  obtain ⟨M₀, hM₀L, x₀, hx₀, hM₀x₀, _⟩ :=
    exists_rank_one_step_three_six hL9 hno1 (W := W₁) (by omega) (by omega)
  obtain ⟨x₄, hM₄x₄⟩ := exists_mulVec_ne_zero_bf hM₄ne
  refine ⟨![x₀, x₁, x₂, x₃, x₄], fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨M₀, hM₀L, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hM₀x₀⟩
  · exact ⟨M₁, hM₁L, fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact hx₀.2, hM₁x₁⟩
  · exact ⟨M₂, hM₂L, fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact hx₀.1.2 | exact hx₁.2, hM₂x₂⟩
  · refine ⟨M₃, hM₃L, fun j hj ↦ ?_, hM₃x₃⟩
    fin_cases j <;> first
      | exact absurd hj (by decide) | exact hx₀.1.1.2 | exact hx₁.1.2 | exact hx₂.2
  · refine ⟨M₄, hM₄L, fun j hj ↦ ?_, hM₄x₄⟩
    fin_cases j <;> first
      | exact absurd hj (by decide) | exact hx₀.1.1.1 | exact hx₁.1.1 | exact hx₂.1 | exact hx₃

/-! ### Theorem D4: Eigenvector compression ceiling at \(D = 6\) -/

private lemma surjective_conjTranspose_mulVecLin {m n : ℕ}
    {V : Matrix (Fin m) (Fin n) ℂ} (hV_inj : Function.Injective V.mulVecLin) :
    Function.Surjective Vᴴ.mulVecLin := by
  have hrn := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hV_inj, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_conjTranspose, hrn,
    Module.finrank_pi, Fintype.card_fin]

/-- **Eigenvector kernel-block compression ceiling at \(D = 6\) (Theorem D4, without trace
preservation).** For a rank-\(3\) orthogonal projection \(P \in M_6(\mathbb{C})\) with
complement \(Q = 1 - P\), if every nonzero matrix in \(K_P = \{A \in S_1(K) : A P = 0\}\)
has rank \(3\) and \(\dim_{\mathbb{C}} K_P \ge 3\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 6\). -/
theorem finrank_range_projCompress_le_six_of_eq_six_of_three_le_rightKernel {ι : Type*}
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ))) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ 6 := by
  by_contra hlt
  set Q : Matrix (Fin 6) (Fin 6) ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem_bf hPidem, hP3]
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set U : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) := W.map (rectTwoSidedMul Q Q)
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin)
    ((Matrix.finrank_range_mulVecLin Q).trans hQ3)
  let V : Matrix (Fin 6) (Fin 3) ℂ := Matrix.of fun i j ↦ (bQ j).val i
  have hV_mulVec : ∀ c : Fin 3 → ℂ, V *ᵥ c = ∑ j : Fin 3, c j • (bQ j).val := fun c ↦ by
    funext i; simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hV_inj : Function.Injective V.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro c hc; funext j
    exact Fintype.linearIndependent_iff.mp bQ.linearIndependent c (Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hV_mulVec c,
        ZeroMemClass.coe_zero] using (show V *ᵥ c = 0 from hc))) j
  have hVh_surj := surjective_conjTranspose_mulVecLin hV_inj
  let ΦV := rectTwoSidedMul V Vᴴ
  have hΦV_inj : Function.Injective ΦV := by
    rw [injective_iff_map_eq_zero]; intro M h0; ext i j
    obtain ⟨u, hu⟩ := hVh_surj (Pi.single j (1 : ℂ))
    have hMj : M *ᵥ Pi.single j (1 : ℂ) = 0 := hV_inj (by
      rw [map_zero, Matrix.mulVecLin_apply, ← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, show V * M * Vᴴ = 0 from h0, Matrix.zero_mulVec])
    simpa [Matrix.mulVec_single_one] using congrFun hMj i
  have hQV : Q * V = V := by
    ext i j; obtain ⟨w, hw⟩ := (bQ j).property
    have hfix : Q *ᵥ (bQ j).val = (bQ j).val := by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQidem]
    exact (show (Q * V) i j = (Q *ᵥ (bQ j).val) i by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V]).trans (congrFun hfix i)
  have hVhQ : Vᴴ * Q = Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, hQh] using congrArg Matrix.conjTranspose hQV
  have hΦV_ran : LinearMap.range ΦV = LinearMap.range (rectTwoSidedMul Q Q) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨M, rfl⟩; refine ⟨V * M * Vᴴ, ?_⟩; change Q * (V * M * Vᴴ) * Q = V * M * Vᴴ
          rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQV, Matrix.mul_assoc (V * M), hVhQ]) ?_
    have h9 := finrank_map_add_finrank_inf_range_rect_eq
      (⊥ : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) Q Q; dsimp only at h9
    have horth : (Matrix.traceBilinForm (Fin 6)).orthogonal ⊥ = ⊤ := eq_top_iff.mpr fun _ _ ↦
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ h0 ↦ by
        rw [(Submodule.mem_bot ℂ).mp h0, map_zero, LinearMap.zero_apply]
    rw [Submodule.map_bot, finrank_bot, zero_add, horth, top_inf_eq, hQh, hQ3] at h9
    rw [LinearMap.finrank_range_of_inj hΦV_inj, Module.finrank_matrix, h9]; simp
  set C := U.comap ΦV
  have hC_map : C.map ΦV = U := Submodule.map_comap_eq_self
    (by rw [hΦV_ran]; rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩)
  have hC_fin : Module.finrank ℂ C = Module.finrank ℂ U := by
    rw [← hC_map, finrank_map_of_inj_bf ΦV hΦV_inj C]
  set Corth := (Matrix.traceBilinForm (Fin 3)).orthogonal C
  have htot9 : Module.finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9 := by
    rw [Module.finrank_matrix]; simp
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin 3)) C
  change Module.finrank ℂ Corth = _ at h1; have hCle9 : Module.finrank ℂ C ≤ 9 :=
    htot9 ▸ Submodule.finrank_le C
  have hdouble : (Matrix.traceBilinForm (Fin 3)).orthogonal Corth = C := by
    refine (Submodule.eq_of_le_of_finrank_eq (fun M hM ↦
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun H hH ↦ by
        have h0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hH M hM
        rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm] at h0; exact h0) ?_).symm
    have := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin 3)) Corth; omega
  let bO := Module.finBasis ℂ Corth; set k := Module.finrank ℂ Corth; have hk2 : k ≤ 2 := by omega
  let H₁ : Matrix (Fin 3) (Fin 3) ℂ := if h : 0 < k then (bO ⟨0, h⟩).val else 0
  let H₂ : Matrix (Fin 3) (Fin 3) ℂ := if h : 1 < k then (bO ⟨1, h⟩).val else 0
  have hCorth_le_span : Corth ≤ Submodule.span ℂ ({H₁, H₂} : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
    intro H hH
    rw [show H = ∑ j : Fin k, bO.repr ⟨H, hH⟩ j • (bO j).val by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (bO.sum_repr ⟨H, hH⟩)).symm]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hj := j.isLt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j.val < 2)) with h0 | h1
    · left; have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
      simp [H₁, show 0 < k by omega, hj0]
    · right; simp [H₂, show 1 < k by omega, show j = ⟨1, by omega⟩ from Fin.ext h1]
  have hex_eig : ∃ b w₀ : Fin 3 → ℂ, b ≠ 0 ∧
      (∃ α₁ : ℂ, H₁ᴴ *ᵥ b = α₁ • w₀) ∧ (∃ α₂ : ℂ, H₂ᴴ *ᵥ b = α₂ • w₀) := by
    by_cases hker : LinearMap.ker H₁ᴴ.mulVecLin = ⊥
    · have hinj1 := LinearMap.ker_eq_bot.mp hker
      let e₁ := LinearEquiv.ofBijective H₁ᴴ.mulVecLin ⟨hinj1, LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq (LinearMap.finrank_range_of_inj hinj1))⟩
      let T : Module.End ℂ (Fin 3 → ℂ) := e₁.symm.toLinearMap.comp H₂ᴴ.mulVecLin
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨b, hbeig⟩ := hμ.exists_hasEigenvector
      have hH2b : H₂ᴴ *ᵥ b = μ • (H₁ᴴ *ᵥ b) := by
        have h1 : e₁ (T b) = μ • e₁ b := by rw [hbeig.apply_eq_smul, e₁.map_smul]
        rw [show T b = e₁.symm (H₂ᴴ *ᵥ b) from rfl, e₁.apply_symm_apply] at h1; exact h1
      exact ⟨b, H₁ᴴ *ᵥ b, hbeig.2, ⟨1, by simp⟩, ⟨μ, hH2b⟩⟩
    · obtain ⟨b, hkerb, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      exact ⟨b, H₂ᴴ *ᵥ b, hbne, ⟨0, by simp [show H₁ᴴ *ᵥ b = 0 from hkerb]⟩, ⟨1, by simp⟩⟩
  obtain ⟨b, w₀, hbne, ⟨α₁, hH1b⟩, ⟨α₂, hH2b⟩⟩ := hex_eig
  let ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ dotProduct (star w₀) a
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  set F₃ := LinearMap.ker ℓ
  have hF₃_ge2 : 2 ≤ Module.finrank ℂ F₃ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
    have := (Submodule.finrank_le (LinearMap.range ℓ)).trans_eq (Module.finrank_self ℂ)
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Module.finrank ℂ (LinearMap.range ℓ) + Module.finrank ℂ F₃ = 3 at hrn; omega
  have hmem_C : ∀ a ∈ F₃, vecMulVec a (star b) ∈ C := fun a ha ↦ by
    rw [← hdouble, LinearMap.BilinForm.mem_orthogonal_iff]; intro H hH
    have htr_of : ∀ (H' : Matrix (Fin 3) (Fin 3) ℂ) (α : ℂ), H'ᴴ *ᵥ b = α • w₀ →
        (H' * vecMulVec a (star b)).trace = 0 := fun H' α hH' ↦ by
      rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, Matrix.dotProduct_mulVec,
        show star b ᵥ* H' = star (H'ᴴ *ᵥ b) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose],
        hH', star_smul, smul_dotProduct, show dotProduct (star w₀) a = 0 from ha, smul_zero]
    have hsp := hCorth_le_span hH; clear hH
    induction hsp using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with rfl | rfl
        · exact htr_of H₁ α₁ hH1b
        · exact htr_of H₂ α₂ hH2b
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul _ _ _ hx => rw [LinearMap.map_smul, LinearMap.smul_apply, hx, smul_zero]
  set F := F₃.map V.mulVecLin
  have hF_ge2 : 2 ≤ Module.finrank ℂ F :=
    (finrank_map_of_inj_bf V.mulVecLin hV_inj F₃).symm ▸ hF₃_ge2
  have hF_leQ : F ≤ LinearMap.range Q.mulVecLin := by
    rintro _ ⟨a, _, rfl⟩; rw [Matrix.mulVecLin_apply, hV_mulVec a]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bQ j).property
  let b₆ : Fin 6 → ℂ := V *ᵥ b
  have hb₆ne : b₆ ≠ 0 := fun h0 ↦ hbne (hV_inj (by rw [map_zero]; exact h0))
  have hb₆Q : Q *ᵥ b₆ = b₆ := by rw [Matrix.mulVec_mulVec, hQV]
  have hrank1_U : ∀ a₆ ∈ F, vecMulVec a₆ (star b₆) ∈ U := by
    rintro _ ⟨a, haF₃, rfl⟩
    have hprod : ΦV (vecMulVec a (star b)) = vecMulVec (V *ᵥ a) (star b₆) := by
      ext i k; simp only [ΦV, rectTwoSidedMul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
        vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, b₆,
        Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [Matrix.mulVecLin_apply, ← hprod, ← hC_map]; exact Submodule.mem_map_of_mem (hmem_C a haF₃)
  set KP : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKP_inj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin, A *ᵥ v = 0 → v = 0 :=
    fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank_bf hA.2 (hKPrank A hA.1 hA.2 hAne)
  have hKP_orth : ∀ A₁ ∈ KP, ∀ A₂ ∈ KP, ∀ a₆ ∈ F,
      dotProduct (star (A₁ *ᵥ b₆)) (A₂ *ᵥ a₆) = 0 := fun A₁ hA₁ A₂ hA₂ a₆ ha₆ ↦ by
    obtain ⟨Z, hZW, hQZQ⟩ := hrank1_U a₆ ha₆
    have hA₁Q : A₁ * Q = A₁ := by simp [Q, Matrix.mul_sub, show A₁ * P = 0 from hA₁.2]
    have hA₂Q : A₂ * Q = A₂ := by simp [Q, Matrix.mul_sub, show A₂ * P = 0 from hA₂.2]
    have hQA₁h : Q * A₁ᴴ = A₁ᴴ := by
      simpa only [Matrix.conjTranspose_mul, hQh] using congrArg Matrix.conjTranspose hA₁Q
    have htr0 : (A₁ᴴ * A₂ * Z).trace = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZW
      (A₁ᴴ * A₂) (conjTranspose_mul_mem_confSpan_bf K hA₁.1 hA₂.1)
    have hcyc : (A₁ᴴ * A₂ * Z).trace = (A₁ᴴ * A₂ * (Q * Z * Q)).trace := by
      calc (A₁ᴴ * A₂ * Z).trace
          = ((Q * A₁ᴴ) * (A₂ * Q) * Z).trace := by rw [hQA₁h, hA₂Q]
        _ = (A₁ᴴ * A₂ * (Q * Z * Q)).trace := by
              rw [Matrix.mul_assoc Q, Matrix.mul_assoc Q, Matrix.trace_mul_comm Q]
              simp only [Matrix.mul_assoc]
    rw [hcyc, show Q * Z * Q = vecMulVec a₆ (star b₆) from hQZQ, Matrix.trace_mul_comm,
      Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec] at htr0; exact htr0
  let eLp : EuclideanSpace ℂ (Fin 6) ≃ₗ[ℂ] (Fin 6 → ℂ) := WithLp.linearEquiv 2 ℂ (Fin 6 → ℂ)
  let Φb := eLp.symm.toLinearMap.comp (evalVecLM KP b₆)
  have hΦb_inj : Function.Injective Φb := by
    rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0; apply Subtype.ext; dsimp only
    by_contra hAne
    exact hb₆ne (hKP_inj A hA hAne b₆ ⟨b₆, hb₆Q⟩ (by simpa [Φb, evalVecLM] using congrArg eLp h0))
  set S_vec : Submodule ℂ (Fin 6 → ℂ) :=
    Submodule.span ℂ {w : Fin 6 → ℂ | ∃ A ∈ KP, ∃ v ∈ F, w = A *ᵥ v}
  have hS_ge4 : 4 ≤ Module.finrank ℂ S_vec := by
    have h := finrank_bilinear_mulVec_span_ge (U := KP) (F := F) (by omega) (by omega)
      (fun A hA hAne v hv ↦ hKP_inj A hA hAne v (hF_leQ hv))
    change _ ≤ Module.finrank ℂ S_vec at h; omega
  have hle_orth : S_vec.map eLp.symm.toLinearMap ≤ (LinearMap.range Φb)ᗮ := by
    rintro _ ⟨w, hw, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨⟨A₁, hA₁⟩, rfl⟩
    induction hw using Submodule.span_induction with
    | mem _ hx => obtain ⟨A₂, hA₂, a₆, ha₆, rfl⟩ := hx
                  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
                  exact hKP_orth A₁ hA₁ A₂ hA₂ a₆ ha₆
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, inner_add_right, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [LinearMap.map_smul, inner_smul_right, h1, mul_zero]
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range Φb)
  rw [finrank_euclideanSpace_fin, LinearMap.finrank_range_of_inj hΦb_inj] at hsum
  have hS_map := finrank_map_of_inj_bf eLp.symm.toLinearMap eLp.symm.injective S_vec
  have := Submodule.finrank_mono hle_orth; omega

/-! ### Theorem D5: Complete unconditional \(D = 6, r \ge 13\) zero-error closure -/

/-- **Codimension at most \(10\) at \(D = 6\) when \(\operatorname{krausRank}(K) \ge 13\),
\(S_1(K)\) avoids rank \(\le 2\), and \(S(K)^\perp\) contains a rank-three element (without trace
preservation).** -/
theorem
  finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_thirteen_le_krausRank_of_rank_ge_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {Z₀ : Matrix (Fin 6) (Fin 6) ℂ}
    (hZ₀ : Z₀ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₀3 : Z₀.rank = 3) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  obtain ⟨B, hB, hBne, hBZ₀, hBle⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  have hB3 : B.rank = 3 := by have := hno2 B hB hBne; omega
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    omega
  set Q : Matrix (Fin 6) (Fin 6) ℂ := 1 - P
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem_bf hPidem, hP3]
  have hPZ₀ : P * Z₀ = Z₀ := proj_mul_eq_self_of_col_mem_range_bf hPidem fun j ↦ by
    rw [hPrange]; change B *ᵥ Z₀.col j = 0
    rw [← Matrix.mulVec_single_one Z₀ j, Matrix.mulVec_mulVec, hBZ₀, Matrix.zero_mulVec]
  have hZ₀hP : Z₀ᴴ * P = Z₀ᴴ := by
    simpa only [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hPZ₀
  have hZ₀hW := conjTranspose_mem_orth_confSpan_bf K hZ₀
  let g := (LinearMap.mulRight ℂ Z₀ᴴ).domRestrict (wordSpan K 1)
  have hgrn := LinearMap.finrank_range_add_finrank_ker g
  have hran_le : LinearMap.range g ≤
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    exact ⟨mul_mem_orth_conjKrausSpan K hA hZ₀hW, A * Z₀ᴴ, by
      change (A * Z₀ᴴ) * P = A * Z₀ᴴ; rw [Matrix.mul_assoc, hZ₀hP]⟩
  have hker_le4 : Module.finrank ℂ (LinearMap.ker g) ≤ 4 := by
    obtain ⟨P₂, _, hP₂idem, hP₂rank, hP₂range⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range Z₀ᴴ.mulVecLin)
    have hQ₂3 : (1 - P₂).rank = 3 := by
      rw [rank_one_sub_idem_bf hP₂idem, hP₂rank, Matrix.finrank_range_mulVecLin,
        Matrix.rank_conjTranspose, hZ₀3]
    let Kg := (LinearMap.ker g).map (wordSpan K 1).subtype
    have hKg_fin := Submodule.finrank_map_subtype_eq (wordSpan K 1) (LinearMap.ker g)
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := 1 - P₂) (t := 2) (U := Kg)
      (by rintro _ ⟨⟨A, _⟩, hAZ, rfl⟩; refine ⟨A, ?_⟩
          change (1 : Matrix (Fin 6) (Fin 6) ℂ) * A * (1 - P₂) = A
          rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
          suffices hAP₂ : A * P₂ = 0 by rw [hAP₂, sub_zero]
          ext i j
          obtain ⟨v, hv⟩ : P₂.col j ∈ LinearMap.range Z₀ᴴ.mulVecLin :=
            hP₂range ▸ ⟨Pi.single j 1, by ext a; simp⟩
          exact (show (A * P₂) i j = (A *ᵥ P₂.col j) i by
            rw [← Matrix.mulVec_single_one P₂ j, Matrix.mulVec_mulVec,
              Matrix.mulVec_single_one]; rfl).trans (by
            rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
              show A * Z₀ᴴ = 0 from hAZ, Matrix.zero_mulVec]; rfl))
      (by rintro _ ⟨⟨A, hA⟩, _, rfl⟩ hne; change 2 < A.rank; have := hno2 A hA hne; omega)
    rw [hKg_fin, rank_one_mat_bf, hQ₂3] at h; omega
  set KP : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKP_le4 : Module.finrank ℂ KP ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Q) (t := 2) (U := KP)
      (fun A hA ↦ ⟨A, by
        change 1 * A * (1 - P) = A; simp [Matrix.mul_sub, show A * P = 0 from hA.2]⟩)
      (fun A hA hne ↦ by have := hno2 A hA.1 hne; omega)
    rw [rank_one_mat_bf, hQ3] at h; omega
  have hVeq : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) + krausRank K =
      18 + Module.finrank ℂ KP := by
    have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
    rw [hPh, hP3] at hident
    let gP := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
    have hrnP := LinearMap.finrank_range_add_finrank_ker gP
    have hranP : LinearMap.range gP = (wordSpan K 1).map (LinearMap.mulRight ℂ P) := by
      ext M; simp [gP]
    have hkerP : (LinearMap.ker gP).map (wordSpan K 1).subtype = KP := by
      ext A; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, gP, LinearMap.mulRight_apply, KP, Submodule.mem_inf]
      exact ⟨by rintro ⟨⟨A, hA⟩, hAP, rfl⟩; exact ⟨hA, hAP⟩, fun ⟨hA, hAP⟩ ↦ ⟨⟨A, hA⟩, hAP, rfl⟩⟩
    rw [hranP, ← Submodule.finrank_map_subtype_eq (wordSpan K 1) (LinearMap.ker gP), hkerP] at hrnP
    change Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) +
      Module.finrank ℂ KP = krausRank K at hrnP; omega
  have hran_mono := Submodule.finrank_mono hran_le
  change Module.finrank ℂ (LinearMap.range g) + Module.finrank ℂ (LinearMap.ker g) =
    krausRank K at hgrn
  have hKP4 : Module.finrank ℂ KP = 4 := by omega
  have hV9 : Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
      LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) = 9 := by omega
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = Q.rank := fun A hA hAP hAne ↦ by
    have := (show A * Q = A by simp [Q, Matrix.mul_sub, hAP]) ▸ Matrix.rank_mul_le_right A Q
    have := hno2 A hA hAne; omega
  have hq4 := finrank_range_projCompress_le K hPh hPidem hKPrank
    (show 6 < 2 * Module.finrank ℂ KP by omega)
  rw [show (1 - P).rank = 3 from hQ3] at hq4
  obtain ⟨hdimW, hU'_le, _, _, _, hKB_le, hprod_mem⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set f₁ := (rectTwoSidedMul Q Q).domRestrict W
  set W₀ := (LinearMap.ker f₁).map W.subtype; set U' := W₀.map (LinearMap.mulLeft ℂ Q)
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hU'_le3 : Module.finrank ℂ U' ≤ 3 := by
    by_contra hlt
    obtain ⟨M₀, hM₀U, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show U' ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hlt; omega)
    obtain ⟨x₀, hM₀x₀⟩ := exists_mulVec_ne_zero_bf hM₀ne
    have hU'_RQ : ∀ M ∈ U', ∀ v, M *ᵥ v ∈ LinearMap.range Q.mulVecLin := fun M hM v ↦ by
      obtain ⟨C, rfl⟩ := hU'_le hM; refine ⟨(Q * C * P) *ᵥ v, ?_⟩
      change Q *ᵥ ((Q * C * P) *ᵥ v) = (Q * C * P) *ᵥ v
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem]
    let ev₀ : U' →ₗ[ℂ] LinearMap.range Q.mulVecLin :=
      { toFun := fun M ↦ ⟨M.val *ᵥ x₀, hU'_RQ M.val M.property x₀⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mulVec])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.smul_mulVec]) }
    have hker₀_ne : LinearMap.ker ev₀ ≠ ⊥ := fun h0 ↦ by
      have hrn₀ := LinearMap.finrank_range_add_finrank_ker ev₀
      have := (Submodule.finrank_le (LinearMap.range ev₀)).trans_eq
        ((Matrix.finrank_range_mulVecLin Q).trans hQ3)
      rw [h0, finrank_bot, add_zero] at hrn₀; omega
    obtain ⟨⟨M₁, hM₁U⟩, hM₁x₀, hM₁ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker₀_ne
    obtain ⟨x₁, hM₁x₁⟩ := exists_mulVec_ne_zero_bf (fun h0 ↦ hM₁ne_sub (Subtype.ext h0))
    have hProd := finrank_bilinear_matrix_span_ge_of_flag (U := KP) (L := U')
      (R := LinearMap.range Q.mulVecLin) (by omega) hU'_RQ
      (fun A hA hAne ↦ inj_on_range_of_mul_proj_zero_rank_bf hA.2 (hKPrank A hA.1 hA.2 hAne))
      (x := ![x₀, x₁]) fun i ↦ by
        fin_cases i
        · exact ⟨M₀, hM₀U, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hM₀x₀⟩
        · exact ⟨M₁, hM₁U, fun j hj ↦ by
            fin_cases j <;> first | exact congrArg Subtype.val hM₁x₀ | exact absurd hj (by decide),
            hM₁x₁⟩
    have hle_V : Submodule.span ℂ {X : Matrix (Fin 6) (Fin 6) ℂ | ∃ A ∈ KP, ∃ M ∈ U', X = A * M} ≤
        ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
      rw [Submodule.span_le]; rintro _ ⟨A, hA, M, hM, rfl⟩; exact hprod_mem A hA.1 hA.2 M hM
    have hle9 := (Submodule.finrank_mono hle_V).trans_eq hV9; omega
  have hKB3 := hKB_le (by omega); omega

private lemma finrank_orth_le_ten_of_eq_six_r13_no_le2 {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hr : 13 ≤ krausRank K) (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by
  have h3 : ∀ {Z}, Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) →
      Z.rank = 3 →
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 :=
   fun {_} hZ hZ3 ↦
   finrank_orthogonal_confusabilitySpan_le_ten_of_eq_six_of_thirteen_le_krausRank_of_rank_ge_three
    K hPI hr hno2 hZ hZ3
  by_cases hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K), Z.rank = 3
  · obtain ⟨Z, hZ, hZ3⟩ := hex3; exact h3 hZ hZ3
  · push Not at hex3
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3)
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) fun Z hZ hZne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
        have := hex3 Z hZ; omega
    omega

/-- **Codimension at most \(11\) at \(D = 6, r \ge 13\) (without trace preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 11 := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
      K hPI hA hAne hA2
  · push Not at hle2
    exact (finrank_orth_le_ten_of_eq_six_r13_no_le2 K hPI hr fun A hA hAne ↦ by
      have := hle2 A hA hAne; omega).trans (by omega)

/-- **Confusability span at least \(25\) at \(D = 6, r \ge 13\) (without trace preservation).** -/
theorem twentyFive_le_finrank_confusabilitySpan_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) :
    25 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have h11 := finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_thirteen_le_krausRank
    K hPI hr
  have := finrank_orth_add_confSpan_bf K; omega

/-- **Unconditional all-shot zero-error closure at \(D = 6, r \ge 13\) (no TP).** -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  by_cases hle2 : ∃ A ∈ wordSpan K 1, A ≠ 0 ∧ A.rank ≤ 2
  · obtain ⟨A, hA, hAne, hA2⟩ := hle2
    exact not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two K hPI hA hAne hA2 k
  · push Not at hle2
    have h10 := finrank_orth_le_ten_of_eq_six_r13_no_le2 K hPI hr fun A hA hAne ↦ by
      have := hle2 A hA hAne; omega
    have hadd := finrank_orth_add_confSpan_bf K
    exact not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten (by omega) K hPI (by omega) k

/-- **Unconditional regularized zero-error closure at \(D = 6, r \ge 13\) (no TP).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 13 ≤ krausRank K) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_eq_six_of_thirteen_le_krausRank K hPI hr k hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 13 ≤ krausRank (block K n)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_thirteen_le_krausRank (block K n) hPI hr

end Kraus

end
