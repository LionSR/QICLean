/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramCompression
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotProjection

/-!
# Right-projection rigidity, exact \(D = 8\) two-shot filtration, and \(n = 4\) Gram reduction

Develops **Engine J** (without trace preservation):
1. **General-\(D\) left-annihilator rank ceiling (Lemma J0):** for any positivity-improving Kraus
   family \(K\) on \(M_D(\mathbb{C})\), orthogonal projection \(P\) onto \(\ker B\), and
   \(A \in S_1(K)\),
   \(\dim_{\mathbb{C}}\{Z \in S(K)^\perp : B Z = 0\} \le
   (\operatorname{rank}(A P) - 1)_+ (D - 1) +
   (\operatorname{rank}(P) - \operatorname{rank}(A P) - 2)_+ (D - 2)\).
2. **\(D = 6\) right-projection rank-\(2\) forcing:** if \(\operatorname{rank}(P) = 3\) and
   \(K_B \neq \{0\}\), every \(A \in S_1(K)\) with \(A P \neq 0\) satisfies
   \(\operatorname{rank}(A P) \ge 2\).
3. **\(D = 8\) two-shot right-kernel ceiling (all Kraus ranks):** if a rank-\(4\) orthogonal
   projection \(P \in M_8(\mathbb{C})\) has \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} \ge 5\),
   then \(E_K\) admits no two-shot zero-error bit (and likewise for \(E_K^n\)).
4. **Exact \(D = 8, r \ge 16\) two-shot filtration:** for any rank-\(4\) Kraus operator
   \(B \in S_1(K)\) with projections \(P\) onto \(\ker B\) and \(P'\) onto \(\operatorname{ran} B\),
   every filtration invariant is frozen to an exact integer: \(r = 16\), \(\dim W = 32\),
   \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\) (dim \(20\)), \(\dim K_B = 12\),
   \(\dim W_P = 4\), \(\dim(Q W Q) = 12\), \(\dim U' = 8\), and \(W_0 = K_B + K_B^\dagger\).
5. **\(D = 8, r \ge 16\) right-projection rigidity and \(n = 4\) Gram-span reduction:** every
   nonzero \(A P\) has \(\operatorname{rank}(A P) \ge 3\); \(\dim K_P^{\mathrm{right}} = 4\) with
   full vector span \(K_P^{\mathrm{right}} \cdot \operatorname{ran}(Q) = \mathbb{C}^8\);
   \(\dim K_P^{\mathrm{right}} \le 3\) is closed; linearly independent
   \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) satisfy \(\dim(\ker C_1 \cap \ker C_2) \le 1\); and
   \(K_P^{\mathrm{right}}\) yields a \(4\)-dimensional full-span constant-rank-\(4\) subspace
   \(K_{\mathrm{rect}} \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span has dimension at
   most \(4\).

**Scope restriction (general dimension \(D \ge 6\)):** locks all right-projection and filtration
invariants of \(D = 8, \operatorname{krausRank}(K^{[n]}) \ge 16\) two-shot channels and reduces
the remaining \(D = 8, r = 16\) frontier to the \(n = 4\) Gram-span obstruction; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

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
local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Local helpers -/

private lemma one_le_rank_of_ne_zero_rpr {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot := Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  exact hM <| Matrix.ext fun a j ↦ by
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    simpa [mulVec_single_one] using congrFun hz a

private lemma rank_one_sub_idem_rpr {P : Mat} (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

private lemma finrank_map_add_inf_ker_rpr {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [Module.Finite ℂ E] (S : Submodule ℂ E) (f : E →ₗ[ℂ] F) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ E) =
      Module.finrank ℂ S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext M; simp,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule ℂ E) by ext M; simp [and_comm]] at hrn

private lemma proj_mul_eq_self_of_col_mem_range_rpr {P Z : Mat} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

private lemma conjTranspose_mem_orth_confSpan_rpr {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢; intro X hX
  have h0 : (Xᴴ * Z).trace = 0 := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply, show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm],
    h0, star_zero]

private lemma conjTranspose_mul_mem_confSpan_rpr {ι : Type*} (K : ι → Mat) {A B : Mat}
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

private lemma finrank_eq_of_conjTranspose_iff_rpr {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let e : U ≃ₗ[ℝ] V :=
    { toFun := fun x ↦ ⟨x.1ᴴ, hUV x.1 x.2⟩, invFun := fun y ↦ ⟨y.1ᴴ, hVU y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (conjTranspose_add _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        change ((r : ℂ) • x.1)ᴴ = (r : ℂ) • x.1ᴴ; simp [conjTranspose_smul])
      left_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _)
      right_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _) }
  have h1 := Module.finrank_mul_finrank ℝ ℂ U; have h2 := Module.finrank_mul_finrank ℝ ℂ V
  have h3 := e.finrank_eq; rw [Complex.finrank_real_complex] at h1 h2; omega

private lemma exists_reshaped_twoShot_ortho_rpr {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat8, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K, (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  have hne : ∀ f : (Fin 2 → Fin 8) → ℂ, f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]; exact congrFun (congrFun h0 _) _
  exact ⟨Matrix.of fun c d ↦ ψ ![c, d], Matrix.of fun a b ↦ φ ![a, b], hne ψ hψ, hne φ hφ,
    fun A hA B hB ↦ (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] fun j ↦ by
      fin_cases j <;> simpa)⟩

private lemma two_lt_rank_of_mem_confSpan_twoShot_eight_rpr {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∀ A ∈ confusabilitySpan K, A ≠ 0 → 2 < A.rank := by
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_rpr K hbit
  obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  exact fun A hA hAne ↦ Nat.lt_of_lt_of_le (by decide)
    (three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot K hPI hX8 hY8 horth hA hAne)

private lemma finrank_orth_conjKrausSpan_inf_range_mulLeft_eight_rpr {ι : Type*}
    (K : ι → Mat8) {B P' : Mat8} (hB4 : B.rank = 4) (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) + krausRank K =
    32 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P') : Submodule ℂ Mat8) := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) B (1 : Mat8)
  dsimp only at hsum
  rw [show (LinearMap.mulLeft ℂ (1 : Mat8)ᴴ).comp (LinearMap.mulRight ℂ B) =
        LinearMap.mulRight ℂ B by ext M i j; simp,
      show (LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (1 : Mat8)ᴴ) =
        LinearMap.mulLeft ℂ B by ext M i j; simp, hB4, Matrix.rank_one, Fintype.card_fin] at hsum
  have hrn := finrank_map_add_inf_ker_rpr (conjKrausSpan K) (LinearMap.mulRight ℂ B)
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff_rpr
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
          (proj_mul_eq_self_of_col_mem_range_rpr hP'idem fun b ↦
            hP'range.symm ▸ ⟨Pi.single b 1, by ext c; simp⟩)
      rw [← hBhP, mul_assoc, hPA, mul_zero]
  have hKeq : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) : Submodule ℂ Mat8) =
      Module.finrank ℂ
        (conjKrausSpan K ⊓ LinearMap.ker (LinearMap.mulRight ℂ B) : Submodule ℂ Mat8) :=
    finrank_eq_of_conjTranspose_iff_rpr
      (fun M hM ↦ ⟨(mem_conjKrausSpan_iff K M).mp hM.1, by
        change Bᴴ * Mᴴ = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show M * B = 0 from hM.2)⟩)
      (fun A hA ↦ ⟨(mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA.1), by
        change Aᴴ * B = 0
        simpa [conjTranspose_mul] using congrArg conjTranspose (show Bᴴ * A = 0 from hA.2)⟩)
  rw [hker_eq] at hKeq; rw [hfin_conj] at hrn; omega

/-! ### General-\(D\) left-annihilator rank ceiling (Lemma J0) and \(D = 6\) consequence -/

/-- **General-\(D\) left-annihilator rank ceiling (Lemma J0, without trace preservation).** If
\(E_K\) is positivity-improving on \(M_D(\mathbb{C})\), \(P\) is an idempotent projecting onto
\(\ker B\), and \(A \in S_1(K)\), then
\(\dim_{\mathbb{C}}\{Z \in S(K)^\perp : B Z = 0\} \le
(\operatorname{rank}(A P) - 1)_+ (D - 1) +
(\operatorname{rank}(P) - \operatorname{rank}(A P) - 2)_+ (D - 2)\). -/
theorem finrank_kerMulLeft_le_of_mulRight_rank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {B P A : Mat} (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hA : A ∈ wordSpan K 1) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat) ≤
      ((A * P).rank - 1) * (D - 1) + (P.rank - (A * P).rank - 2) * (D - 2) := by
  set W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  set KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  have hPZ : ∀ Z ∈ KB, P * Z = Z := fun Z hZ ↦
    proj_mul_eq_self_of_col_mem_range_rpr hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← mulVec_single_one Z j, mulVec_mulVec, show B * Z = 0 from hZ.2, zero_mulVec]
  have hrn := finrank_map_add_inf_ker_rpr KB (LinearMap.mulLeft ℂ A)
  have hran_le : Module.finrank ℂ (KB.map (LinearMap.mulLeft ℂ A)) ≤
      ((A * P).rank - 1) * (D - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := A * P) (B := (1 : Mat))
      (t := 1) (U := KB.map (LinearMap.mulLeft ℂ A))
      (by rintro _ ⟨Z, hZ, rfl⟩; refine ⟨Z, ?_⟩
          change (A * P) * Z * 1 = A * Z; rw [mul_one, mul_assoc, hPZ Z hZ])
      (by rintro _ ⟨Z, hZ, rfl⟩ hne
          exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
            (mul_mem_orth_conjKrausSpan K hA hZ.1) hne)
    rwa [Matrix.rank_one, Fintype.card_fin] at h
  let rA := A.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
  have hrAran : LinearMap.range rA = LinearMap.range (A * P).mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by simp [rA, mulVec_mulVec]⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by simp [rA, mulVec_mulVec]⟩⟩
  let E : Submodule ℂ (Fin D → ℂ) := (LinearMap.ker rA).map (LinearMap.range P.mulVecLin).subtype
  have hEfin : Module.finrank ℂ E = P.rank - (A * P).rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker rA
    rw [hrAran] at h1; rw [Submodule.finrank_map_subtype_eq]
    change (A * P).rank + Module.finrank ℂ (LinearMap.ker rA) = P.rank at h1; omega
  obtain ⟨PE, _, hPEidem, hPErank, hPErange⟩ := exists_orthProj_onto_submodule E
  have hker_le : Module.finrank ℂ (KB ⊓ LinearMap.ker (LinearMap.mulLeft ℂ A) : Submodule ℂ Mat) ≤
      (P.rank - (A * P).rank - 2) * (D - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PE) (B := (1 : Mat)) (t := 2)
      (U := KB ⊓ LinearMap.ker (LinearMap.mulLeft ℂ A))
      (fun Z ⟨hZKB, hAZ⟩ ↦ ⟨Z, by
        change PE * Z * 1 = Z; rw [mul_one]
        exact proj_mul_eq_self_of_col_mem_range_rpr hPEidem fun j ↦ by
          rw [hPErange]; refine ⟨⟨Z.col j, ⟨Z.col j, by
            rw [mulVecLin_apply, ← col_mul_eq_mulVec_col, hPZ Z hZKB]⟩⟩,
            by change A *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, show A * Z = 0 from hAZ]; rfl,
            rfl⟩⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1.1); omega)
    rwa [hPErank, hEfin, Matrix.rank_one, Fintype.card_fin] at h
  omega

/-- **Right-projection rank-\(2\) forcing at \(D = 6\) (without trace preservation).** If \(E_K\) is
positivity-improving on \(M_6(\mathbb{C})\), \(P\) projects onto \(\ker B\) with
\(\operatorname{rank}(P) = 3\), and \(K_B = \{Z \in S(K)^\perp : B Z = 0\} \neq \{0\}\), then
every \(A \in S_1(K)\) with \(A P \neq 0\) satisfies \(\operatorname{rank}(A P) \ge 2\). -/
theorem two_le_rank_mulRight_of_eq_six_of_kerMulLeft_ne_bot {ι : Type*} [Fintype ι]
    (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    {B P A : Mat6} (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKBne : ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
      LinearMap.ker (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat6) ≠ ⊥)
    (hA : A ∈ wordSpan K 1) (hAPne : A * P ≠ 0) :
    2 ≤ (A * P).rank := by
  by_contra hlt
  have hpos := one_le_rank_of_ne_zero_rpr hAPne
  have h1 : (A * P).rank = 1 := by omega
  have hle := finrank_kerMulLeft_le_of_mulRight_rank K hPI hPidem hPrange hA
  rw [h1, hP3] at hle
  exact hKBne (Submodule.finrank_eq_zero.mp (by omega))

/-! ### \(D = 8\) two-shot right-kernel ceiling (all Kraus ranks) -/

/-- **Unconditional \(D = 8\) two-shot closure for \(\dim K_P^{\mathrm{right}} \ge 5\) (all Kraus
ranks, without trace preservation).** If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\)
and a rank-\(4\) orthogonal projection \(P\) satisfies
\(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \ge 5\), then \(E_K\) transmits no two-shot
zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_five_le_rightKernel {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat8} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hKP5 : 5 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8)) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have hS2 := two_lt_rank_of_mem_confSpan_twoShot_eight_rpr K hPI hbit
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem_rpr hPidem, hP4]
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
    fun A hA hAP hAne ↦ by
      have hge4 : 4 ≤ A.rank := by
        by_contra h3
        exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
          (le_refl 8) K hPI hA hAne (by omega) hbit
      have hle4 : A.rank ≤ (1 - P).rank :=
        (show A * (1 - P) = A by simp [mul_sub, hAP]) ▸ rank_mul_le_right A (1 - P)
      omega
  have hq9 := finrank_range_projCompress_le K hPh hPidem hKPrank (by omega)
  have hq12 := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS2
    (show (1 - P)ᴴ = 1 - P by simp [hPh])
  dsimp only at hq12; rw [hQ4] at hq9 hq12; omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_eq_eight_of_five_le_rightKernel`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_five_le_rightKernel {ι : Type*} [Fintype ι]
    (K : ι → Mat8) {n : ℕ} (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {P : Mat8} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hKP5 : 5 ≤ Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8)) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_five_le_rightKernel
    (block K n) hPI hPh hPidem hP4 hKP5

/-! ### Exact \(D = 8, r \ge 16\) two-shot filtration and right-projection rigidity -/

/-- **Exact \(D = 8, r \ge 16\) two-shot filtration lock (without trace preservation).** Under
`HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, \operatorname{krausRank}(K) \ge 16\), for any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projections \(P\) onto \(\ker B\) and \(P'\)
onto \(\operatorname{ran} B\), every filtration invariant is frozen to an exact integer:
\(r = 16\), \(\dim W = 32\), \(B W = V \cap \operatorname{ran}(Z \mapsto B Z)\) (dim \(20\)),
\(\dim K_B = 12\), \(\dim W_P = 4\), \(\dim(Q W Q) = 12\), \(\dim U' = 8\), and
\(W_0 = K_B + K_B^\dagger\). -/
theorem exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P P' : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hP'h : P'ᴴ = P') (hP'idem : P' * P' = P')
    (hP'range : LinearMap.range P'.mulVecLin = LinearMap.range B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    let V := (Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K)
    let W₀ := (LinearMap.ker ((rectTwoSidedMul (1 - P) (1 - P)).domRestrict W)).map W.subtype
    let U' := W₀.map (LinearMap.mulLeft ℂ (1 - P))
    let KB : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
    let KBadj : Submodule ℂ Mat8 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
    krausRank K = 16 ∧ Module.finrank ℂ W = 32 ∧
    W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) ∧
    Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 20 ∧
    Module.finrank ℂ KB = 12 ∧
    Module.finrank ℂ (projSupportedSubmodule W P) = 4 ∧
    Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P) (1 - P))) = 12 ∧
    Module.finrank ℂ U' = 8 ∧
    W₀ = KB ⊔ KBadj := by
  intro W V W₀ U' KB KBadj
  obtain ⟨hW32, hr16⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_thirtyTwo_of_twoShot_eq_eight_of_sixteen_le_krausRank
      K hPI hr hbit
  change Module.finrank ℂ W = 32 at hW32
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  set Q : Mat8 := 1 - P
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem_rpr hPidem, hP4]
  have hKP'4 := (finrank_rangeKernel_eq_four_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hP'h hP'idem hP'range).1
  have hVB_eq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eight_rpr K hB4 hP'h hP'idem hP'range
  change Module.finrank ℂ (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) +
    krausRank K = _ at hVB_eq
  have hVB20 : Module.finrank ℂ
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) = 20 := by omega
  have hBW_le_VB : W.map (LinearMap.mulLeft ℂ B) ≤
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) := by
    rintro _ ⟨Z, hZW, rfl⟩; exact ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hBW_le20 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤ 20 :=
    hVB20 ▸ Submodule.finrank_mono hBW_le_VB
  have hPZ_of_BZ : ∀ Z : Mat8, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range_rpr hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← mulVec_single_one Z j, mulVec_mulVec, hBZ, zero_mulVec]
  have hKB_le12 : Module.finrank ℂ KB ≤ 12 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := (1 : Mat8)) (t := 2)
      (U := KB) (fun Z hZ ↦ ⟨Z, by change P * Z * 1 = Z; rw [mul_one]; exact hPZ_of_BZ Z hZ.2⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega)
    rw [hP4, Matrix.rank_one, Fintype.card_fin] at h; omega
  have hrnB := finrank_map_add_inf_ker_rpr W (LinearMap.mulLeft ℂ B)
  change Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) + Module.finrank ℂ KB =
    Module.finrank ℂ W at hrnB
  have hBW20 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) = 20 := by omega
  have hKB12 : Module.finrank ℂ KB = 12 := by omega
  have hBW_eq_VB : W.map (LinearMap.mulLeft ℂ B) =
      (V ⊓ LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ Mat8) :=
    Submodule.eq_of_le_of_finrank_eq hBW_le_VB (by omega)
  have hWP_ge4 : 4 ≤ Module.finrank ℂ (projSupportedSubmodule W P) := by
    by_contra h3
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_projSupported_le_three
      K hPI hr hB hB4 hPh hPidem hPrange
      (by change Module.finrank ℂ (projSupportedSubmodule W P) ≤ 3; omega) hbit
  have hWP_le4 : Module.finrank ℂ (projSupportedSubmodule W P) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 2)
      (U := projSupportedSubmodule W P)
      (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩)
      (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega)
    rw [hP4] at h; omega
  have hWP4 : Module.finrank ℂ (projSupportedSubmodule W P) = 4 := by omega
  have hS2 := two_lt_rank_of_mem_confSpan_twoShot_eight_rpr K hPI hbit
  have hQ_ge12 : 12 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) := by
    have h := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS2
      (show Qᴴ = Q by simp [Q, hPh])
    change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - 2) ^ 2 at h
    rw [hQ4] at h; omega
  have hKBadj12 : Module.finrank ℂ KBadj = 12 := hKB12 ▸ finrank_eq_of_conjTranspose_iff_rpr
    (fun Z hZ ↦ ⟨conjTranspose_mem_orth_confSpan_rpr K hZ.1, by
      change Zᴴ * Bᴴ = 0; rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]⟩)
    (fun Z hZ ↦ ⟨conjTranspose_mem_orth_confSpan_rpr K hZ.1, by
      change B * Zᴴ = 0
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)⟩)
  have hZP_of_adj : ∀ Z ∈ KBadj, Z * P = Z := fun Z hZ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPh] using
      congrArg conjTranspose (hPZ_of_BZ Zᴴ hBZh)
  have hKB_le_W₀ : KB ≤ W₀ := fun Z ⟨hZW, hBZ⟩ ↦ ⟨⟨Z, hZW⟩, by
    change Q * Z * Q = 0; simp [Q, sub_mul, hPZ_of_BZ Z hBZ], rfl⟩
  have hKBadj_le_W₀ : KBadj ≤ W₀ := fun Z hZ ↦ ⟨⟨Z, hZ.1⟩, by
    change Q * Z * Q = 0; rw [mul_assoc, show Z * Q = 0 by simp [Q, mul_sub, hZP_of_adj Z hZ],
      mul_zero], rfl⟩
  have hU'_ge8 : 8 ≤ Module.finrank ℂ U' := by
    have hrn := finrank_map_add_inf_ker_rpr KBadj (LinearMap.mulLeft ℂ Q)
    have hran_le : Module.finrank ℂ (KBadj.map (LinearMap.mulLeft ℂ Q)) ≤ Module.finrank ℂ U' :=
      Submodule.finrank_mono fun _ ⟨Z, hZ, hEq⟩ ↦ ⟨Z, hKBadj_le_W₀ hZ, hEq⟩
    have hker_le : Module.finrank ℂ (KBadj ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Q) :
        Submodule ℂ Mat8) ≤ Module.finrank ℂ (projSupportedSubmodule W P) :=
      Submodule.finrank_mono fun Z ⟨hZ, hQZ⟩ ↦ ⟨hZ.1, by
        have h1 : (1 - P) * Z = 0 := hQZ; rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm,
        hZP_of_adj Z hZ⟩
    omega
  obtain ⟨hdimW, _, _, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  change Module.finrank ℂ W = Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) +
    Module.finrank ℂ U' + Module.finrank ℂ KB at hdimW
  have hQ12 : Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) = 12 := by omega
  have hU'8 : Module.finrank ℂ U' = 8 := by omega
  have hBP : B * P = 0 := by
    ext i j
    have hcol : P.col j ∈ LinearMap.ker B.mulVecLin := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have h1 : (B * P) i j = (B *ᵥ P.col j) i := by simp [mul_apply, mulVec, dotProduct]
    rw [h1, show B *ᵥ P.col j = 0 from hcol]; rfl
  have hinf_eq : (KB ⊓ KBadj : Submodule ℂ Mat8) = projSupportedSubmodule W P := by
    ext Z; constructor
    · rintro ⟨⟨hZW, hBZ⟩, hZadj⟩; exact ⟨hZW, hPZ_of_BZ Z hBZ, hZP_of_adj Z hZadj⟩
    · rintro ⟨hZW, hPZ, hZP⟩
      refine ⟨⟨hZW, by change B * Z = 0; rw [← hPZ, ← mul_assoc, hBP, zero_mul]⟩,
        ⟨hZW, by change Z * Bᴴ = 0
                 rw [← hZP, mul_assoc, show P * Bᴴ = 0 by
                   simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hBP, mul_zero]⟩⟩
  have hW₀20 : Module.finrank ℂ W₀ = 20 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((rectTwoSidedMul Q Q).domRestrict W)
    rw [show LinearMap.range ((rectTwoSidedMul Q Q).domRestrict W) =
          W.map (rectTwoSidedMul Q Q) by ext M; simp,
        ← Submodule.finrank_map_subtype_eq W] at hrn
    change Module.finrank ℂ _ + Module.finrank ℂ W₀ = Module.finrank ℂ W at hrn; omega
  have hW₀_eq : W₀ = KB ⊔ KBadj :=
    (Submodule.eq_of_le_of_finrank_eq (sup_le hKB_le_W₀ hKBadj_le_W₀) (by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq KB KBadj
      rw [hinf_eq] at hgr; omega)).symm
  exact ⟨hr16, hW32, hBW_eq_VB, hBW20, hKB12, hWP4, hQ12, hU'8, hW₀_eq⟩

/-- **Rank-\(3\) right-projection forcing at \(D = 8, r \ge 16\) two-shot (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), for any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\), every
\(A \in S_1(K)\) with \(A P \neq 0\) satisfies \(\operatorname{rank}(A P) \ge 3\). -/
theorem three_le_rank_mulRight_of_twoShot_eq_eight_of_sixteen_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    {A : Mat8} (hA : A ∈ wordSpan K 1) (hAPne : A * P ≠ 0) :
    3 ≤ (A * P).rank := by
  by_contra hlt
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hKB12 := (exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.1
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  have hpos := one_le_rank_of_ne_zero_rpr hAPne
  have hle := finrank_kerMulLeft_le_of_mulRight_rank K hPI hPidem hPrange hA
  rw [hP4] at hle
  rcases (show (A * P).rank = 1 ∨ (A * P).rank = 2 by omega) with h1 | h2
  · rw [h1] at hle; omega
  · rw [h2] at hle; omega

/-- **Exact right-kernel dimension \(4\) and full span at \(D = 8, r \ge 16\) two-shot (without
trace preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), for any
rank-\(4\) operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\) and
\(Q = 1 - P\), \(\dim_{\mathbb{C}} K_P^{\mathrm{right}} = 4\) and
\(K_P^{\mathrm{right}} \cdot \operatorname{ran}(Q) = \mathbb{C}^8\). -/
theorem finrank_rightKernel_eq_four_and_fullSpan_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) = 4 ∧
      Submodule.span ℂ {w : Fin 8 → ℂ |
        ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8),
        ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤ := by
  have hP4 : P.rank = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 8 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4
    rw [hPrange]; omega
  have hKP_le4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 4 := by
    by_contra h5
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_five_le_rightKernel
      K hPI hPh hPidem hP4 (by omega) hbit
  have hKP_ge4 : 4 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) := by
    have hrn := finrank_map_add_inf_ker_rpr (wordSpan K 1) (LinearMap.mulRight ℂ P)
    have hran_le : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) ≤ 12 := by
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat8)) (B := P) (t := 2)
        (U := (wordSpan K 1).map (LinearMap.mulRight ℂ P))
        (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, by simp [rectTwoSidedMul]⟩)
        (by rintro _ ⟨A, hA, rfl⟩ hne
            change 2 < (A * P).rank
            have := three_le_rank_mulRight_of_twoShot_eq_eight_of_sixteen_le_krausRank
              K hPI hr hbit hB hB4 hPh hPidem hPrange hA hne; omega)
      rw [Matrix.rank_one, Fintype.card_fin, hP4] at h; omega
    change Module.finrank ℂ _ + _ = krausRank K at hrn; omega
  have hKP4 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) = 4 := by omega
  refine ⟨hKP4, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [Module.finrank_pi, Fintype.card_fin]
  set E := Submodule.span ℂ {w : Fin 8 → ℂ |
    ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8),
    ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}
  have hEle8 : Module.finrank ℂ E ≤ 8 := by
    have := Submodule.finrank_le E; rwa [Module.finrank_pi, Fintype.card_fin] at this
  by_contra hne
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem_rpr hPidem, hP4]
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
    fun A hA hAP hAne ↦ by
      have hge4 : 4 ≤ A.rank := by
        by_contra h3
        exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
          (le_refl 8) K hPI hA hAne (by omega) hbit
      have hle4 : A.rank ≤ (1 - P).rank :=
        (show A * (1 - P) = A by simp [mul_sub, hAP]) ▸ rank_mul_le_right A (1 - P)
      omega
  have hElt : Module.finrank ℂ E < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) := by omega
  have hq9 := finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem hKPrank hElt
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hq12 := (exactFiltration_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange hP'h hP'idem hP'range).2.2.2.2.2.2.1
  rw [hQ4] at hq9; omega

/-- **\(D = 8, r \ge 16\) two-shot closure for \(\dim K_P^{\mathrm{right}} \le 3\) (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_rightKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K)
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := fun hbit ↦ by
  have h4 := (finrank_rightKernel_eq_four_and_fullSpan_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hB hB4 hPh hPidem hPrange).1
  omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_rightKernel_le_three`. -/
theorem
  not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_sixteen_le_krausRank_of_rightKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Mat8) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 16 ≤ krausRank (block K n))
    {B P : Mat8} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hKP3 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat8) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_rightKernel_le_three
    (block K n) hPI hr hB hB4 hPh hPidem hPrange hKP3

/-! ### Pairwise kernel-intersection bound and \(n = 4\) Gram-span reduction -/

/-- **Pairwise kernel-intersection ceiling at \(D = 8, r \ge 16\) two-shot (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), any two
linearly independent operators \(C_1, C_2 \in K_{Q'}^{\mathrm{left}}\) for a rank-\(4\)
orthogonal projection \(Q'\) satisfy \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\). -/
theorem finrank_ker_inf_ker_le_one_of_twoShot_eq_eight_of_sixteen_le_krausRank {ι : Type*}
    [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {Q' C₁ C₂ : Mat8} (hQ'idem : Q' * Q' = Q') (hQ'4 : Q'.rank = 4)
    (hC₁ : C₁ ∈ wordSpan K 1) (hQ'C₁ : Q' * C₁ = 0)
    (hC₂ : C₂ ∈ wordSpan K 1) (hQ'C₂ : Q' * C₂ = 0)
    (hli : LinearIndependent ℂ ![C₁, C₂]) :
    Module.finrank ℂ
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) ≤ 1 := by
  have hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank := fun A hA hAne ↦ by
    by_contra h3
    exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hA hAne (by omega) hbit
  have hC₁ne : C₁ ≠ 0 := hli.ne_zero 0
  have hC₂ne : C₂ ≠ 0 := hli.ne_zero 1
  set P' : Mat8 := 1 - Q'
  have hP'4 : P'.rank = 4 := by rw [rank_one_sub_idem_rpr hQ'idem, hQ'4]
  have hP'C₁ : P' * C₁ = C₁ := by simp [P', sub_mul, hQ'C₁]
  have hP'C₂ : P' * C₂ = C₂ := by simp [P', sub_mul, hQ'C₂]
  have hC₁4 : C₁.rank = 4 := le_antisymm
    ((hP'C₁ ▸ rank_mul_le_left P' C₁).trans_eq hP'4) (hno3 C₁ hC₁ hC₁ne)
  have hC₂4 : C₂.rank = 4 := le_antisymm
    ((hP'C₂ ▸ rank_mul_le_left P' C₂).trans_eq hP'4) (hno3 C₂ hC₂ hC₂ne)
  have hranC₁ : LinearMap.range C₁.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₁ *ᵥ v, by change P' *ᵥ (C₁ *ᵥ v) = C₁ *ᵥ v
                                                rw [mulVec_mulVec, hP'C₁]⟩)
      (by change C₁.rank = P'.rank; omega)
  have hranC₂ : LinearMap.range C₂.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₂ *ᵥ v, by change P' *ᵥ (C₂ *ᵥ v) = C₂ *ᵥ v
                                                rw [mulVec_mulVec, hP'C₂]⟩)
      (by change C₂.rank = P'.rank; omega)
  obtain ⟨P₁, hP₁h, hP₁idem, hP₁rank, hP₁range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker C₁.mulVecLin)
  have hkerC₁4 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn; change C₁.rank + _ = 8 at hrn; omega
  have hP₁4 : P₁.rank = 4 := hP₁rank.trans hkerC₁4
  have hC₂P₁_ne : C₂ * P₁ ≠ 0 := fun h0 ↦ by
    set Q₁ : Mat8 := 1 - P₁
    have hQ₁4 : Q₁.rank = 4 := by rw [rank_one_sub_idem_rpr hP₁idem, hP₁4]
    have hker_le : LinearMap.ker C₁.mulVecLin ≤ LinearMap.ker C₂.mulVecLin := by
      intro v hv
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
    have hf₁_inj : Function.Injective f₁ := (injective_iff_map_eq_zero _).mpr fun ⟨v, hvQ⟩ hfv ↦
      Subtype.ext <| by
        have hCv : C₁ *ᵥ v = 0 := congrArg Subtype.val hfv
        have hPv : P₁ *ᵥ v = v := by
          obtain ⟨w, hw⟩ : v ∈ LinearMap.range P₁.mulVecLin := hP₁range.symm ▸ hCv
          rw [← hw, mulVecLin_apply, mulVec_mulVec, hP₁idem]
        obtain ⟨u, hu⟩ := hvQ
        have hP₁Q₁ : P₁ * Q₁ = 0 := by simp [Q₁, mul_sub, hP₁idem]
        change v = 0
        rw [← hPv, ← hu, mulVecLin_apply, mulVec_mulVec, hP₁Q₁, zero_mulVec]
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
      have h3 : (e₁ (μ • ⟨v, hvQ⟩)).1 = μ • (C₁ *ᵥ v) := by
        rw [e₁.map_smul]; rfl
      rw [h2, h3] at h1; rw [sub_mulVec, smul_mulVec, h1, sub_self]
    have hcomb_ne : C₂ - μ • C₁ ≠ 0 := fun h0 ↦ by
      have hlin := Fintype.linearIndependent_iff.mp hli ![-μ, 1] (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using h0) 1
      exact one_ne_zero hlin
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
    have hker5 : 5 ≤ Module.finrank ℂ (LinearMap.ker (C₂ - μ • C₁).mulVecLin) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt_ker; omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₂ - μ • C₁).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hge4 := hno3 (C₂ - μ • C₁) ((wordSpan K 1).sub_mem hC₂ ((wordSpan K 1).smul_mem μ hC₁))
      hcomb_ne
    change (C₂ - μ • C₁).rank + _ = 8 at hrn; omega
  have hge3 := three_le_rank_mulRight_of_twoShot_eq_eight_of_sixteen_le_krausRank
    K hPI hr hbit hC₁ hC₁4 hP₁h hP₁idem hP₁range hC₂ hC₂P₁_ne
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
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin : Submodule ℂ (Fin 8 → ℂ)) := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, g]
    exact ⟨by rintro ⟨⟨v, hv1⟩, hv2, rfl⟩; exact ⟨hv1, hv2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.ker C₁.mulVecLin), hker_eq] at hrng
  change (C₂ * P₁).rank + _ = _ at hrng; omega

/-- **\(n = 4\) Gram-span reduction for \(D = 8, r \ge 16\) two-shot channels (without trace
preservation).** Under `HasKShotZeroErrorBit 2 (mapLM K)` at \(D = 8, r \ge 16\), any rank-\(4\)
operator \(B \in S_1(K)\) with orthogonal projection \(P\) onto \(\ker B\) produces a
\(4\)-dimensional full-span constant-rank-\(4\) subspace
\(K_{\mathrm{rect}} \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span
\(\operatorname{span}_{\mathbb{C}}\{A^\dagger C : A, C \in K_{\mathrm{rect}}\}\) has dimension
at most \(4\). -/
theorem exists_fullSpan_gramSpan_le_four_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat8) (hPI : IsPositivityImproving (mapLM K))
    (hr : 16 ≤ krausRank K) (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {B P : Mat8} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    ∃ Krect : Submodule ℂ Mat84,
      Module.finrank ℂ Krect = 4 ∧
      (∀ A ∈ Krect, A ≠ 0 → A.rank = 4) ∧
      Submodule.span ℂ {w : Fin 8 → ℂ | ∃ A ∈ Krect, ∃ v : Fin 4 → ℂ, w = A *ᵥ v} = ⊤ ∧
      Module.finrank ℂ (Submodule.span ℂ
        {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C}) ≤ 4 := by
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
  have hQ4 : Q.rank = 4 := by rw [rank_one_sub_idem_rpr hPidem, hP4]
  set KP : Submodule ℂ Mat8 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have hKP_inj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin, A *ᵥ v = 0 → v = 0 :=
    fun A hA hAne ↦ by
      have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
      have hA4 : A.rank = 4 := by
        have hge4 : 4 ≤ A.rank := by
          by_contra h3
          exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
            (le_refl 8) K hPI hA.1 hAne (by omega) hbit
        have hle4 : A.rank ≤ 4 := (hAQ ▸ rank_mul_le_right A Q).trans_eq hQ4
        omega
      let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
      have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
        ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
          by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, mulVec_mulVec, hAQ]⟩⟩
      have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
      have hbot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
        change A.rank + _ = Q.rank at hgrn; omega)
      intro v hv hAv
      have hmem : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
      rw [hbot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin) hQ4
  let VQ : Mat84 := Matrix.of fun i j ↦ (bQ j).1 i
  have hVQ_mv : ∀ c : Fin 4 → ℂ, VQ *ᵥ c = ∑ j : Fin 4, c j • (bQ j).1 := fun c ↦ by
    funext i; simp only [mulVec, dotProduct, VQ, of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hVQ_inj : Function.Injective VQ.mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      funext j; exact Fintype.linearIndependent_iff.mp bQ.linearIndependent c (Subtype.ext (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hVQ_mv c,
          ZeroMemClass.coe_zero] using (show VQ *ᵥ c = 0 from hc))) j
  have hVQ_ran : LinearMap.range VQ.mulVecLin = LinearMap.range Q.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, hVQ_mv]
          exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bQ j).2)
      (by rw [LinearMap.finrank_range_of_inj hVQ_inj, Module.finrank_pi, Fintype.card_fin]
          exact hQ4.symm)
  let rVQ : Mat8 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ A * VQ, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hrVQ_inj : Function.Injective (rVQ.domRestrict KP) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ Subtype.ext <| by
      dsimp only; by_contra hAne
      have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
      exact hAne <| Matrix.ext fun i j ↦ by
        have hcol : Q.col j ∈ LinearMap.range Q.mulVecLin := ⟨Pi.single j 1, by ext a; simp⟩
        obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hcol
        have h1 : (A * Q) i j = (A *ᵥ Q.col j) i := by simp [mul_apply, mulVec, dotProduct]
        rw [← hAQ, h1, ← hc, mulVecLin_apply, mulVec_mulVec, show A * VQ = 0 from h0,
          zero_mulVec]; rfl
  set Krect : Submodule ℂ Mat84 := KP.map rVQ
  refine ⟨Krect, ?_, ?_, ?_, ?_⟩
  · rw [show Krect = LinearMap.range (rVQ.domRestrict KP) by ext M; simp [Krect],
      LinearMap.finrank_range_of_inj hrVQ_inj]; exact hKP4
  · rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rVQ, h0])
    have hinj : Function.Injective (A * VQ).mulVecLin :=
      (injective_iff_map_eq_zero _).mpr fun c hc ↦ hVQ_inj (by
        rw [LinearMap.map_zero]; exact hKP_inj A hA hAne (VQ *ᵥ c) (hVQ_ran ▸ ⟨c, rfl⟩)
          (by rw [mulVec_mulVec]; exact hc))
    have hrn := LinearMap.finrank_range_add_finrank_ker (A * VQ).mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
      Fintype.card_fin] at hrn; exact hrn
  · rw [eq_top_iff, ← hfull, Submodule.span_le]
    rintro _ ⟨A, hA, v, hvQ, rfl⟩
    obtain ⟨c, hc⟩ := hVQ_ran.symm ▸ hvQ
    exact Submodule.subset_span ⟨A * VQ, ⟨A, hA, rfl⟩, c, by
      rw [← hc, mulVecLin_apply, mulVec_mulVec]⟩
  · set S_Q : Submodule ℂ Mat8 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
    have hgram_le : Submodule.span ℂ {X : Mat4 | ∃ A ∈ Krect, ∃ C ∈ Krect, X = Aᴴ * C} ≤
        S_Q.map (rectTwoSidedMul VQᴴ VQ) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨C, hC, rfl⟩, rfl⟩
      have hAQ : A * Q = A := by simp [Q, mul_sub, show A * P = 0 from hA.2]
      have hCQ : C * Q = C := by simp [Q, mul_sub, show C * P = 0 from hC.2]
      have hQAh : Q * Aᴴ = Aᴴ := by simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hAQ
      refine ⟨Aᴴ * C, ⟨conjTranspose_mul_mem_confSpan_rpr K hA.1 hC.1, Aᴴ * C, by
        change Q * (Aᴴ * C) * Q = Aᴴ * C; rw [← mul_assoc, hQAh, mul_assoc, hCQ]⟩, ?_⟩
      change VQᴴ * (Aᴴ * C) * VQ = (A * VQ)ᴴ * (C * VQ); simp [conjTranspose_mul, Matrix.mul_assoc]
    set W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
    have hsum := finrank_map_add_finrank_inf_range_eq W Q Q; dsimp only at hsum
    have horthW : (Matrix.traceBilinForm (Fin 8)).orthogonal W = confusabilitySpan K :=
      LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
        (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h)
        (confusabilitySpan K)
    rw [hQh, horthW, mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q, hQ4] at hsum
    change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ S_Q = 4 * 4 at hsum
    have hSQ4 : Module.finrank ℂ S_Q = 4 := by omega
    exact ((Submodule.finrank_mono hgram_le).trans (Submodule.finrank_map_le _ _)).trans_eq hSQ4

end Kraus

end
