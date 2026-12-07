/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Positive.NPositivityChainStrict
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag
import QICLean.Kraus.Wielandt.ConfusabilityGramScalarRigidity

/-!
# Gram-span rigidity at \((6, 3)\), sharp \(D = 6\) compression ceiling, and full-span lemma

For complex matrix subspaces and finite Kraus families \(K = (K_i)_{i \in \iota}\) (without trace
preservation), this file combines the scalar and non-scalar \(M_3(\mathbb{C})\) rigidity theorems
to prove the \((6, 3)\) Gram-span lower bound, the sharp \(D = 6\) projection-compression ceiling,
and the general-\(D\) full-span compression lemma:

1. **Gram-span lower bound at \((6, 3)\):** every subspace
   \(K_P \subseteq M_{6 \times 3}(\mathbb{C})\) of dimension at least \(3\) whose nonzero elements
   all have rank \(3\) satisfies
   \(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K_P\} \ge 4\).
2. **Sharp \(D = 6\) projection-compression ceiling:** by trace duality against \(S(K) \cap
   \operatorname{ran}(C \mapsto Q C Q)\), every rank-\(3\) orthogonal projection \(P\) with
   \(\dim_{\mathbb{C}} K_P \ge 3\) and constant rank \(3\) on \(K_P \setminus \{0\}\) satisfies
   \(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 5\).
3. **General-\(D\) full-span compression lemma:** whenever
   \(\dim_{\mathbb{C}}(K_P \cdot \operatorname{ran}(Q)) < 2 \dim_{\mathbb{C}} K_P\) with constant
   rank \(\operatorname{rank}(Q)\) on \(K_P \setminus \{0\}\), rank-\(1\) orthogonality excludes
   rank \(1\) from \(Q S(K)^\perp Q\), forcing
   \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \le (\operatorname{rank}(Q) - 1)_+^2\). In particular, at
   \(D = 6\), \(\dim_{\mathbb{C}} K_P \ge 3\) and \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \ge 5\)
   force full span \(K_P \cdot \operatorname{ran}(Q) = \mathbb{C}^6\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the sharp Gram-span and full-span
rigidity engines powering the \(D = 6, r \ge 12\) collapse and \(D = 8, r \ge 16\) two-shot
right-projection rigidity; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.four_le_finrank_gramSpan_of_eq_six_three`
* `Kraus.finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel`
* `Kraus.finrank_range_projCompress_le_of_span_lt_two_mul`
* `Kraus.span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress`

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Shared rank, projection, and basis-column matrix lemmas -/

/-- Every nonzero complex matrix has rank at least \(1\). -/
lemma one_le_rank_of_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot := Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  exact hM <| Matrix.ext fun a j ↦ by
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    simpa [mulVec_single_one] using congrFun hz a

/-- The complementary idempotent \(1 - P\) has rank \(D - \operatorname{rank}(P)\). -/
lemma rank_one_sub_idem {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

/-- Rank-nullity for a linear map restricted to a finite-dimensional complex submodule. -/
lemma finrank_map_add_inf_ker {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [Module.Finite ℂ E] (S : Submodule ℂ E) (f : E →ₗ[ℂ] F) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ E) =
      Module.finrank ℂ S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext M; simp,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule ℂ E) by ext M; simp [and_comm]] at hrn

/-- If an idempotent \(P\) contains every column of \(Z\) in its range, then \(P Z = Z\). -/
lemma proj_mul_eq_self_of_col_mem_range {D : ℕ} {P Z : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

/-- The trace-orthogonal complement \(S(K)^\perp\) is closed under conjugate transpose. -/
lemma conjTranspose_mem_orthogonal_confusabilitySpan {D : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {Z : Matrix (Fin D) (Fin D) ℂ}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢; intro X hX
  have h0 : (Xᴴ * Z).trace = 0 := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply, show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm],
    h0, star_zero]

/-- For \(A, B \in S_1(K)\), the product \(A^\dagger B\) lies in the confusability span \(S(K)\). -/
lemma conjTranspose_mul_mem_confusabilitySpan {D : ℕ} {ι : Type*}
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

/-- Two complex matrix subspaces exchanged by conjugate transpose have equal complex dimension. -/
lemma finrank_eq_of_conjTranspose_iff {D : ℕ} {U V : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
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

/-- Dimension complementarity \(\dim_{\mathbb{C}} S(K)^\perp + \dim_{\mathbb{C}} S(K) = D^2\). -/
lemma finrank_orthogonal_confusabilitySpan_add_finrank {D : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D * D := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have h2 : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D * D := by
    rw [Module.finrank_matrix]; simp
  have h3 := Submodule.finrank_le (confusabilitySpan K); omega

/-- A complex vector whose Hermitian self-pairing vanishes is zero. -/
lemma eq_zero_of_dotProduct_star_self_zero {n : ℕ} {v : Fin n → ℂ}
    (h : dotProduct (star v) v = 0) : v = 0 := by
  rw [Matrix.dotProduct_star_self_ofReal, Matrix.dotProduct_star_self_re] at h
  have hR : ∑ i : Fin n, ‖v i‖ ^ 2 = 0 := by exact_mod_cast h
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hR i (Finset.mem_univ i)))

/-- If \(A P = 0\) and \(\operatorname{rank}(A) = \operatorname{rank}(1 - P)\), then \(A\) is
injective on \(\operatorname{ran}(1 - P)\). -/
lemma inj_on_range_of_mul_proj_zero_rank {D : ℕ}
    {P A : Matrix (Fin D) (Fin D) ℂ} (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  set Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
  have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
  let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, mulVec_mulVec, hAQ]⟩⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
  have hker_bot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
    change A.rank + Module.finrank ℂ (LinearMap.ker g) = Q.rank at hgrn; omega)
  intro v hv hAv
  have hm : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
  rw [hker_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm

/-- The \(D \times k\) matrix whose columns are the vectors of a basis of a \(k\)-dimensional
subspace \(S \subseteq \mathbb{C}^D\). -/
def basisColMatrix {D k : ℕ} {S : Submodule ℂ (Fin D → ℂ)}
    (b : Module.Basis (Fin k) ℂ S) : Matrix (Fin D) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (b j).1 i

/-- Action, injectivity, and column range of `basisColMatrix b`. -/
lemma basisColMatrix_spec {D k : ℕ} {S : Submodule ℂ (Fin D → ℂ)}
    (b : Module.Basis (Fin k) ℂ S) :
    (∀ c : Fin k → ℂ, basisColMatrix b *ᵥ c = ∑ j : Fin k, c j • (b j).1) ∧
    Function.Injective (basisColMatrix b).mulVecLin ∧
    LinearMap.range (basisColMatrix b).mulVecLin = S := by
  have hmv : ∀ c : Fin k → ℂ, basisColMatrix b *ᵥ c = ∑ j : Fin k, c j • (b j).1 := fun c ↦ by
    funext i; simp only [mulVec, dotProduct, basisColMatrix, of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinj : Function.Injective (basisColMatrix b).mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      funext j; exact Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hmv c,
          ZeroMemClass.coe_zero] using (show basisColMatrix b *ᵥ c = 0 from hc))) j
  refine ⟨hmv, hinj, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, hmv]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- If \(A Q = A\) and \(A\) annihilates a basis-column matrix of \(\operatorname{ran}(Q)\), then
\(A = 0\). -/
lemma eq_zero_of_mul_basisColMatrix_eq_zero {D k : ℕ} {Q A : Matrix (Fin D) (Fin D) ℂ}
    (hAQ : A * Q = A) (b : Module.Basis (Fin k) ℂ (LinearMap.range Q.mulVecLin))
    (hAV : A * basisColMatrix b = 0) : A = 0 := by
  have hVran := (basisColMatrix_spec b).2.2
  exact Matrix.ext fun i j ↦ by
    have hcol : Q.col j ∈ LinearMap.range Q.mulVecLin := ⟨Pi.single j 1, by ext a; simp⟩
    obtain ⟨c, hc⟩ := hVran.symm ▸ hcol
    have h1 : (A * Q) i j = (A *ᵥ Q.col j) i := by simp [mul_apply, mulVec, dotProduct]
    rw [← hAQ, h1, ← hc, mulVecLin_apply, mulVec_mulVec, hAV, zero_mulVec]; rfl

/-- If \(A P = 0\) and \(\operatorname{rank}(A) = \operatorname{rank}(1 - P)\), then multiplying
\(A\) on the right by a basis-column matrix of \(\operatorname{ran}(1 - P)\) yields rank \(k\). -/
lemma rank_mul_basisColMatrix_of_mul_proj_zero {D k : ℕ} {P A : Matrix (Fin D) (Fin D) ℂ}
    (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank)
    (b : Module.Basis (Fin k) ℂ (LinearMap.range (1 - P).mulVecLin)) :
    (A * basisColMatrix b).rank = k := by
  obtain ⟨_, hVinj, hVran⟩ := basisColMatrix_spec b
  have hinj : Function.Injective (A * basisColMatrix b).mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ hVinj (by
      rw [map_zero]
      exact inj_on_range_of_mul_proj_zero_rank hAP hArank (basisColMatrix b *ᵥ c)
        (hVran.le ⟨c, rfl⟩) (by rw [mulVec_mulVec]; exact hc))
  have hrn := LinearMap.finrank_range_add_finrank_ker (A * basisColMatrix b).mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_fin] at hrn
  exact hrn

/-! ### Gram-span lower bound at \((6, 3)\) -/

/-- **Gram-span lower bound at \((6, 3)\).**
For any complex subspace \(K_P \subseteq M_{6 \times 3}(\mathbb{C})\) of dimension at least \(3\)
whose nonzero elements all have rank \(3\), the Gram span
\(\operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K_P\} \subseteq M_3(\mathbb{C})\) has
dimension at least \(4\). -/
theorem four_le_finrank_gramSpan_of_eq_six_three
    {Ksub : Submodule ℂ (Matrix (Fin 6) (Fin 3) ℂ)}
    (hdim : 3 ≤ Module.finrank ℂ Ksub) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 3) :
    4 ≤ Module.finrank ℂ
      (Submodule.span ℂ {X : Mat3 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) := by
  by_contra hlt
  set T : Submodule ℂ Mat3 := Submodule.span ℂ {X : Mat3 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hT3 : Module.finrank ℂ T ≤ 3 := by omega
  have hTadj : ∀ X ∈ T, Xᴴ ∈ T := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx => obtain ⟨A, hA, B, hB, rfl⟩ := hx
                  exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
    | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
  let bK := Module.finBasis ℂ Ksub
  let emb : Fin 3 → Fin (Module.finrank ℂ Ksub) := fun j ↦ ⟨j.1, by omega⟩
  have hK3_li : LinearIndependent ℂ (fun j : Fin 3 ↦ (bK (emb j)).1) :=
    (bK.linearIndependent.comp emb
      (fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h))).map'
      Ksub.subtype (Submodule.ker_subtype Ksub)
  let K3 : Submodule ℂ (Matrix (Fin 6) (Fin 3) ℂ) :=
    Submodule.span ℂ (Set.range fun j : Fin 3 ↦ (bK (emb j)).1)
  have hK3_le : K3 ≤ Ksub := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bK (emb j)).2)
  have hK3_dim : Module.finrank ℂ K3 = 3 := by rw [finrank_span_eq_card hK3_li, Fintype.card_fin]
  have hinj_A : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change A.rank + _ = 3 at hrn; rw [hrank A hA hAne] at hrn; omega
  have hGram_posDef : ∀ A ∈ Ksub, A ≠ 0 → (Aᴴ * A).PosDef := fun A hA hAne ↦ by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [IsHermitian, conjTranspose_mul], fun v hv ↦ ?_⟩
    have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj_A A hA hAne (by simpa using h0))
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hAv
    rw [show dotProduct (star v) ((Aᴴ * A) *ᵥ v) = ((∑ a : Fin 6, ‖(A *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, Matrix.dotProduct_star_self_ofReal,
        Matrix.dotProduct_star_self_re]]
    exact_mod_cast Finset.sum_pos' (fun (a : Fin 6) _ ↦ sq_nonneg ‖(A *ᵥ v) a‖)
      ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩
  have hGram_ne0 : ∀ A ∈ Ksub, A ≠ 0 → Aᴴ * A ≠ 0 := fun A hA hAne h0 ↦ by
    have he0 : (Pi.single (0 : Fin 3) (1 : ℂ) : Fin 3 → ℂ) ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0)
    have hpd := (posDef_iff_dotProduct_mulVec.mp (hGram_posDef A hA hAne)).2 he0
    rw [h0, zero_mulVec, dotProduct_zero] at hpd; exact lt_irrefl _ hpd
  have hex_orth : ∃ A₁ ∈ K3, ∃ A₂ ∈ K3, A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₁ᴴ * A₂ = 0 := by
    let X := (bK (emb 0)).1; let Y := (bK (emb 1)).1
    have hX3 : X ∈ K3 := Submodule.subset_span ⟨0, rfl⟩
    have hY3 : Y ∈ K3 := Submodule.subset_span ⟨1, rfl⟩
    have hXne : X ≠ 0 := fun h0 ↦ bK.ne_zero (emb 0) (Subtype.ext h0)
    let φX : K3 →ₗ[ℂ] T :=
      { toFun := fun Z ↦ ⟨Xᴴ * Z.1, Submodule.subset_span ⟨X, hK3_le hX3, Z.1, hK3_le Z.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
    let φY : K3 →ₗ[ℂ] T :=
      { toFun := fun Z ↦ ⟨Yᴴ * Z.1, Submodule.subset_span ⟨Y, hK3_le hY3, Z.1, hK3_le Z.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
    by_cases hker : LinearMap.ker φX = ⊥
    · have hinjX := LinearMap.ker_eq_bot.mp hker
      have hsurjX : Function.Surjective φX := LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq (by
          have := Submodule.finrank_le (LinearMap.range φX)
          rw [LinearMap.finrank_range_of_inj hinjX, hK3_dim] at this ⊢; omega))
      let eX : K3 ≃ₗ[ℂ] T := LinearEquiv.ofBijective φX ⟨hinjX, hsurjX⟩
      have : Nontrivial K3 := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hK3_dim]; omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (eX.symm.toLinearMap.comp φY)
      obtain ⟨⟨Z, hZ3⟩, hZeig⟩ := hμ.exists_hasEigenvector
      have hYZ : Yᴴ * Z = μ • (Xᴴ * Z) := by
        have h1 := congrArg eX hZeig.apply_eq_smul
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eX.apply_symm_apply, eX.map_smul]
          at h1
        exact congrArg Subtype.val h1
      let A₁ := Y - star μ • X
      have hA₁ne : A₁ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) <| by
        simpa using Fintype.linearIndependent_iff.mp hK3_li ![-star μ, 1, 0]
          (by simpa [Fin.sum_univ_three, A₁, sub_eq_add_neg, add_comm] using h0) 1
      refine ⟨A₁, K3.sub_mem hY3 (K3.smul_mem _ hX3), Z, hZ3, hA₁ne,
        fun h0 ↦ hZeig.2 (Subtype.ext h0), ?_⟩
      rw [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul, Matrix.smul_mul,
        hYZ, sub_self]
    · obtain ⟨⟨Z, hZ3⟩, hXZ, hZne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      exact ⟨X, hX3, Z, hZ3, hXne, fun h0 ↦ hZne_sub (Subtype.ext h0), congrArg Subtype.val hXZ⟩
  obtain ⟨A₁, hA₁3, A₂, hA₂3, hA₁ne, hA₂ne, hA₁₂⟩ := hex_orth
  have hli12 : LinearIndependent ℂ ![A₁, A₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hval : c 0 • A₁ + c 1 • A₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h1 := congrArg (A₁ᴴ * ·) hval
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA₁₂, smul_zero, add_zero,
      Matrix.mul_zero] at h1
    have hc0 : c 0 = 0 := (smul_eq_zero.mp h1).resolve_right (hGram_ne0 A₁ (hK3_le hA₁3) hA₁ne)
    rw [hc0, zero_smul, zero_add] at hval
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hval).resolve_right hA₂ne
    fin_cases j <;> assumption
  obtain ⟨A₃, hA₃3, hA₃not⟩ :
      ∃ A₃ ∈ K3, A₃ ∉ Submodule.span ℂ ({A₁, A₂} : Set (Matrix (Fin 6) (Fin 3) ℂ)) := by
    by_contra hall; push Not at hall
    have h2 : Module.finrank ℂ
        (Submodule.span ℂ ({A₁, A₂} : Set (Matrix (Fin 6) (Fin 3) ℂ))) = 2 := by
      rw [show ({A₁, A₂} : Set _) = Set.range ![A₁, A₂] by ext x; simp [or_comm],
        finrank_span_eq_card hli12, Fintype.card_fin]
    have := Submodule.finrank_mono (show K3 ≤ _ from hall); omega
  have hli123 : ∀ c₁ c₂ : ℂ, A₃ - c₁ • A₁ - c₂ • A₂ ≠ 0 := fun c₁ c₂ h0 ↦ hA₃not <| by
    have hEq : A₃ = c₁ • A₁ + c₂ • A₂ := by
      have := eq_of_sub_eq_zero h0; rw [sub_eq_iff_eq_add] at this; rw [this, add_comm]
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  let G₁ : Mat3 := A₁ᴴ * A₁
  have hG₁pd : G₁.PosDef := hGram_posDef A₁ (hK3_le hA₁3) hA₁ne
  have hG₁h : G₁.IsHermitian := hG₁pd.1
  let U₁ : Mat3 := hG₁h.eigenvectorUnitary
  have hU₁hU₁ : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hG₁h.eigenvectorUnitary.2
  have hU₁U₁h : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG₁h.eigenvectorUnitary.2
  have hG₁spec : G₁ = U₁ * diagonal (RCLike.ofReal ∘ hG₁h.eigenvalues) * U₁ᴴ := by
    simpa only [U₁, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hG₁h.spectral_theorem
  let R₁ : Mat3 := U₁ * diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ)) * U₁ᴴ
  let S₁ : Mat3 := U₁ * diagonal (fun j ↦ (Real.sqrt (hG₁h.eigenvalues j) : ℂ)) * U₁ᴴ
  have hR₁h : R₁ᴴ = R₁ := by
    simp only [R₁, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hR₁S₁ : R₁ * S₁ = 1 := by
    have hd : diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ)) *
        diagonal (fun j ↦ (Real.sqrt (hG₁h.eigenvalues j) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij
        have hne : (Real.sqrt (hG₁h.eigenvalues i) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (hG₁pd.eigenvalues_pos i)).ne'
        simp [inv_mul_cancel₀ hne]
      · simp [hij]
    calc R₁ * S₁ = U₁ * (diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ)) *
            ((U₁ᴴ * U₁) * diagonal (fun j ↦ (Real.sqrt (hG₁h.eigenvalues j) : ℂ)))) * U₁ᴴ := by
          simp only [R₁, S₁, mul_assoc]
      _ = U₁ * 1 * U₁ᴴ := by rw [hU₁hU₁, one_mul, hd]
      _ = 1 := by rw [mul_one, hU₁U₁h]
  have hS₁R₁ : S₁ * R₁ = 1 := mul_eq_one_comm.mp hR₁S₁
  have hR₁G₁R₁ : R₁ᴴ * G₁ * R₁ = 1 := by
    have hd : diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ)) *
        diagonal (RCLike.ofReal ∘ hG₁h.eigenvalues) *
        diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; have hpos := hG₁pd.eigenvalues_pos i
        have hsq : (Real.sqrt (hG₁h.eigenvalues i) : ℂ) * (Real.sqrt (hG₁h.eigenvalues i) : ℂ) =
            (hG₁h.eigenvalues i : ℂ) := by exact_mod_cast Real.mul_self_sqrt hpos.le
        have hne : (Real.sqrt (hG₁h.eigenvalues i) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        simp only [diagonal_apply_eq, one_apply_eq, Function.comp_apply, Complex.coe_algebraMap]
        rw [← hsq]; field_simp [hne]
      · simp [hij]
    calc R₁ᴴ * G₁ * R₁
        = U₁ * (diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ)) *
            ((U₁ᴴ * U₁) * diagonal (RCLike.ofReal ∘ hG₁h.eigenvalues) * (U₁ᴴ * U₁)) *
            diagonal (fun j ↦ ((Real.sqrt (hG₁h.eigenvalues j))⁻¹ : ℂ))) * U₁ᴴ := by
          rw [hR₁h]; conv_lhs => rw [hG₁spec]
          simp only [R₁, mul_assoc]
      _ = U₁ * 1 * U₁ᴴ := by rw [hU₁hU₁, one_mul, mul_one, hd]
      _ = 1 := by rw [mul_one, hU₁U₁h]
  let B₂ := A₂ * R₁; let G₂ : Mat3 := B₂ᴴ * B₂
  have hG₂pd : G₂.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [IsHermitian, G₂, conjTranspose_mul], fun v hv ↦ ?_⟩
    have hRv : R₁ *ᵥ v ≠ 0 := fun h0 ↦
      hv (by simpa [mulVec_mulVec, hS₁R₁] using congrArg (S₁ *ᵥ ·) h0)
    have h1 := (posDef_iff_dotProduct_mulVec.mp (hGram_posDef A₂ (hK3_le hA₂3) hA₂ne)).2 hRv
    simpa [G₂, B₂, conjTranspose_mul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.mul_assoc] using h1
  have hG₂h : G₂.IsHermitian := hG₂pd.1
  let W₀ : Mat3 := hG₂h.eigenvectorUnitary
  have hW₀hW₀ : W₀ᴴ * W₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hG₂h.eigenvectorUnitary.2
  have hW₀W₀h : W₀ * W₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG₂h.eigenvectorUnitary.2
  let p : Fin 3 → ℝ := fun j ↦ Real.sqrt (hG₂h.eigenvalues j)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ Real.sqrt_pos.mpr (hG₂pd.eigenvalues_pos j)
  let P : Mat3 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat3 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Mat3 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  have hPinvP : Pinv * P = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (by exact_mod_cast (hp_pos i).ne' : (p i : ℂ) ≠ 0)]
    · simp [hij]
  have hP2_eq : P * P = P2 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [P2, sq]
    · simp [hij, P2]
  let M : Mat3 := R₁ * W₀; let Minv : Mat3 := W₀ᴴ * S₁
  have hMinvM : Minv * M = 1 := by
    simp only [Minv, M, mul_assoc, ← mul_assoc S₁ R₁, hS₁R₁, one_mul, hW₀hW₀]
  have hMMinv : M * Minv = 1 := by
    simp only [Minv, M, mul_assoc, ← mul_assoc W₀ W₀ᴴ, hW₀W₀h, one_mul, hR₁S₁]
  let C₁ := A₁ * M; let C₂ := A₂ * M; let C₃ := A₃ * M
  have hC₁₁ : C₁ᴴ * C₁ = 1 := by
    calc C₁ᴴ * C₁ = W₀ᴴ * (R₁ᴴ * G₁ * R₁) * W₀ := by
          simp only [C₁, M, G₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR₁G₁R₁, mul_one, hW₀hW₀]
  have hC₁₂ : C₁ᴴ * C₂ = 0 := by
    calc C₁ᴴ * C₂ = Mᴴ * (A₁ᴴ * A₂) * M := by
          simp only [C₁, C₂, conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hA₁₂, mul_zero, zero_mul]
  have hC₂₂ : C₂ᴴ * C₂ = P2 := by
    have hs : G₂ = W₀ * diagonal (RCLike.ofReal ∘ hG₂h.eigenvalues) * W₀ᴴ := by
      simpa only [W₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hG₂h.spectral_theorem
    calc C₂ᴴ * C₂ = W₀ᴴ * G₂ * W₀ := by
          simp only [C₂, M, G₂, B₂, conjTranspose_mul, Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hG₂h.eigenvalues) := by
            conv_lhs => rw [hs]
            simp only [mul_assoc, ← mul_assoc W₀ᴴ W₀, hW₀hW₀, one_mul, mul_one]
      _ = P2 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp only [diagonal_apply_eq, Function.comp_apply, Complex.coe_algebraMap,
                P2, p]
              exact_mod_cast (Real.sq_sqrt (hG₂pd.eigenvalues_pos i).le).symm
            · simp [hij, P2]
  have hPinv_h : Pinvᴴ = Pinv := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Pinv]
    · simp [Pinv, hij, Ne.symm hij]
  let Ublk : Mat6 := Matrix.of fun i j ↦
    if hj : j.1 < 3 then C₁ i ⟨j.1, hj⟩ else (C₂ * Pinv) i ⟨j.1 - 3, by omega⟩
  have hUblk_hUblk : Ublkᴴ * Ublk = 1 := by
    have hC21 : C₂ᴴ * C₁ = 0 := by simpa [conjTranspose_mul] using congrArg conjTranspose hC₁₂
    have hC2P_sq : (C₂ * Pinv)ᴴ * (C₂ * Pinv) = 1 := by
      calc (C₂ * Pinv)ᴴ * (C₂ * Pinv) = Pinvᴴ * (C₂ᴴ * C₂) * Pinv := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (Pinv * P) * (P * Pinv) := by rw [hPinv_h, hC₂₂, ← hP2_eq]; simp only [mul_assoc]
        _ = 1 := by rw [hPinvP, one_mul, mul_eq_one_comm.mp hPinvP]
    ext a b
    by_cases ha : a.1 < 3 <;> by_cases hb : b.1 < 3
    · have h := congrFun (congrFun hC₁₁ ⟨a.1, ha⟩) ⟨b.1, hb⟩
      rw [show (1 : Mat6) a b = (1 : Mat3) ⟨a.1, ha⟩ ⟨b.1, hb⟩ by
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, show (⟨a.1, ha⟩ : Fin 3) ≠ ⟨b.1, hb⟩ from fun h0 ↦
            hab (Fin.ext (by simpa using congrArg Fin.val h0))]]
      simpa [Ublk, mul_apply, conjTranspose_apply, ha, hb] using h
    · have h := congrFun (congrFun (show C₁ᴴ * (C₂ * Pinv) = 0 by
        rw [← Matrix.mul_assoc, hC₁₂, zero_mul]) ⟨a.1, ha⟩) ⟨b.1 - 3, by omega⟩
      have hab : a ≠ b := fun h0 ↦ hb (h0 ▸ ha)
      rw [one_apply_ne hab]
      simpa [Ublk, mul_apply, conjTranspose_apply, ha, hb] using h
    · have h := congrFun (congrFun (show (C₂ * Pinv)ᴴ * C₁ = 0 by
        rw [conjTranspose_mul, Matrix.mul_assoc, hC21, mul_zero]) ⟨a.1 - 3, by omega⟩) ⟨b.1, hb⟩
      have hab : a ≠ b := fun h0 ↦ ha (h0.symm ▸ hb)
      rw [one_apply_ne hab]
      simpa only [Ublk, mul_apply, conjTranspose_apply, of_apply, ha, hb, ↓reduceDIte,
        Matrix.zero_apply] using h
    · have h := congrFun (congrFun hC2P_sq ⟨a.1 - 3, by omega⟩) ⟨b.1 - 3, by omega⟩
      rw [show (1 : Mat6) a b = (1 : Mat3) ⟨a.1 - 3, by omega⟩ ⟨b.1 - 3, by omega⟩ by
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, show (⟨a.1 - 3, by omega⟩ : Fin 3) ≠ ⟨b.1 - 3, by omega⟩ from fun h0 ↦
            hab (Fin.ext (by have := congrArg Fin.val h0; dsimp only at this; omega))]]
      simpa only [Ublk, mul_apply, conjTranspose_apply, of_apply, ha, hb, ↓reduceDIte] using h
  have hUblk_Ublkh : Ublk * Ublkᴴ = 1 := mul_eq_one_comm.mp hUblk_hUblk
  let U : Mat3 := C₁ᴴ * C₃; let V : Mat3 := Pinv * (C₂ᴴ * C₃)
  have hC₃₃ : C₃ᴴ * C₃ = Uᴴ * U + Vᴴ * V := by
    have hpart : Ublk * Ublkᴴ = C₁ * C₁ᴴ + (C₂ * Pinv) * (C₂ * Pinv)ᴴ := by
      ext i j; simp only [mul_apply, Matrix.add_apply, Ublk, conjTranspose_apply,
        Fin.sum_univ_six, Fin.sum_univ_three]
      norm_num; ring
    calc C₃ᴴ * C₃ = C₃ᴴ * (Ublk * Ublkᴴ) * C₃ := by rw [hUblk_Ublkh, Matrix.mul_one]
      _ = C₃ᴴ * C₁ * (C₁ᴴ * C₃) + C₃ᴴ * (C₂ * Pinv) * ((C₂ * Pinv)ᴴ * C₃) := by
            rw [hpart, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * U + Vᴴ * V := by
            simp only [U, V, conjTranspose_mul, conjTranspose_conjTranspose, hPinv_h,
              Matrix.mul_assoc]
  have hno_UV : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, U *ᵥ v = μ • v) ∧ (∃ ν : ℂ, (Pinv * V) *ᵥ v = ν • v)) :=
    fun v hv ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ ↦ by
      let y : Fin 6 → ℂ := (C₃ - μ • C₁ - ν • C₂) *ᵥ v
      have hy1 : C₁ᴴ *ᵥ y = 0 := by
        simp only [y, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_mulVec, hC₁₁,
          hC₁₂, zero_mulVec, smul_zero, sub_zero, one_mulVec]
        exact sub_eq_zero.mpr hμ
      have hy2 : (C₂ * Pinv)ᴴ *ᵥ y = 0 := by
        have hC21 : C₂ᴴ * C₁ = 0 := by simpa [conjTranspose_mul] using congrArg conjTranspose hC₁₂
        have hPVv : V *ᵥ v = ν • (P *ᵥ v) := by
          simpa [mulVec_mulVec, ← mul_assoc, mul_eq_one_comm.mp hPinvP, mulVec_smul] using
            congrArg (P *ᵥ ·) hν
        have h1 : (C₂ * Pinv)ᴴ * C₃ = V := by
          simp only [V, conjTranspose_mul, hPinv_h, Matrix.mul_assoc]
        have h2 : (C₂ * Pinv)ᴴ * C₁ = 0 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, hC21, mul_zero]
        have h3 : (C₂ * Pinv)ᴴ * C₂ = P := by
          rw [conjTranspose_mul, hPinv_h, Matrix.mul_assoc, hC₂₂, ← hP2_eq, ← mul_assoc,
            hPinvP, one_mul]
        simp only [y, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_mulVec, h1, h2, h3,
          zero_mulVec, smul_zero, sub_zero]
        exact sub_eq_zero.mpr hPVv
      have hUhy : Ublkᴴ *ᵥ y = 0 := by
        ext a; by_cases ha : a.1 < 3
        · simpa [Ublk, mulVec, dotProduct, conjTranspose_apply, ha] using congrFun hy1 ⟨a.1, ha⟩
        · simpa [Ublk, mulVec, dotProduct, conjTranspose_apply, ha] using
            congrFun hy2 ⟨a.1 - 3, by omega⟩
      have hy0 : y = 0 := by simpa [mulVec_mulVec, hUblk_Ublkh] using congrArg (Ublk *ᵥ ·) hUhy
      have hMv : M *ᵥ v ≠ 0 := fun h0 ↦ hv (by
        simpa [mulVec_mulVec, hMinvM] using congrArg (Minv *ᵥ ·) h0)
      have hcomb_v : (A₃ - μ • A₁ - ν • A₂) *ᵥ (M *ᵥ v) = 0 := by
        rw [mulVec_mulVec, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
        exact hy0
      exact hMv (hinj_A _ (hK3_le (K3.sub_mem (K3.sub_mem hA₃3 (K3.smul_mem _ hA₁3))
        (K3.smul_mem _ hA₂3))) (hli123 μ ν) (by rw [mulVecLin_apply, hcomb_v, map_zero]))
  let eM : Mat3 ≃ₗ[ℂ] Mat3 :=
    { toFun := fun X ↦ Mᴴ * X * M
      invFun := fun X ↦ Minvᴴ * X * Minv
      left_inv := fun X ↦ by
        calc Minvᴴ * (Mᴴ * X * M) * Minv = (M * Minv)ᴴ * X * (M * Minv) := by
              simp only [conjTranspose_mul, mul_assoc]
          _ = X := by rw [hMMinv, conjTranspose_one, one_mul, mul_one]
      right_inv := fun X ↦ by
        calc Mᴴ * (Minvᴴ * X * Minv) * M = (Minv * M)ᴴ * X * (Minv * M) := by
              simp only [conjTranspose_mul, mul_assoc]
          _ = X := by rw [hMinvM, conjTranspose_one, one_mul, mul_one]
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp }
  let T' : Submodule ℂ Mat3 := T.map eM.toLinearMap
  have hT'3 : Module.finrank ℂ T' ≤ 3 := by rwa [LinearEquiv.finrank_map_eq]
  have hT'adj : ∀ X ∈ T', Xᴴ ∈ T' := by
    rintro _ ⟨X, hX, rfl⟩; exact ⟨Xᴴ, hTadj X hX, by simp [eM, conjTranspose_mul, mul_assoc]⟩
  have hmemT' : ∀ {A B : Matrix (Fin 6) (Fin 3) ℂ}, A ∈ Ksub → B ∈ Ksub →
      (A * M)ᴴ * (B * M) ∈ T' := fun {A B} hA hB ↦
    ⟨Aᴴ * B, Submodule.subset_span ⟨A, hA, B, hB, rfl⟩,
      by simp [eM, conjTranspose_mul, Matrix.mul_assoc]⟩
  have hI_T' : (1 : Mat3) ∈ T' := hC₁₁ ▸ hmemT' (hK3_le hA₁3) (hK3_le hA₁3)
  have hP2_T' : P2 ∈ T' := hC₂₂ ▸ hmemT' (hK3_le hA₂3) (hK3_le hA₂3)
  have hU_T' : U ∈ T' := hmemT' (hK3_le hA₁3) (hK3_le hA₃3)
  have hPV_T' : P * V ∈ T' := by
    rw [show P * V = C₂ᴴ * C₃ by simp only [V, ← mul_assoc, mul_eq_one_comm.mp hPinvP, one_mul]]
    exact hmemT' (hK3_le hA₂3) (hK3_le hA₃3)
  have hquad_T' : Uᴴ * U + Vᴴ * V ∈ T' := hC₃₃ ▸ hmemT' (hK3_le hA₃3) (hK3_le hA₃3)
  by_cases hnon : ∃ i j : Fin 3, p i ≠ p j
  · obtain ⟨v, hv, hUv, hVv⟩ := exists_common_eigenvector_of_nonscalar_gramSpan_le_three
      hT'3 hT'adj hp_pos hnon hI_T' hP2_T' hU_T' hPV_T' hquad_T'
    exact hno_UV v hv ⟨hUv, hVv⟩
  · push Not at hnon
    have hP_smul : P = (p 0 : ℂ) • (1 : Mat3) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [P, hnon i 0]
      · simp [P, hij]
    have hPinv_smul : Pinv = ((p 0)⁻¹ : ℂ) • (1 : Mat3) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Pinv, hnon i 0]
      · simp [Pinv, hij]
    have hp0ne : (p 0 : ℂ) ≠ 0 := by exact_mod_cast (hp_pos 0).ne'
    have hV_T' : V ∈ T' := by
      rw [hP_smul, Matrix.smul_mul, one_mul] at hPV_T'
      have hsm := T'.smul_mem ((p 0 : ℂ)⁻¹) hPV_T'
      rwa [smul_smul, inv_mul_cancel₀ hp0ne, one_smul] at hsm
    obtain ⟨v, hv, hUv, ⟨ν, hVv⟩⟩ :=
      exists_common_eigenvector_of_scalar_gramSpan_le_three hT'3 hT'adj hI_T' hU_T' hV_T' hquad_T'
    exact hno_UV v hv ⟨hUv, ⟨((p 0)⁻¹ : ℂ) * ν, by
      rw [hPinv_smul, Matrix.smul_mul, one_mul, smul_mulVec, hVv, smul_smul]⟩⟩

/-! ### Sharp \(D = 6\) projection-compression ceiling and general-\(D\) full-span lemma -/

/-- **Sharp \(D = 6\) projection-compression ceiling (without trace preservation).**
For a rank-\(3\) orthogonal projection \(P \in M_6(\mathbb{C})\) with complement \(Q = 1 - P\), if
every nonzero matrix in \(K_P = \{A \in S_1(K) : A P = 0\}\) has rank \(3\) and
\(\dim_{\mathbb{C}} K_P \ge 3\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 5\). -/
theorem finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel {ι : Type*}
    (K : ι → Mat6)
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ 5 := by
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  set KP : Submodule ℂ Mat6 := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  let bQ := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin) hQ3
  let V : Matrix (Fin 6) (Fin 3) ℂ := basisColMatrix bQ
  let rV : Mat6 →ₗ[ℂ] Matrix (Fin 6) (Fin 3) ℂ :=
    { toFun := fun A ↦ A * V, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hrV_inj : Function.Injective (rV.domRestrict KP) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦ Subtype.ext <|
      eq_zero_of_mul_basisColMatrix_eq_zero
        (by simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]) bQ h0
  set Krect : Submodule ℂ (Matrix (Fin 6) (Fin 3) ℂ) := KP.map rV
  have hKrect_dim : 3 ≤ Module.finrank ℂ Krect := by
    have : Module.finrank ℂ Krect = Module.finrank ℂ KP := by
      rw [show Krect = LinearMap.range (rV.domRestrict KP) by ext M; simp [Krect],
        LinearMap.finrank_range_of_inj hrV_inj]
    omega
  have hKrect_rank : ∀ M ∈ Krect, M ≠ 0 → M.rank = 3 := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [rV, h0])
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2 (hKPrank A hA.1 hA.2 hAne) bQ
  have hgram4 := four_le_finrank_gramSpan_of_eq_six_three hKrect_dim hKrect_rank
  set S_Q : Submodule ℂ Mat6 := confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)
  have hgram_le : Submodule.span ℂ {X : Mat3 | ∃ A ∈ Krect, ∃ B ∈ Krect, X = Aᴴ * B} ≤
      S_Q.map (rectTwoSidedMul Vᴴ V) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]
    have hBQ : B * Q = B := by simp [Q, Matrix.mul_sub, show B * P = 0 from hB.2]
    have hQAh : Q * Aᴴ = Aᴴ := by simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hAQ
    refine ⟨Aᴴ * B, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hB.1, Aᴴ * B, by
      change Q * (Aᴴ * B) * Q = Aᴴ * B; rw [← mul_assoc, hQAh, mul_assoc, hBQ]⟩, ?_⟩
    change Vᴴ * (Aᴴ * B) * V = (A * V)ᴴ * (B * V); simp [conjTranspose_mul, Matrix.mul_assoc]
  have hSQ4 : 4 ≤ Module.finrank ℂ S_Q :=
    hgram4.trans ((Submodule.finrank_mono hgram_le).trans (Submodule.finrank_map_le _ _))
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  have hsum := finrank_map_add_finrank_inf_range_eq W Q Q; dsimp only at hsum
  have horthW : (Matrix.traceBilinForm (Fin 6)).orthogonal W = confusabilitySpan K :=
    LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
      (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, trace_mul_comm]; exact h)
      (confusabilitySpan K)
  rw [hQh, horthW, mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q, hQ3] at hsum
  change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + Module.finrank ℂ S_Q = 3 * 3 at hsum
  omega

/-- **General-\(D\) full-span compression lemma (without trace preservation).**
For an orthogonal projection \(P \in M_D(\mathbb{C})\) with complement \(Q = 1 - P\) and right
kernel \(K_P = \{A \in S_1(K) : A P = 0\}\), if every nonzero \(A \in K_P\) has rank
\(\operatorname{rank}(Q)\) and
\(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}
\{A v : A \in K_P,\, v \in \operatorname{ran}(Q)\} < 2 \dim_{\mathbb{C}} K_P\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le (\operatorname{rank}(Q) - 1)_+^2\). -/
theorem finrank_range_projCompress_le_of_span_lt_two_mul {D : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    {P : Matrix (Fin D) (Fin D) ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hspan : Module.finrank ℂ (Submodule.span ℂ {w : Fin D → ℂ |
        ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
          Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)),
        ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}) <
      2 * Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ ((1 - P).rank - 1) ^ 2 := by
  set Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  set KP : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  set E : Submodule ℂ (Fin D → ℂ) :=
    Submodule.span ℂ {w : Fin D → ℂ | ∃ A ∈ KP, ∃ v ∈ LinearMap.range Q.mulVecLin, w = A *ᵥ v}
  rw [sq]
  refine finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := Q) (t := 1)
    (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, rfl⟩) ?_
  rintro _ ⟨Z, hZ, rfl⟩ hne
  change Q * Z * Q ≠ 0 at hne; change 1 < (Q * Z * Q).rank; by_contra hle
  have hpos := one_le_rank_of_ne_zero hne
  obtain ⟨a, w, ha, hw, hQeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (Q * Z * Q) (by omega)
  let b : Fin D → ℂ := star w
  have hb : b ≠ 0 := fun h0 ↦ hw (by simpa [b] using congrArg star h0)
  have hQeq' : Q * Z * Q = vecMulVec a (star b) := by rw [hQeq, star_star]
  have haQ : Q *ᵥ a = a := by
    have h1 : Q * vecMulVec a (star b) = vecMulVec a (star b) := by
      rw [← hQeq', ← mul_assoc, ← mul_assoc, hQidem]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb; funext i
    have hent := congrFun (congrFun h1 i) j₀
    rw [mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
    exact mul_right_cancel₀ (star_ne_zero.mpr hj₀) hent
  have hbQ : Q *ᵥ b = b := by
    have h1 : Q * vecMulVec b (star a) = vecMulVec b (star a) := by
      have hconj := congrArg conjTranspose (show vecMulVec a (star b) * Q = vecMulVec a (star b) by
        rw [← hQeq', mul_assoc (Q * Z), hQidem])
      have hv : (vecMulVec a (star b))ᴴ = vecMulVec b (star a) := by
        ext i j; simp [vecMulVec_apply, mul_comm]
      simpa only [conjTranspose_mul, hQh, hv] using hconj
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha; funext i
    have hent := congrFun (congrFun h1 i) j₀
    rw [mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
    exact mul_right_cancel₀ (star_ne_zero.mpr hj₀) hent
  have hKP_orth : ∀ A₁ ∈ KP, ∀ A₂ ∈ KP, dotProduct (star (A₁ *ᵥ b)) (A₂ *ᵥ a) = 0 :=
    fun A₁ hA₁ A₂ hA₂ ↦ by
      have hA₁Q : A₁ * Q = A₁ := by simp [Q, Matrix.mul_sub, show A₁ * P = 0 from hA₁.2]
      have hA₂Q : A₂ * Q = A₂ := by simp [Q, Matrix.mul_sub, show A₂ * P = 0 from hA₂.2]
      have hQA₁h : Q * A₁ᴴ = A₁ᴴ := by
        simpa [conjTranspose_mul, hQh] using congrArg conjTranspose hA₁Q
      have htr0 : (A₁ᴴ * A₂ * Z).trace = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ
        (A₁ᴴ * A₂) (conjTranspose_mul_mem_confusabilitySpan K hA₁.1 hA₂.1)
      have hcyc : (A₁ᴴ * A₂ * Z).trace = (A₁ᴴ * A₂ * (Q * Z * Q)).trace := by
        calc (A₁ᴴ * A₂ * Z).trace = ((Q * A₁ᴴ) * (A₂ * Q) * Z).trace := by rw [hQA₁h, hA₂Q]
          _ = (A₁ᴴ * A₂ * (Q * Z * Q)).trace := by
                rw [mul_assoc Q, mul_assoc Q, trace_mul_comm Q]; simp only [mul_assoc]
      rw [hcyc, hQeq', trace_mul_comm, trace_vecMulVec_mul, ← mulVec_mulVec, dotProduct_mulVec,
        ← star_mulVec] at htr0
      exact htr0
  let Φa : KP →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun A ↦ A.1 *ᵥ a, map_add' := fun _ _ ↦ add_mulVec _ _ _,
      map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }
  let Φb : KP →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun A ↦ A.1 *ᵥ b, map_add' := fun _ _ ↦ add_mulVec _ _ _,
      map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }
  have hinj_v : ∀ v : Fin D → ℂ, Q *ᵥ v = v → v ≠ 0 → ∀ A ∈ KP, A *ᵥ v = 0 → A = 0 :=
    fun v hvQ hvne A hA hAv ↦ by
      by_contra hAne
      exact hvne (inj_on_range_of_mul_proj_zero_rank hA.2 (hKPrank A hA.1 hA.2 hAne) v
        ⟨v, hvQ⟩ hAv)
  have hΦa_inj : Function.Injective Φa := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦
    Subtype.ext (hinj_v a haQ ha A hA h0)
  have hΦb_inj : Function.Injective Φb := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦
    Subtype.ext (hinj_v b hbQ hb A hA h0)
  have hdisj : (LinearMap.range Φa ⊓ LinearMap.range Φb : Submodule ℂ (Fin D → ℂ)) = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨⟨⟨A₂, hA₂⟩, h2⟩, ⟨⟨A₁, hA₁⟩, h1⟩⟩
    rw [Submodule.mem_bot]
    exact eq_zero_of_dotProduct_star_self_zero <| calc
      dotProduct (star v) v = dotProduct (star (Φb ⟨A₁, hA₁⟩)) (Φa ⟨A₂, hA₂⟩) := by rw [h1, h2]
      _ = 0 := hKP_orth A₁ hA₁ A₂ hA₂
  have hsup_le : (LinearMap.range Φa ⊔ LinearMap.range Φb : Submodule ℂ (Fin D → ℂ)) ≤ E :=
    sup_le (by rintro _ ⟨⟨A, hA⟩, rfl⟩; exact Submodule.subset_span ⟨A, hA, a, ⟨a, haQ⟩, rfl⟩)
      (by rintro _ ⟨⟨A, hA⟩, rfl⟩; exact Submodule.subset_span ⟨A, hA, b, ⟨b, hbQ⟩, rfl⟩)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Φa) (LinearMap.range Φb)
  rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hΦa_inj,
    LinearMap.finrank_range_of_inj hΦb_inj] at hgr
  have hmono := Submodule.finrank_mono hsup_le; omega

/-- **Full-span forcing at \(D = 6\) (without trace preservation).** For a rank-\(3\) orthogonal
projection \(P \in M_6(\mathbb{C})\) with complement \(Q = 1 - P\) and right kernel
\(K_P = \{A \in S_1(K) : A P = 0\}\), if every nonzero \(A \in K_P\) has rank \(3\),
\(\dim_{\mathbb{C}} K_P \ge 3\), and \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \ge 5\), then
\(K_P \cdot \operatorname{ran}(Q) = \mathbb{C}^6\). -/
theorem span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress {ι : Type*}
    (K : ι → Mat6)
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6))
    (hQ5 : 5 ≤ Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P)))) :
    Submodule.span ℂ {w : Fin 6 → ℂ |
      ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6),
      ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤ := by
  set E := Submodule.span ℂ {w : Fin 6 → ℂ |
    ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6),
    ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Module.finrank_pi, Fintype.card_fin]
  have hle : Module.finrank ℂ E ≤ 6 := by
    have := Submodule.finrank_le E; rwa [Module.finrank_pi, Fintype.card_fin] at this
  by_contra hne
  have hlt : Module.finrank ℂ E <
      2 * Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ Mat6) := by omega
  have hq4 := finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem hKPrank hlt
  rw [rank_one_sub_idem hPidem, hP3] at hq4; omega

end Kraus

end
