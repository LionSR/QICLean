/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGrassmannSlice
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression

/-!
# Dual compression filtration, complete \(D = 6\) rank-\(\le 2\) closure, and TP gauge equivalence

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file develops **Engine B**
(full-rank confusability obstructions and the inverted compression filtration) and **Engine E**
(gauge equivalence to trace preservation), and proves the unconditional \(D = 6\) rank-\(\le 2\)
all-shot and regularized zero-error closure:

1. **Full-rank confusability obstructions:** whenever a minimal \((k + 1)\)-shot slice
   \(X, Y \in M_{D \times N}(\mathbb{C})\) has full rank \(\operatorname{rank}(X) =
   \operatorname{rank}(Y) = D\), every nonzero matrix in \(S(K)\) has rank at least \(2\);
   for a full-rank two-shot orthogonal pair \(X, Y \in M_D(\mathbb{C})\), every nonzero matrix
   in \(S(K)\) has rank at least \(3\).
2. **Inverted compression filtration (master inequality):** whenever every nonzero
   \(A \in S(K)\) has \(\operatorname{rank}(A) > s\), and \(P\) is the orthogonal projection
   onto \(\ker B\) with \(Q = 1 - P\), two-sided rank-nullity on \(W = S(K)^\perp\) gives
   \(\dim_{\mathbb{C}}(Q W Q) + (\operatorname{rank}(B) - s)_+^2 \ge \operatorname{rank}(B)^2\)
   and therefore
   \(\dim_{\mathbb{C}} W + \operatorname{rank}(B)^2 \le
   2 \dim_{\mathbb{C}}(B W) + \dim_{\mathbb{C}} W_P + (\operatorname{rank}(B) - s)_+^2\).
3. **Complete \(D = 6\) rank-\(\le 2\) Kraus closure (all \(r\), without trace preservation):**
   combining the codimension-\(10\) closure and codimension-\(11\) \((6, 6)\) forcing from
   `ConfusabilityGrassmannSlice.lean` with the inverted compression filtration at \(b = 2, s = 1\)
   forces \(\dim_{\mathbb{C}} W \le 10 < 11\), closing all-shot and regularized zero-error
   capacity at \(D = 6\) whenever \(S_1(K)\) contains a nonzero matrix of rank at most \(2\).
4. **Gauge equivalence to trace preservation:** for any positivity-improving finite Kraus family
   \(K\), the Gram operator \(G = \sum_i K_i^\dagger K_i\) is positive definite, and rescaling
   \(\tilde{K}_i = K_i G^{-1/2}\) yields a trace-preserving, positivity-improving family with
   identical Kraus rank, confusability-span dimension, complement dimension, and \(k\)-shot
   zero-error transmission for every \(k \in \mathbb{N}\).

**Scope restriction (general dimension \(D \ge 6\)):** this module closes \(D = 6\) completely
whenever \(S_1(K^{[n]})\) contains a nonzero matrix of rank at most \(2\) and establishes that
the trace-preservation hypothesis carries no obstruction for positivity-improving zero-error
capacity; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.one_lt_rank_of_mem_confusabilitySpan_of_fullRank_slice`,
  `Kraus.three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot`,
  `Kraus.finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt`.
* `Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two` (and `_pow`).
* `Kraus.exists_isTracePreserving_same_zeroError_of_isPositivityImproving`.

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

private lemma traceBilinForm_isRefl_dc : (Matrix.traceBilinForm (Fin D)).IsRefl := fun _ _ h ↦ by
  rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact h

private lemma one_le_rank_of_ne_zero_dc {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_dc : (1 : Mat).rank = D := by
  rw [Matrix.rank_one, Fintype.card_fin]

private lemma finrank_orth_add_confSpan_dc {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma conjTranspose_mem_orth_confSpan_dc {ι : Type*} (K : ι → Mat)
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

private lemma finrank_eq_of_conjTranspose_iff_dc {U V : Submodule ℂ Mat}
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

private lemma exists_right_inv_of_rank_eq_dc {N : ℕ} {X : Matrix (Fin D) (Fin N) ℂ}
    (hXD : X.rank = D) : ∃ R : Matrix (Fin N) (Fin D) ℂ, X * R = 1 := by
  have htop : LinearMap.range X.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin]; exact hXD)
  obtain ⟨Rlm, hRlm⟩ := X.mulVecLin.exists_rightInverse_of_surjective htop
  refine ⟨Matrix.of fun a b ↦ Rlm (Pi.single b (1 : ℂ)) a, ?_⟩
  ext i j
  have hvec := congrFun (congrArg (fun f ↦ f (Pi.single j (1 : ℂ))) hRlm) i
  have hlhs : (X * Matrix.of fun a b ↦ Rlm (Pi.single b (1 : ℂ)) a) i j =
      (X *ᵥ Rlm (Pi.single j (1 : ℂ))) i := rfl
  have hrhs : (1 : Mat) i j = (Pi.single j (1 : ℂ) : Fin D → ℂ) i := by
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [hlhs, hrhs]; exact hvec

private lemma rank_conjTranspose_mul_mul_eq_of_rank_eq_dc {N : ℕ}
    {X Y : Matrix (Fin D) (Fin N) ℂ} (hXD : X.rank = D) (hYD : Y.rank = D) (A : Mat) :
    (Yᴴ * A * X).rank = A.rank ∧ (Yᴴ * A * X = 0 ↔ A = 0) := by
  obtain ⟨R, hXR⟩ := exists_right_inv_of_rank_eq_dc hXD
  obtain ⟨S, hYS⟩ := exists_right_inv_of_rank_eq_dc hYD
  have hShYh : Sᴴ * Yᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hYS
  have hrec : Sᴴ * (Yᴴ * A * X) * R = A := by
    calc Sᴴ * (Yᴴ * A * X) * R
        = (Sᴴ * Yᴴ) * A * (X * R) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hShYh, hXR, Matrix.one_mul, Matrix.mul_one]
  have hle₁ : (Yᴴ * A * X).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left (Yᴴ * A) X).trans (Matrix.rank_mul_le_right Yᴴ A)
  have hle₂ : A.rank ≤ (Yᴴ * A * X).rank := by
    calc A.rank = (Sᴴ * (Yᴴ * A * X) * R).rank := congrArg Matrix.rank hrec.symm
      _ ≤ (Sᴴ * (Yᴴ * A * X)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Yᴴ * A * X).rank := Matrix.rank_mul_le_right _ _
  refine ⟨le_antisymm hle₁ hle₂, ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩⟩
  rw [← hrec, h0, Matrix.mul_zero, Matrix.zero_mul]

private lemma rank_one_sub_idem_dc {P : Mat} (hPidem : P * P = P) :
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
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hrange]; omega

/-! ### Engine B: Full-rank confusability obstructions and inverted compression filtration -/

/-- **Full-rank multi-shot slice obstruction on \(S(K)\).** If rectangular matrices
\(X, Y \in M_{D \times N}(\mathbb{C})\) have full rank \(D\) and satisfy
\(\operatorname{rank}(Y^\dagger A X) > 1\) whenever \(A \in S(K)\) has \(Y^\dagger A X \neq 0\),
then every nonzero \(A \in S(K)\) has rank at least two. -/
theorem one_lt_rank_of_mem_confusabilitySpan_of_fullRank_slice {ι : Type*} (K : ι → Mat)
    {N : ℕ} {X Y : Matrix (Fin D) (Fin N) ℂ} (hXD : X.rank = D) (hYD : Y.rank = D)
    (hno1 : ∀ A ∈ confusabilitySpan K, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank)
    {A : Mat} (hA : A ∈ confusabilitySpan K) (hAne : A ≠ 0) :
    1 < A.rank := by
  obtain ⟨hrank, hiff⟩ := rank_conjTranspose_mul_mul_eq_of_rank_eq_dc hXD hYD A
  rw [← hrank]
  exact hno1 A hA (fun h0 ↦ hAne (hiff.mp h0))

/-- **Full-rank two-shot obstruction on \(S(K)\) (without trace preservation).** If \(E_K\) is
positivity-improving and invertible \(X, Y \in M_D(\mathbb{C})\) form a two-shot orthogonal pair,
then every nonzero \(A \in S(K)\) has rank at least three. -/
theorem three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat} (hXD : X.rank = D) (hYD : Y.rank = D)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0)
    {A : Mat} (hA : A ∈ confusabilitySpan K) (hAne : A ≠ 0) :
    3 ≤ A.rank := by
  obtain ⟨hrank, hiff⟩ := rank_conjTranspose_mul_mul_eq_of_rank_eq_dc hXD hYD A
  have hne : (Yᴴ * A * X)ᵀ ≠ 0 := fun h0 ↦ hAne (hiff.mp (by
    rw [← Matrix.transpose_transpose (Yᴴ * A * X), h0, Matrix.transpose_zero]))
  have horthT : ∀ B ∈ confusabilitySpan K, (B * (Yᴴ * A * X)ᵀ).trace = 0 := fun B hB ↦ by
    have ht : (B * (Yᴴ * A * X)ᵀ).trace = (Yᴴ * A * X * Bᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [ht]; exact horth A hA B hB
  have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne horthT
  rw [Matrix.rank_transpose, hrank] at h3
  exact h3

/-- **Dual compression lower bound on \(Q W Q\).** If every nonzero matrix in \(S(K)\) has rank
strictly exceeding \(s\) and \(Q \in M_D(\mathbb{C})\) is Hermitian, then
\(\operatorname{rank}(Q)^2 \le \dim_{\mathbb{C}}(Q W Q) + (\operatorname{rank}(Q) - s)_+^2\),
where \(W = S(K)^\perp\). -/
theorem finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt {ι : Type*} (K : ι → Mat)
    {s : ℕ} (hS : ∀ A ∈ confusabilitySpan K, A ≠ 0 → s < A.rank)
    {Q : Mat} (hQh : Qᴴ = Q) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    Q.rank ^ 2 ≤
      Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - s) ^ 2 := by
  intro W
  have hsum := finrank_map_add_finrank_inf_range_eq W Q Q
  dsimp only at hsum
  have horthW : (Matrix.traceBilinForm (Fin D)).orthogonal W = confusabilitySpan K :=
    LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
      traceBilinForm_isRefl_dc (confusabilitySpan K)
  have hmul_eq : (LinearMap.mulLeft ℂ Q).comp (LinearMap.mulRight ℂ Q) =
      rectTwoSidedMul Q Q := mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q
  rw [hQh, horthW, hmul_eq] at hsum
  have hle : Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q) : Submodule ℂ Mat) ≤
      (Q.rank - s) ^ 2 := by
    rw [sq]
    exact finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := Q) (t := s)
      inf_le_right fun A hA hne ↦ hS A hA.1 hne
  rw [sq]; omega

/-- **Master inverted compression filtration inequality.** If every nonzero matrix in \(S(K)\) has
rank strictly exceeding \(s\) and \(P \in M_D(\mathbb{C})\) is the orthogonal projection onto
\(\ker B\), then
\(\dim_{\mathbb{C}} W + \operatorname{rank}(B)^2 \le
2 \dim_{\mathbb{C}}(B W) + \dim_{\mathbb{C}} W_P + (\operatorname{rank}(B) - s)_+^2\),
where \(W = S(K)^\perp\). -/
theorem finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt {ι : Type*}
    (K : ι → Mat) {s : ℕ} (hS : ∀ A ∈ confusabilitySpan K, A ≠ 0 → s < A.rank)
    {B P : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) :
    let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
    Module.finrank ℂ W + B.rank ^ 2 ≤
      2 * Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) +
        Module.finrank ℂ (projSupportedSubmodule W P) + (B.rank - s) ^ 2 := by
  intro W
  set Q : Mat := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQrank : Q.rank = B.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hPrank : P.rank = Module.finrank ℂ (LinearMap.ker B.mulVecLin) := by
      rw [← Matrix.finrank_range_mulVecLin, hPrange]
    have h1 := rank_one_sub_idem_dc hPidem
    rw [Matrix.finrank_range_mulVecLin] at hrn
    change Q.rank = D - P.rank at h1; omega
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
  let fB : W →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict W
  have hrnB := LinearMap.finrank_range_add_finrank_ker fB
  have hranB : LinearMap.range fB = W.map (LinearMap.mulLeft ℂ B) := by ext M; simp [fB]
  let KB : Submodule ℂ Mat := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  have hkerB : (LinearMap.ker fB).map W.subtype = KB := by
    ext Z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, fB, LinearMap.mulLeft_apply, KB, Submodule.mem_inf]
    exact ⟨by rintro ⟨⟨Z, hZW⟩, hBZ, rfl⟩; exact ⟨hZW, hBZ⟩,
      fun ⟨hZW, hBZ⟩ ↦ ⟨⟨Z, hZW⟩, hBZ, rfl⟩⟩
  have hkerB_fin : Module.finrank ℂ (LinearMap.ker fB) = Module.finrank ℂ KB := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker fB), hkerB]
  let f₁ : W →ₗ[ℂ] Mat := (rectTwoSidedMul Q Q).domRestrict W
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker f₁
  have hran₁ : LinearMap.range f₁ = W.map (rectTwoSidedMul Q Q) := by ext M; simp [f₁]
  let W₀ : Submodule ℂ Mat := (LinearMap.ker f₁).map W.subtype
  have hW₀_fin : Module.finrank ℂ W₀ = Module.finrank ℂ (LinearMap.ker f₁) :=
    Submodule.finrank_map_subtype_eq W (LinearMap.ker f₁)
  have hW₀_mem : ∀ Z, Z ∈ W₀ ↔ Z ∈ W ∧ Q * Z * Q = 0 := fun Z ↦ by
    simp only [W₀, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f₁, rectTwoSidedMul, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨by rintro ⟨⟨Z, hZW⟩, hQZQ, rfl⟩; exact ⟨hZW, hQZQ⟩,
      fun ⟨hZW, hQZQ⟩ ↦ ⟨⟨Z, hZW⟩, hQZQ, rfl⟩⟩
  let f₂ : W₀ →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Q).domRestrict W₀
  let U' : Submodule ℂ Mat := W₀.map (LinearMap.mulLeft ℂ Q)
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
  let KBadj : Submodule ℂ Mat :=
    { carrier := {Z | Z ∈ W ∧ Z * Bᴴ = 0}
      add_mem' := fun h1 h2 ↦ ⟨W.add_mem h1.1 h2.1, by rw [Matrix.add_mul, h1.2, h2.2, add_zero]⟩
      zero_mem' := ⟨W.zero_mem, by simp⟩
      smul_mem' := fun c _ hZ ↦ ⟨W.smul_mem c hZ.1, by rw [Matrix.smul_mul, hZ.2, smul_zero]⟩ }
  have hKBadj_fin : Module.finrank ℂ KBadj = Module.finrank ℂ KB :=
    finrank_eq_of_conjTranspose_iff_dc
      (fun M hM ↦ ⟨conjTranspose_mem_orth_confSpan_dc K hM.1, by
        rw [← Matrix.conjTranspose_mul, show B * M = 0 from hM.2, Matrix.conjTranspose_zero]⟩)
      (fun M hM ↦ ⟨conjTranspose_mem_orth_confSpan_dc K hM.1, by
        change B * Mᴴ = 0
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hM.2⟩)
  have hZP : ∀ Z ∈ KBadj, Z * P = Z := fun Z hZ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hZ.2
    have hQZh : Q * Zᴴ = 0 := (hQB_iff Zᴴ).mpr hBZh
    have hPZh : P * Zᴴ = Zᴴ := (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQZh)).symm
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using
      congrArg Matrix.conjTranspose hPZh
  let gQ : KBadj →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Q).domRestrict KBadj
  have hrngQ := LinearMap.finrank_range_add_finrank_ker gQ
  have hgQ_ran : Module.finrank ℂ (LinearMap.range gQ) ≤ Module.finrank ℂ U' := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨Z, hZ⟩, rfl⟩
    have hZQ : Z * Q = 0 := by simp [Q, Matrix.mul_sub, hZP Z hZ]
    exact ⟨Z, (hW₀_mem Z).mpr ⟨hZ.1, by rw [Matrix.mul_assoc, hZQ, Matrix.mul_zero]⟩, rfl⟩
  have hgQ_ker :
      Module.finrank ℂ (LinearMap.ker gQ) ≤ Module.finrank ℂ (projSupportedSubmodule W P) := by
    rw [← Submodule.finrank_map_subtype_eq KBadj (LinearMap.ker gQ)]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨Z, hZ⟩, hQZ, rfl⟩
    have hQZ' : Q * Z = 0 := hQZ
    have hPZ : P * Z = Z := (sub_eq_zero.mp (by simpa [Q, Matrix.sub_mul] using hQZ')).symm
    exact ⟨hZ.1, hPZ, hZP Z hZ⟩
  have hdual := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS hQh
  change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - s) ^ 2 at hdual
  rw [hQrank] at hdual
  rw [hranB] at hrnB; rw [hran₁] at hrn₁; rw [hran₂] at hrn₂
  omega

/-! ### Theorem B3: Complete \(D = 6\) rank-\(\le 2\) Kraus closure (all \(r\), no TP) -/

private lemma not_hasKShotZeroErrorBit_zero_dc (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ, tensorPowLinearMap E 0 X = X :=
    fun X ↦ by
      ext x y; rw [Subsingleton.elim x default, Subsingleton.elim y default]
      change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default; simp
  rw [hmap, hmap, show (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply], h0t, h1t, mul_one] at horth
  exact one_ne_zero horth

/-- **Complete \(D = 6\) rank-\(\le 2\) all-shot zero-error closure (all Kraus ranks, without
trace preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and \(S_1(K)\)
contains a nonzero matrix of rank at most \(2\), then \(E_K\) transmits no \(k\)-shot zero-error
bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hA2 : A.rank ≤ 2)
    (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  have hApos := one_le_rank_of_ne_zero_dc hAne
  rcases (show A.rank = 1 ∨ A.rank = 2 by omega) with hA1 | hAeq2
  · have h8 :=
      finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one K hPI hA hA1
    have hadd := finrank_orth_add_confSpan_dc K
    exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI (by omega) k
  · have hW11 :=
      finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
        K hPI hA hAne hA2
    have hadd := finrank_orth_add_confSpan_dc K
    induction k with
    | zero => exact not_hasKShotZeroErrorBit_zero_dc (mapLM K)
    | succ k ih =>
        intro hbit
        obtain ⟨X, Y, hXne, hYne, hno1⟩ := exists_reshaped_succShot_avoiding_rank_one K ih hbit
        obtain ⟨hX6, hY6⟩ := rank_eq_six_of_succShot_slice_of_le_nine_of_codim_eq_eleven
          (by omega) K hPI (by omega) hXne hYne hno1
        have hSgt : ∀ M ∈ confusabilitySpan K, M ≠ 0 → 1 < M.rank := fun M hM hMne ↦
          one_lt_rank_of_mem_confusabilitySpan_of_fullRank_slice K hX6 hY6 hno1 hM hMne
        obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
          exists_orthProj_onto_submodule (LinearMap.ker A.mulVecLin)
        have hP4 : P.rank = 4 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin] at hrn
          rw [← Matrix.finrank_range_mulVecLin] at hAeq2; omega
        have hWP3 := finrank_projSupportedSubmodule_le_three_of_eq_six_of_rank_eq_four K hPI hP4
        set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
        have hAW5 : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ A)) ≤ 5 := by
          have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
            (A := A) (B := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (t := 1)
            (U := W.map (LinearMap.mulLeft ℂ A))
            (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, by simp [rectTwoSidedMul]⟩)
            (by
              rintro _ ⟨Z, hZW, rfl⟩ hne
              exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI
                (mul_mem_orth_conjKrausSpan K hA hZW) hne)
          rw [hAeq2, rank_one_mat_dc] at h; omega
        have hinv := finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt
          K hSgt hPh hPidem hPrange
        change Module.finrank ℂ W + A.rank ^ 2 ≤
          2 * Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ A)) +
            Module.finrank ℂ (projSupportedSubmodule W P) + (A.rank - 1) ^ 2 at hinv
        rw [hAeq2] at hinv
        have hW10 : Module.finrank ℂ W ≤ 10 := by omega
        exact not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_ten (by omega) K hPI
          (by omega) (k + 1) hbit

/-- **Complete \(D = 6\) rank-\(\le 2\) regularized zero-error closure (all Kraus ranks, without
trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hA2 : A.rank ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two K hPI hA hAne hA2 k hbit

/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_exists_rank_le_two
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan (block K n) 1) (hAne : A ≠ 0)
    (hA2 : A.rank ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two
    (block K n) hPI hA hAne hA2

/-! ### Engine E: Gauge equivalence to trace preservation -/

private lemma tensorPowMatrix_one_dc {k : ℕ} :
    tensorPowMatrix (fun _ : Fin k ↦ (1 : Mat)) = 1 := by
  ext x y; simp only [tensorPowMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma dotProduct_star_self_eq_dc (v : Fin D → ℂ) :
    dotProduct (star v) v = ((∑ a : Fin D, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma posDef_gram_of_isPositivityImproving_dc {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hPI : IsPositivityImproving (mapLM K)) : (∑ i : ι, (K i)ᴴ * K i).PosDef := by
  let G : Mat := ∑ i : ι, (K i)ᴴ * K i
  have hGh : G.IsHermitian := by
    simp only [Matrix.IsHermitian, G, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  change G.PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hGh, fun v hv ↦ ?_⟩
  have hspread : vectorSpreadSpan K v 1 = ⊤ :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
      (by simpa only [pow_one] using hPI) v hv
  have hex : ∃ i₀ : ι, K i₀ *ᵥ v ≠ 0 := by
    by_contra hall; push Not at hall
    have hle_bot : vectorSpreadSpan K v 1 ≤ ⊥ := by
      rw [vectorSpreadSpan, Submodule.span_le]
      rintro _ ⟨σ, rfl⟩; simp [evalWord, List.ofFn_succ, hall (σ 0)]
    exact hv ((Submodule.mem_bot ℂ).mp (hle_bot (hspread ▸ Submodule.mem_top)))
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hi₀
  have hdot : dotProduct (star v) (G *ᵥ v) =
      ((∑ i : ι, ∑ a : Fin D, ‖(K i *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [G, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      dotProduct_star_self_eq_dc, Complex.ofReal_sum]
  have hreal : (0 : ℝ) < ∑ i : ι, ∑ a : Fin D, ‖(K i *ᵥ v) a‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀,
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩⟩
  rw [hdot]; exact_mod_cast hreal

private lemma exists_gauge_of_posDef_dc {G : Mat} (hGh : G.IsHermitian) (hGpos : G.PosDef) :
    ∃ R S : Mat, Rᴴ = R ∧ Sᴴ = S ∧ R * S = 1 ∧ S * R = 1 ∧ Rᴴ * G * R = 1 := by
  let U : Matrix.unitaryGroup (Fin D) ℂ := hGh.eigenvectorUnitary
  let Um : Mat := U
  have hU_mul : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hUh_mul : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hGspec : G = Um * Matrix.diagonal (RCLike.ofReal ∘ hGh.eigenvalues) * Umᴴ := by
    simpa only [Um, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hGh.spectral_theorem
  have heig_pos : ∀ j : Fin D, 0 < hGh.eigenvalues j := hGpos.eigenvalues_pos
  let dR : Fin D → ℂ := fun j ↦ ((Real.sqrt (hGh.eigenvalues j))⁻¹ : ℝ)
  let dS : Fin D → ℂ := fun j ↦ (Real.sqrt (hGh.eigenvalues j) : ℝ)
  let R : Mat := Um * Matrix.diagonal dR * Umᴴ
  let S : Mat := Um * Matrix.diagonal dS * Umᴴ
  have hRh : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
  have hSh : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
  have hRS : R * S = 1 := by
    have hdiag : Matrix.diagonal dR * Matrix.diagonal dS = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hne : (Real.sqrt (hGh.eigenvalues i) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (heig_pos i)).ne'
        simp [dR, dS, inv_mul_cancel₀ hne]
      · simp [hij]
    calc R * S
        = Um * (Matrix.diagonal dR * ((Umᴴ * Um) * Matrix.diagonal dS)) * Umᴴ := by
            simp only [R, S, Matrix.mul_assoc]
      _ = Um * (Matrix.diagonal dR * Matrix.diagonal dS) * Umᴴ := by rw [hUh_mul, Matrix.one_mul]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul]
  have hSR : S * R = 1 := by
    have hdiag : Matrix.diagonal dS * Matrix.diagonal dR = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hne : (Real.sqrt (hGh.eigenvalues i) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (heig_pos i)).ne'
        simp [dR, dS, mul_inv_cancel₀ hne]
      · simp [hij]
    calc S * R
        = Um * (Matrix.diagonal dS * ((Umᴴ * Um) * Matrix.diagonal dR)) * Umᴴ := by
            simp only [R, S, Matrix.mul_assoc]
      _ = Um * (Matrix.diagonal dS * Matrix.diagonal dR) * Umᴴ := by rw [hUh_mul, Matrix.one_mul]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul]
  have hRGR : Rᴴ * G * R = 1 := by
    have hdiag : Matrix.diagonal dR * Matrix.diagonal (RCLike.ofReal ∘ hGh.eigenvalues) *
        Matrix.diagonal dR = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos := heig_pos i
        have hsq : Real.sqrt (hGh.eigenvalues i) * Real.sqrt (hGh.eigenvalues i) =
            hGh.eigenvalues i := Real.mul_self_sqrt hpos.le
        have hne : (Real.sqrt (hGh.eigenvalues i) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        have hsqC : (Real.sqrt (hGh.eigenvalues i) : ℂ) * (Real.sqrt (hGh.eigenvalues i) : ℂ) =
            (hGh.eigenvalues i : ℂ) := by exact_mod_cast hsq
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, dR, Function.comp_apply,
          Complex.coe_algebraMap, Complex.ofReal_inv]
        calc (Real.sqrt (hGh.eigenvalues i) : ℂ)⁻¹ * (hGh.eigenvalues i : ℂ) *
              (Real.sqrt (hGh.eigenvalues i) : ℂ)⁻¹
            = (Real.sqrt (hGh.eigenvalues i) : ℂ)⁻¹ *
                ((Real.sqrt (hGh.eigenvalues i) : ℂ) * (Real.sqrt (hGh.eigenvalues i) : ℂ)) *
                (Real.sqrt (hGh.eigenvalues i) : ℂ)⁻¹ := by rw [hsqC]
          _ = 1 := by field_simp [hne]
      · simp [hij]
    rw [hRh]
    calc R * G * R
        = Um * (Matrix.diagonal dR * ((Umᴴ * Um) *
            Matrix.diagonal (RCLike.ofReal ∘ hGh.eigenvalues) *
            ((Umᴴ * Um) * Matrix.diagonal dR))) * Umᴴ := by
            conv_lhs => rw [hGspec]
            simp only [R, Matrix.mul_assoc]
      _ = Um * (Matrix.diagonal dR * Matrix.diagonal (RCLike.ofReal ∘ hGh.eigenvalues) *
            Matrix.diagonal dR) * Umᴴ := by
            simp only [hUh_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul]
  exact ⟨R, S, hRh, hSh, hRS, hSR, hRGR⟩

/-- **Gauge equivalence to trace preservation for positivity-improving Kraus families.**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), the Gram operator
\(G = \sum_i K_i^\dagger K_i\) is positive definite, and rescaling \(\tilde{K}_i = K_i G^{-1/2}\)
produces a trace-preserving, positivity-improving Kraus family with identical Kraus rank,
confusability-span dimension, complement dimension, and \(k\)-shot zero-error transmission for
every \(k \in \mathbb{N}\). -/
theorem exists_isTracePreserving_same_zeroError_of_isPositivityImproving {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ∃ K' : ι → Mat,
      IsTP K' ∧
      IsPositivityImproving (mapLM K') ∧
      krausRank K' = krausRank K ∧
      Module.finrank ℂ (confusabilitySpan K') = Module.finrank ℂ (confusabilitySpan K) ∧
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K')) =
        Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ∧
      (∀ k : ℕ, HasKShotZeroErrorBit k (mapLM K') ↔ HasKShotZeroErrorBit k (mapLM K)) := by
  let G : Mat := ∑ i : ι, (K i)ᴴ * K i
  have hGh : G.IsHermitian := by
    simp only [Matrix.IsHermitian, G, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hGpos : G.PosDef := posDef_gram_of_isPositivityImproving_dc K hPI
  obtain ⟨R, S, hRh, hSh, hRS, hSR, hRGR⟩ := exists_gauge_of_posDef_dc hGh hGpos
  let K' : ι → Mat := fun i ↦ K i * R
  have hTP : IsTP K' := by
    unfold IsTP
    calc ∑ i : ι, (K' i)ᴴ * K' i
        = Rᴴ * (∑ i : ι, (K i)ᴴ * K i) * R := by
            simp only [K', Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul,
              Matrix.mul_assoc]
      _ = 1 := hRGR
  have hPI' : IsPositivityImproving (mapLM K') := by
    intro ρ hρpsd hρne
    have hmap : mapLM K' ρ = mapLM K (R * ρ * Rᴴ) := by
      simp only [mapLM_apply, map_apply, K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmap]
    refine hPI (R * ρ * Rᴴ) (hρpsd.mul_mul_conjTranspose_same R) fun h0 ↦ hρne ?_
    calc ρ = S * (R * ρ * Rᴴ) * Sᴴ := by
          rw [hRh, hSh]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S R, hSR, Matrix.one_mul]
          rw [hRS, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hkr : krausRank K' = krausRank K := by
    let eR : Mat ≃ₗ[ℂ] Mat :=
      { toFun := fun M ↦ M * R
        invFun := fun M ↦ M * S
        left_inv := fun M ↦ by dsimp only; rw [Matrix.mul_assoc, hRS, Matrix.mul_one]
        right_inv := fun M ↦ by dsimp only; rw [Matrix.mul_assoc, hSR, Matrix.mul_one]
        map_add' := fun _ _ ↦ Matrix.add_mul _ _ _
        map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
    have hmap : (wordSpan K 1).map eR.toLinearMap = wordSpan K' 1 := by
      rw [wordSpan_one, wordSpan_one, Submodule.map_span]
      congr 1; ext M; simp [eR, K']
    change Module.finrank ℂ (wordSpan K' 1) = Module.finrank ℂ (wordSpan K 1)
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hSdim :
      Module.finrank ℂ (confusabilitySpan K') = Module.finrank ℂ (confusabilitySpan K) := by
    let eC : Mat ≃ₗ[ℂ] Mat :=
      { toFun := fun M ↦ Rᴴ * M * R
        invFun := fun M ↦ Sᴴ * M * S
        left_inv := fun M ↦ by
          dsimp only; rw [hRh, hSh]
          calc S * (R * M * R) * S = (S * R) * M * (R * S) := by simp only [Matrix.mul_assoc]
            _ = M := by rw [hSR, hRS, Matrix.one_mul, Matrix.mul_one]
        right_inv := fun M ↦ by
          dsimp only; rw [hRh, hSh]
          calc R * (S * M * S) * R = (R * S) * M * (S * R) := by simp only [Matrix.mul_assoc]
            _ = M := by rw [hRS, hSR, Matrix.one_mul, Matrix.mul_one]
        map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by simp }
    have hmap : (confusabilitySpan K).map eC.toLinearMap = confusabilitySpan K' := by
      rw [confusabilitySpan, confusabilitySpan, Submodule.map_span]
      congr 1; ext M
      simp only [Set.mem_image, Set.mem_range, eC, LinearMap.coe_mk, AddHom.coe_mk,
        confusabilityKraus, K']
      constructor
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨p, by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
      · rintro ⟨p, rfl⟩
        exact ⟨(K p.1)ᴴ * K p.2, ⟨p, rfl⟩, by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hWdim :
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K')) =
        Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) := by
    have h1 := finrank_orth_add_confSpan_dc K
    have h2 := finrank_orth_add_confSpan_dc K'
    omega
  have hconf_mem : ∀ X ∈ confusabilitySpan K, Rᴴ * X * R ∈ confusabilitySpan K' := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨p, rfl⟩ := hx
        have heq : Rᴴ * confusabilityKraus K p * R = confusabilityKraus K' p := by
          simp [confusabilityKraus, K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        exact heq ▸ Submodule.subset_span ⟨p, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
        simp only [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx =>
        simp only [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hconf_mem' : ∀ X ∈ confusabilitySpan K', Sᴴ * X * S ∈ confusabilitySpan K := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨p, rfl⟩ := hx
        have heq : Sᴴ * confusabilityKraus K' p * S = confusabilityKraus K p := by
          simp only [confusabilityKraus, K', Matrix.conjTranspose_mul, hRh, hSh, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S R, hSR, Matrix.one_mul, hRS, Matrix.mul_one]
        exact heq ▸ Submodule.subset_span ⟨p, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
        simp only [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx =>
        simp only [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hbit_iff : ∀ k : ℕ,
      HasKShotZeroErrorBit k (mapLM K') ↔ HasKShotZeroErrorBit k (mapLM K) := fun k ↦ by
    rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow,
      hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    let Rk : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ := tensorPowMatrix fun _ ↦ R
    let Sk : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ := tensorPowMatrix fun _ ↦ S
    have hRkSk : Rk * Sk = 1 := by
      simp only [Rk, Sk, tensorPowMatrix_mul, hRS, tensorPowMatrix_one_dc]
    have hSkRk : Sk * Rk = 1 := by
      simp only [Rk, Sk, tensorPowMatrix_mul, hSR, tensorPowMatrix_one_dc]
    have hRkh : Rkᴴ = Rk := by simp only [Rk, tensorPowMatrix_conjTranspose, hRh]
    have hSkh : Skᴴ = Sk := by simp only [Sk, tensorPowMatrix_conjTranspose, hSh]
    constructor
    · rintro ⟨φ, ψ, hφ, hψ, horth⟩
      refine ⟨Rk *ᵥ φ, Rk *ᵥ ψ,
        fun h0 ↦ hφ (by simpa [Matrix.mulVec_mulVec, hSkRk] using congrArg (Sk *ᵥ ·) h0),
        fun h0 ↦ hψ (by simpa [Matrix.mulVec_mulVec, hSkRk] using congrArg (Sk *ᵥ ·) h0),
        fun N hN ↦ ?_⟩
      have hconj : Rkᴴ * tensorPowMatrix N * Rk =
          tensorPowMatrix fun j ↦ Rᴴ * N j * R := by
        simp only [Rk, tensorPowMatrix_conjTranspose, tensorPowMatrix_mul]
      calc dotProduct (star (Rk *ᵥ φ)) (tensorPowMatrix N *ᵥ (Rk *ᵥ ψ))
          = dotProduct (star φ) ((Rkᴴ * tensorPowMatrix N * Rk) *ᵥ ψ) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (star φ) (tensorPowMatrix (fun j ↦ Rᴴ * N j * R) *ᵥ ψ) := by rw [hconj]
        _ = 0 := horth (fun j ↦ Rᴴ * N j * R) fun j ↦ hconf_mem (N j) (hN j)
    · rintro ⟨φ, ψ, hφ, hψ, horth⟩
      refine ⟨Sk *ᵥ φ, Sk *ᵥ ψ,
        fun h0 ↦ hφ (by simpa [Matrix.mulVec_mulVec, hRkSk] using congrArg (Rk *ᵥ ·) h0),
        fun h0 ↦ hψ (by simpa [Matrix.mulVec_mulVec, hRkSk] using congrArg (Rk *ᵥ ·) h0),
        fun N hN ↦ ?_⟩
      have hconj : Skᴴ * tensorPowMatrix N * Sk =
          tensorPowMatrix fun j ↦ Sᴴ * N j * S := by
        simp only [Sk, tensorPowMatrix_conjTranspose, tensorPowMatrix_mul]
      calc dotProduct (star (Sk *ᵥ φ)) (tensorPowMatrix N *ᵥ (Sk *ᵥ ψ))
          = dotProduct (star φ) ((Skᴴ * tensorPowMatrix N * Sk) *ᵥ ψ) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (star φ) (tensorPowMatrix (fun j ↦ Sᴴ * N j * S) *ᵥ ψ) := by rw [hconj]
        _ = 0 := horth (fun j ↦ Sᴴ * N j * S) fun j ↦ hconf_mem' (N j) (hN j)
  exact ⟨K', hTP, hPI', hkr, hSdim, hWdim, hbit_iff⟩

end Kraus

end
