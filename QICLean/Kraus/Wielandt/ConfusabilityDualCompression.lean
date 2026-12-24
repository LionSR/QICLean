/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
public import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport
public import QICLean.Analysis.FunctionalCalculus.SimultaneousCongruence
import QICLean.Kraus.Wielandt.ConfusabilityGrassmannSlice
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityMultiShotBound
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice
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

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.one_lt_rank_of_mem_confusabilitySpan_of_fullRank_slice`,
  `Kraus.three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot`,
  `Kraus.finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt`.
* `Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_le_two`.
* `Kraus.exists_isTracePreserving_same_zeroError_of_isPositivityImproving`.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Local helpers -/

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

/-- **Duality count for compressions.** For Hermitian \(Q \in M_D(\mathbb{C})\) and
\(W = S(K)^\perp\),
\(\dim_{\mathbb{C}}(Q W Q) + \dim_{\mathbb{C}}(S(K) \cap Q M_D(\mathbb{C}) Q) =
\operatorname{rank}(Q)^2\). -/
theorem finrank_projCompress_add_finrank_confusabilitySpan_inf {ι : Type*} (K : ι → Mat)
    {Q : Mat} (hQh : Qᴴ = Q) :
    Module.finrank ℂ (((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul Q Q)) +
      Module.finrank ℂ (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q) :
        Submodule ℂ Mat) = Q.rank ^ 2 := by
  have hsum := finrank_map_add_finrank_inf_range_eq
    ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) Q Q
  dsimp only at hsum
  rwa [hQh, LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
    traceBilinForm_isRefl (confusabilitySpan K), mulLeft_comp_mulRight_eq_rectTwoSidedMul Q Q,
    ← sq] at hsum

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
  have hsum := finrank_projCompress_add_finrank_confusabilitySpan_inf K hQh
  change Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + _ = _ at hsum
  have hle : Module.finrank ℂ
      (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q) : Submodule ℂ Mat) ≤
      (Q.rank - s) ^ 2 := by
    rw [sq]
    exact finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := Q) (t := s)
      inf_le_right fun A hA hne ↦ hS A hA.1 hne
  omega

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
  obtain ⟨hQrank, -, hsum, hKB⟩ := finrank_eq_projCompress_filtration (W := W)
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K) hPh hPidem hPrange
  set Q : Mat := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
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
  have hdual := finrank_range_projCompress_ge_of_confusabilitySpan_rank_gt K hS hQh
  change Q.rank ^ 2 ≤ Module.finrank ℂ (W.map (rectTwoSidedMul Q Q)) + (Q.rank - s) ^ 2 at hdual
  rw [hQrank] at hdual
  rw [hranB] at hrnB
  simp only [KB] at hkerB_fin
  omega

/-! ### Theorem B3: Complete \(D = 6\) rank-\(\le 2\) Kraus closure (all \(r\), no TP) -/

/-- **Complete \(D = 6\) rank-\(\le 2\) all-shot zero-error closure (all Kraus ranks, without
trace preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and \(S_1(K)\)
contains a nonzero matrix of rank at most \(2\), then \(E_K\) transmits no \(k\)-shot zero-error
bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_exists_rank_le_two {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hA2 : A.rank ≤ 2)
    (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  have hApos := one_le_rank_of_ne_zero hAne
  rcases (show A.rank = 1 ∨ A.rank = 2 by omega) with hA1 | hAeq2
  · have h8 :=
      finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one K hPI hA hA1
    have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
    exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI (by omega) k
  · have hW11 :=
      finrank_orthogonal_confusabilitySpan_le_eleven_of_eq_six_of_exists_rank_le_two
        K hPI hA hAne hA2
    have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
    induction k with
    | zero => exact not_hasKShotZeroErrorBit_zero (mapLM K)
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
          have hrn := Matrix.rank_add_finrank_ker A
          omega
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
          rw [hAeq2, rank_one_mat] at h; omega
        have hinv := finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt
          K hSgt hPh hPidem hPrange
        change Module.finrank ℂ W + A.rank ^ 2 ≤
          2 * Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ A)) +
            Module.finrank ℂ (projSupportedSubmodule W P) + (A.rank - 1) ^ 2 at hinv
        rw [hAeq2] at hinv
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

/-! ### Engine E: Gauge equivalence to trace preservation -/

/-- Right multiplication of a Kraus family by one matrix does not increase the Kraus rank or the
dimension of the confusability span. -/
private theorem finrank_spans_mul_right_le {ι : Type*} (K : ι → Mat) (R : Mat) :
    krausRank (fun i ↦ K i * R) ≤ krausRank K ∧
      Module.finrank ℂ (confusabilitySpan fun i ↦ K i * R) ≤
        Module.finrank ℂ (confusabilitySpan K) := by
  constructor
  · have hmap : wordSpan (fun i ↦ K i * R) 1 = (wordSpan K 1).map (LinearMap.mulRight ℂ R) := by
      rw [wordSpan_one, wordSpan_one, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [krausRank, hmap]
    exact Submodule.finrank_map_le _ _
  · have hmap : confusabilitySpan (fun i ↦ K i * R) =
        (confusabilitySpan K).map (rectTwoSidedMul Rᴴ R) := by
      rw [confusabilitySpan, confusabilitySpan, Submodule.map_span, ← Set.range_comp]
      congr 2; ext1 p
      change (K p.1 * R)ᴴ * (K p.2 * R) = Rᴴ * ((K p.1)ᴴ * K p.2) * R
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmap]
    exact Submodule.finrank_map_le _ _

/-- A `k`-shot zero-error pair of the family `K i * R` with `R` left-invertible gives one of `K`:
apply the `k`-th tensor power of `R` to both vectors. -/
private theorem hasKShotZeroErrorBit_of_mul_right {ι : Type*} [Fintype ι] (K : ι → Mat)
    {R S : Mat} (hSR : S * R = 1) {k : ℕ}
    (h : HasKShotZeroErrorBit k (mapLM fun i ↦ K i * R)) : HasKShotZeroErrorBit k (mapLM K) := by
  rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow] at h ⊢
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ := h
  have hinj : ∀ v, v ≠ 0 → (tensorPowMatrix fun _ : Fin k ↦ R) *ᵥ v ≠ 0 := fun v hv h0 ↦ hv (by
    simpa [Matrix.mulVec_mulVec, tensorPowMatrix_mul, hSR, tensorPowMatrix_one] using
      congrArg ((tensorPowMatrix fun _ : Fin k ↦ S) *ᵥ ·) h0)
  refine ⟨_, _, hinj φ hφ, hinj ψ hψ, fun N hN ↦ ?_⟩
  have h := horth (fun j ↦ Rᴴ * N j * R)
    fun j ↦ conjTranspose_mul_mul_mem_confusabilitySpan K R (hN j)
  rwa [← tensorPowMatrix_mul, ← tensorPowMatrix_mul, ← tensorPowMatrix_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec] at h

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
  set G : Mat := ∑ i : ι, (K i)ᴴ * K i
  have hG : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, G, Matrix.conjTranspose_sum], fun v hv ↦ ?_⟩
    have hpos := hPI _ (Matrix.posSemidef_vecMulVec_self_star v) (by simpa using hv)
    have : Nonempty (Fin D) := ⟨(Function.ne_iff.mp hv).choose⟩
    convert hpos.trace_pos using 1
    simp only [G, Matrix.sum_mulVec, dotProduct_sum, mapLM_apply, map_apply, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
      dotProduct_comm (K i *ᵥ v), ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  set S : Mat := CFC.sqrt G
  have hS := hG.isUnit_det_cfc_sqrt
  have hRS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS
  have hSR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have hback : (fun i ↦ K i * S⁻¹ * S) = K := by
    ext1 i; rw [Matrix.mul_assoc, hRS, Matrix.mul_one]
  have hle := finrank_spans_mul_right_le K S⁻¹
  have hge := finrank_spans_mul_right_le (fun i ↦ K i * S⁻¹) S
  rw [hback] at hge
  have hSdim := le_antisymm hle.2 hge.2
  refine ⟨fun i ↦ K i * S⁻¹, ?_, fun ρ hρ hρne ↦ ?_, le_antisymm hle.1 hge.1, hSdim, ?_, fun k ↦
    ⟨hasKShotZeroErrorBit_of_mul_right K hSR, fun h ↦ ?_⟩⟩
  · rw [IsTP, ← Matrix.conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef G hG]
    simp only [Matrix.conjTranspose_mul, G, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, S]
  · have hmap : mapLM (fun i ↦ K i * S⁻¹) ρ = mapLM K (S⁻¹ * ρ * S⁻¹ᴴ) := by
      simp only [mapLM_apply, map_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmap]
    refine hPI _ (hρ.mul_mul_conjTranspose_same _) fun h0 ↦ hρne ?_
    have h1 : S⁻¹ᴴ * Sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hSR, Matrix.conjTranspose_one]
    calc ρ = (S * S⁻¹) * ρ * (S⁻¹ᴴ * Sᴴ) := by rw [hSR, h1, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * ρ * S⁻¹ᴴ) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · have h1 := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
    have h2 := finrank_orthogonal_confusabilitySpan_add_finrank_sq fun i ↦ K i * S⁻¹
    omega
  · exact hasKShotZeroErrorBit_of_mul_right _ hRS (by rwa [hback])

end Kraus

end
