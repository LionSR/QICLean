/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityAsymmetricSlice
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import QICLean.Kraus.Wielandt.ConfusabilityHigherRankBounds
import QICLean.Kraus.Wielandt.ConfusabilityKernelCompression
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds
import QICLean.Kraus.Wielandt.ConfusabilityTwoShotSlice

/-!
# Two-copy output-support compression and \(D = 8\) two-shot zero-error closures

For a positivity-improving finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\)
(without trace preservation), this file develops **Engine C** (two-copy output-support compression
on \(O_X, O_Y, W_X, W_Y\)) and slashes the open two-shot window at \(D = 8\):
1. **Output-support duality (Lemma C1):** \(O_X^\dagger \subseteq W_Y\),
   \(O_Y^\dagger \subseteq W_X\), \(\dim_{\mathbb{C}} W_X + \dim_{\mathbb{C}} W_Y \ge D^2\),
   and rank \(\ge 3\) on all nonzero matrices in \(W_X, W_Y, O_X, O_Y\).
2. **Kernel ceilings at \(D = 8\) (Theorems C2, C3):** \(\dim_{\mathbb{C}}\{A \in S_1(K) :
   A P = 0\} \le 4\) and \(\dim_{\mathbb{C}}\{A \in S_1(K) : P A = 0\} \le 4\) for every
   rank-\(4\) orthogonal projection \(P \in M_8(\mathbb{C})\).
3. **\(D = 8\) coupling \(\dim_{\mathbb{C}} W + r \le 48\) and closures (Theorem C4):**
   closes \(r \ge 17\) and \(\dim_{\mathbb{C}} W \ge 34\) unconditionally, forces
   \(\dim_{\mathbb{C}} W = 32\) at \(r = 16\), and closes \(r = 16\) when \(\dim_{\mathbb{C}} W_P
   \le 3\) or left-kernel dimension \(\le 3\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Two-copy output-support definition and shared local helpers -/

/-- The reshaped two-copy output support
\(\operatorname{span}_{\mathbb{C}}\{A X B^T : A, B \in S_1(K)\} \subseteq M_D(\mathbb{C})\)
of a finite Kraus family \(K\) acting on a bipartite state reshaped as \(X \in M_D(\mathbb{C})\). -/
def twoCopyOutputSupport {ι : Type*} (K : ι → Mat) (X : Mat) : Submodule ℂ Mat :=
  Submodule.span ℂ {N : Mat | ∃ A ∈ wordSpan K 1, ∃ B ∈ wordSpan K 1, N = A * X * Bᵀ}

lemma twoShot_ortho_swap {ι : Type*} (K : ι → Mat) {X Y : Mat}
    (horth : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Yᴴ * P * X * Qᵀ).trace = 0) :
    ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Xᴴ * P * Y * Qᵀ).trace = 0 := fun P hP Q hQ ↦ by
  have h0 := horth Pᴴ (conjTranspose_mem_confusabilitySpan K hP)
    Qᴴ (conjTranspose_mem_confusabilitySpan K hQ)
  have hQt : ((Qᴴ)ᵀ)ᴴ = Qᵀ := by ext a b; simp
  have hconj : (Xᴴ * P * Y * Qᵀ).trace = star ((Yᴴ * Pᴴ * X * (Qᴴ)ᵀ).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.trace_mul_comm (Xᴴ * P * Y) Qᵀ]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQt, Matrix.mul_assoc]
  rw [hconj, h0, star_zero]

/-- Trace-orthogonality to the two-copy output support, tested on one-letter Kraus words. -/
lemma mem_orth_twoCopyOutputSupport_iff {ι : Type*} (K : ι → Mat) (X M : Mat) :
    M ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K X) ↔
      ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1, (M * (A * X * Bᵀ)).trace = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; constructor
  · intro h A hA B hB
    have h0 := h (A * X * Bᵀ) (Submodule.subset_span ⟨A, hA, B, hB, rfl⟩)
    rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm] at h0; exact h0
  · intro h N hN
    induction hN using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨A, hA, B, hB, rfl⟩ := hx
        rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact h A hA B hB
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul _ _ _ hx => rw [LinearMap.map_smul, LinearMap.smul_apply, hx, smul_zero]

private lemma conjTranspose_mem_orth_twoCopyOutputSupport {ι : Type*} (K : ι → Mat) {X Y : Mat}
    (horth : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Yᴴ * P * X * Qᵀ).trace = 0)
    {M : Mat} (hM : M ∈ twoCopyOutputSupport K X) :
    Mᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K Y) := by
  rw [mem_orth_twoCopyOutputSupport_iff]; intro A₁ hA₁ B₁ hB₁
  induction hM using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨A₂, hA₂, B₂, hB₂, rfl⟩ := hx
      have hB2t : (B₂ᵀ)ᴴ = (B₂ᴴ)ᵀ := by ext a b; simp
      have h1 := twoShot_ortho_swap K horth (A₂ᴴ * A₁)
        (conjTranspose_mul_mem_confusabilitySpan K hA₂ hA₁)
        (B₂ᴴ * B₁) (conjTranspose_mul_mem_confusabilitySpan K hB₂ hB₁)
      have h2 : ((B₂ᵀ)ᴴ * (Xᴴ * A₂ᴴ * A₁ * Y * B₁ᵀ)).trace = 0 := by
        rw [Matrix.trace_mul_comm]
        simpa only [Matrix.mul_assoc, hB2t, Matrix.transpose_mul] using h1
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h2
  | zero => simp
  | add _ _ _ _ hx hy => rw [Matrix.conjTranspose_add, Matrix.add_mul, trace_add, hx, hy, add_zero]
  | smul _ _ _ hx =>
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]

/-! ### Lemma C1: Two-copy output-support structure and rank-three obstruction -/

/-- **Two-copy output-support duality and rank-three obstruction (Lemma C1, all dimensions,
without trace preservation).** For any positivity-improving finite Kraus family \(K\) on
\(M_D(\mathbb{C})\) and any nonzero two-shot orthogonal pair \(X, Y \in M_D(\mathbb{C})\),
the output supports \(O_X, O_Y\) and their trace-orthogonal complements \(W_X, W_Y\) satisfy
\(O_X^\dagger \subseteq W_Y\), \(O_Y^\dagger \subseteq W_X\),
\(\dim_{\mathbb{C}} W_X + \dim_{\mathbb{C}} W_Y \ge D^2\), and every nonzero matrix in
\(W_X, W_Y, O_X, O_Y\) has rank at least three. -/
theorem twoCopyOutputSupport_properties_of_twoShot_ortho {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Yᴴ * P * X * Qᵀ).trace = 0) :
    let OX := twoCopyOutputSupport K X
    let OY := twoCopyOutputSupport K Y
    let WX := (Matrix.traceBilinForm (Fin D)).orthogonal OX
    let WY := (Matrix.traceBilinForm (Fin D)).orthogonal OY
    (∀ M ∈ OX, Mᴴ ∈ WY) ∧ (∀ M ∈ OY, Mᴴ ∈ WX) ∧
    D ^ 2 ≤ Module.finrank ℂ WX + Module.finrank ℂ WY ∧
    (∀ M ∈ WX, M ≠ 0 → 3 ≤ M.rank) ∧ (∀ M ∈ WY, M ≠ 0 → 3 ≤ M.rank) ∧
    (∀ M ∈ OX, M ≠ 0 → 3 ≤ M.rank) ∧ (∀ M ∈ OY, M ≠ 0 → 3 ≤ M.rank) := by
  intro OX OY WX WY
  have hOX_WY : ∀ M ∈ OX, Mᴴ ∈ WY := fun _ ↦ conjTranspose_mem_orth_twoCopyOutputSupport K horth
  have hOY_WX : ∀ M ∈ OY, Mᴴ ∈ WX := fun _ ↦
    conjTranspose_mem_orth_twoCopyOutputSupport K (twoShot_ortho_swap K horth)
  let OXh : Submodule ℂ Mat :=
    { carrier := {N | Nᴴ ∈ OX}, zero_mem' := by simp
      add_mem' := fun h1 h2 ↦ by
        change (_ + _)ᴴ ∈ OX; rw [Matrix.conjTranspose_add]; exact OX.add_mem h1 h2
      smul_mem' := fun _ _ h ↦ by
        change (_ • _)ᴴ ∈ OX; rw [Matrix.conjTranspose_smul]; exact OX.smul_mem _ h }
  have hOXh_fin : Module.finrank ℂ OXh = Module.finrank ℂ OX :=
    finrank_eq_of_conjTranspose_iff (fun _ hM ↦ by simpa [OXh] using hM) (fun _ hM ↦ hM)
  have hOXh_le : OXh ≤ WY := fun N hN ↦ by
    simpa only [Matrix.conjTranspose_conjTranspose] using hOX_WY Nᴴ hN
  have hsum : Module.finrank ℂ WX + Module.finrank ℂ OX = D ^ 2 := by
    have hfin := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin D)) OX
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    have := htot ▸ Submodule.finrank_le OX
    change Module.finrank ℂ WX = Module.finrank ℂ Mat - Module.finrank ℂ OX at hfin
    rw [htot] at hfin; omega
  have hdim : D ^ 2 ≤ Module.finrank ℂ WX + Module.finrank ℂ WY := by
    have := Submodule.finrank_mono hOXh_le; omega
  have hWX3 : ∀ M ∈ WX, M ≠ 0 → 3 ≤ M.rank := fun M hM hMne ↦
    (twoCopySupport_rank_bounds K hPI hXne hMne
      ((mem_orth_twoCopyOutputSupport_iff K X M).mp hM)).1
  have hWY3 : ∀ M ∈ WY, M ≠ 0 → 3 ≤ M.rank := fun M hM hMne ↦
    (twoCopySupport_rank_bounds K hPI hYne hMne
      ((mem_orth_twoCopyOutputSupport_iff K Y M).mp hM)).1
  exact ⟨hOX_WY, hOY_WX, hdim, hWX3, hWY3,
    fun M hM hMne ↦ Matrix.rank_conjTranspose M ▸
      hWY3 Mᴴ (hOX_WY M hM) fun h0 ↦ hMne (by simpa using congrArg Matrix.conjTranspose h0),
    fun M hM hMne ↦ Matrix.rank_conjTranspose M ▸
      hWX3 Mᴴ (hOY_WX M hM) fun h0 ↦ hMne (by simpa using congrArg Matrix.conjTranspose h0)⟩

/-! ### Multiplication by \(X B^T\) on spaces orthogonal to an output support -/

/-- Let \(X\) be invertible and \(\operatorname{tr}(Z A X C) = 0\) for all \(A \in S_1(K)\). If
\(C Z \ne 0\), then \(C Z\) has rank at least two. -/
theorem one_lt_rank_mul_of_forall_trace_eq_zero {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {X C Z : Mat} (hX : IsUnit X)
    (h : ∀ A ∈ wordSpan K 1, (Z * (A * X * C)).trace = 0) (hne : C * Z ≠ 0) :
    1 < (C * Z).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det X (C * Z) ((isUnit_iff_isUnit_det X).1 hX)]
  refine one_lt_rank_of_mem_orth_wordSpan_one K hPI
    (LinearMap.BilinForm.mem_orthogonal_iff.2 fun A hA ↦ ?_) fun h0 ↦
      hne (hX.mul_right_eq_zero.1 h0)
  rw [Matrix.traceBilinForm_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
  exact h A hA

/-- **Left multiplication by \(C\) on a space orthogonal to \(S_1(K) X C\).** If \(X\) is
invertible and \(\operatorname{tr}(Z A X C) = 0\) for all \(Z \in S\) and \(A \in S_1(K)\), then
\(\dim_{\mathbb{C}} S \le (\operatorname{rank}(C) - 1)(D - 1) +
\dim_{\mathbb{C}}\{Z \in S : C Z = 0\}\). -/
theorem finrank_le_add_finrank_inf_ker_mulLeft {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (S : Submodule ℂ Mat) {X C : Mat}
    (hX : IsUnit X) (h : ∀ Z ∈ S, ∀ A ∈ wordSpan K 1, (Z * (A * X * C)).trace = 0) :
    Module.finrank ℂ S ≤ (C.rank - 1) * (D - 1) +
      Module.finrank ℂ (S ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat) := by
  rw [← finrank_map_add_inf_ker S (LinearMap.mulLeft ℂ C)]
  have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := C) (B := (1 : Mat)) (t := 1)
    (U := S.map (LinearMap.mulLeft ℂ C))
    (by rintro _ ⟨Z, _, rfl⟩; exact ⟨Z, Matrix.mul_one (C * Z)⟩)
    (by rintro _ ⟨Z, hZ, rfl⟩ hne
        exact one_lt_rank_mul_of_forall_trace_eq_zero K hPI hX (h Z hZ) hne)
  rw [rank_one_mat] at hle
  exact Nat.add_le_add_right hle _

/-- If every nonzero matrix in \(S\) has rank at least three and \(P Z = Z\) for all
\(Z \in S\), then \(\dim_{\mathbb{C}}\{Z \in S : C Z = 0\} \le
(\operatorname{rank}(P) - \operatorname{rank}(C P) - 2)(D - 2)\). -/
theorem finrank_inf_ker_mulLeft_le_of_three_le_rank {S : Submodule ℂ Mat} {P : Mat} (C : Mat)
    (hSP : ∀ Z ∈ S, P * Z = Z) (hS3 : ∀ Z ∈ S, Z ≠ 0 → 3 ≤ Z.rank) :
    Module.finrank ℂ (S ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C) : Submodule ℂ Mat) ≤
      (P.rank - (C * P).rank - 2) * (D - 2) := by
  obtain ⟨PE, _, hPEidem, hPErank, hPErange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range P.mulVecLin ⊓ LinearMap.ker C.mulVecLin)
  have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PE) (B := (1 : Mat)) (t := 2)
    (U := S ⊓ LinearMap.ker (LinearMap.mulLeft ℂ C))
    (fun Z hZ ↦ ⟨Z, (Matrix.mul_one (PE * Z)).trans
      (proj_mul_eq_self_of_range_inf_ker_le hPEidem hPErange.ge (hSP Z hZ.1) hZ.2)⟩)
    (fun Z hZ hne ↦ hS3 Z hZ.1 hne)
  rw [rank_one_mat, hPErank] at h
  rwa [← rank_mul_add_finrank_range_inf_ker C P, Nat.add_sub_cancel_left]

/-- Let \(P\) be Hermitian with \(Q = 1 - P\), let every nonzero matrix in
\(K_F = \{A \in S_1(K) : P A = 0\}\) have rank at least \(\operatorname{rank}(Q)\), suppose
\(K_F \ne 0\), and let \(X\) be invertible. If \(Q^T W_X Q\) contains \(a b^\dagger\) for a nonzero
\(b \in \operatorname{ran}(Q)\) and all \(a\) in a nonzero
\(F \subseteq \operatorname{ran}(Q^T)\), then
\(2 \dim_{\mathbb{C}} K_F + \dim_{\mathbb{C}} F \le D + 1\). -/
theorem two_mul_finrank_leftKernel_add_finrank_le_of_vecMulVec_mem {ι : Type*} (K : ι → Mat)
    {X P : Mat} (hX : IsUnit X) (hPh : Pᴴ = P)
    (hKrank : ∀ A ∈ wordSpan K 1, P * A = 0 → A ≠ 0 → (1 - P).rank ≤ A.rank)
    (hKpos : 1 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ Mat))
    {b : Fin D → ℂ} (hb : b ≠ 0) (hbQ : (1 - P) *ᵥ b = b) {F : Submodule ℂ (Fin D → ℂ)}
    (hF : F ≤ LinearMap.range (1 - P)ᵀ.mulVecLin) (hFpos : 1 ≤ Module.finrank ℂ F)
    (hab : ∀ a ∈ F, vecMulVec a (star b) ∈
      ((Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K X)).map
        (rectTwoSidedMul (1 - P)ᵀ (1 - P))) :
    2 * Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ Mat) +
      Module.finrank ℂ F ≤ D + 1 := by
  set KF : Submodule ℂ Mat := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P)
  set 𝒜 : Submodule ℂ Mat := conjKrausSpan K ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
  have h𝒜KF : ∀ A ∈ 𝒜, Aᴴ ∈ KF := fun A hA ↦ ⟨(mem_conjKrausSpan_iff K A).1 hA.1, by
    simpa [hPh] using congrArg conjTranspose (show A * P = 0 from hA.2)⟩
  have h𝒜 : Module.finrank ℂ 𝒜 = Module.finrank ℂ KF := finrank_eq_of_conjTranspose_iff
    (fun A hA ↦ ⟨(mem_conjKrausSpan_iff K _).2 (by simpa using hA.1), by
      simpa [hPh] using congrArg conjTranspose (show P * A = 0 from hA.2)⟩) h𝒜KF
  let ψ : Mat →ₗ[ℂ] Mat :=
    (LinearMap.mulLeft ℂ X).comp (Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ).toLinearMap
  have hψ : Module.finrank ℂ (KF.map ψ) = Module.finrank ℂ KF :=
    finrank_map_of_inj ψ ((injective_iff_map_eq_zero _).2 fun B hB ↦
      transpose_eq_zero.1 (hX.mul_right_eq_zero.1 hB)) KF
  have hQt : (1 - P)ᵀ = 1 - Pᵀ := by simp
  have hrank : ∀ A ∈ KF, A.rank ≤ (1 - P).rank := fun A hA ↦ by
    have hQA : (1 - P) * A = A := by simp [Matrix.sub_mul, show P * A = 0 from hA.2]
    exact (congrArg Matrix.rank hQA).symm.trans_le (rank_mul_le_left _ _)
  have h := finrank_add_finrank_add_finrank_le_of_star_dotProduct_eq_zero (𝒜 := 𝒜)
    (ℬ := KF.map ψ) (E := ⊤) (F := F) (b := b) (fun A hA hAb ↦ ?_) (by omega) hFpos ?_
    (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) ?_
  · rw [finrank_top, Module.finrank_fin_fun, h𝒜, hψ] at h
    omega
  · by_contra hAne
    have hr : A.rank = (1 - P).rank := by
      rw [← rank_conjTranspose A]
      exact (hrank _ (h𝒜KF A hA)).antisymm
        (hKrank _ (h𝒜KF A hA).1 (h𝒜KF A hA).2 (mt conjTranspose_eq_zero.1 hAne))
    exact hb (inj_on_range_of_mul_proj_zero_rank hA.2 hr b ⟨b, hbQ⟩ hAb)
  · rintro _ ⟨B, hB, rfl⟩ hne v hv hv0
    have hBne : B ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
    have hv0' : Bᵀ *ᵥ v = 0 := mulVec_injective_of_isUnit hX (by
      rw [mulVec_zero, mulVec_mulVec]; exact hv0)
    refine inj_on_range_of_mul_proj_zero_rank (P := Pᵀ) (A := Bᵀ)
      (by rw [← transpose_mul, show P * B = 0 from hB.2, transpose_zero]) ?_ v (hQt ▸ hF hv) hv0'
    rw [← hQt, rank_transpose, rank_transpose]
    exact (hrank B hB).antisymm (hKrank B hB.1 hB.2 hBne)
  · rintro A hA _ ⟨B, hB, rfl⟩ a ha
    obtain ⟨M, hM, hMab⟩ := hab a ha
    have h₀ := (mem_orth_twoCopyOutputSupport_iff K X M).1 hM Aᴴ (h𝒜KF A hA).1 B hB.1
    have hQA : (1 - P) * Aᴴ = Aᴴ := by
      simp [Matrix.sub_mul, show P * Aᴴ = 0 from (h𝒜KF A hA).2]
    have hBQ : Bᵀ * (1 - P)ᵀ = Bᵀ := by
      rw [← transpose_mul, Matrix.sub_mul, Matrix.one_mul, show P * B = 0 from hB.2, sub_zero]
    rw [← hQA, ← hBQ, show M * ((1 - P) * Aᴴ * X * (Bᵀ * (1 - P)ᵀ)) =
        M * (1 - P) * (Aᴴ * X * Bᵀ) * (1 - P)ᵀ by simp only [Matrix.mul_assoc], trace_mul_comm,
      show (1 - P)ᵀ * (M * (1 - P) * (Aᴴ * X * Bᵀ)) = (1 - P)ᵀ * M * (1 - P) * (Aᴴ * X * Bᵀ) by
        simp only [Matrix.mul_assoc], show (1 - P)ᵀ * M * (1 - P) = _ from hMab,
      vecMulVec_mul, trace_vecMulVec, ← vecMul_vecMul, ← vecMul_vecMul, ← star_mulVec,
      dotProduct_comm, ← dotProduct_mulVec, ← dotProduct_mulVec] at h₀
    change star (A *ᵥ b) ⬝ᵥ ((X * Bᵀ) *ᵥ a) = 0
    rwa [← mulVec_mulVec]

/-- Under the hypotheses of `two_mul_finrank_leftKernel_add_finrank_le_of_vecMulVec_mem`, if
\(D < 2 \dim_{\mathbb{C}} K_F\), then
\(\dim_{\mathbb{C}}(Q^T W_X Q) \le (\operatorname{rank}(Q) - 1)^2\). -/
theorem finrank_outputCompression_le_of_lt_two_mul_leftKernel {ι : Type*} (K : ι → Mat)
    {X P : Mat} (hX : IsUnit X) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKrank : ∀ A ∈ wordSpan K 1, P * A = 0 → A ≠ 0 → (1 - P).rank ≤ A.rank)
    (hK : D < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ Mat)) :
    Module.finrank ℂ (((Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K X)).map
      (rectTwoSidedMul (1 - P)ᵀ (1 - P))) ≤ ((1 - P).rank - 1) ^ 2 := by
  have hQidem : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.mul_sub, Matrix.sub_mul, hPidem]
  rw [sq]
  nth_rw 1 [← rank_transpose (1 - P)]
  refine finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 - P)ᵀ) (B := 1 - P) (t := 1)
    (by rintro _ ⟨M, _, rfl⟩; exact ⟨M, rfl⟩) ?_
  rintro _ ⟨M, hM, rfl⟩ hne
  change 1 < ((1 - P)ᵀ * M * (1 - P)).rank
  by_contra hle
  obtain ⟨a, b, ha, hb, haQ, hbQ, hMab⟩ := exists_eq_vecMulVec_star_of_rank_eq_one
    (R := (1 - P)ᵀ) (Q := 1 - P) (Z := (1 - P)ᵀ * M * (1 - P)) (by simp [hPh])
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hQidem])
    (by rw [Matrix.mul_assoc, hQidem]) (le_antisymm (not_lt.1 hle) (one_le_rank_of_ne_zero hne))
  have h := two_mul_finrank_leftKernel_add_finrank_le_of_vecMulVec_mem K hX hPh hKrank (by omega)
    hb hbQ (F := Submodule.span ℂ {a})
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨a, haQ⟩)) (finrank_span_singleton ha).ge
    fun a' ha' ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha'
      rw [smul_vecMulVec, ← hMab]
      exact Submodule.smul_mem _ _ ⟨M, hM, rfl⟩
  rw [finrank_span_singleton ha] at h
  omega

/-- Under the hypotheses of `two_mul_finrank_leftKernel_add_finrank_le_of_vecMulVec_mem`, if
\(1 \le s < \operatorname{rank}(Q)\) and
\(D + s + 1 < 2 \dim_{\mathbb{C}} K_F + \operatorname{rank}(Q)\), then
\(\dim_{\mathbb{C}}(Q^T W_X Q) + s + 1 < \operatorname{rank}(Q)^2\). -/
theorem finrank_outputCompression_add_lt {ι : Type*} (K : ι → Mat)
    {X P : Mat} (hX : IsUnit X) (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hKrank : ∀ A ∈ wordSpan K 1, P * A = 0 → A ≠ 0 → (1 - P).rank ≤ A.rank)
    {s : ℕ} (hs : 1 ≤ s) (hsQ : s < (1 - P).rank)
    (hK : D + s + 1 < 2 * Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ Mat) + (1 - P).rank) :
    Module.finrank ℂ (((Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K X)).map
      (rectTwoSidedMul (1 - P)ᵀ (1 - P))) + s + 1 < (1 - P).rank ^ 2 := by
  by_contra hlt
  have hQh : (1 - P)ᴴ = 1 - P := by simp [hPh]
  have hQidem : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hQtr : (1 - P)ᵀ.rank = (1 - P).rank := rank_transpose _
  obtain ⟨b, hb, hbQ, F, hF, hFdim, hab⟩ := exists_vecMulVec_mem_of_finrank_ge
    (R := (1 - P)ᵀ) (Q := 1 - P) (congrArg transpose hQh)
    (by rw [← transpose_mul, hQidem]) hQh hQidem
    (U := ((Matrix.traceBilinForm (Fin D)).orthogonal (twoCopyOutputSupport K X)).map
      (rectTwoSidedMul (1 - P)ᵀ (1 - P)))
    (by rintro _ ⟨M, _, rfl⟩; exact ⟨M, rfl⟩) (c := s + 1) (s := s)
    (by rw [hQtr, ← sq]; omega) (by rw [hQtr, Nat.add_sub_cancel_left]; omega)
  have hQD := rank_le_width (1 - P)
  have h := two_mul_finrank_leftKernel_add_finrank_le_of_vecMulVec_mem K hX hPh hKrank (by omega)
    hb hbQ hF (by omega) hab
  omega

/-! ### Theorem C2: Right-kernel ceiling at \(D = 8\) two-shot -/

/-- **Right-kernel ceiling at \(D = 8\) two-shot (Theorem C2, without trace preservation).**
If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\) and admits a two-shot zero-error bit,
then for every rank-\(4\) orthogonal projection \(P \in M_8(\mathbb{C})\),
\(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \le 4\). -/
theorem finrank_rightKernel_le_four_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {P : Matrix (Fin 8) (Fin 8) ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4) :
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) ≤ 4 := by
  by_contra hlt
  have hKP5 : 5 ≤ Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
      Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) := by omega
  have hno3 := four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank :=
    fun A hA hAP hAne ↦ by
      have hAle : A.rank ≤ (1 - P).rank :=
        (show A * (1 - P) = A by simp [Matrix.mul_sub, hAP]) ▸ Matrix.rank_mul_le_right A (1 - P)
      have := hno3 A hA hAne; omega
  obtain ⟨B, ⟨hB, hBP⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _) ≠ ⊥ from
      fun h0 ↦ by rw [h0, finrank_bot] at hKP5; omega)
  have hB4 : B.rank = 4 := (hKPrank B hB hBP hBne).trans hQ4
  have hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin :=
    range_eq_ker_of_mul_eq_zero hBP (by omega)
  have hq9 := finrank_range_projCompress_le K hPh hPidem hKPrank (by omega)
  rw [hQ4] at hq9
  obtain ⟨hdimW, _, _, hU'le, hKBle, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hWP4 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P) ≤ 4 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := P) (t := 2)
      (U := projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P)
      (fun Z hZ ↦ ⟨Z, by change P * Z * P = Z; rw [hZ.2.1, hZ.2.2]⟩) (fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega)
    rw [hP4] at h; exact h
  rw [hB4, hP4] at hU'le hKBle; have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit

/-! ### Theorem C3: Left-kernel ceiling via transpose output-support compression -/

private lemma finrank_orth_twoCopyOutputSupport_le_thirty {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    {X P : Matrix (Fin 8) (Fin 8) ℂ} (hX : IsUnit X)
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank)
    (hKF5 : 5 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ))) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ≤ 30 := by
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem hPidem, hP4]
  have hQt4 : (1 - P)ᵀ.rank = 4 := (rank_transpose _).trans hQ4
  have hX0 : X ≠ 0 := fun h0 ↦ by simp [h0] at hX
  set W : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ) :=
    (Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)
  have h₁ : Module.finrank ℂ (W.map (rectTwoSidedMul (1 - P)ᵀ (1 - P))) ≤ 9 := by
    have h := finrank_outputCompression_le_of_lt_two_mul_leftKernel K hX hPh hPidem
      (fun A hA _ hAne ↦ hQ4.trans_le (hno3 A hA hAne)) (by omega)
    rwa [hQ4] at h
  obtain ⟨B, ⟨hB, hPB⟩, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P)) fun h0 ↦ by
      rw [h0, finrank_bot] at hKF5; omega
  have hBQ : Bᵀ * (1 - P)ᵀ = Bᵀ := by
    rw [← transpose_mul, Matrix.sub_mul, Matrix.one_mul, show P * B = 0 from hPB, sub_zero]
  have hB4 : Bᵀ.rank = 4 := (hBQ ▸ (rank_mul_le_right Bᵀ (1 - P)ᵀ).trans_eq hQt4).antisymm
    ((rank_transpose B).symm ▸ hno3 B hB hBne)
  set W₀ := W ⊓ LinearMap.ker (rectTwoSidedMul (1 - P)ᵀ (1 - P))
  have h₂ : Module.finrank ℂ (W₀.map (LinearMap.mulLeft ℂ Bᵀ)) ≤ 9 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Bᵀ) (B := P) (t := 1)
      (U := W₀.map (LinearMap.mulLeft ℂ Bᵀ))
      (by
        rintro _ ⟨M, hM, rfl⟩
        refine ⟨M, ?_⟩
        have h0 : Bᵀ * M * (1 - P) = 0 := by
          rw [← hBQ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ M,
            show (1 - P)ᵀ * M * (1 - P) = 0 from hM.2, Matrix.mul_zero]
        rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
        exact h0.symm)
      (by
        rintro _ ⟨M, hM, rfl⟩ hne
        exact one_lt_rank_mul_of_forall_trace_eq_zero K hPI hX
          (fun A hA ↦ (mem_orth_twoCopyOutputSupport_iff K X M).1 hM.1 A hA B hB) hne)
    rwa [hB4, hP4] at h
  have h₃ := finrank_inf_ker_mulLeft_le_of_three_le_rank (S := W₀) (P := 1) Bᵀ
    (fun Z _ ↦ Matrix.one_mul Z) fun Z hZ hne ↦
      (twoCopySupport_rank_bounds K hPI hX0 hne
        ((mem_orth_twoCopyOutputSupport_iff K X Z).1 hZ.1)).1
  rw [Matrix.mul_one, hB4, rank_one_mat] at h₃
  have h₄ := finrank_map_add_inf_ker W (rectTwoSidedMul (1 - P)ᵀ (1 - P))
  change _ + Module.finrank ℂ W₀ = _ at h₄
  have h₅ := finrank_map_add_inf_ker W₀ (LinearMap.mulLeft ℂ Bᵀ)
  omega

/-- **Left-kernel ceiling at \(D = 8\) two-shot (Theorem C3, without trace preservation).**
If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\) and admits a two-shot zero-error bit,
then for every rank-\(4\) orthogonal projection \(P \in M_8(\mathbb{C})\),
\(\dim_{\mathbb{C}}\{A \in S_1(K) : P A = 0\} \le 4\). -/
theorem finrank_leftKernel_le_four_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K))
    {P : Matrix (Fin 8) (Fin 8) ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4) :
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) ≤ 4 := by
  by_contra hlt
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  have hno3 := four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit
  have hWX30 := finrank_orth_twoCopyOutputSupport_le_thirty K hPI
    ((isUnit_iff_rank_eq_card X).2 hX8) hPh hPidem hP4 hno3 (by omega)
  have hWY30 := finrank_orth_twoCopyOutputSupport_le_thirty K hPI
    ((isUnit_iff_rank_eq_card Y).2 hY8) hPh hPidem hP4 hno3 (by omega)
  have h64 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.1
  omega

/-! ### Theorem C4: \(\dim_{\mathbb{C}} W + r \le 48\) and \(D = 8\) two-shot closures -/

lemma exists_rank_four_mem_wordSpan_one_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ B ∈ wordSpan K 1, B.rank = 4 := by
  have hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K), Z.rank = 3 := by
    by_contra hall; push Not at hall
    exact not_hasKShotZeroErrorBit_two_of_rank_ge_four_of_le_ten (by omega) K
      (fun Z hZ hZne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
        have := hall Z hZ; omega) hbit
  obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
  obtain ⟨B, hB, hBne, _, hBle⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  have hgt3 : 4 ≤ B.rank :=
    four_le_rank_of_mem_wordSpan_one_of_twoShot (le_refl 8) K hPI hbit _ hB hBne
  have hne5 : B.rank ≠ 5 := fun h5 ↦
    not_hasKShotZeroErrorBit_two_of_eq_eight_of_exists_rank_five K hPI hB h5 hbit
  exact ⟨B, hB, by omega⟩

private lemma finrank_orth_le_add_leftKernel_of_eq_eight {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    {B : Matrix (Fin 8) (Fin 8) ℂ} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) +
        krausRank K ≤
      44 + Module.finrank ℂ
        (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) :
          Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) := by
  set W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
  have hrn := finrank_map_add_inf_ker W (LinearMap.mulLeft ℂ B)
  have hran_le : Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ B)) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ _) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦
      hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hker_le := finrank_inf_ker_mulLeft_le_of_three_le_rank (S := W) (P := 1) B
    (fun Z _ ↦ Matrix.one_mul Z) fun Z hZ hne ↦
      rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        (LinearMap.BilinForm.mem_orthogonal_iff.1 hZ)
  rw [Matrix.mul_one, hB4, rank_one_mat] at hker_le
  have heq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_conjTranspose K B
  rw [hB4] at heq
  omega

/-- **Coupled codimension-Kraus-rank ceiling at \(D = 8\) two-shot (Theorem C4, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_8(\mathbb{C})\) and admits a two-shot
zero-error bit, then \(\dim_{\mathbb{C}} S(K)^\perp + \operatorname{krausRank}(K) \le 48\). -/
theorem finrank_orthogonal_confusabilitySpan_add_krausRank_le_fortyEight_of_twoShot_eq_eight
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) +
      krausRank K ≤ 48 := by
  obtain ⟨B, hB, hB4⟩ := exists_rank_four_mem_wordSpan_one_of_twoShot_eq_eight K hPI hbit
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hle4 :=
    finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hPh hPidem
      (hPrank.trans ((Matrix.finrank_range_mulVecLin B).trans hB4))
  have hmain := finrank_orth_le_add_leftKernel_of_eq_eight K hPI hB hB4
  rw [ker_mulLeft_conjTranspose_eq_of_range_eq hPh hPrange] at hmain; omega

/-- **Complete \(D = 8, \operatorname{krausRank}(K) \ge 17\) two-shot zero-error closure (without
trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_seventeen_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hr : 17 ≤ krausRank K) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  have h48 :=
    finrank_orthogonal_confusabilitySpan_add_krausRank_le_fortyEight_of_twoShot_eq_eight K hPI hbit
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit

/-- **Unconditional \(D = 8\), codimension-\(\ge 34\) two-shot zero-error closure (without trace
preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyFour_le_codim {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : Module.finrank ℂ (confusabilitySpan K) + 34 ≤ 8 ^ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  have h48 :=
    finrank_orthogonal_confusabilitySpan_add_krausRank_le_fortyEight_of_twoShot_eq_eight K hPI hbit
  have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K; omega

/-- **Codimension-\(32\) forcing at \(D = 8, \operatorname{krausRank}(K) \ge 16\) two-shot
(without trace preservation).** -/
theorem
    finrank_orthogonal_confusabilitySpan_eq_thirtyTwo_of_twoShot_eq_eight_of_sixteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 16 ≤ krausRank K)
    (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) = 32 ∧
      krausRank K = 16 := by
  have h48 :=
    finrank_orthogonal_confusabilitySpan_add_krausRank_le_fortyEight_of_twoShot_eq_eight K hPI hbit
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  have hge32 :
      32 ≤ Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) := by
    by_contra hlt
    exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit
  omega

/-- **\(D = 8, r \ge 16\) two-shot closure when a rank-\(4\) Kraus operator has
\(\dim_{\mathbb{C}} W_P \le 3\) (without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_projSupported_le_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 16 ≤ krausRank K)
    {B P : Matrix (Fin 8) (Fin 8) ℂ} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hWP3 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)) P) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  have hSgt : ∀ A ∈ confusabilitySpan K, A ≠ 0 → 2 < A.rank := fun A hA hAne ↦
    Nat.lt_of_lt_of_le (by decide)
      (three_le_rank_of_mem_confusabilitySpan_of_fullRank_twoShot K hPI hX8 hY8 horth hA hAne)
  obtain ⟨P', hP'h, hP'idem, hP'rank, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  have hle4 :=
    finrank_leftKernel_le_four_of_twoShot_eq_eight K hPI hbit hP'h hP'idem
      (hP'rank.trans ((Matrix.finrank_range_mulVecLin B).trans hB4))
  have hBW_le : Module.finrank ℂ (((Matrix.traceBilinForm (Fin 8)).orthogonal
      (confusabilitySpan K)).map (LinearMap.mulLeft ℂ B)) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ _) :=
    Submodule.finrank_mono fun _ ⟨Z, hZW, hEq⟩ ↦
      hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  have hVeq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq K hP'h hP'range
  rw [hB4] at hVeq
  have hinv := finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt
    K hSgt hPh hPidem hPrange
  dsimp only at hinv; rw [hB4] at hinv
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit

/-- **\(D = 8, r \ge 16\) two-shot closure when a rank-\(4\) Kraus operator has left-kernel
dimension at most \(3\) (without trace preservation).** Equivalently, the right kernel
\(\{M \in S_1(K)^\dagger : M B = 0\}\) has dimension at most \(3\). -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 16 ≤ krausRank K)
    {B : Matrix (Fin 8) (Fin 8) ℂ} (hB : B ∈ wordSpan K 1) (hB4 : B.rank = 4)
    (hK3 : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  have hmain := finrank_orth_le_add_leftKernel_of_eq_eight K hPI hB hB4
  have hadd := finrank_orthogonal_confusabilitySpan_add_finrank_sq K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega)

end Kraus

end
