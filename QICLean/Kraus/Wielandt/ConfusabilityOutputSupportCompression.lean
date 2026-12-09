/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityDualCompression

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

**Scope restriction (general dimension \(D \ge 6\)):** slashes the open \(D = 8\) two-shot window
to \(r \in \{15, 16\}\) with \(32 \le \dim_{\mathbb{C}} W \le 33\) (\(\dim_{\mathbb{C}} W = 32\) at
\(r = 16\)); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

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

private lemma one_le_rank_of_ne_zero_os {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin M).trans (by omega))
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_os : (1 : Mat).rank = D := by
  rw [Matrix.rank_one, Fintype.card_fin]

private lemma finrank_orth_add_confSpan_os {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have := htot ▸ Submodule.finrank_le (confusabilitySpan K); omega

private lemma conjTranspose_mul_mem_confSpan_os {ι : Type*} (K : ι → Mat)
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

private lemma finrank_eq_of_conjLinearEquiv {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (e : E ≃ₗ⋆[ℂ] F) : Module.finrank ℂ E = Module.finrank ℂ F := by
  let eR : E ≃ₗ[ℝ] F :=
    { e with
      map_smul' := fun r x ↦ by
        change e ((r : ℂ) • x) = (r : ℂ) • e x
        rw [e.map_smulₛₗ]; simp }
  have h1 := Module.finrank_mul_finrank ℝ ℂ E
  have h2 := Module.finrank_mul_finrank ℝ ℂ F
  have h3 := eR.finrank_eq
  rw [Complex.finrank_real_complex] at h1 h2; omega

private lemma finrank_eq_of_conjTranspose_iff_os {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U :=
  (finrank_eq_of_conjLinearEquiv
    { toFun := fun x ↦ ⟨x.valᴴ, hUV x.val x.property⟩
      invFun := fun y ↦ ⟨y.valᴴ, hVU y.val y.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.conjTranspose_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.conjTranspose_smul])
      left_inv := fun _ ↦ Subtype.ext (Matrix.conjTranspose_conjTranspose _)
      right_inv := fun _ ↦ Subtype.ext (Matrix.conjTranspose_conjTranspose _) }).symm

private lemma rank_one_sub_idem_os {P : Mat} (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPidem,
        sub_self, Matrix.zero_mulVec],
      fun hv ↦ ⟨v, by rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        show P *ᵥ v = 0 from hv, sub_zero]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  simp only [← Matrix.finrank_range_mulVecLin]
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

private lemma proj_mul_eq_self_of_col_mem_range_os {P Z : Mat} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  have hfix : P *ᵥ Z.col j = Z.col j := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
  exact (show (P * Z) i j = (P *ᵥ Z.col j) i by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl).trans
    (congrFun hfix i)

private lemma exists_reshaped_twoShot_ortho_os {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
        (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  have hne_of : ∀ f : (Fin 2 → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
      exact congrFun (congrFun h0 (x 0)) (x 1)
  refine ⟨Matrix.of fun c d ↦ ψ ![c, d], Matrix.of fun a b ↦ φ ![a, b],
    hne_of ψ hψ, hne_of φ hφ, fun A hA B hB ↦ ?_⟩
  exact (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] (fun j ↦ by fin_cases j <;> simpa))

private lemma twoShot_ortho_swap_os {ι : Type*} (K : ι → Mat) {X Y : Mat}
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

private lemma mem_orth_twoCopyOutputSupport_iff {ι : Type*} (K : ι → Mat) (X M : Mat) :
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

private lemma ker_mulLeft_conjTranspose_eq_proj_os {B P : Mat}
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P) := by
  ext A; simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]; constructor
  · intro hBhA; ext i j
    obtain ⟨v, hv⟩ : P.col i ∈ LinearMap.range B.mulVecLin :=
      hPrange ▸ ⟨Pi.single i 1, by ext a; simp⟩
    have hProw : ∀ k, P i k = star (P k i) := fun k ↦ by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPh.symm i) k
    have h1 : (P * A) i j = dotProduct (star (P.col i)) (A.col j) := by
      simp [Matrix.mul_apply, dotProduct, Matrix.col_apply, hProw]
    have h2 : Bᴴ *ᵥ A.col j = 0 := by
      rw [← Matrix.mulVec_single_one A j, Matrix.mulVec_mulVec, hBhA, Matrix.zero_mulVec]
    rw [h1, ← hv, Matrix.mulVecLin_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      h2, dotProduct_zero]; rfl
  · intro hPA
    have hPB : P * B = B := proj_mul_eq_self_of_col_mem_range_os hPidem
      fun b ↦ hPrange.symm ▸ ⟨Pi.single b 1, by ext c; simp⟩
    have hBhP : Bᴴ * P = Bᴴ := by
      simpa only [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hPB
    rw [← hBhP, Matrix.mul_assoc, hPA, Matrix.mul_zero]

private lemma mulVec_eq_self_of_mul_vecMulVec {R : Mat} {u w : Fin D → ℂ}
    (hw : w ≠ 0) (h : R * vecMulVec u w = vecMulVec u w) : R *ᵥ u = u := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw; funext i
  have hent := congrFun (congrFun h i) j₀
  rw [Matrix.mul_vecMulVec, vecMulVec_apply, vecMulVec_apply] at hent
  exact mul_right_cancel₀ hj₀ hent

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
      have h1 := twoShot_ortho_swap_os K horth (A₂ᴴ * A₁)
        (conjTranspose_mul_mem_confSpan_os K hA₂ hA₁)
        (B₂ᴴ * B₁) (conjTranspose_mul_mem_confSpan_os K hB₂ hB₁)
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
    conjTranspose_mem_orth_twoCopyOutputSupport K (twoShot_ortho_swap_os K horth)
  let OXh : Submodule ℂ Mat :=
    { carrier := {N | Nᴴ ∈ OX}, zero_mem' := by simp
      add_mem' := fun h1 h2 ↦ by
        change (_ + _)ᴴ ∈ OX; rw [Matrix.conjTranspose_add]; exact OX.add_mem h1 h2
      smul_mem' := fun _ _ h ↦ by
        change (_ • _)ᴴ ∈ OX; rw [Matrix.conjTranspose_smul]; exact OX.smul_mem _ h }
  have hOXh_fin : Module.finrank ℂ OXh = Module.finrank ℂ OX :=
    finrank_eq_of_conjTranspose_iff_os (fun _ hM ↦ by simpa [OXh] using hM) (fun _ hM ↦ hM)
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
  have hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank := fun A hA hAne ↦ by
    by_contra hle; exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hA hAne (by omega) hbit
  have hQ4 : (1 - P).rank = 4 := by rw [rank_one_sub_idem_os hPidem, hP4]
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
    Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        show B * P = 0 from hBP, Matrix.zero_mulVec]) (by
      have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      simp only [Matrix.finrank_range_mulVecLin] at hrn ⊢; omega)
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
  rw [hB4, hP4] at hU'le hKBle; have hadd := finrank_orth_add_confSpan_os K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit

/-! ### Theorem C3: Left-kernel ceiling via transpose output-support compression -/

private lemma inj_on_range_of_mul_proj_zero_rank_os {P A : Mat}
    (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  set Q : Mat := 1 - P
  have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
  let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, Matrix.mulVec_mulVec, hAQ]⟩⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
  have hker_bot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
    simp only [Matrix.finrank_range_mulVecLin] at hgrn
    change A.rank + Module.finrank ℂ (LinearMap.ker g) = Q.rank at hgrn; omega)
  intro v hv hAv
  have hmem : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
  rw [hker_bot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem

private lemma finrank_orth_twoCopyOutputSupport_le_thirty {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    {X P : Matrix (Fin 8) (Fin 8) ℂ} (hX8 : X.rank = 8)
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hP4 : P.rank = 4)
    (hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank)
    (hKF5 : 5 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ))) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)) ≤ 30 := by
  set KF : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ) :=
    wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P)
  set QF : Matrix (Fin 8) (Fin 8) ℂ := 1 - P
  set RF : Matrix (Fin 8) (Fin 8) ℂ := QFᵀ
  set PFt : Matrix (Fin 8) (Fin 8) ℂ := Pᵀ
  have hQFh : QFᴴ = QF := by simp [QF, hPh]
  have hQFidem : QF * QF = QF := by simp [QF, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hQF4 : QF.rank = 4 := by rw [rank_one_sub_idem_os hPidem, hP4]
  have hRFidem : RF * RF = RF := by
    rw [show RF * RF = (QF * QF)ᵀ by simp [RF, Matrix.transpose_mul], hQFidem]
  have hRF4 : RF.rank = 4 := Matrix.rank_transpose QF ▸ hQF4
  have hPFt4 : PFt.rank = 4 := Matrix.rank_transpose P ▸ hP4
  have hRF_sub : 1 - RF = PFt := (eq_sub_of_add_eq' (show RF + PFt = 1 by simp [RF, PFt, QF])).symm
  have hXinj : Function.Injective X.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    simp only [Matrix.finrank_range_mulVecLin] at hrn
    change X.rank + _ = 8 at hrn; omega
  have hXne : X ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hX8; omega
  have hKF_QF : ∀ A ∈ KF, QF * A = A := fun A hA ↦ by
    simp [QF, Matrix.sub_mul, show P * A = 0 from hA.2]
  have hKF_RF : ∀ B ∈ KF, Bᵀ * RF = Bᵀ := fun B hB ↦ by
    simpa only [Matrix.transpose_mul, RF] using congrArg Matrix.transpose (hKF_QF B hB)
  have hKF_inj : ∀ A ∈ KF, A ≠ 0 →
      ∀ v ∈ LinearMap.range QF.mulVecLin, Aᴴ *ᵥ v = 0 → v = 0 := fun A hA hAne ↦ by
    have hAhP : Aᴴ * P = 0 := by
      simpa only [Matrix.conjTranspose_mul, hPh, Matrix.conjTranspose_zero] using
        congrArg Matrix.conjTranspose (show P * A = 0 from hA.2)
    have hArank : Aᴴ.rank = QF.rank := by
      rw [Matrix.rank_conjTranspose]
      have hAle : A.rank ≤ QF.rank := (hKF_QF A hA) ▸ Matrix.rank_mul_le_left QF A
      have hAge := hno3 A hA.1 hAne; omega
    exact inj_on_range_of_mul_proj_zero_rank_os hAhP hArank
  have hstar_mulVec_trans : ∀ (M : Matrix (Fin 8) (Fin 8) ℂ) (u : Fin 8 → ℂ),
      star (Mᵀ *ᵥ u) = Mᴴ *ᵥ star u := fun M u ↦ by
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hQF_star_u : ∀ u : Fin 8 → ℂ, RF *ᵥ u = u → QF *ᵥ star u = star u := fun u hu ↦ by
    calc QF *ᵥ star u = QFᴴ *ᵥ star u := by rw [hQFh]
      _ = star (RF *ᵥ u) := (hstar_mulVec_trans QF u).symm
      _ = star u := by rw [hu]
  set WX : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ) :=
    (Matrix.traceBilinForm (Fin 8)).orthogonal (twoCopyOutputSupport K X)
  let f₁ : WX →ₗ[ℂ] Matrix (Fin 8) (Fin 8) ℂ := (rectTwoSidedMul RF QF).domRestrict WX
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker f₁
  have hran₁_rank : ∀ Z ∈ LinearMap.range f₁, Z ≠ 0 → 1 < Z.rank := by
    rintro _ ⟨⟨M, hMW⟩, rfl⟩ hne; by_contra hle
    have hpos : 1 ≤ (RF * M * QF).rank := one_le_rank_of_ne_zero_os hne
    change ¬ 1 < (RF * M * QF).rank at hle
    obtain ⟨u, w, hu, hw, hEq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (RF * M * QF) (by omega)
    let v : Fin 8 → ℂ := star w
    have hv : v ≠ 0 := fun h0 ↦ hw (by simpa [v] using congrArg star h0)
    have hEq' : RF * M * QF = vecMulVec u (star v) := by rw [hEq, star_star]
    have huRF : RF *ᵥ u = u := mulVec_eq_self_of_mul_vecMulVec (star_ne_zero.mpr hv) (by
      rw [← hEq', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRFidem])
    have hvQF : QF *ᵥ v = v := mulVec_eq_self_of_mul_vecMulVec (star_ne_zero.mpr hu) (by
      have hconj := congrArg Matrix.conjTranspose
        (show vecMulVec u (star v) * QF = vecMulVec u (star v) by
          rw [← hEq', Matrix.mul_assoc (RF * M), hQFidem])
      have hvv : (vecMulVec u (star v))ᴴ = vecMulVec v (star u) := by
        ext i j; simp [vecMulVec_apply, mul_comm]
      simpa only [Matrix.conjTranspose_mul, hQFh, hvv] using hconj)
    have horth_AB : ∀ A ∈ KF, ∀ B ∈ KF,
        dotProduct (star (Aᴴ *ᵥ v)) (X *ᵥ (Bᵀ *ᵥ u)) = 0 := fun A hA B hB ↦ by
      have htr0 : (M * (A * X * Bᵀ)).trace = 0 :=
        (mem_orth_twoCopyOutputSupport_iff K X M).mp hMW A hA.1 B hB.1
      have hcyc : (M * (A * X * Bᵀ)).trace = ((RF * M * QF) * (A * X * Bᵀ)).trace := by
        calc (M * (A * X * Bᵀ)).trace
            = (M * ((QF * A) * X * (Bᵀ * RF))).trace := by rw [hKF_QF A hA, hKF_RF B hB]
          _ = ((RF * M * QF) * (A * X * Bᵀ)).trace := by
                rw [Matrix.mul_assoc RF, Matrix.mul_assoc RF, Matrix.trace_mul_comm RF]
                simp only [Matrix.mul_assoc]
      rw [hcyc, hEq', Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        at htr0
      have hAv : star (Aᴴ *ᵥ v) = Aᵀ *ᵥ star v := by
        simpa [star_star] using (congrArg star (hstar_mulVec_trans A (star v))).symm
      rw [hAv, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]; exact htr0
    let eLp : EuclideanSpace ℂ (Fin 8) ≃ₗ[ℂ] (Fin 8 → ℂ) := WithLp.linearEquiv 2 ℂ (Fin 8 → ℂ)
    let Φ₁ : KF →ₛₗ[starRingEnd ℂ] EuclideanSpace ℂ (Fin 8) :=
      { toFun := fun A ↦ eLp.symm (A.valᴴ *ᵥ v)
        map_add' := fun _ _ ↦ by simp [Matrix.conjTranspose_add, Matrix.add_mulVec]
        map_smul' := fun _ _ ↦ by simp [Matrix.conjTranspose_smul, Matrix.smul_mulVec] }
    let Φ₂ : KF →ₗ[ℂ] EuclideanSpace ℂ (Fin 8) :=
      { toFun := fun B ↦ eLp.symm (X *ᵥ (B.valᵀ *ᵥ u))
        map_add' := fun _ _ ↦ by simp [Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec_add]
        map_smul' := fun _ _ ↦ by
          simp [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul] }
    have hΦ₁_inj : Function.Injective Φ₁ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ h0; apply Subtype.ext; dsimp only
      by_contra hAne
      exact hv (hKF_inj A hA hAne v ⟨v, hvQF⟩ (by simpa [Φ₁] using congrArg eLp h0))
    have hΦ₂_inj : Function.Injective Φ₂ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨B, hB⟩ h0; apply Subtype.ext; dsimp only
      by_contra hBne
      have hXB : X.mulVecLin (Bᵀ *ᵥ u) = X.mulVecLin 0 := by
        rw [map_zero]; exact by simpa [Φ₂] using congrArg eLp h0
      have hBhu : Bᴴ *ᵥ star u = 0 := by rw [← hstar_mulVec_trans B u, hXinj hXB, star_zero]
      exact (star_ne_zero.mpr hu) (hKF_inj B hB hBne (star u) ⟨star u, hQF_star_u u huRF⟩ hBhu)
    have hle_orth : LinearMap.range Φ₂ ≤ (LinearMap.range Φ₁)ᗮ := by
      rintro _ ⟨⟨B, hB⟩, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨⟨A, hA⟩, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact horth_AB A hA B hB
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range Φ₁)
    rw [finrank_euclideanSpace_fin] at hsum
    have hdim₁ := (finrank_eq_of_conjLinearEquiv (LinearEquiv.ofInjective Φ₁ hΦ₁_inj)).symm
    have hdim₂ := LinearMap.finrank_range_of_inj hΦ₂_inj
    have := Submodule.finrank_mono hle_orth; omega
  have hran₁_le : Module.finrank ℂ (LinearMap.range f₁) ≤ 9 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := RF) (B := QF) (t := 1)
      (U := LinearMap.range f₁) (by rintro _ ⟨⟨M, _⟩, rfl⟩; exact ⟨M, rfl⟩) hran₁_rank
    rw [hRF4, hQF4] at h; omega
  let WX₀ := (LinearMap.ker f₁).map WX.subtype
  have hWX₀_fin : Module.finrank ℂ WX₀ = Module.finrank ℂ (LinearMap.ker f₁) :=
    Submodule.finrank_map_subtype_eq WX (LinearMap.ker f₁)
  have hWX₀_mem : ∀ M, M ∈ WX₀ ↔ M ∈ WX ∧ RF * M * QF = 0 := fun M ↦ by
    simp only [WX₀, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f₁, rectTwoSidedMul, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨by rintro ⟨⟨M, hMW⟩, h0, rfl⟩; exact ⟨hMW, h0⟩, fun ⟨hMW, h0⟩ ↦ ⟨⟨M, hMW⟩, h0, rfl⟩⟩
  let f₂ := (LinearMap.mulLeft ℂ RF).domRestrict WX₀
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker f₂
  have hKF_ne : KF ≠ ⊥ := fun h0 ↦ by
    have : Module.finrank ℂ KF = 0 := by rw [h0, finrank_bot]
    omega
  obtain ⟨B₀, hB₀KF, hB₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKF_ne
  have hran₂_le : Module.finrank ℂ (LinearMap.range f₂) ≤ 9 := by
    have hle_ran : LinearMap.range f₂ ≤ LinearMap.range (rectTwoSidedMul RF P) := by
      rintro _ ⟨⟨M, hM₀⟩, rfl⟩; refine ⟨M, ?_⟩
      have h1 : RF * M * (QF + P) = RF * M := by simp [QF]
      rw [Matrix.mul_add, ((hWX₀_mem M).mp hM₀).2, zero_add] at h1; exact h1
    have hrank₂ : ∀ Z ∈ LinearMap.range f₂, Z ≠ 0 → 1 < Z.rank := by
      rintro _ ⟨⟨M, hM₀⟩, rfl⟩ hne; by_contra hle
      have hpos : 1 ≤ (RF * M).rank := one_le_rank_of_ne_zero_os hne
      change ¬ 1 < (RF * M).rank at hle
      obtain ⟨u, w, hu, hw, hEq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (RF * M) (by omega)
      have huRF : RF *ᵥ u = u := mulVec_eq_self_of_mul_vecMulVec hw
        (by rw [← hEq, ← Matrix.mul_assoc, hRFidem])
      have hB₀u : B₀ᵀ *ᵥ u ≠ 0 := fun h0 ↦ by
        have h1 : B₀ᴴ *ᵥ star u = 0 := by rw [← hstar_mulVec_trans B₀ u, h0, star_zero]
        exact (star_ne_zero.mpr hu) (hKF_inj B₀ hB₀KF hB₀ne (star u) ⟨star u, hQF_star_u u huRF⟩ h1)
      let z : Fin 8 → ℂ := X *ᵥ (B₀ᵀ *ᵥ u)
      have hz : z ≠ 0 := fun h0 ↦ hB₀u (hXinj (show X.mulVecLin (B₀ᵀ *ᵥ u) = X.mulVecLin 0 by
        rw [map_zero]; exact h0))
      have horth_i : ∀ i : ι, dotProduct (K i *ᵥ z) w = 0 := fun i ↦ by
        have htr0 : (M * (K i * X * B₀ᵀ)).trace = 0 :=
          (mem_orth_twoCopyOutputSupport_iff K X M).mp ((hWX₀_mem M).mp hM₀).1 (K i)
            (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) B₀ hB₀KF.1
        have hcyc : (M * (K i * X * B₀ᵀ)).trace = ((RF * M) * (K i * X * B₀ᵀ)).trace := by
          calc (M * (K i * X * B₀ᵀ)).trace
              = (M * (K i * X * (B₀ᵀ * RF))).trace := by rw [hKF_RF B₀ hB₀KF]
            _ = ((RF * M) * (K i * X * B₀ᵀ)).trace := by
                  rw [Matrix.mul_assoc RF, Matrix.trace_mul_comm RF]; simp only [Matrix.mul_assoc]
        rw [hcyc, hEq, Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at htr0; exact htr0
      have hspread : vectorSpreadSpan K z 1 = ⊤ :=
        (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
          (by simpa only [pow_one] using hPI) z hz
      have horth_all : ∀ y ∈ vectorSpreadSpan K z 1, dotProduct y w = 0 := fun y hy ↦ by
        induction hy using Submodule.span_induction with
        | mem _ hx => obtain ⟨σ, rfl⟩ := hx; simpa [evalWord, List.ofFn_succ] using horth_i (σ 0)
        | zero => simp
        | add _ _ _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
        | smul _ _ _ hx => rw [smul_dotProduct, hx, smul_zero]
      have hw0 : dotProduct (star w) w = 0 := horth_all (star w) (hspread ▸ Submodule.mem_top)
      have hnorm : ∑ a : Fin 8, ‖w a‖ ^ 2 = 0 := by
        have hdot : dotProduct (star w) w = ((∑ a : Fin 8, ‖w a‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hdot] at hw0; exact_mod_cast hw0
      exact hw <| funext fun a ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm a (Finset.mem_univ a)))
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := RF) (B := P) (t := 1)
      hle_ran hrank₂
    rw [hRF4, hP4] at h; omega
  have hker₂_le : Module.finrank ℂ (LinearMap.ker f₂) ≤ 12 := by
    let K₂ := (LinearMap.ker f₂).map WX₀.subtype
    have hK₂_fin : Module.finrank ℂ K₂ = Module.finrank ℂ (LinearMap.ker f₂) :=
      Submodule.finrank_map_subtype_eq WX₀ (LinearMap.ker f₂)
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := PFt) (B := (1 : Matrix (Fin 8) (Fin 8) ℂ)) (t := 2) (U := K₂)
      (by rintro _ ⟨⟨M, _⟩, hRFM, rfl⟩; refine ⟨M, ?_⟩; change PFt * M * 1 = M
          rw [Matrix.mul_one, ← hRF_sub, Matrix.sub_mul, Matrix.one_mul,
            show RF * M = 0 from hRFM, sub_zero])
      (by rintro _ ⟨⟨M, hM₀⟩, _, rfl⟩ hne
          have h3 := (twoCopySupport_rank_bounds K hPI hXne hne
            ((mem_orth_twoCopyOutputSupport_iff K X M).mp ((hWX₀_mem M).mp hM₀).1)).1; omega)
    rw [hK₂_fin, hPFt4, rank_one_mat_os] at h; omega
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
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_os K hbit
  obtain ⟨hX8, hY8⟩ := rank_eq_eight_of_twoShot_ortho_of_eq_eight K hPI hXne hYne horth
  have hno3 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 4 ≤ A.rank := fun A hA hAne ↦ by
    by_contra hle
    exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hA hAne (by omega) hbit
  have hWX30 := finrank_orth_twoCopyOutputSupport_le_thirty K hPI hX8 hPh hPidem hP4 hno3 (by omega)
  have hWY30 := finrank_orth_twoCopyOutputSupport_le_thirty K hPI hY8 hPh hPidem hP4 hno3 (by omega)
  have h64 := (twoCopyOutputSupport_properties_of_twoShot_ortho K hPI hXne hYne horth).2.2.1
  omega

/-! ### Theorem C4: \(\dim_{\mathbb{C}} W + r \le 48\) and \(D = 8\) two-shot closures -/

private lemma finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_of_eq_eight {ι : Type*}
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ)
    {B : Matrix (Fin 8) (Fin 8) ℂ} (hB4 : B.rank = 4) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
          LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) +
      krausRank K =
    32 + Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) := by
  have hsum :=
    finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) B (1 : Matrix (Fin 8) (Fin 8) ℂ)
  dsimp only at hsum
  rw [show (LinearMap.mulLeft ℂ (1 : Matrix (Fin 8) (Fin 8) ℂ)ᴴ).comp (LinearMap.mulRight ℂ B) =
        LinearMap.mulRight ℂ B by ext M i j; simp,
      show (LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (1 : Matrix (Fin 8) (Fin 8) ℂ)ᴴ) =
        LinearMap.mulLeft ℂ B by ext M i j; simp, hB4, rank_one_mat_os] at hsum
  let g := (LinearMap.mulRight ℂ B).domRestrict (conjKrausSpan K)
  have hgrn := LinearMap.finrank_range_add_finrank_ker g
  have hgran : LinearMap.range g = (conjKrausSpan K).map (LinearMap.mulRight ℂ B) := by
    ext M; simp [g, Submodule.mem_map]
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff_os
      (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
  let Ksub := (LinearMap.ker g).map (conjKrausSpan K).subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker g) :=
    Submodule.finrank_map_subtype_eq (conjKrausSpan K) (LinearMap.ker g)
  have hKeq : Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) :
      Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) = Module.finrank ℂ Ksub :=
    finrank_eq_of_conjTranspose_iff_os
      (by rintro _ ⟨⟨M, hM⟩, hMB, rfl⟩; exact ⟨(mem_conjKrausSpan_iff K M).mp hM, by
            change Bᴴ * Mᴴ = 0
            simpa [Matrix.conjTranspose_mul] using
              congrArg Matrix.conjTranspose (show M * B = 0 from hMB)⟩)
      (by rintro A ⟨hA, hBhA⟩
          refine ⟨⟨Aᴴ, (mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA)⟩, ?_, rfl⟩
          change Aᴴ * B = 0
          simpa [Matrix.conjTranspose_mul] using
            congrArg Matrix.conjTranspose (show Bᴴ * A = 0 from hBhA))
  rw [hgran, hfin_conj] at hgrn; omega

private lemma exists_rank_four_mem_wordSpan_one_of_twoShot_eq_eight {ι : Type*} [Fintype ι]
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
  have hgt3 : 4 ≤ B.rank := by
    by_contra hle; exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_three
      (le_refl 8) K hPI hB hBne (by omega) hbit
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
  let W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
  let f : W →ₗ[ℂ] Matrix (Fin 8) (Fin 8) ℂ := (LinearMap.mulLeft ℂ B).domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hran_le : Module.finrank ℂ (LinearMap.range f) ≤
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin 8)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ B) : Submodule ℂ _) :=
    Submodule.finrank_mono fun _ ⟨⟨Z, hZW⟩, hEq⟩ ↦
      hEq ▸ ⟨mul_mem_orth_conjKrausSpan K hB hZW, Z, rfl⟩
  obtain ⟨P, _, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  have hP4 : P.rank = 4 := by
    have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrnB
    simp only [Matrix.finrank_range_mulVecLin] at hrnB
    change B.rank + _ = 8 at hrnB; omega
  have hker_le : Module.finrank ℂ (LinearMap.ker f) ≤ 12 := by
    let KB := (LinearMap.ker f).map W.subtype
    have hKB_fin : Module.finrank ℂ KB = Module.finrank ℂ (LinearMap.ker f) :=
      Submodule.finrank_map_subtype_eq W (LinearMap.ker f)
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := P) (B := (1 : Matrix (Fin 8) (Fin 8) ℂ)) (t := 2) (U := KB)
      (by rintro _ ⟨⟨Z, _⟩, hBZ, rfl⟩; refine ⟨Z, ?_⟩; change P * Z * 1 = Z; rw [Matrix.mul_one]
          exact proj_mul_eq_self_of_col_mem_range_os hPidem fun j ↦ by
            rw [hPrange]; change B *ᵥ Z.col j = 0
            rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, show B * Z = 0 from hBZ,
              Matrix.zero_mulVec])
      (by rintro _ ⟨⟨Z, hZW⟩, _, rfl⟩ hne
          have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
            ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW); omega)
    rw [hKB_fin, hP4, rank_one_mat_os] at h; omega
  have heq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_of_eq_eight K hB4
  change Module.finrank ℂ W + krausRank K ≤ _; omega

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
  rw [ker_mulLeft_conjTranspose_eq_proj_os hPh hPidem hPrange] at hmain; omega

/-- **Complete \(D = 8, \operatorname{krausRank}(K) \ge 17\) two-shot zero-error closure (without
trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_eq_eight_of_seventeen_le_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 8) (Fin 8) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hr : 17 ≤ krausRank K) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  have h48 :=
    finrank_orthogonal_confusabilitySpan_add_krausRank_le_fortyEight_of_twoShot_eq_eight K hPI hbit
  have hadd := finrank_orth_add_confSpan_os K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_seventeen_le_krausRank`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_seventeen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 17 ≤ krausRank (block K n)) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_seventeen_le_krausRank (block K n) hPI hr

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
  have hadd := finrank_orth_add_confSpan_os K; omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyFour_le_codim`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_thirtyFour_le_codim
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : Module.finrank ℂ (confusabilitySpan (block K n)) + 34 ≤ 8 ^ 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_thirtyFour_le_codim (block K n) hPI hcodim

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
  have hadd := finrank_orth_add_confSpan_os K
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
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho_os K hbit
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
  have hVeq := finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_of_eq_eight K hB4
  rw [ker_mulLeft_conjTranspose_eq_proj_os hP'h hP'idem hP'range] at hVeq
  have hinv := finrank_orthogonal_confusabilitySpan_le_of_confusabilitySpan_rank_gt
    K hSgt hPh hPidem hPrange
  dsimp only at hinv; rw [hB4] at hinv; have hadd := finrank_orth_add_confSpan_os K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega) hbit

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_projSupported_le_three`. -/
theorem
    not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_sixteen_le_krausRank_of_projSupported_le_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 16 ≤ krausRank (block K n))
    {B P : Matrix (Fin 8) (Fin 8) ℂ} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    (hWP3 : Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan (block K n))) P) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_projSupported_le_three
    (block K n) hPI hr hB hB4 hPh hPidem hPrange hWP3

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
  have hadd := finrank_orth_add_confSpan_os K
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_codim_le_thirtyOne K hPI (by omega)

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_leftKernel_le_three`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_eq_eight_of_sixteen_le_krausRank_of_leftKernel_le_three
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 8) (Fin 8) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) (hr : 16 ≤ krausRank (block K n))
    {B : Matrix (Fin 8) (Fin 8) ℂ} (hB : B ∈ wordSpan (block K n) 1) (hB4 : B.rank = 4)
    (hK3 : Module.finrank ℂ
      (wordSpan (block K n) 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) :
        Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ)) ≤ 3) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_eq_eight_of_sixteen_le_krausRank_of_leftKernel_le_three
    (block K n) hPI hr hB hB4 hK3

end Kraus

end
