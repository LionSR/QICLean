/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound

/-!
# Subspace slices and two-copy output-support rank obstructions

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves two complementary
families of results:

1. **Subspace-restriction Kraus-span bound and five-block ceiling (\(D \le 9\)):** for any matrix
   \(P \in M_D(\mathbb{C})\) of rank \(m \ge 1\), whenever \((D - r)(m - r) < D + m - 1\) some
   \(B \in S_1(K)\) satisfies \(1 \le \operatorname{rank}(B P) \le r\), while the \(P\)-supported
   slice \(W_P = \{Z \in S(K)^\perp : P Z = Z = Z P\}\) satisfies
   \(\dim_{\mathbb{C}} W_P \le (\operatorname{rank}(B P) - 1)(m - 1) +
   (m - \operatorname{rank}(B P) - 2)(m - 2)\). For \(m = 5\) and \(D \le 9\),
   \(2(D - 3) < D + 4\) gives \(\dim_{\mathbb{C}} W_P \le 8\).
2. **Two-copy output-support rank-three obstruction, full-rank outputs on Schmidt-rank-\(\le 2\)
   pure states, and \(D = 8\) rank-\(\le 2\) Kraus two-shot closure:** for any nonzero
   \(Y, M \in M_D(\mathbb{C})\) satisfying \(\operatorname{tr}(M A Y B^T) = 0\) for all
   \(A, B \in S_1(K)\), two-sided rank-nullity on \(S_1(K)\) gives
   \(\operatorname{rank}(M), \operatorname{rank}(Y) \ge 3\) and
   \((\operatorname{rank}(M) - 2)(\operatorname{rank}(Y) - 2) \ge 2\). Consequently:
   * \(E_K^{\otimes 2}(|\varphi\rangle\langle\varphi|)\) is positive definite for every nonzero
     pure state \(|\varphi\rangle \in (\mathbb{C}^D)^{\otimes 2}\) of Schmidt rank at most \(2\);
   * every \(A \in S_1(K)\) of rank at most \(2\) annihilates any reshaped two-shot witness
     \((X, Y)\) on both sides (\(A X = X A^T = A Y = Y A^T = 0\)), closing two-shot zero-error
     vanishing for \(D \le 8\) whenever \(S_1(K)\) contains a nonzero matrix of rank at most \(2\).

**Scope restriction (general dimension \(D \ge 6\)):** the results here prove full-rank two-copy
outputs on all Schmidt-rank-\(\le 2\) pure states in every dimension and close two-shot vanishing
for \(D \le 8\) whenever \(S_1(K^{[n]})\) contains a nonzero matrix of rank \(\le 2\). Two-shot
vanishing for \(D \ge 8\) when \(S_1(K^{[n]})\) avoids rank \(\le 2\) and
\(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\) remains open; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `Kraus.blockProj`, `Kraus.projSupportedSubmodule`.

## Main results

* `Kraus.exists_mem_wordSpan_one_mul_proj_rank_le`,
  `Kraus.finrank_projSupportedSubmodule_le_of_mem_wordSpan_one`,
  `Kraus.finrank_projSupportedSubmodule_le_eight_of_rank_eq_five`.
* `Kraus.twoCopySupport_rank_bounds`,
  `Kraus.posDef_tensorPow_two_of_rank_le_two`,
  `Kraus.mul_eq_zero_of_twoShot_ortho_of_rank_le_two`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_two`,
  `Kraus.not_hasKShotZeroErrorBit_two_pow_of_le_eight_of_exists_rank_le_two`.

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

/-! ### Block projections and supported slices -/

/-- The diagonal orthogonal projection matrix onto the coordinate block
\(\{a \in \operatorname{Fin} D : \mathrm{blk}(a) = r\}\). -/
def blockProj {β : Type*} [DecidableEq β] (blk : Fin D → β) (r : β) : Mat :=
  Matrix.diagonal fun a ↦ if blk a = r then (1 : ℂ) else 0

/-- The slice of a matrix subspace \(W \subseteq M_D(\mathbb{C})\) supported inside a projection
\(P\): \(\{Z \in W : P Z = Z \land Z P = Z\}\). -/
def projSupportedSubmodule (W : Submodule ℂ Mat) (P : Mat) : Submodule ℂ Mat where
  carrier := {Z | Z ∈ W ∧ P * Z = Z ∧ Z * P = Z}
  add_mem' := fun h1 h2 ↦
    ⟨W.add_mem h1.1 h2.1,
      by rw [Matrix.mul_add, h1.2.1, h2.2.1], by rw [Matrix.add_mul, h1.2.2, h2.2.2]⟩
  zero_mem' := ⟨W.zero_mem, by simp, by simp⟩
  smul_mem' := fun c _ hZ ↦
    ⟨W.smul_mem c hZ.1, by rw [Matrix.mul_smul, hZ.2.1], by rw [Matrix.smul_mul, hZ.2.2]⟩

/-! ### Shared local helpers -/

private lemma dotProduct_star_self_eq₂ (v : Fin D → ℂ) :
    dotProduct (star v) v = ((∑ a : Fin D, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma one_le_rank_of_ne_zero₂ {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma conjTranspose_mul_mem_confSpan {ι : Type*} (K : ι → Mat)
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

private lemma conjTranspose_mem_orth_confSpan₂ {ι : Type*} (K : ι → Mat)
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

private def conjKrausSpan₂ {ι : Type*} (K : ι → Mat) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range fun i ↦ (K i)ᴴ)

private lemma one_lt_rank_of_mem_orth_conjKrausSpan₂ {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X : Mat} (hX : X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan₂ K))
    (hXne : X ≠ 0) :
    1 < X.rank := by
  by_contra hle
  have hpos : 1 ≤ X.rank := one_le_rank_of_ne_zero₂ hXne
  obtain ⟨u, w, hu, hw, hXeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one X (by omega)
  let v : Fin D → ℂ := star w
  have hv : v ≠ 0 := fun h0 ↦ hw (by simpa [v] using congrArg star h0)
  have hXeq' : X = vecMulVec u (star v) := by rw [hXeq, star_star]
  have horth_i : ∀ i : ι, dotProduct (K i *ᵥ v) (star u) = 0 := fun i ↦ by
    have htr0 : ((K i)ᴴ * X).trace = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff).mp hX (K i)ᴴ (Submodule.subset_span ⟨i, rfl⟩)
    have htr : ((K i)ᴴ * vecMulVec u (star v)).trace = dotProduct (star (K i *ᵥ v)) u := by
      rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec]
    rw [hXeq', htr] at htr0
    have hs := congrArg star htr0
    rw [star_dotProduct, star_star, star_zero, dotProduct_comm] at hs; exact hs
  have hspread : vectorSpreadSpan K v 1 = ⊤ :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
      (by simpa only [pow_one] using hPI) v hv
  have horth_all : ∀ y ∈ vectorSpreadSpan K v 1, dotProduct y (star u) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨σ, rfl⟩ := hx; simpa [evalWord, List.ofFn_succ] using horth_i (σ 0)
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul _ _ _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hu0 : dotProduct (star u) u = 0 :=
    (dotProduct_comm _ _).trans (horth_all u (hspread ▸ Submodule.mem_top))
  have hnorm : ∑ a : Fin D, ‖u a‖ ^ 2 = 0 := by
    rw [dotProduct_star_self_eq₂] at hu0; exact_mod_cast hu0
  apply hu; funext a
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm a (Finset.mem_univ a)))

private lemma mul_mem_orth_conjKrausSpan₂ {ι : Type*} (K : ι → Mat)
    {B Z : Mat} (hB : B ∈ wordSpan K 1)
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    B * Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan₂ K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Y hY; rw [Matrix.traceBilinForm_apply]
  induction hY using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx; rw [← Matrix.mul_assoc]
      have hmem : (K i)ᴴ * B ∈ confusabilitySpan K :=
        conjTranspose_mul_mem_confSpan K
          (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) hB
      exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ ((K i)ᴴ * B) hmem
  | zero => simp
  | add _ _ _ _ hx hy => simp [Matrix.add_mul, hx, hy]
  | smul _ _ _ hx => simp [hx]

private lemma exists_proj_onto_submodule₂ (S : Submodule ℂ (Fin D → ℂ)) :
    ∃ P : Mat, P.rank = Module.finrank ℂ S ∧ ∀ v ∈ S, P *ᵥ v = v := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let π := S.subtype.comp (Submodule.projectionOnto S C hC)
  let P : Mat := LinearMap.toMatrix' π
  have hP_fix : ∀ v ∈ S, P *ᵥ v = v := fun v hv ↦ by
    change (LinearMap.toMatrix' π) *ᵥ (⟨v, hv⟩ : S) = v
    simp [π, Submodule.projectionOnto_apply_left hC ⟨v, hv⟩]
  have hP_range : LinearMap.range P.mulVecLin = S :=
    le_antisymm (by rintro _ ⟨v, rfl⟩; simp [P, π]) fun v hv ↦ ⟨v, hP_fix v hv⟩
  refine ⟨P, ?_, hP_fix⟩
  rw [← Matrix.finrank_range_mulVecLin, hP_range]

/-! ### Subspace-restriction Kraus-span bound and five-block ceiling -/

/-- **Low-rank Kraus element extraction on a subspace (all dimensions, without trace
preservation).** For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
matrix \(P \in M_D(\mathbb{C})\) of rank \(m \ge 1\), if \((D - r)(m - r) < D + m - 1\) then
some \(B \in S_1(K)\) satisfies \(B P \neq 0\) and \(\operatorname{rank}(B P) \le r\). -/
theorem exists_mem_wordSpan_one_mul_proj_rank_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {P : Mat} {r : ℕ}
    (hm : 1 ≤ P.rank) (hcond : (D - r) * (P.rank - r) < D + P.rank - 1) :
    ∃ B ∈ wordSpan K 1, B * P ≠ 0 ∧ (B * P).rank ≤ r := by
  set m : ℕ := P.rank with hm_def
  have hmD : m ≤ D := Matrix.rank_le_height P
  let bR : Module.Basis (Fin m) ℂ (LinearMap.range P.mulVecLin) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.range P.mulVecLin)
      ((Matrix.finrank_range_mulVecLin P).trans hm_def.symm)
  let ιV : Matrix (Fin D) (Fin m) ℂ := Matrix.of fun i α ↦ (bR α : Fin D → ℂ) i
  have hιV_mulVec : ∀ w : Fin m → ℂ,
      ιV *ᵥ w = ∑ α : Fin m, w α • (bR α : Fin D → ℂ) := fun w ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, ιV, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  have hιV_inj : Function.Injective ιV.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro w hw
    rw [Matrix.mulVecLin_apply, hιV_mulVec] at hw
    funext α
    exact Fintype.linearIndependent_iff.mp bR.linearIndependent w
      (Subtype.ext (by simpa using hw)) α
  have hιV_range : LinearMap.range ιV.mulVecLin = LinearMap.range P.mulVecLin := by
    refine le_antisymm ?_ fun v hv ↦ ?_
    · rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, hιV_mulVec]
      exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (bR α).property
    · refine ⟨fun α ↦ bR.repr ⟨v, hv⟩ α, ?_⟩
      rw [Matrix.mulVecLin_apply, hιV_mulVec]
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (bR.sum_repr ⟨v, hv⟩)
  have hrank_eq : ∀ B : Mat, (B * ιV).rank = (B * P).rank := fun B ↦ by
    have hreq : LinearMap.range (B * ιV).mulVecLin = LinearMap.range (B * P).mulVecLin := by
      ext y; constructor
      · rintro ⟨w, rfl⟩
        have hmem : ιV *ᵥ w ∈ LinearMap.range P.mulVecLin := hιV_range ▸ ⟨w, rfl⟩
        obtain ⟨v, hv⟩ := hmem
        exact ⟨v, by simpa [Matrix.mulVec_mulVec] using congrArg (fun x ↦ B *ᵥ x) hv⟩
      · rintro ⟨v, rfl⟩
        have hmem : P *ᵥ v ∈ LinearMap.range ιV.mulVecLin := hιV_range.symm ▸ ⟨v, rfl⟩
        obtain ⟨w, hw⟩ := hmem
        exact ⟨w, by simpa [Matrix.mulVec_mulVec] using congrArg (fun x ↦ B *ᵥ x) hw⟩
    rw [← Matrix.finrank_range_mulVecLin (B * ιV), ← Matrix.finrank_range_mulVecLin (B * P), hreq]
  let toRect : Mat →ₗ[ℂ] Matrix (Fin D) (Fin m) ℂ :=
    { toFun := fun B ↦ B * ιV
      map_add' := fun _ _ ↦ Matrix.add_mul _ _ _
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  let L : Submodule ℂ (Matrix (Fin D) (Fin m) ℂ) := (wordSpan K 1).map toRect
  let bL : Module.Basis (Fin (Module.finrank ℂ L)) ℂ L := Module.finBasis ℂ L
  let ev : Matrix (Fin m) (Fin D) ℂ →ₗ[ℂ] (Fin (Module.finrank ℂ L) → ℂ) :=
    { toFun := fun X t ↦ ((bL t : Matrix (Fin D) (Fin m) ℂ) * X).trace
      map_add' := fun _ _ ↦ by funext t; simp [Matrix.mul_add]
      map_smul' := fun _ _ ↦ by funext t; simp [Matrix.mul_smul] }
  have hker_rank : ∀ X ∈ LinearMap.ker ev, X ≠ 0 → 1 < X.rank := by
    intro X hXker hXne; by_contra hle
    have hpos : 1 ≤ X.rank := one_le_rank_of_ne_zero₂ hXne
    obtain ⟨u, w, hu, hw, hXeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one X (by omega)
    let v : Fin D → ℂ := ιV *ᵥ u
    have hv : v ≠ 0 := fun h0 ↦ hu (hιV_inj (by simpa [v] using h0))
    have htr0 : ∀ i : ι, (K i * ιV * X).trace = 0 := fun i ↦ by
      have hmemL : K i * ιV ∈ L :=
        ⟨K i, by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩, rfl⟩
      have hrepr : K i * ιV =
          ∑ t : Fin (Module.finrank ℂ L), bL.repr ⟨K i * ιV, hmemL⟩ t •
            (bL t : Matrix (Fin D) (Fin m) ℂ) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          (congrArg Subtype.val (bL.sum_repr ⟨K i * ιV, hmemL⟩)).symm
      rw [hrepr, Matrix.sum_mul, trace_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul,
        show ((bL t : Matrix (Fin D) (Fin m) ℂ) * X).trace = ev X t from rfl,
        hXker, Pi.zero_apply, smul_zero]
    have horth_i : ∀ i : ι, dotProduct (K i *ᵥ v) w = 0 := fun i ↦ by
      have h0 := htr0 i
      rw [hXeq, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, ← Matrix.mulVec_mulVec] at h0
      exact h0
    have hspread : vectorSpreadSpan K v 1 = ⊤ :=
      (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
        (by simpa only [pow_one] using hPI) v hv
    have horth_all : ∀ y ∈ vectorSpreadSpan K v 1, dotProduct y w = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hx =>
          obtain ⟨σ, rfl⟩ := hx; simpa [evalWord, List.ofFn_succ] using horth_i (σ 0)
      | zero => simp
      | add _ _ _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul _ _ _ hx => rw [smul_dotProduct, hx, smul_zero]
    have hw0 : dotProduct (star w) w = 0 := horth_all (star w) (hspread ▸ Submodule.mem_top)
    have hnorm : ∑ a : Fin D, ‖w a‖ ^ 2 = 0 := by
      rw [dotProduct_star_self_eq₂] at hw0; exact_mod_cast hw0
    apply hw; funext a
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm a (Finset.mem_univ a)))
  have hker_le : Module.finrank ℂ (LinearMap.ker ev) ≤ (m - 1) * (D - 1) :=
    finrank_le_mul_sub_of_forall_rank_gt (LinearMap.ker ev) hker_rank
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hdom : Module.finrank ℂ (Matrix (Fin m) (Fin D) ℂ) = m * D := by
    rw [Module.finrank_matrix]; simp
  have hran_le : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ L := by
    simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (LinearMap.range ev)
  have hL_ge : D + m - 1 ≤ Module.finrank ℂ L := by
    have hsum : m * D ≤ Module.finrank ℂ L + Module.finrank ℂ (LinearMap.ker ev) := by omega
    zify [hm, show 1 ≤ D by omega, show 1 ≤ D + m by omega] at hker_le hsum ⊢
    nlinarith
  by_contra hall; push Not at hall
  have hL_rank : ∀ M ∈ L, M ≠ 0 → r < M.rank := by
    rintro _ ⟨B, hB, rfl⟩ hne
    have hBPne : B * P ≠ 0 := fun h0 ↦ by
      have h1 := one_le_rank_of_ne_zero₂ hne
      have h2 := hrank_eq B; rw [h0, Matrix.rank_zero] at h2
      change (B * ιV).rank ≥ 1 at h1; omega
    rw [show toRect B = B * ιV from rfl, hrank_eq B]
    exact hall B hB hBPne
  have hL_le := finrank_le_mul_sub_of_forall_rank_gt L hL_rank
  omega

/-- **Subspace-slice rank-nullity bound (all dimensions, without trace preservation).**
For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), any matrix
\(P \in M_D(\mathbb{C})\), and any \(B \in S_1(K)\), the \(P\)-supported slice
\(W_P = \{Z \in S(K)^\perp : P Z = Z = Z P\}\) satisfies
\(\dim_{\mathbb{C}} W_P \le (\operatorname{rank}(B P) - 1)(\operatorname{rank}(P) - 1) +
(\operatorname{rank}(P) - \operatorname{rank}(B P) - 2)(\operatorname{rank}(P) - 2)\). -/
theorem finrank_projSupportedSubmodule_le_of_mem_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (P : Mat)
    {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤
      ((B * P).rank - 1) * (P.rank - 1) + (P.rank - (B * P).rank - 2) * (P.rank - 2) := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  let WP := projSupportedSubmodule W P
  let f : WP →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict WP
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : LinearMap.range f ≤ LinearMap.range (rectTwoSidedMul (B * P) P) := by
    rintro _ ⟨⟨Z, _, hPZ, hZP⟩, rfl⟩
    refine ⟨Z, ?_⟩
    change (B * P) * Z * P = B * Z
    rw [Matrix.mul_assoc B P Z, hPZ, Matrix.mul_assoc, hZP]
  have hrange_rank : ∀ M ∈ LinearMap.range f, M ≠ 0 → 1 < M.rank := by
    rintro _ ⟨⟨Z, hZW, _, _⟩, rfl⟩ hne
    exact one_lt_rank_of_mem_orth_conjKrausSpan₂ K hPI
      (mul_mem_orth_conjKrausSpan₂ K hB hZW) hne
  have hrange_bound :
      Module.finrank ℂ (LinearMap.range f) ≤ ((B * P).rank - 1) * (P.rank - 1) :=
    finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B * P) (B := P) (t := 1)
      hrange_le hrange_rank
  let S : Submodule ℂ (Fin D → ℂ) := LinearMap.range P.mulVecLin ⊓ LinearMap.ker B.mulVecLin
  have hS_dim : Module.finrank ℂ S = P.rank - (B * P).rank := by
    let g := B.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
    have hgrn := LinearMap.finrank_range_add_finrank_ker g
    have hgran : LinearMap.range g = LinearMap.range (B * P).mulVecLin := by
      ext y; constructor
      · rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by simp [g, Matrix.mulVec_mulVec]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, Matrix.mulVec_mulVec]⟩
    have hgker : (LinearMap.ker g).map (LinearMap.range P.mulVecLin).subtype = S := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, S, Submodule.mem_inf, g]
      exact ⟨by rintro ⟨⟨v, hv⟩, hBv, rfl⟩; exact ⟨hv, hBv⟩,
        fun ⟨hv, hBv⟩ ↦ ⟨⟨v, hv⟩, hBv, rfl⟩⟩
    rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.range P.mulVecLin) (LinearMap.ker g),
      hgker] at hgrn
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at hgrn
    omega
  obtain ⟨P₀, hP₀rank, hP₀fix⟩ := exists_proj_onto_submodule₂ S
  let Ksub : Submodule ℂ Mat := (LinearMap.ker f).map WP.subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker f) :=
    Submodule.finrank_map_subtype_eq WP (LinearMap.ker f)
  have hKle : Ksub ≤ LinearMap.range (rectTwoSidedMul P₀ P) := by
    rintro _ ⟨⟨Z, _, hPZ, hZP⟩, hBZ, rfl⟩
    refine ⟨Z, ?_⟩
    have hP₀Z : P₀ * Z = Z := by
      ext i j
      have hcol : Z.col j ∈ S := by
        refine ⟨⟨Z.col j, ?_⟩, ?_⟩
        · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, hPZ,
            Matrix.mulVec_single_one]
        · change B *ᵥ Z.col j = 0
          rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, show B * Z = 0 from hBZ,
            Matrix.zero_mulVec]
      have h2 : (P₀ * Z) i j = (P₀ *ᵥ Z.col j) i := by
        rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
      rw [h2, congrFun (hP₀fix (Z.col j) hcol) i]; rfl
    change P₀ * Z * P = Z; rw [hP₀Z, hZP]
  have hKrank : ∀ M ∈ Ksub, M ≠ 0 → 2 < M.rank := by
    rintro _ ⟨⟨Z, hZW, _, _⟩, _, rfl⟩ hne
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
    omega
  have hker_bound : Module.finrank ℂ (LinearMap.ker f) ≤
      (P.rank - (B * P).rank - 2) * (P.rank - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P₀) (B := P) (t := 2)
      hKle hKrank
    rwa [hKfin, hP₀rank, hS_dim] at h
  change Module.finrank ℂ WP ≤ _; omega

/-- **Five-block codimension ceiling for \(D \le 9\) (without trace preservation).**
For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 9\) and any
matrix \(P \in M_D(\mathbb{C})\) of rank \(5\),
\(\dim_{\mathbb{C}} \{Z \in S(K)^\perp : P Z = Z = Z P\} \le 8\). -/
theorem finrank_projSupportedSubmodule_le_eight_of_rank_eq_five (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat} (hP5 : P.rank = 5) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) ≤ 8 := by
  have h5D : 5 ≤ D := hP5 ▸ Matrix.rank_le_height P
  obtain ⟨B, hB, hBPne, hBPle⟩ :=
    exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 3)
      (by omega) (by rw [hP5]; omega)
  have hBPpos : 1 ≤ (B * P).rank := one_le_rank_of_ne_zero₂ hBPne
  have hle := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
  rw [hP5] at hle; omega

/-! ### Theorem E: Two-copy output-support obstruction and \(D = 8\) rank-\(\le 2\) closure -/

private lemma one_lt_rank_of_mem_orth_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (wordSpan K 1))
    (hZne : Z ≠ 0) :
    1 < Z.rank := by
  by_contra hle
  have hpos : 1 ≤ Z.rank := one_le_rank_of_ne_zero₂ hZne
  obtain ⟨u, w, hu, hw, hZeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one Z (by omega)
  have horth_i : ∀ i : ι, dotProduct (K i *ᵥ u) w = 0 := fun i ↦ by
    have htr0 : (K i * Z).trace = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ (K i)
        (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [hZeq, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec] at htr0; exact htr0
  have hspread : vectorSpreadSpan K u 1 = ⊤ :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
      (by simpa only [pow_one] using hPI) u hu
  have horth_all : ∀ y ∈ vectorSpreadSpan K u 1, dotProduct y w = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨σ, rfl⟩ := hx; simpa [evalWord, List.ofFn_succ] using horth_i (σ 0)
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul _ _ _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hw0 : dotProduct (star w) w = 0 := horth_all (star w) (hspread ▸ Submodule.mem_top)
  have hnorm : ∑ a : Fin D, ‖w a‖ ^ 2 = 0 := by
    rw [dotProduct_star_self_eq₂] at hw0; exact_mod_cast hw0
  apply hw; funext a
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm a (Finset.mem_univ a)))

/-- **Two-copy output-support rank-three obstruction (all dimensions, without trace preservation).**
For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and nonzero matrices
\(Y, M \in M_D(\mathbb{C})\) satisfying \(\operatorname{tr}(M A Y B^T) = 0\) for all
\(A, B \in S_1(K)\), their ranks \(m = \operatorname{rank}(M)\) and \(y = \operatorname{rank}(Y)\)
satisfy \(m \ge 3\), \(y \ge 3\), \((m - 2)(y - 2) \ge 2\), and \(\max(m, y) \ge 4\). -/
theorem twoCopySupport_rank_bounds {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Y M : Mat} (hYne : Y ≠ 0) (hMne : M ≠ 0)
    (horth : ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1, (M * (A * Y * Bᵀ)).trace = 0) :
    3 ≤ M.rank ∧ 3 ≤ Y.rank ∧
      2 ≤ (M.rank - 2) * (Y.rank - 2) ∧ 4 ≤ max M.rank Y.rank := by
  let S₁ := wordSpan K 1
  let V₀ : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S₁
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ M).comp (LinearMap.mulRight ℂ Y)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Y).comp (LinearMap.mulRight ℂ M)
  let W₁ : Submodule ℂ Mat := S₁.map Φ
  let W₂ : Submodule ℂ Mat := V₀ ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = Y.rank * M.rank := by
    have h := finrank_map_add_finrank_inf_range_eq S₁ Y Mᴴ
    dsimp only at h
    rw [Matrix.conjTranspose_conjTranspose, Matrix.rank_conjTranspose] at h
    exact h
  have hW₁_rank : ∀ Z ∈ W₁, Z ≠ 0 → 1 < Z.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hTne : (Φ A)ᵀ ≠ 0 := fun h0 ↦
      hne (by rw [← Matrix.transpose_transpose (Φ A), h0]; simp)
    have hTmem : (Φ A)ᵀ ∈ V₀ := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB; rw [Matrix.traceBilinForm_apply]
      have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [ht]
      change (M * (A * Y) * Bᵀ).trace = 0
      rw [Matrix.mul_assoc M (A * Y) Bᵀ]; exact horth A hA B hB
    have hgt := one_lt_rank_of_mem_orth_wordSpan_one K hPI hTmem hTne
    rwa [Matrix.rank_transpose] at hgt
  have hW₁_le : Module.finrank ℂ W₁ ≤ (M.rank - 1) * (Y.rank - 1) :=
    finrank_le_mul_sub_of_le_range_mulLeft_mulRight (A := M) (B := Y) (r := 1)
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩) hW₁_rank
  have hW₂_le : Module.finrank ℂ W₂ ≤ (Y.rank - 1) * (M.rank - 1) :=
    finrank_le_mul_sub_of_le_range_mulLeft_mulRight (A := Y) (B := M) (r := 1)
      inf_le_right fun Z hZ hne ↦ one_lt_rank_of_mem_orth_wordSpan_one K hPI hZ.1 hne
  have hineq : M.rank * Y.rank ≤ 2 * ((M.rank - 1) * (Y.rank - 1)) := by
    have : (Y.rank - 1) * (M.rank - 1) = (M.rank - 1) * (Y.rank - 1) := mul_comm _ _
    have : Y.rank * M.rank = M.rank * Y.rank := mul_comm _ _
    omega
  have hMpos := one_le_rank_of_ne_zero₂ hMne
  have hYpos := one_le_rank_of_ne_zero₂ hYne
  have hM3 : 3 ≤ M.rank := by
    by_contra hlt
    rcases (show M.rank = 1 ∨ M.rank = 2 by omega) with h1 | h2
    · rw [h1] at hineq; omega
    · rw [h2] at hineq; omega
  have hY3 : 3 ≤ Y.rank := by
    by_contra hlt
    rcases (show Y.rank = 1 ∨ Y.rank = 2 by omega) with h1 | h2
    · rw [h1] at hineq; omega
    · rw [h2] at hineq; omega
  have hquad : 2 ≤ (M.rank - 2) * (Y.rank - 2) := by
    zify [show 1 ≤ M.rank by omega, show 1 ≤ Y.rank by omega, show 2 ≤ M.rank by omega,
      show 2 ≤ Y.rank by omega] at hineq ⊢
    nlinarith
  have hmax : 4 ≤ max M.rank Y.rank := by
    by_contra hlt
    have hm3 : max M.rank Y.rank ≤ 3 := by omega
    have : (M.rank - 2) * (Y.rank - 2) ≤ 1 * 1 :=
      Nat.mul_le_mul (by have := (le_max_left M.rank Y.rank).trans hm3; omega)
        (by have := (le_max_right M.rank Y.rank).trans hm3; omega)
    omega
  exact ⟨hM3, hY3, hquad, hmax⟩

/-- **Full-rank two-copy outputs on all Schmidt-rank-\(\le 2\) pure states (all dimensions,
without trace preservation).** For every positivity-improving Kraus family \(K\) on
\(M_D(\mathbb{C})\) and every nonzero bipartite vector \(\varphi \in (\mathbb{C}^D)^{\otimes 2}\)
whose reshaped matrix has rank at most \(2\), \(E_K^{\otimes 2}(|\varphi\rangle\langle\varphi|)\)
is positive definite. -/
theorem posDef_tensorPow_two_of_rank_le_two {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {φ : (Fin 2 → Fin D) → ℂ} (hφ : φ ≠ 0)
    (hrank : (Matrix.of fun a b ↦ φ ![a, b]).rank ≤ 2) :
    (tensorPowLinearMap (mapLM K) 2 (vecMulVec φ (star φ))).PosDef := by
  set Y : Mat := Matrix.of fun a b ↦ φ ![a, b]
  have hYne : Y ≠ 0 := fun h0 ↦ hφ <| funext fun x ↦ by
    rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
    exact congrFun (congrFun h0 (x 0)) (x 1)
  have hsum : tensorPowLinearMap (mapLM K) 2 (vecMulVec φ (star φ)) =
      ∑ f : Fin 2 → ι, vecMulVec (tensorPowKraus K 2 f *ᵥ φ)
        (star (tensorPowKraus K 2 f *ᵥ φ)) := by
    rw [tensorPowLinearMap_mapLM, mapLM_apply, map_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.mul_assoc, vecMulVec_mul, ← star_mulVec (tensorPowKraus K 2 f) φ, mul_vecMulVec]
  rw [hsum, Matrix.posDef_sum_vecMulVec_iff_span_eq_top]
  let eMat : Mat ≃ₗ[ℂ] ((Fin 2 → Fin D) → ℂ) :=
    { toFun := fun N x ↦ N (x 0) (x 1)
      invFun := fun ψ ↦ Matrix.of fun a b ↦ ψ ![a, b]
      left_inv := fun N ↦ by ext a b; rfl
      right_inv := fun ψ ↦ funext fun x ↦ by
        simp [show ![x 0, x 1] = x by ext j; fin_cases j <;> rfl]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let U : Submodule ℂ Mat :=
    Submodule.span ℂ (Set.range fun f : Fin 2 → ι ↦ K (f 0) * Y * (K (f 1))ᵀ)
  have heMat_img : ∀ f : Fin 2 → ι,
      eMat (K (f 0) * Y * (K (f 1))ᵀ) = tensorPowKraus K 2 f *ᵥ φ := fun f ↦ by
    funext x
    let e2 : Fin D × Fin D ≃ (Fin 2 → Fin D) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun y ↦ (y 0, y 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun y ↦ by ext j; fin_cases j <;> rfl }
    change (K (f 0) * Y * (K (f 1))ᵀ) (x 0) (x 1) = (tensorPowKraus K 2 f *ᵥ φ) x
    rw [Matrix.mulVec, dotProduct, ← e2.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, tensorPowKraus, tensorPowMatrix_apply,
      Fin.prod_univ_two, Finset.sum_mul, Y, Matrix.of_apply, e2, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hU_top : U = ⊤ := by
    refine Matrix.eq_top_of_trace_separating fun M hM ↦ ?_
    by_contra hMne
    have hpair : ∀ i j : ι, (M * (K i * Y * (K j)ᵀ)).trace = 0 := fun i j ↦
      hM (K i * Y * (K j)ᵀ) (Submodule.subset_span ⟨![i, j], rfl⟩)
    have horth : ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1,
        (M * (A * Y * Bᵀ)).trace = 0 := by
      intro A hA B hB; rw [wordSpan_one] at hA hB
      induction hA using Submodule.span_induction with
      | mem _ hx =>
          obtain ⟨i, rfl⟩ := hx
          induction hB using Submodule.span_induction with
          | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact hpair i j
          | zero => simp
          | add _ _ _ _ h1 h2 =>
              simp only [Matrix.transpose_add, Matrix.mul_add, trace_add, h1, h2, add_zero]
          | smul _ _ _ h1 =>
              simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero]
      | zero => simp
      | add _ _ _ _ h1 h2 =>
          simp only [Matrix.add_mul, Matrix.mul_add, trace_add, h1, h2, add_zero]
      | smul _ _ _ h1 =>
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero]
    have hY3 := (twoCopySupport_rank_bounds K hPI hYne hMne horth).2.1
    omega
  rw [eq_top_iff]; intro w _
  have hmap : ∀ N ∈ U,
      eMat N ∈ Submodule.span ℂ (Set.range fun f : Fin 2 → ι ↦ tensorPowKraus K 2 f *ᵥ φ) := by
    intro N hN
    induction hN using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨f, rfl⟩ := hx; rw [heMat_img f]; exact Submodule.subset_span ⟨f, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [LinearEquiv.map_smul]; exact Submodule.smul_mem _ _ hx
  simpa using hmap (eMat.symm w) (hU_top ▸ Submodule.mem_top)

private lemma mul_right_eq_zero_of_twoShot_ortho {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X Y A : Mat} (hXne : X ≠ 0)
    (horth : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Yᴴ * P * X * Qᵀ).trace = 0)
    (hA : A ∈ wordSpan K 1) (hArank : A.rank ≤ 2) :
    A * Y = 0 := by
  have hAYC : ∀ C ∈ wordSpan K 1, C * (A * Y)ᵀ = 0 := by
    intro C hC
    let M : Mat := (Cᴴ)ᵀ * (A * Y)ᴴ
    have hM0 : M = 0 := by
      by_contra hMne
      have hMle : M.rank ≤ 2 := by
        calc M.rank ≤ ((A * Y)ᴴ).rank := Matrix.rank_mul_le_right _ _
          _ = (A * Y).rank := Matrix.rank_conjTranspose _
          _ ≤ A.rank := Matrix.rank_mul_le_left _ _
          _ ≤ 2 := hArank
      have hMorth : ∀ B ∈ wordSpan K 1, ∀ E ∈ wordSpan K 1,
          (M * (B * X * Eᵀ)).trace = 0 := by
        intro B hB E hE
        have hcyc : (M * (B * X * Eᵀ)).trace = (Yᴴ * (Aᴴ * B) * X * (Cᴴ * E)ᵀ).trace := by
          calc (M * (B * X * Eᵀ)).trace
              = ((Cᴴ)ᵀ * ((A * Y)ᴴ * B * X * Eᵀ)).trace := by
                  simp only [M, Matrix.mul_assoc]
            _ = ((A * Y)ᴴ * B * X * Eᵀ * (Cᴴ)ᵀ).trace := Matrix.trace_mul_comm _ _
            _ = (Yᴴ * (Aᴴ * B) * X * (Cᴴ * E)ᵀ).trace := by
                simp only [Matrix.conjTranspose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hcyc]
        exact horth (Aᴴ * B) (conjTranspose_mul_mem_confSpan K hA hB)
          (Cᴴ * E) (conjTranspose_mul_mem_confSpan K hC hE)
      have hM3 := (twoCopySupport_rank_bounds K hPI hXne hMne hMorth).1
      omega
    have h1 := congrArg Matrix.conjTranspose hM0
    have h2 : A * Y * Cᵀ = 0 := by
      have hChT : ((Cᴴ)ᵀ)ᴴ = Cᵀ := by ext a b; simp
      simpa only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero, hChT] using h1
    have h3 := congrArg Matrix.transpose h2
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h3
  have hT0 : (A * Y)ᵀ = 0 := by
    ext i j; by_contra hne
    let v : Fin D → ℂ := ((A * Y)ᵀ).col j
    have hv : v ≠ 0 := fun h0 ↦ hne (congrFun h0 i)
    have hKv0 : ∀ t : ι, K t *ᵥ v = 0 := fun t ↦ by
      have h0 := hAYC (K t) (by rw [wordSpan_one]; exact Submodule.subset_span ⟨t, rfl⟩)
      dsimp only [v]
      rw [← Matrix.mulVec_single_one (A * Y)ᵀ j, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
    have hspread : vectorSpreadSpan K v 1 = ⊤ :=
      (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
        (by simpa only [pow_one] using hPI) v hv
    have hle_bot : vectorSpreadSpan K v 1 ≤ ⊥ := by
      rw [vectorSpreadSpan, Submodule.span_le]
      rintro _ ⟨σ, rfl⟩; simp [evalWord, List.ofFn_succ, hKv0 (σ 0)]
    have hvbot : v ∈ (⊥ : Submodule ℂ (Fin D → ℂ)) :=
      hle_bot (hspread ▸ Submodule.mem_top)
    exact hv ((Submodule.mem_bot ℂ).mp hvbot)
  rw [← Matrix.transpose_transpose (A * Y), hT0, Matrix.transpose_zero]

/-- **Two-sided annihilation of two-shot witnesses by rank-\(\le 2\) Kraus operators (all
dimensions, without trace preservation).** If \(E_K\) is positivity-improving and nonzero
\(X, Y \in M_D(\mathbb{C})\) satisfy \(\operatorname{tr}(Y^\dagger P X Q^T) = 0\) for all
\(P, Q \in S(K)\), then every \(A \in S_1(K)\) with \(\operatorname{rank}(A) \le 2\) obeys
\(A X = 0\), \(X A^T = 0\), \(A Y = 0\), and \(Y A^T = 0\). -/
theorem mul_eq_zero_of_twoShot_ortho_of_rank_le_two {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X Y A : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Yᴴ * P * X * Qᵀ).trace = 0)
    (hA : A ∈ wordSpan K 1) (hArank : A.rank ≤ 2) :
    A * X = 0 ∧ X * Aᵀ = 0 ∧ A * Y = 0 ∧ Y * Aᵀ = 0 := by
  have hAY : A * Y = 0 := mul_right_eq_zero_of_twoShot_ortho K hPI hXne horth hA hArank
  have hswap : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      (Xᴴ * P * Y * Qᵀ).trace = 0 := fun P hP Q hQ ↦ by
    have h0 := horth Pᴴ (conjTranspose_mem_confusabilitySpan K hP)
      Qᴴ (conjTranspose_mem_confusabilitySpan K hQ)
    have hconj : (Xᴴ * P * Y * Qᵀ).trace = star ((Yᴴ * Pᴴ * X * (Qᴴ)ᵀ).trace) := by
      have hQt : ((Qᴴ)ᵀ)ᴴ = Qᵀ := by ext a b; simp
      rw [← Matrix.trace_conjTranspose]
      calc (Xᴴ * P * Y * Qᵀ).trace
          = (Qᵀ * (Xᴴ * P * Y)).trace := Matrix.trace_mul_comm _ _
        _ = (Yᴴ * Pᴴ * X * (Qᴴ)ᵀ)ᴴ.trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQt,
              Matrix.mul_assoc]
    rw [hconj, h0, star_zero]
  have hAX : A * X = 0 := mul_right_eq_zero_of_twoShot_ortho K hPI hYne hswap hA hArank
  have htrans : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      ((Yᵀ)ᴴ * P * Xᵀ * Qᵀ).trace = 0 := fun P hP Q hQ ↦ by
    have hYt : ((Yᵀ)ᴴ)ᵀ = Yᴴ := by ext a b; simp
    have ht : ((Yᵀ)ᴴ * P * Xᵀ * Qᵀ).trace = (Yᴴ * Q * X * Pᵀ).trace := by
      rw [← Matrix.trace_transpose]
      calc ((Yᵀ)ᴴ * P * Xᵀ * Qᵀ)ᵀ.trace
          = (Q * X * Pᵀ * Yᴴ).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hYt, Matrix.mul_assoc]
        _ = (Yᴴ * (Q * X * Pᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (Yᴴ * Q * X * Pᵀ).trace := by simp only [Matrix.mul_assoc]
    rw [ht]; exact horth Q hQ P hP
  have hXneT : Xᵀ ≠ 0 := fun h0 ↦ hXne (by rw [← Matrix.transpose_transpose X, h0]; simp)
  have hYneT : Yᵀ ≠ 0 := fun h0 ↦ hYne (by rw [← Matrix.transpose_transpose Y, h0]; simp)
  have hAYt : A * Yᵀ = 0 := mul_right_eq_zero_of_twoShot_ortho K hPI hXneT htrans hA hArank
  have hswapT : ∀ P ∈ confusabilitySpan K, ∀ Q ∈ confusabilitySpan K,
      ((Xᵀ)ᴴ * P * Yᵀ * Qᵀ).trace = 0 := fun P hP Q hQ ↦ by
    have hXt : ((Xᵀ)ᴴ)ᵀ = Xᴴ := by ext a b; simp
    have ht : ((Xᵀ)ᴴ * P * Yᵀ * Qᵀ).trace = (Xᴴ * Q * Y * Pᵀ).trace := by
      rw [← Matrix.trace_transpose]
      calc ((Xᵀ)ᴴ * P * Yᵀ * Qᵀ)ᵀ.trace
          = (Q * Y * Pᵀ * Xᴴ).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXt, Matrix.mul_assoc]
        _ = (Xᴴ * (Q * Y * Pᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (Xᴴ * Q * Y * Pᵀ).trace := by simp only [Matrix.mul_assoc]
    rw [ht]; exact hswap Q hQ P hP
  have hAXt : A * Xᵀ = 0 := mul_right_eq_zero_of_twoShot_ortho K hPI hYneT hswapT hA hArank
  refine ⟨hAX, ?_, hAY, ?_⟩
  · simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAXt
  · simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAYt

private lemma exists_reshaped_twoShot_ortho₂ {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
        (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  let Y : Mat := Matrix.of fun a b ↦ φ ![a, b]
  let X : Mat := Matrix.of fun c d ↦ ψ ![c, d]
  have hne_of : ∀ f : (Fin 2 → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
      exact congrFun (congrFun h0 (x 0)) (x 1)
  refine ⟨X, Y, hne_of ψ hψ, hne_of φ hφ, fun A hA B hB ↦ ?_⟩
  exact (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] (fun j ↦ by fin_cases j <;> simpa))

/-- **Two-shot zero-error closure at \(D \le 8\) whenever \(S_1(K)\) contains a nonzero matrix of
rank at most \(2\) (without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_two (hD : D ≤ 8)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {A : Mat} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hArank : A.rank ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  by_cases hD7 : D ≤ 7
  · exact not_hasKShotZeroErrorBit_two_of_le_seven hD7 K hPI
  · have hD8 : D = 8 := by omega
    subst hD8
    have hApos : 1 ≤ A.rank := one_le_rank_of_ne_zero₂ hAne
    rcases (show A.rank = 1 ∨ A.rank = 2 by omega) with hA1 | hA2
    · obtain ⟨u, w, hu, hw, hAeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one A hA1
      let v : Fin 8 → ℂ := star w
      have hv : v ≠ 0 := fun h0 ↦ hw (by simpa [v] using congrArg star h0)
      have hAeq' : A = vecMulVec u (star v) := by rw [hAeq, star_star]
      have hnorm_pos : (0 : ℝ) < ∑ a : Fin 8, ‖v a‖ ^ 2 := by
        obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩
      let c : ℂ := ((∑ a : Fin 8, ‖v a‖ ^ 2 : ℝ) : ℂ)⁻¹
      have hc_dot : c * dotProduct (star v) v = 1 := by
        rw [dotProduct_star_self_eq₂]; exact inv_mul_cancel₀ (by exact_mod_cast hnorm_pos.ne')
      let P : Matrix (Fin 8) (Fin 8) ℂ := 1 - c • vecMulVec v (star v)
      have hPh : Pᴴ = P := by
        simp only [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
        congr 1; ext a b
        simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
          star_mul', c, RCLike.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_conj,
          smul_eq_mul]
        ring
      have hPker : LinearMap.ker P.mulVecLin = ℂ ∙ v := by
        ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
        constructor
        · intro hx
          refine ⟨c * dotProduct (star v) x, ?_⟩
          have hsub : x - (c * dotProduct (star v) x) • v = 0 := by
            simpa [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
              Matrix.vecMulVec_mulVec, smul_smul] using hx
          exact (sub_eq_zero.mp hsub).symm
        · rintro ⟨α, rfl⟩
          funext a
          simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            Matrix.vecMulVec_mulVec, dotProduct_smul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
          calc α * v a - c * (v a * (α * dotProduct (star v) v))
              = α * v a - α * (c * dotProduct (star v) v) * v a := by ring
            _ = 0 := by rw [hc_dot]; ring
      have hPrank : P.rank = 7 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin, hPker, finrank_span_singleton hv] at hrn
        rw [← Matrix.finrank_range_mulVecLin]
        omega
      set W := (Matrix.traceBilinForm (Fin 8)).orthogonal (confusabilitySpan K)
      have hAZ0 : ∀ Z ∈ W, A * Z = 0 := fun Z hZ ↦ by
        by_contra hne
        have hgt := one_lt_rank_of_mem_orth_conjKrausSpan₂ K hPI
          (mul_mem_orth_conjKrausSpan₂ K hA hZ) hne
        have hle : (A * Z).rank ≤ 1 := (Matrix.rank_mul_le_left A Z).trans_eq hA1
        omega
      have hPZ : ∀ Z ∈ W, P * Z = Z := fun Z hZ ↦ by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
        have hrow0 : ∀ j : Fin 8, ∑ k : Fin 8, star (v k) * Z k j = 0 := fun j ↦ by
          have hent := congrFun (congrFun (hAZ0 Z hZ) i₀) j
          simp only [hAeq', Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
            Matrix.zero_apply, mul_assoc, ← Finset.mul_sum] at hent
          exact (mul_eq_zero.mp hent).resolve_left hi₀
        have hvZ : vecMulVec v (star v) * Z = 0 := by
          ext a j; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.zero_apply,
            mul_assoc, ← Finset.mul_sum, hrow0 j, mul_zero]
        simp [P, Matrix.sub_mul, hvZ]
      have hW_le : W ≤ projSupportedSubmodule W P := fun Z hZ ↦ by
        refine ⟨hZ, hPZ Z hZ, ?_⟩
        have h1 := congrArg Matrix.conjTranspose
          (hPZ Zᴴ (conjTranspose_mem_orth_confSpan₂ K hZ))
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using h1
      obtain ⟨B, hB, hBPne, hBPle⟩ :=
        exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := 4)
          (by omega) (by rw [hPrank]; omega)
      have hBPpos : 1 ≤ (B * P).rank := one_le_rank_of_ne_zero₂ hBPne
      have hWP_le := finrank_projSupportedSubmodule_le_of_mem_wordSpan_one K hPI P hB
      change Module.finrank ℂ (projSupportedSubmodule W P) ≤ _ at hWP_le
      rw [hPrank] at hWP_le
      have hW23 : Module.finrank ℂ W ≤ 23 := (Submodule.finrank_mono hW_le).trans (by omega)
      have hfin := LinearMap.BilinForm.finrank_orthogonal
        (Matrix.traceBilinForm_nondegenerate (n := Fin 8)) (confusabilitySpan K)
      change Module.finrank ℂ W = _ at hfin
      have htot : Module.finrank ℂ (Matrix (Fin 8) (Fin 8) ℂ) = 8 ^ 2 := by
        rw [Module.finrank_matrix]; simp [sq]
      exact not_hasKShotZeroErrorBit_two_of_codim_le_twentyThree K hPI (by omega)
    · intro hbit
      obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho₂ K hbit
      obtain ⟨hAX, _, hAY, _⟩ :=
        mul_eq_zero_of_twoShot_ortho_of_rank_le_two K hPI hXne hYne horth hA hArank
      have hle_of_mul : ∀ M : Matrix (Fin 8) (Fin 8) ℂ, A * M = 0 → M.rank ≤ 6 := by
        intro M hM
        have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]
        have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        have hMle : M.rank ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
          simpa only [Matrix.finrank_range_mulVecLin] using Submodule.finrank_mono hle
        rw [Matrix.finrank_range_mulVecLin] at hrn
        omega
      have hmax7 := (rank_bounds_of_twoShot_ortho K hPI hXne hYne horth).2.1
      have hmax6 : max X.rank Y.rank ≤ 6 := max_le (hle_of_mul X hAX) (hle_of_mul Y hAY)
      omega

/-- Blocked-power form of
`not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_two`. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_eight_of_exists_rank_le_two (hD : D ≤ 8)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {A : Mat} (hA : A ∈ wordSpan (block K n) 1) (hAne : A ≠ 0) (hArank : A.rank ≤ 2) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_eight_of_exists_rank_le_two hD (block K n) hPI
    hA hAne hArank

end Kraus

end
