/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityMultiShotBound

/-!
# Kraus-span rank-nullity bound on confusability spans and zero-error vanishing

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves a universal Kraus-rank
lower bound and couples it with the sharp determinantal rank-avoiding bound via rank-nullity for
left multiplication by a low-rank Kraus operator:

1. **Universal Kraus-rank lower bound without trace preservation:** the trace-orthogonal complement
   \(V = (\operatorname{span}_{\mathbb{C}}\{K_i^\dagger\})^\perp\) avoids rank at most one,
   forcing \(\dim_{\mathbb{C}} V \le (D - 1)^2\) and hence
   \(\operatorname{krausRank}(K) \ge 2D - 1\).
2. **Low-rank Kraus element bound and universal confusability-span sharpening:** every
   \(B \in S_1(K)\) maps \(S(K)^\perp\) into \(V\), so rank-nullity for \(Z \mapsto B Z\) on
   \(S(K)^\perp\) gives
   \(\dim_{\mathbb{C}} S(K)^\perp \le (\operatorname{rank}(B) - 1)(D - 1) +
   (D - \operatorname{rank}(B) - 2)(D - 2)\). For \(D \ge 3\), the Kraus-rank bound produces a
   nonzero \(B \in S_1(K)\) with \(\operatorname{rank}(B) \le D - \lfloor\sqrt{2D - 2}\rfloor\),
   strengthening \((D - 2)^2\) to
   \(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\) and
   \(\dim_{\mathbb{C}} S(K) \ge 4D - 5 + \lfloor\sqrt{2D - 2}\rfloor\).
3. **Unconditional \(D \le 3\), \(D \le 5\), and two-shot \(D \le 7\) consequences:**
   * \(S(K) = M_D(\mathbb{C})\) for \(D \le 3\) without assuming trace preservation;
   * \(\dim_{\mathbb{C}} S(K)^\perp \le 8\) for \(D \le 5\), closing all \(k\)-shot and
     regularized zero-error vanishing unconditionally for \(D \le 5\) without trace preservation
     and upgrading the unconditional regularized zero-error dichotomy at the exact index \(q(E)\)
     to all \(1 \le D \le 5\);
   * \(\dim_{\mathbb{C}} S(K)^\perp \le 23\) for \(D \le 7\), closing two-shot zero-error
     vanishing unconditionally for \(D \le 7\) without trace preservation.
4. **Trace-preservation-free Hermitian spectral and rank-four obstructions:** every Hermitian
   matrix \(Z \in S(K)^\perp\) has neither exactly one positive nor exactly one negative
   eigenvalue, and every nonzero Hermitian \(Z \in S(K)^\perp\) has
   \(\operatorname{rank}(Z) \ge 4\), without assuming trace preservation.

**Scope restriction (general dimension \(D \ge 6\)):** the theorems proved here close all-shot and
regularized zero-error vanishing unconditionally for all \(D \le 5\) (including the regularized
dichotomy at \(q(E)\) for \(1 \le D \le 5\)) and close two-shot zero-error vanishing
unconditionally for all \(D \le 7\) (without trace preservation), while universally sharpening the
codimension ceiling to \(\dim_{\mathbb{C}} S(K^{[n]})^\perp \le (D - 2)^2 + 1 -
\lfloor\sqrt{2D - 2}\rfloor\) for \(D \ge 3\). Multi-shot vanishing for \(k \ge 3\) when
\(D \ge 6\) with non-commuting \(S(K^{[n]})^\perp\) of dimension at least \(9\), together with
\(k = 2\) when \(D \ge 8\) and \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\), remains
open; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.two_mul_sub_one_le_krausRank_of_isPositivityImproving`: universal bound
  \(\operatorname{krausRank}(K) \ge 2D - 1\) without trace preservation.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one`: rank-nullity upper bound
  from any \(B \in S_1(K)\).
* `Kraus.finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt`,
  `Kraus.four_mul_sub_five_add_sqrt_le_finrank_confusabilitySpan`: universal sharpened bounds
  \(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\) and
  \(\dim_{\mathbb{C}} S(K) \ge 4D - 5 + \lfloor\sqrt{2D - 2}\rfloor\) for \(D \ge 3\).
* `Kraus.confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three'`: full confusability span
  for \(D \le 3\) without trace preservation.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_eight_of_le_five`,
  `Kraus.not_hasKShotZeroErrorBit_of_le_five`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_isPositivityImproving_of_le_five`,
  `Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_five`: unconditional
  all-shot vanishing and regularized dichotomy at \(q(E)\) for \(D \le 5\).
* `Kraus.finrank_orthogonal_confusabilitySpan_le_twentyThree_of_le_seven`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_le_seven`,
  `Kraus.not_hasKShotZeroErrorBit_two_pow_of_le_seven`: unconditional two-shot vanishing for
  \(D \le 7\).
* `Kraus.card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan_of_isPositivityImproving`,
  `Kraus.four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving`:
  Hermitian spectral and rank-four obstructions in \(S(K)^\perp\) without trace preservation.

## References

* H. Flanders, *On spaces of linear transformations with bounded rank*, J. London Math. Soc.
  37 (1962), 10--16.
* R. Westwick, *Spaces of matrices of fixed rank*, Linear and Multilinear Algebra 20 (1987),
  171--174.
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

/-! ### Universal Kraus-rank lower bound without trace preservation -/

/-- The conjugate-transposed one-letter Kraus span
\(\operatorname{span}_{\mathbb{C}}\{K_i^\dagger : i \in \iota\} \subseteq M_D(\mathbb{C})\). -/
def conjKrausSpan {ι : Type*} (K : ι → Mat) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range fun i ↦ (K i)ᴴ)

/-- Membership in `conjKrausSpan K` is equivalent to conjugate-transpose membership in
`wordSpan K 1`. -/
lemma mem_conjKrausSpan_iff {ι : Type*} (K : ι → Mat) (M : Mat) :
    M ∈ conjKrausSpan K ↔ Mᴴ ∈ wordSpan K 1 := by
  have hto : ∀ N ∈ wordSpan K 1, Nᴴ ∈ conjKrausSpan K := by
    intro N hN; rw [wordSpan_one] at hN
    induction hN using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx
  constructor
  · intro hM; rw [wordSpan_one]
    induction hM using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx; rw [Matrix.conjTranspose_conjTranspose]
        exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx
  · intro hM; simpa using hto Mᴴ hM

private lemma finrank_conjKrausSpan {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ (conjKrausSpan K) = krausRank K := by
  let b : Module.Basis (Fin (krausRank K)) ℂ (wordSpan K 1) := Module.finBasis ℂ (wordSpan K 1)
  let f : Fin (krausRank K) → conjKrausSpan K :=
    fun t ↦ ⟨(b t : Mat)ᴴ, (mem_conjKrausSpan_iff K _).2 (by simpa using (b t).property)⟩
  have hf_li : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hval : (∑ s : Fin (krausRank K), c s • (b s : Mat)ᴴ) = 0 := by
      simpa [f, Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hc
    have hconj : ∑ s : Fin (krausRank K), star (c s) • (b s : Mat) = 0 := by
      simpa [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hval
    have hsum : ∑ s : Fin (krausRank K), star (c s) • b s = 0 := Subtype.ext (by simpa using hconj)
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent (fun s ↦ star (c s))
      hsum t)
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rintro ⟨M, hM⟩ _
    let w : wordSpan K 1 := ⟨Mᴴ, (mem_conjKrausSpan_iff K M).1 hM⟩
    have hrepr : Mᴴ = ∑ s : Fin (krausRank K), b.repr w s • (b s : Mat) := by
      have hsum : (∑ s : Fin (krausRank K), b.repr w s • b s : wordSpan K 1) = w := b.sum_repr w
      simpa only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val hsum).symm
    have hMeq : (⟨M, hM⟩ : conjKrausSpan K) = ∑ s : Fin (krausRank K), star (b.repr w s) • f s := by
      apply Subtype.ext
      simpa [f, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hrepr
    rw [hMeq]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let bc : Module.Basis (Fin (krausRank K)) ℂ (conjKrausSpan K) := Module.Basis.mk hf_li hf_span
  rw [Module.finrank_eq_card_basis bc, Fintype.card_fin]

private lemma dotProduct_star_self_eq (v : Fin D → ℂ) :
    dotProduct (star v) v = ((∑ a : Fin D, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma finrank_orth_add_confusabilitySpan {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma one_le_rank_of_ne_zero {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 := by
    have hm : M *ᵥ Pi.single j (1 : ℂ) ∈ (⊥ : Submodule ℂ (Fin D → ℂ)) :=
      hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
    rwa [Submodule.mem_bot] at hm
  simpa [Matrix.mulVec_single_one] using congrFun hz a

/-- **Rank-two obstruction in \((S_1(K)^\dagger)^\perp\) (without trace preservation).**
For every positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), every nonzero matrix
trace-orthogonal to `conjKrausSpan K` has rank at least two. -/
theorem one_lt_rank_of_mem_orth_conjKrausSpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X : Mat} (hX : X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K))
    (hXne : X ≠ 0) :
    1 < X.rank := by
  by_contra hle
  have hpos : 1 ≤ X.rank := one_le_rank_of_ne_zero hXne
  have hrank1 : X.rank = 1 := by omega
  obtain ⟨u, w, hu, hw, hXeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one X hrank1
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
    rw [star_dotProduct, star_star, star_zero, dotProduct_comm] at hs
    exact hs
  have hspread : vectorSpreadSpan K v 1 = ⊤ :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
      (by simpa only [pow_one] using hPI) v hv
  have horth_all : ∀ y ∈ vectorSpreadSpan K v 1, dotProduct y (star u) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨σ, rfl⟩ := hx
        simpa [evalWord, List.ofFn_succ] using horth_i (σ 0)
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul _ _ _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hu0 : dotProduct (star u) u = 0 :=
    (dotProduct_comm _ _).trans (horth_all u (hspread ▸ Submodule.mem_top))
  have hnorm : ∑ a : Fin D, ‖u a‖ ^ 2 = 0 := by
    rw [dotProduct_star_self_eq] at hu0; exact_mod_cast hu0
  apply hu; funext a
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm a (Finset.mem_univ a)))

/-- Left multiplication by any \(B \in S_1(K)\) sends \(S(K)^\perp\) into
\((S_1(K)^\dagger)^\perp\). -/
lemma mul_mem_orth_conjKrausSpan {ι : Type*} (K : ι → Mat)
    {B Z : Mat} (hB : B ∈ wordSpan K 1)
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    B * Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) := by
  have hmul : ∀ A ∈ wordSpan K 1, Aᴴ * B ∈ confusabilitySpan K := by
    intro A hA; rw [wordSpan_one] at hA hB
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
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Y hY; rw [Matrix.traceBilinForm_apply]
  induction hY using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx; rw [← Matrix.mul_assoc]
      exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ ((K i)ᴴ * B)
        (hmul (K i) (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩))
  | zero => simp
  | add _ _ _ _ hx hy => simp [Matrix.add_mul, hx, hy]
  | smul _ _ _ hx => simp [hx]

/-- **Universal Kraus-rank lower bound for positivity-improving maps (without trace preservation).**
For any finite Kraus family \(K\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is positivity-improving,
the Kraus rank satisfies \(\operatorname{krausRank}(K) \ge 2D - 1\). -/
theorem two_mul_sub_one_le_krausRank_of_isPositivityImproving {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    2 * D - 1 ≤ krausRank K := by
  by_cases hD : D = 0
  · simp [hD]
  let V : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K)
  have hVle : Module.finrank ℂ V ≤ (D - 1) ^ 2 := by
    rw [sq]
    exact finrank_le_mul_sub_of_forall_rank_gt (m := D) (n := D) (r := 1) V fun X hX hXne ↦
      one_lt_rank_of_mem_orth_conjKrausSpan K hPI hX hXne
  have hVeq := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (conjKrausSpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hkr_le : krausRank K ≤ D ^ 2 := htot ▸ Submodule.finrank_le (wordSpan K 1)
  have hid : (D - 1) ^ 2 + (2 * D - 1) = D ^ 2 := by
    zify [show 1 ≤ D by omega, show 1 ≤ 2 * D by omega]; ring
  rw [finrank_conjKrausSpan, htot] at hVeq
  change Module.finrank ℂ V = D ^ 2 - krausRank K at hVeq
  omega

/-! ### Low-rank Kraus element bound and universal confusability-span sharpening -/

private lemma exists_proj_onto_ker_mulVecLin (B : Mat) :
    ∃ P : Mat, P.rank = D - B.rank ∧ ∀ Z : Mat, B * Z = 0 → P * Z = Z := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker B.mulVecLin)
  let π : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ) :=
    (LinearMap.ker B.mulVecLin).subtype.comp (Submodule.projectionOnto _ _ hC)
  let P : Mat := LinearMap.toMatrix' π
  have hP_apply : ∀ v : Fin D → ℂ, P *ᵥ v = π v := fun v ↦ by simp [P]
  have hP_fix : ∀ v ∈ LinearMap.ker B.mulVecLin, P *ᵥ v = v := fun v hv ↦ by
    change P *ᵥ (⟨v, hv⟩ : LinearMap.ker B.mulVecLin) = v
    rw [hP_apply, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hC ⟨v, hv⟩]
    rfl
  have hP_range : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin := by
    refine le_antisymm ?_ fun v hv ↦ ⟨v, hP_fix v hv⟩
    rintro _ ⟨v, rfl⟩
    change P *ᵥ v ∈ LinearMap.ker B.mulVecLin
    rw [hP_apply]; exact (Submodule.projectionOnto _ _ hC v).property
  have hP_rank : P.rank = D - B.rank := by
    rw [← Matrix.finrank_range_mulVecLin P, ← Matrix.finrank_range_mulVecLin B]
    rw [hP_range]
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  refine ⟨P, hP_rank, fun Z hBZ ↦ ?_⟩
  ext i j
  have hcol : Z.col j ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one Z j,
      Matrix.mulVec_mulVec, hBZ, Matrix.zero_mulVec]
  have h1 := congrFun (hP_fix (Z.col j) hcol) i
  have h2 : (P * Z) i j = (P *ᵥ Z.col j) i := by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  rw [h2, h1]; rfl

private lemma rank_one_mat : (1 : Mat).rank = D := by
  simpa only [Fintype.card_fin] using (Matrix.rank_one (n := Fin D) (R := ℂ))

/-- **Low-rank Kraus element bound on \(\dim_{\mathbb{C}} S(K)^\perp\) (without trace
preservation).** For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) and
any matrix \(B \in S_1(K)\) in its one-letter Kraus span,
\(\dim_{\mathbb{C}} S(K)^\perp \le (\operatorname{rank}(B) - 1)(D - 1) +
(D - \operatorname{rank}(B) - 2)(D - 2)\). -/
theorem finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (B.rank - 1) * (D - 1) + (D - B.rank - 2) * (D - 2) := by
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  let V : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K)
  have hBZ_mem_V : ∀ Z ∈ W, B * Z ∈ V := by
    intro Z hZ
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro Y hY
    rw [Matrix.traceBilinForm_apply]
    induction hY using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [wordSpan_one] at hB
        induction hB using Submodule.span_induction with
        | mem _ hj =>
            obtain ⟨j, rfl⟩ := hj
            rw [← Matrix.mul_assoc]
            exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ (confusabilityKraus K (i, j))
              (Submodule.subset_span ⟨(i, j), rfl⟩)
        | zero => simp
        | add _ _ _ _ hx hy => simp [Matrix.add_mul, Matrix.mul_add, hx, hy]
        | smul _ _ _ hx => simp [hx]
    | zero => simp
    | add _ _ _ _ hx hy => simp [Matrix.add_mul, hx, hy]
    | smul _ _ _ hx => simp [hx]
  let f : W →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict W
  have hrn : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ W := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : LinearMap.range f ≤ LinearMap.range (rectTwoSidedMul B (1 : Mat)) := by
    rintro _ ⟨⟨Z, _⟩, rfl⟩
    exact ⟨Z, by simp [f, rectTwoSidedMul]⟩
  have hrange_rank : ∀ M ∈ LinearMap.range f, M ≠ 0 → 1 < M.rank := by
    rintro _ ⟨⟨Z, hZW⟩, rfl⟩ hne
    exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI (hBZ_mem_V Z hZW) hne
  have hrange_bound : Module.finrank ℂ (LinearMap.range f) ≤ (B.rank - 1) * (D - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := (1 : Mat)) (t := 1)
      hrange_le hrange_rank
    rwa [rank_one_mat] at h
  obtain ⟨P, hPrank, hPZ⟩ := exists_proj_onto_ker_mulVecLin B
  let Ksub : Submodule ℂ Mat := (LinearMap.ker f).map W.subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker f) :=
    Submodule.finrank_map_subtype_eq W (LinearMap.ker f)
  have hKle : Ksub ≤ LinearMap.range (rectTwoSidedMul P (1 : Mat)) := by
    rintro _ ⟨⟨Z, _⟩, hker, rfl⟩
    exact ⟨Z, by simpa [rectTwoSidedMul] using hPZ Z hker⟩
  have hKrank : ∀ M ∈ Ksub, M ≠ 0 → 2 < M.rank := by
    rintro _ ⟨⟨Z, hZW⟩, _, rfl⟩ hne
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
    omega
  have hker_bound : Module.finrank ℂ (LinearMap.ker f) ≤ (D - B.rank - 2) * (D - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := (1 : Mat)) (t := 2)
      hKle hKrank
    rwa [hKfin, hPrank, rank_one_mat] at h
  change Module.finrank ℂ W ≤ _
  omega

private lemma sqrt_two_mul_sub_two_le (hD : 3 ≤ D) :
    Nat.sqrt (2 * D - 2) ≤ D - 1 ∧ Nat.sqrt (2 * D - 2) ≤ (D - 2) ^ 2 + 1 := by
  have hs_le : Nat.sqrt (2 * D - 2) ≤ D - 1 := by
    have hs_sq : Nat.sqrt (2 * D - 2) * Nat.sqrt (2 * D - 2) ≤ 2 * D - 2 := Nat.sqrt_le _
    by_contra hlt
    have hsq : D * D ≤ Nat.sqrt (2 * D - 2) * Nat.sqrt (2 * D - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * D - 2 ≤ 2 * D := Nat.sub_le _ _
    nlinarith
  have hle_rhs : D - 1 ≤ (D - 2) ^ 2 + 1 := by
    zify [show 1 ≤ D by omega, show 2 ≤ D by omega]; nlinarith
  exact ⟨hs_le, hs_le.trans hle_rhs⟩

/-- **Universal sharpened upper bound on \(\dim_{\mathbb{C}} S(K)^\perp\) for \(D \ge 3\)
(without trace preservation).** For any positivity-improving finite Kraus family \(K\) on
\(M_D(\mathbb{C})\) with \(D \ge 3\),
\(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\). -/
theorem finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (hD : 3 ≤ D)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 2) ^ 2 + 1 - Nat.sqrt (2 * D - 2) := by
  set s : ℕ := Nat.sqrt (2 * D - 2)
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s * s ≤ 2 * D - 2 := Nat.sqrt_le (2 * D - 2)
  have hs_le : s ≤ D - 1 := (sqrt_two_mul_sub_two_le hD).1
  have hs_le_rhs : s ≤ (D - 2) ^ 2 + 1 := (sqrt_two_mul_sub_two_le hD).2
  have hkr : 2 * D - 1 ≤ krausRank K :=
    two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
  have hex : ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B.rank ≤ D - s := by
    by_contra hall; push Not at hall
    have hle := finrank_le_mul_sub_of_forall_rank_gt (m := D) (n := D) (r := D - s)
      (wordSpan K 1) hall
    have hsub : D - (D - s) = s := by omega
    rw [hsub] at hle
    change krausRank K ≤ s * s at hle
    omega
  obtain ⟨B, hBmem, hBne, hBrank_le⟩ := hex
  have hBrank_pos : 1 ≤ B.rank := one_le_rank_of_ne_zero hBne
  have hbound := finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one K hPI hBmem
  have halg : (B.rank - 1) * (D - 1) + (D - B.rank - 2) * (D - 2) ≤ (D - 2) ^ 2 + 1 - s := by
    rw [Nat.sub_sub]
    zify [hBrank_pos, show 1 ≤ D by omega, show B.rank + 2 ≤ D by omega,
      show 2 ≤ D by omega, hs_le_rhs]
    have hBs : (B.rank : ℤ) + (s : ℤ) ≤ (D : ℤ) := by omega
    nlinarith
  exact hbound.trans halg

/-- **Universal sharpened lower bound on \(\dim_{\mathbb{C}} S(K)\) for \(D \ge 3\)
(without trace preservation).** For any positivity-improving finite Kraus family \(K\) on
\(M_D(\mathbb{C})\) with \(D \ge 3\),
\(\dim_{\mathbb{C}} S(K) \ge 4D - 5 + \lfloor\sqrt{2D - 2}\rfloor\). -/
theorem four_mul_sub_five_add_sqrt_le_finrank_confusabilitySpan (hD : 3 ≤ D)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    4 * D - 5 + Nat.sqrt (2 * D - 2) ≤ Module.finrank ℂ (confusabilitySpan K) := by
  set s : ℕ := Nat.sqrt (2 * D - 2)
  have horth := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt hD K hPI
  have hadd := finrank_orth_add_confusabilitySpan K
  have hs_le_rhs : s ≤ (D - 2) ^ 2 + 1 := (sqrt_two_mul_sub_two_le hD).2
  have hid : ((D - 2) ^ 2 + 1 - s) + (4 * D - 5 + s) = D ^ 2 := by
    zify [show 2 ≤ D by omega, show 5 ≤ 4 * D by omega, hs_le_rhs]; ring
  omega

/-! ### Unconditional \(D \le 3\), \(D \le 5\), and two-shot \(D \le 7\) vanishing -/

/-- **Full confusability span for \(D \le 3\) without trace preservation.** Every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 3\) has full
confusability span \(S(K) = M_D(\mathbb{C})\). -/
theorem confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three' (hD : D ≤ 3)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    confusabilitySpan K = ⊤ := by
  have horth0 :
      Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) = 0 := by
    by_cases hD2 : D ≤ 2
    · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq K hPI
      have h0 : (D - 2) ^ 2 = 0 := by
        have : D - 2 = 0 := by omega
        rw [this]; norm_num
      omega
    · have hD3 : D = 3 := by omega
      subst hD3
      have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (by omega) K hPI
      have hsqrt : Nat.sqrt (2 * 3 - 2) = 2 := by
        rw [show 2 * 3 - 2 = 2 * 2 by norm_num, Nat.sqrt_eq]
      rw [hsqrt] at h
      omega
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have hle := Submodule.finrank_le (confusabilitySpan K)
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **Codimension at most 8 for all \(D \le 5\) (without trace preservation).** Every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 5\) satisfies
\(\dim_{\mathbb{C}} S(K)^\perp \le 8\). -/
theorem finrank_orthogonal_confusabilitySpan_le_eight_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 8 := by
  by_cases hD2 : D ≤ 2
  · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq K hPI
    have h0 : (D - 2) ^ 2 = 0 := by
      have : D - 2 = 0 := by omega
      rw [this]; norm_num
    omega
  · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (by omega) K hPI
    have hs2 : 2 ≤ Nat.sqrt (2 * D - 2) := Nat.le_sqrt.mpr (by omega)
    have hsq : (D - 2) ^ 2 ≤ 9 := (Nat.pow_le_pow_left (by omega : D - 2 ≤ 3) 2).trans (by norm_num)
    omega

/-- **Unconditional all-shot zero-error vanishing for \(D \le 5\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 5\)
transmits no \(k\)-shot zero-error bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le_eight_of_le_five hD K hPI
  have hadd := finrank_orth_add_confusabilitySpan K
  exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI (by omega) k

/-- **Unconditional regularized zero-error vanishing for \(D \le 5\) (without trace
preservation).** Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with
\(D \le 5\) has zero regularized zero-error classical capacity: \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_le_five hD K hPI k hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five`: if \(D \le 5\) and
\(E_K^n\) is positivity-improving (without assuming trace preservation), then
\(C_0(E_K^n) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_isPositivityImproving_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_five hD (block K n) hPI

open Classical in
/-- **Unconditional regularized zero-error dichotomy at the exact positivity-improving index
\(q(E)\) for \(D \le 5\).** For a trace-preserving finite Kraus family of Kraus rank
\(r = \dim_{\mathbb{C}} S_1(K)\) (`Module.finrank ℂ (wordSpan K 1)`) on \(M_D(\mathbb{C})\)
with \(1 \le D \le 5\) whose channel \(E\) has a full-rank fixed point, either every power
\(E^n\) has nonzero regularized zero-error classical capacity, or \(E\) is irreducible and
primitive with \(q(E) \le i(K) \le (D^2 - r + 1) D^2\), \(E^{q(E)}\) is positivity-improving,
and every power \(E^n\) with \(n \ge q(E)\) satisfies \(C_0(E^n) = 0\).
Source: arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`), proved unconditionally for
\(D \le 5\). -/
theorem regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_five
    [NeZero D] (hD : D ≤ 5) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) :=
  regularizedZeroError_dichotomy_positivityImprovingIndex_of K hTP hρ hρfix fun _ hPIn ↦
    not_hasRegularizedZeroErrorCapacity_pow_of_isPositivityImproving_of_le_five hD K hPIn

/-- **Codimension at most 23 for all \(D \le 7\) (without trace preservation).** Every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 7\) satisfies
\(\dim_{\mathbb{C}} S(K)^\perp \le 23\). -/
theorem finrank_orthogonal_confusabilitySpan_le_twentyThree_of_le_seven (hD : D ≤ 7)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 23 := by
  by_cases hD5 : D ≤ 5
  · exact (finrank_orthogonal_confusabilitySpan_le_eight_of_le_five hD5 K hPI).trans (by omega)
  · have h := finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_sqrt (by omega) K hPI
    have hs3 : 3 ≤ Nat.sqrt (2 * D - 2) := Nat.le_sqrt.mpr (by omega)
    have hsq : (D - 2) ^ 2 ≤ 25 :=
      (Nat.pow_le_pow_left (by omega : D - 2 ≤ 5) 2).trans (by norm_num)
    omega

/-- **Unconditional two-shot zero-error vanishing for \(D \le 7\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 7\)
transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_le_seven (hD : D ≤ 7)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le_twentyThree_of_le_seven hD K hPI
  have hadd := finrank_orth_add_confusabilitySpan K
  exact not_hasKShotZeroErrorBit_two_of_codim_le_twentyThree K hPI (by omega)

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_seven`: if \(D \le 7\) and \(E_K^n\)
is positivity-improving (without assuming trace preservation), then \(E_K^n\) transmits no
two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_seven (hD : D ≤ 7)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_seven hD (block K n) hPI

/-! ### Hermitian spectral and rank-four obstructions without trace preservation -/

private def spreadLM {ι : Type*} [Fintype ι] (K : ι → Mat) (x : Fin D → ℂ) :
    (ι → ℂ) →ₗ[ℂ] (Fin D → ℂ) where
  toFun c := ∑ i : ι, c i • (K i *ᵥ x)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

private lemma range_spreadLM_eq_top {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {x : Fin D → ℂ} (hx : x ≠ 0) :
    LinearMap.range (spreadLM K x) = ⊤ := by
  classical
  have hspread : vectorSpreadSpan K x 1 = ⊤ :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
      (by simpa only [pow_one] using hPI) x hx
  rw [eq_top_iff, ← hspread, vectorSpreadSpan, Submodule.span_le]
  rintro _ ⟨σ, rfl⟩
  exact ⟨Pi.single (σ 0) (1 : ℂ), by simp [spreadLM, evalWord, List.ofFn_succ]⟩

private lemma exists_neg_of_pos_of_weighted_spread_zero {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (e : Fin D → Fin D → ℂ)
    (horth_e : ∀ r s : Fin D, dotProduct (star (e r)) (e s) = if r = s then 1 else 0)
    (f : Fin D → ℝ)
    (hquad : ∀ c : ι → ℂ,
      ∑ r : Fin D, f r * (∑ a : Fin D, ‖(spreadLM K (e r) c) a‖ ^ 2) = 0)
    {r₀ : Fin D} (hr₀ : 0 < f r₀) :
    ∃ r₁ : Fin D, f r₁ < 0 := by
  by_contra hall; push Not at hall
  have he₀ : e r₀ ≠ 0 := fun h0 ↦ by have := horth_e r₀ r₀; simp [h0] at this
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp
    (range_spreadLM_eq_top K hPI he₀ ▸ Submodule.mem_top (x := e r₀))
  have hnorm1 : ∑ a : Fin D, ‖e r₀ a‖ ^ 2 = 1 := by
    have h1 := horth_e r₀ r₀
    simp only [↓reduceIte, dotProduct_star_self_eq] at h1
    exact_mod_cast h1
  have hpos : 0 < ∑ r : Fin D, f r * (∑ a : Fin D, ‖(spreadLM K (e r) c) a‖ ^ 2) :=
    Finset.sum_pos' (fun r _ ↦ mul_nonneg (hall r) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      ⟨r₀, Finset.mem_univ r₀, by rw [hc, hnorm1, mul_one]; exact hr₀⟩
  linarith [hquad c]

private lemma not_card_pos_eq_one_of_weighted_spread_zero' {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (e : Fin D → Fin D → ℂ)
    (horth_e : ∀ r s : Fin D, dotProduct (star (e r)) (e s) = if r = s then 1 else 0)
    (f : Fin D → ℝ)
    (hquad : ∀ c : ι → ℂ,
      ∑ r : Fin D, f r * (∑ a : Fin D, ‖(spreadLM K (e r) c) a‖ ^ 2) = 0) :
    (Finset.univ.filter fun r : Fin D ↦ 0 < f r).card ≠ 1 := by
  classical
  intro hcard1
  obtain ⟨r₀, hr₀set⟩ := Finset.card_eq_one.mp hcard1
  have hr₀pos : 0 < f r₀ :=
    (Finset.mem_filter.mp (show r₀ ∈ Finset.univ.filter (fun r : Fin D ↦ 0 < f r) from
      hr₀set ▸ Finset.mem_singleton_self r₀)).2
  have hle0_of_ne : ∀ r : Fin D, r ≠ r₀ → f r ≤ 0 := fun r hr ↦ by
    by_contra hpos; push Not at hpos
    exact hr (Finset.mem_singleton.mp
      (hr₀set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩))
  obtain ⟨r₁, hr₁neg⟩ := exists_neg_of_pos_of_weighted_spread_zero K hPI e horth_e f hquad hr₀pos
  have hr₁ne : r₁ ≠ r₀ := fun h ↦ by subst h; linarith
  have hker : LinearMap.ker (spreadLM K (e r₀)) ≤ LinearMap.ker (spreadLM K (e r₁)) := by
    intro c hc; rw [LinearMap.mem_ker] at hc ⊢
    have hq := hquad c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hc] at hq
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero, mul_zero, zero_add] at hq
    have hsum_neg : ∑ r ∈ Finset.univ.erase r₀,
        (-f r) * (∑ a : Fin D, ‖(spreadLM K (e r) c) a‖ ^ 2) = 0 := by
      simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hq
    have hterm1 := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
      mul_nonneg (neg_nonneg.mpr (hle0_of_ne r (Finset.ne_of_mem_erase hr)))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum_neg r₁
      (Finset.mem_erase.mpr ⟨hr₁ne, Finset.mem_univ r₁⟩)
    have hsq0 : ∑ a : Fin D, ‖(spreadLM K (e r₁) c) a‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm1).resolve_left (neg_pos.mpr hr₁neg).ne'
    ext a; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 a (Finset.mem_univ a)))
  have he₀ne : e r₀ ≠ 0 := fun h0 ↦ by have := horth_e r₀ r₀; simp [h0] at this
  obtain ⟨R, hR⟩ :=
    (spreadLM K (e r₀)).exists_rightInverse_of_surjective (range_spreadLM_eq_top K hPI he₀ne)
  let T : Module.End ℂ (Fin D → ℂ) := (spreadLM K (e r₁)).comp R
  have hT_factor : ∀ c : ι → ℂ, T (spreadLM K (e r₀) c) = spreadLM K (e r₁) c := fun c ↦ by
    have hd : spreadLM K (e r₁) (R (spreadLM K (e r₀) c) - c) = 0 := hker <| by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hR, LinearMap.id_apply, sub_self]
    exact sub_eq_zero.mp (map_sub (spreadLM K (e r₁)) _ _ ▸ hd)
  have : Nontrivial (Fin D → ℂ) := ⟨⟨e r₀, 0, he₀ne⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let S : Module.End ℂ (Fin D → ℂ) := T - μ • LinearMap.id
  have hS_ne_top : LinearMap.range S ≠ ⊤ := fun htop ↦
    hv.2 (((LinearMap.injective_iff_surjective (f := S)).mpr (LinearMap.range_eq_top.mp htop))
      (by simp [S, hv.apply_eq_smul]))
  let w : Fin D → ℂ := e r₁ - μ • e r₀
  have hwne : w ≠ 0 := fun hw0 ↦ by
    have hdot : dotProduct (star (e r₁)) w = 1 := by
      simp [w, dotProduct_sub, dotProduct_smul, horth_e r₁ r₁, horth_e r₁ r₀, hr₁ne]
    rw [hw0, dotProduct_zero] at hdot; exact zero_ne_one hdot
  have hLw_le : LinearMap.range (spreadLM K w) ≤ LinearMap.range S := by
    rintro _ ⟨c, rfl⟩; refine ⟨spreadLM K (e r₀) c, ?_⟩
    dsimp only [S]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hT_factor]
    simp only [spreadLM, LinearMap.coe_mk, AddHom.coe_mk, w, Matrix.mulVec_sub, Matrix.mulVec_smul,
      smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  exact hS_ne_top (top_unique (range_spreadLM_eq_top K hPI hwne ▸ hLw_le))

private lemma weighted_spread_zero_of_orth_confusabilitySpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) {Z : Mat} (hZ : Z.IsHermitian)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    let e : Fin D → Fin D → ℂ := fun r a ↦ (hZ.eigenvectorUnitary : Mat) a r
    (∀ r s : Fin D, dotProduct (star (e r)) (e s) = if r = s then 1 else 0) ∧
      ∀ c : ι → ℂ,
        ∑ r : Fin D, hZ.eigenvalues r * (∑ a : Fin D, ‖(spreadLM K (e r) c) a‖ ^ 2) = 0 := by
  let U : Mat := hZ.eigenvectorUnitary
  let e : Fin D → Fin D → ℂ := fun r a ↦ U a r
  have horth_e : ∀ r s : Fin D, dotProduct (star (e r)) (e s) = if r = s then 1 else 0 := by
    intro r s
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hZ.eigenvectorUnitary.property
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, e] using
      congrFun (congrFun hUhU r) s
  have hZeq : Z = ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) • vecMulVec (e r) (star (e r)) := by
    have hspec : Z = U * Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hZ.spectral_theorem
    conv_lhs => rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hpair : ∀ i j : ι,
      ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
        dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) = 0 := fun i j ↦ by
    have h0 := hZorth (confusabilityKraus K (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
    rw [hZeq] at h0
    have htr : ∀ r : Fin D,
        ((K i)ᴴ * K j * vecMulVec (e r) (star (e r))).trace =
          dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) := fun r ↦ by
      rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simpa only [confusabilityKraus, Finset.mul_sum, Matrix.mul_smul, trace_sum, Matrix.trace_smul,
      smul_eq_mul, htr] using h0
  refine ⟨horth_e, fun c ↦ ?_⟩
  have hC : ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
      dotProduct (star (spreadLM K (e r) c)) (spreadLM K (e r) c) = 0 := by
    have hexp : ∀ r : Fin D,
        dotProduct (star (spreadLM K (e r) c)) (spreadLM K (e r) c) =
          ∑ i : ι, ∑ j : ι, star (c i) * c j *
            dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) := fun r ↦ by
      change dotProduct (star (∑ i : ι, c i • (K i *ᵥ e r))) (∑ j : ι, c j • (K j *ᵥ e r)) = _
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfactor : ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
        (star (c i) * c j * dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r)) =
        star (c i) * c j * ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
          dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfactor, hpair i j, mul_zero]
  simp_rw [dotProduct_star_self_eq] at hC; exact_mod_cast hC

/-- **No rank-one positive or negative spectral part in \(S(K)^\perp\) (without trace
preservation).** If \(E_K\) is positivity-improving, then no Hermitian matrix \(Z\) orthogonal to
the confusability span \(S(K)\) has exactly one positive eigenvalue or exactly one negative
eigenvalue. -/
theorem card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z.IsHermitian)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    (Finset.univ.filter fun r : Fin D ↦ 0 < hZ.eigenvalues r).card ≠ 1 ∧
      (Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r < 0).card ≠ 1 := by
  obtain ⟨horth_e, hquad⟩ := weighted_spread_zero_of_orth_confusabilitySpan K hZ hZorth
  refine ⟨not_card_pos_eq_one_of_weighted_spread_zero' K hPI _ horth_e hZ.eigenvalues hquad, ?_⟩
  have hneg := not_card_pos_eq_one_of_weighted_spread_zero' K hPI _ horth_e
    (fun r ↦ -hZ.eigenvalues r)
    (fun c ↦ by simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hquad c)
  simpa only [Left.neg_pos_iff] using hneg

/-- **Hermitian rank-four obstruction in \(S(K)^\perp\) (without trace preservation).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), every nonzero
Hermitian matrix \(Z\) trace-orthogonal to the confusability span \(S(K)\) has rank at least
four. -/
theorem four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z.IsHermitian) (hZne : Z ≠ 0)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    4 ≤ Z.rank := by
  classical
  obtain ⟨horth_e, hquad⟩ := weighted_spread_zero_of_orth_confusabilitySpan K hZ hZorth
  obtain ⟨hpos1, hneg1⟩ :=
    card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan_of_isPositivityImproving K hPI hZ hZorth
  let U : Mat := hZ.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hZ.eigenvectorUnitary.property
  have hspec : Z = U * Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hZ.spectral_theorem
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin D, hZ.eigenvalues r ≠ 0 := by
    by_contra hall; push Not at hall; apply hZne; rw [hspec]
    have hd : Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) = (0 : Mat) := by
      ext a b; by_cases h : a = b <;> simp [h, hall]
    rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  let Spos := Finset.univ.filter fun r : Fin D ↦ 0 < hZ.eigenvalues r
  let Sneg := Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r < 0
  let Snz := Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r ≠ 0
  have hquad_neg : ∀ c : ι → ℂ,
      ∑ r : Fin D, (-hZ.eigenvalues r) *
        (∑ a : Fin D, ‖(spreadLM K (fun b ↦ U b r) c) a‖ ^ 2) = 0 := fun c ↦ by
    simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hquad c
  have hpos_neg : (∃ r : Fin D, 0 < hZ.eigenvalues r) ∧ (∃ r : Fin D, hZ.eigenvalues r < 0) := by
    rcases lt_or_gt_of_ne hr₀ with hlt | hgt
    · obtain ⟨rp, hrp⟩ := exists_neg_of_pos_of_weighted_spread_zero K hPI _ horth_e
        (fun r ↦ -hZ.eigenvalues r) hquad_neg (neg_pos.mpr hlt)
      exact ⟨⟨rp, by linarith⟩, ⟨r₀, hlt⟩⟩
    · obtain ⟨rn, hrn⟩ := exists_neg_of_pos_of_weighted_spread_zero K hPI _ horth_e
        hZ.eigenvalues hquad hgt
      exact ⟨⟨r₀, hgt⟩, ⟨rn, hrn⟩⟩
  have hpos_ge1 : 1 ≤ Spos.card :=
    Finset.card_pos.mpr (hpos_neg.1.imp fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  have hneg_ge1 : 1 ≤ Sneg.card :=
    Finset.card_pos.mpr (hpos_neg.2.imp fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  have hunion : Spos ∪ Sneg = Snz := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg,
      Snz]
    rw [or_comm, ← ne_iff_lt_or_gt]
  have hSnz_ge : 4 ≤ Snz.card := by
    rw [← hunion, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    change Spos.card ≠ 1 at hpos1; change Sneg.card ≠ 1 at hneg1
    change 4 ≤ Spos.card + Sneg.card; omega
  have hDmat_eq : Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) = Uᴴ * Z * U := by
    have h1 := congrArg (fun M ↦ Uᴴ * M * U) hspec
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUhU,
      Matrix.one_mul, Matrix.mul_one] using h1.symm
  have hDmat_le : (Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues)).rank ≤ Z.rank :=
    hDmat_eq ▸ (Matrix.rank_mul_le_left (Uᴴ * Z) U).trans (Matrix.rank_mul_le_right Uᴴ Z)
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hDmat_le
  have hfilt :
      (Finset.univ.filter fun r : Fin D ↦ (RCLike.ofReal (K := ℂ) ∘ hZ.eigenvalues) r ≠ 0) =
        Snz := by
    ext r; simp [Snz]
  rw [hfilt] at hDmat_le; omega

end Kraus

end
