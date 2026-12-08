/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilitySharpBounds
import QICLean.Kraus.Wielandt.ConfusabilityHigherRankBounds
import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport

/-!
# Asymmetric two-sided slice bounds, rank-one reduction, and \(D \le 9\) all-shot closures

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file develops the orthogonal
projection and conjugate-Kraus-span infrastructure together with two algebraic engines for
multi-shot zero-error capacity:

1. **Engine 1 (Rectangular asymmetric two-sided slice bound):** for any rectangular matrices
   \(X, Y \in M_{D \times N}(\mathbb{C})\) and any \(B \in S_1(K)\), restricting left
   multiplication \(Z \mapsto B Z\) to \(W_2 = S(K)^\perp \cap \operatorname{ran}(C \mapsto
   X C Y^\dagger)\) yields
   \(\dim_{\mathbb{C}} W_2 \le (\operatorname{rank}(B X) - 1)(\operatorname{rank}(Y) - 1) +
   (\operatorname{rank}(X) - \operatorname{rank}(B X) - 2)(\operatorname{rank}(Y) - 2)\), and
   symmetrically with \(X, Y\) swapped. Combined with rectangular low-rank Kraus extraction this
   closes:
   * all-shot and regularized zero-error vanishing through codimension \(9\) for all \(D \le 9\);
   * all-shot and regularized vanishing through codimension \(10\) at \(D = 6\) whenever
     \(\operatorname{krausRank}(K) \ge 13\) or \(S_1(K)\) contains a nonzero matrix of rank at
     most \(2\).
2. **Engine 2 (Rank-one Kraus reduction \(D \to D - 1\)):** a rank-\(1\) element
   \(A \in S_1(K)\) confines \(S(K)^\perp\) inside the supported slice of the rank-\((D - 1)\)
   orthogonal projection onto \(\ker A\), immediately closing \(D = 6\) with
   \(\dim_{\mathbb{C}} S(K)^\perp \le 8\) and \(C_0(E_K) = 0\).

**Scope restriction (general dimension \(D \ge 6\)):** together with
`ConfusabilityTwoShotSlice.lean` and `ConfusabilityKernelCompression.lean`, these results narrow
the open \(D = 6\) multi-shot window to \(11 \le \operatorname{krausRank}(K^{[n]}) \le 13\) and
\(\dim_{\mathbb{C}} S(K^{[n]})^\perp \ge 10\) (and \(\ge 11\) when \(\operatorname{krausRank} =
13\) or \(S_1(K^{[n]})\) contains a rank-\(2\) operator); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `Kraus.conjKrausSpan`: the conjugate-transposed one-letter Kraus span
  \(\operatorname{span}_{\mathbb{C}}\{K_i^\dagger : i \in \iota\}\).

## Main results

* `Kraus.mem_conjKrausSpan_iff`, `Kraus.one_lt_rank_of_mem_orth_conjKrausSpan`,
  `Kraus.mul_mem_orth_conjKrausSpan`, `Kraus.exists_orthProj_onto_submodule`,
  `Kraus.finrank_projSupportedSubmodule_eq_zero_of_rank_le_three`.
* `Kraus.finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one` (and `_right`),
  `Kraus.exists_mem_wordSpan_one_mul_rect_rank_le`.
* `Kraus.not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_nine`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_nine` (and `_pow`).
* `Kraus.exists_orthProj_rank_sub_one_le_projSupported_of_rank_one`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_one` (and `_pow`).
* `Kraus.not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank`
  (and `_pow`),
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_exists_rank_le_two`
  (and `_pow`).

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Conjugate Kraus span, orthogonal projections, and small-slice vanishing -/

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

private lemma one_le_rank_of_ne_zero_rect' {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma dotProduct_star_self_eq_as (v : Fin D → ℂ) :
    dotProduct (star v) v = ((∑ a : Fin D, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Rank-two obstruction in \((S_1(K)^\dagger)^\perp\) (without trace preservation).**
For every positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), every nonzero matrix
trace-orthogonal to `conjKrausSpan K` has rank at least two. -/
theorem one_lt_rank_of_mem_orth_conjKrausSpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X : Mat} (hX : X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K))
    (hXne : X ≠ 0) :
    1 < X.rank := by
  by_contra hle
  have hpos : 1 ≤ X.rank := one_le_rank_of_ne_zero_rect' hXne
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
    rw [dotProduct_star_self_eq_as] at hu0; exact_mod_cast hu0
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

/-- **Orthogonal projection onto a complex vector subspace.** Every subspace
\(S \subseteq \mathbb{C}^D\) is the column space of a Hermitian idempotent matrix
\(P \in M_D(\mathbb{C})\) with \(P^\dagger = P\), \(P^2 = P\), and
\(\operatorname{rank}(P) = \dim_{\mathbb{C}} S\). -/
theorem exists_orthProj_onto_submodule (S : Submodule ℂ (Fin D → ℂ)) :
    ∃ P : Mat, Pᴴ = P ∧ P * P = P ∧ P.rank = Module.finrank ℂ S ∧
      LinearMap.range P.mulVecLin = S := by
  classical
  let eLp : EuclideanSpace ℂ (Fin D) ≃ₗ[ℂ] (Fin D → ℂ) :=
    WithLp.linearEquiv 2 ℂ (Fin D → ℂ)
  let S' : Submodule ℂ (EuclideanSpace ℂ (Fin D)) := S.map eLp.symm.toLinearMap
  let b := stdOrthonormalBasis ℂ S'
  let v : Fin (Module.finrank ℂ S') → (Fin D → ℂ) :=
    fun α ↦ (b α : EuclideanSpace ℂ (Fin D)).ofLp
  have hv_mem : ∀ α, v α ∈ S := fun α ↦ by
    obtain ⟨w, hwS, hweq⟩ := Submodule.mem_map.mp (b α).property
    have hEq : v α = w := congrArg WithLp.ofLp hweq.symm
    exact hEq ▸ hwS
  have hv_orth : ∀ α β, dotProduct (star (v α)) (v β) = if α = β then 1 else 0 := fun α β ↦ by
    have h : @inner ℂ (EuclideanSpace ℂ (Fin D)) _ (b α) (b β) = if α = β then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal α β
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  let P : Mat := ∑ α, vecMulVec (v α) (star (v α))
  have hPh : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ext i j; simp [vecMulVec_apply, mul_comm]
  have hPidem : P * P = P := by
    change (∑ α, vecMulVec (v α) (star (v α))) * (∑ β, vecMulVec (v β) (star (v β))) =
      ∑ α, vecMulVec (v α) (star (v α))
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    have hmul : ∀ β, vecMulVec (v α) (star (v α)) * vecMulVec (v β) (star (v β)) =
        (if α = β then (1 : ℂ) else 0) • vecMulVec (v α) (star (v β)) := fun β ↦ by
      rw [← hv_orth α β]; ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, dotProduct,
        Pi.star_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp [hmul]
  have hP_mulVec : ∀ x : Fin D → ℂ,
      P *ᵥ x = ∑ α, dotProduct (star (v α)) x • v α := fun x ↦ by
    funext i
    simp only [P, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  have hP_fix : ∀ x ∈ S, P *ᵥ x = x := fun x hxS ↦ by
    let x' : S' := ⟨eLp.symm x, Submodule.mem_map.mpr ⟨x, hxS, rfl⟩⟩
    have hrepr : x = ∑ α, b.repr x' α • v α := by
      have hsum := congrArg (fun z : S' ↦ (z : EuclideanSpace ℂ (Fin D)).ofLp) (b.sum_repr x')
      change (eLp.symm x).ofLp = _; simpa [x', v] using hsum.symm
    have hdot : ∀ α, dotProduct (star (v α)) x = b.repr x' α := fun α ↦ by
      conv_lhs => rw [hrepr]
      rw [dotProduct_sum]; simp_rw [dotProduct_smul, smul_eq_mul, hv_orth α]; simp
    rw [hP_mulVec]; simp_rw [hdot]; exact hrepr.symm
  have hPrange : LinearMap.range P.mulVecLin = S :=
    le_antisymm (by
      rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, hP_mulVec]
      exact Submodule.sum_mem S fun α _ ↦ Submodule.smul_mem S _ (hv_mem α))
      fun x hx ↦ ⟨x, hP_fix x hx⟩
  exact ⟨P, hPh, hPidem, by rw [← Matrix.finrank_range_mulVecLin, hPrange],
    hPrange⟩

private lemma rank_one_mat_as : (1 : Mat).rank = D := by
  rw [← Matrix.finrank_range_mulVecLin]
  have htop : LinearMap.range (1 : Mat).mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma finrank_orth_add_confSpan_as {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma conjTranspose_mem_orth_confSpan_as {ι : Type*} (K : ι → Mat)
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

private lemma finrank_eq_of_conjTranspose_iff_as {U V : Submodule ℂ Mat}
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

private lemma mul_eq_self_of_idem_range {P : Mat} (hPidem : P * P = P) {N : ℕ}
    {Z : Matrix (Fin D) (Fin N) ℂ}
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) :
    P * Z = Z := by
  ext i j
  obtain ⟨v, hv⟩ := hcol j
  have hfix : P *ᵥ Z.col j = Z.col j := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
  have h2 : (P * Z) i j = (P *ᵥ Z.col j) i := by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  rw [h2, congrFun hfix i]; rfl

private lemma rank_add_le_of_mul_eq_zero_rect {N : ℕ} {A : Mat} {M : Matrix (Fin D) (Fin N) ℂ}
    (h : A * M = 0) : A.rank + M.rank ≤ D := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hM : M.rank ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact Submodule.finrank_mono hle
  rw [← Matrix.finrank_range_mulVecLin A]
  omega

/-- **Vanishing of rank-at-most-three Hermitian projection slices (without trace preservation).**
For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any Hermitian matrix
\(P \in M_D(\mathbb{C})\) of rank at most \(3\), the \(P\)-supported slice of \(S(K)^\perp\) is
trivial. -/
theorem finrank_projSupportedSubmodule_eq_zero_of_rank_le_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {P : Mat} (hPh : Pᴴ = P) (hP3 : P.rank ≤ 3) :
    Module.finrank ℂ (projSupportedSubmodule
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P) = 0 := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  let WP := projSupportedSubmodule W P
  have hbot : WP = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro Z hZ; by_contra hZne
    have hZh : Zᴴ ∈ WP := ⟨conjTranspose_mem_orth_confSpan_as K hZ.1,
      by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hZ.2.2,
      by simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hZ.2.1⟩
    let H₁ : Mat := Z + Zᴴ
    let H₂ : Mat := Complex.I • (Z - Zᴴ)
    have hH : ∃ H ∈ WP, H.IsHermitian ∧ H ≠ 0 := by
      by_cases h10 : H₁ = 0
      · refine ⟨H₂, WP.smul_mem _ (WP.sub_mem hZ hZh),
          by simp [Matrix.IsHermitian, H₂, Complex.conj_I, neg_smul, ← smul_neg], fun h20 ↦ ?_⟩
        apply hZne
        have hsub : Z - Zᴴ = 0 := (smul_eq_zero.mp h20).resolve_left Complex.I_ne_zero
        have h2 : (2 : ℂ) • Z = 0 := by
          have : (2 : ℂ) • Z = H₁ + (Z - Zᴴ) := by simp only [H₁, two_smul]; abel
          rw [this, h10, hsub, add_zero]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      · exact ⟨H₁, WP.add_mem hZ hZh, by simp [Matrix.IsHermitian, H₁, add_comm], h10⟩
    obtain ⟨H, hHWP, hHH, hHne⟩ := hH
    have hH4 :=
      four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
        K hPI hHH hHne ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHWP.1)
    have hHle : H.rank ≤ P.rank := by
      rw [← hHWP.2.1]; exact Matrix.rank_mul_le_left P H
    omega
  change Module.finrank ℂ WP = 0; rw [hbot, finrank_bot]

/-! ### Engine 1: Rectangular asymmetric two-sided slice bound -/

/-- **Rectangular asymmetric two-sided slice bound (left form, without trace preservation).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), any rectangular
matrices \(X, Y \in M_{D \times N}(\mathbb{C})\), and any \(B \in S_1(K)\),
\(\dim_{\mathbb{C}}(S(K)^\perp \cap \operatorname{ran}(C \mapsto X C Y^\dagger)) \le
(\operatorname{rank}(B X) - 1)(\operatorname{rank}(Y) - 1) +
(\operatorname{rank}(X) - \operatorname{rank}(B X) - 2)(\operatorname{rank}(Y) - 2)\). -/
theorem finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      ((B * X).rank - 1) * (Y.rank - 1) + (X.rank - (B * X).rank - 2) * (Y.rank - 2) := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ)
  let f : W₂ →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict W₂
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : LinearMap.range f ≤ LinearMap.range (rectTwoSidedMul (B * X) Yᴴ) := by
    rintro _ ⟨⟨_, _, C, rfl⟩, rfl⟩
    exact ⟨C, by simp [f, rectTwoSidedMul, Matrix.mul_assoc]⟩
  have hrange_rank : ∀ M ∈ LinearMap.range f, M ≠ 0 → 1 < M.rank := by
    rintro _ ⟨⟨Z, hZW, _⟩, rfl⟩ hne
    exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI (mul_mem_orth_conjKrausSpan K hB hZW) hne
  have hrange_bound : Module.finrank ℂ (LinearMap.range f) ≤ ((B * X).rank - 1) * (Y.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B * X) (B := Yᴴ) (t := 1)
      hrange_le hrange_rank
    rwa [Matrix.rank_conjTranspose] at h
  let S₀ : Submodule ℂ (Fin D → ℂ) := LinearMap.range X.mulVecLin ⊓ LinearMap.ker B.mulVecLin
  have hS₀_dim : Module.finrank ℂ S₀ = X.rank - (B * X).rank := by
    let g := B.mulVecLin.domRestrict (LinearMap.range X.mulVecLin)
    have hgrn := LinearMap.finrank_range_add_finrank_ker g
    have hgran : LinearMap.range g = LinearMap.range (B * X).mulVecLin := by
      ext y; constructor
      · rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by simp [g, Matrix.mulVec_mulVec]⟩
      · rintro ⟨v, rfl⟩; exact ⟨⟨X *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, Matrix.mulVec_mulVec]⟩
    have hgker : (LinearMap.ker g).map (LinearMap.range X.mulVecLin).subtype = S₀ := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, S₀, Submodule.mem_inf, g]
      exact ⟨by rintro ⟨⟨v, hv⟩, hBv, rfl⟩; exact ⟨hv, hBv⟩,
        fun ⟨hv, hBv⟩ ↦ ⟨⟨v, hv⟩, hBv, rfl⟩⟩
    rw [hgran, ← Submodule.finrank_map_subtype_eq (LinearMap.range X.mulVecLin) (LinearMap.ker g),
      hgker] at hgrn
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at hgrn
    omega
  obtain ⟨P₀, _, hP₀idem, hP₀rank, hP₀range⟩ := exists_orthProj_onto_submodule S₀
  let Ksub : Submodule ℂ Mat := (LinearMap.ker f).map W₂.subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker f) :=
    Submodule.finrank_map_subtype_eq W₂ (LinearMap.ker f)
  have hKle : Ksub ≤ LinearMap.range (rectTwoSidedMul P₀ Yᴴ) := by
    rintro _ ⟨⟨Z, _, C, hZeq⟩, hBZ, rfl⟩
    change X * C * Yᴴ = Z at hZeq
    have hP₀Z : P₀ * Z = Z := mul_eq_self_of_idem_range hP₀idem fun j ↦ by
      rw [hP₀range]; refine ⟨?_, ?_⟩
      · refine ⟨(C * Yᴴ) *ᵥ Pi.single j (1 : ℂ), ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZeq,
          Matrix.mulVec_single_one]
      · change B *ᵥ Z.col j = 0
        rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, show B * Z = 0 from hBZ,
          Matrix.zero_mulVec]
    refine ⟨X * C, ?_⟩
    change P₀ * (X * C) * Yᴴ = Z
    rw [Matrix.mul_assoc P₀ (X * C) Yᴴ, hZeq, hP₀Z]
  have hKrank : ∀ M ∈ Ksub, M ≠ 0 → 2 < M.rank := by
    rintro _ ⟨⟨Z, hZW, _⟩, _, rfl⟩ hne
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
    omega
  have hker_bound :
      Module.finrank ℂ (LinearMap.ker f) ≤ (X.rank - (B * X).rank - 2) * (Y.rank - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P₀) (B := Yᴴ) (t := 2)
      hKle hKrank
    rwa [hKfin, hP₀rank, hS₀_dim, Matrix.rank_conjTranspose] at h
  change Module.finrank ℂ W₂ ≤ _; omega

/-- **Rectangular asymmetric two-sided slice bound (right form, without trace preservation).**
Conjugate-transpose symmetric companion of
`finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one`. -/
theorem finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one_right {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    (X Y : Matrix (Fin D) (Fin N) ℂ) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
          LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤
      ((B * Y).rank - 1) * (X.rank - 1) + (Y.rank - (B * Y).rank - 2) * (X.rank - 2) := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  have heq : Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
      Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul Y Xᴴ) : Submodule ℂ Mat) :=
    finrank_eq_of_conjTranspose_iff_as
      (fun M ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_as K hMW, Cᴴ, by
        rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
      (fun M ⟨hMW, C, hC⟩ ↦ ⟨conjTranspose_mem_orth_confSpan_as K hMW, Cᴴ, by
        rw [← hC]; simp [rectTwoSidedMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
  rw [heq]
  exact finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI Y X hB

private lemma rank_mul_eq_of_range_eq {N : ℕ} {P : Mat} {X : Matrix (Fin D) (Fin N) ℂ}
    (hPrange : LinearMap.range P.mulVecLin = LinearMap.range X.mulVecLin) (B : Mat) :
    (B * X).rank = (B * P).rank := by
  have hrange_eq : LinearMap.range (B * X).mulVecLin = LinearMap.range (B * P).mulVecLin := by
    ext y; constructor
    · rintro ⟨w, rfl⟩
      have hmem : X *ᵥ w ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := hmem
      exact ⟨v, by simpa [Matrix.mulVec_mulVec] using congrArg (fun z ↦ B *ᵥ z) hv⟩
    · rintro ⟨v, rfl⟩
      have hmem : P *ᵥ v ∈ LinearMap.range X.mulVecLin := hPrange ▸ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hmem
      exact ⟨w, by simpa [Matrix.mulVec_mulVec] using congrArg (fun z ↦ B *ᵥ z) hw⟩
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hrange_eq]

/-- **Low-rank Kraus element extraction on a rectangular column space (without trace
preservation).** For any positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(X \in M_{D \times N}(\mathbb{C})\) with \(\operatorname{rank}(X) \ge 1\), if
\((D - s)(\operatorname{rank}(X) - s) < D + \operatorname{rank}(X) - 1\), then some
\(B \in S_1(K)\) satisfies \(B X \neq 0\) and \(\operatorname{rank}(B X) \le s\). -/
theorem exists_mem_wordSpan_one_mul_rect_rank_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N s : ℕ}
    (X : Matrix (Fin D) (Fin N) ℂ) (hx : 1 ≤ X.rank)
    (hcond : (D - s) * (X.rank - s) < D + X.rank - 1) :
    ∃ B ∈ wordSpan K 1, B * X ≠ 0 ∧ (B * X).rank ≤ s := by
  obtain ⟨P, _, _, hPrank, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.range X.mulVecLin)
  rw [Matrix.finrank_range_mulVecLin] at hPrank
  obtain ⟨B, hB, hBPne, hBPle⟩ := exists_mem_wordSpan_one_mul_proj_rank_le K hPI (P := P) (r := s)
    (hPrank.symm ▸ hx) (hPrank.symm ▸ hcond)
  have hrank_eq := rank_mul_eq_of_range_eq hPrange B
  have hBXne : B * X ≠ 0 := fun h0 ↦ by
    have h1 := one_le_rank_of_ne_zero_rect' hBPne
    rw [← hrank_eq, h0, Matrix.rank_zero] at h1; omega
  exact ⟨B, hB, hBXne, hrank_eq.le.trans hBPle⟩

/-! ### All-shot codimension-9 closure (\(D \le 9\)) and rank-1 Kraus reduction -/

private lemma not_hasKShotZeroErrorBit_zero_as (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ, tensorPowLinearMap E 0 X = X :=
    fun X ↦ by
      ext x y; rw [Subsingleton.elim x default, Subsingleton.elim y default]
      change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default; simp
  rw [hmap, hmap, show (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply], h0t, h1t, mul_one] at horth
  exact one_ne_zero horth

private lemma succShot_trace_eq_as {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (φ ψ : (Fin (k + 1) → Fin D) → ℂ) (A : Mat) (M : Fin k → Mat) :
    let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
    let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (Yᴴ * A * X * Bᵀ).trace =
      dotProduct (star φ) (tensorPowMatrix (Fin.cons A M) *ᵥ ψ) := by
  intro Y X B
  let eProd : Fin D × Fin (D ^ k) ≃ (Fin (k + 1) → Fin D) :=
    { toFun := fun p ↦ Fin.cons p.1 (e.symm p.2)
      invFun := fun x ↦ (x 0, e (Fin.tail x))
      left_inv := fun ⟨a, t⟩ ↦ by simp [Fin.tail_cons]
      right_inv := fun x ↦ by simp [Fin.cons_self_tail] }
  rw [dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.of_apply, eProd, Equiv.coe_fn_mk, tensorPowMatrix_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Y, X, B]
  conv_rhs =>
    rw [Finset.sum_comm]; arg 2; ext t; rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma vecMulVec_trace_transpose_eq_as {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (u w : Fin (D ^ k) → ℂ) (M : Fin k → Mat) :
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (vecMulVec u w * Bᵀ).trace =
      dotProduct (star fun b ↦ star (u (e b))) (tensorPowMatrix M *ᵥ fun d ↦ w (e d)) := by
  intro B
  rw [dotProduct, ← e.symm.sum_comp]
  simp_rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_star, Equiv.apply_symm_apply,
    Finset.mul_sum, B]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma exists_reshaped_succShot_slice {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {k : ℕ}
    (hprev : ¬ HasKShotZeroErrorBit k (mapLM K))
    (hbit : HasKShotZeroErrorBit (k + 1) (mapLM K)) :
    ∃ X Y : Matrix (Fin D) (Fin (D ^ k)) ℂ,
      let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
      let w₂ := Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat)
      4 ≤ X.rank ∧ 4 ≤ Y.rank ∧ 10 ≤ X.rank + Y.rank ∧ 25 ≤ X.rank * Y.rank ∧
      X.rank + Y.rank - 1 ≤ w₂ ∧ w₂ ≤ Module.finrank ℂ W := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K (k + 1)).mp hbit
  let e : (Fin k → Fin D) ≃ Fin (D ^ k) := Fintype.equivFinOfCardEq (by simp)
  let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
  let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
  have hne_of : ∀ f : (Fin (k + 1) → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a t ↦ f (Fin.cons a (e.symm t))) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      simpa [Fin.cons_self_tail] using congrFun (congrFun h0 (x 0)) (e (Fin.tail x))
  have hXpos : 1 ≤ X.rank := one_le_rank_of_ne_zero_rect' (hne_of ψ hψ)
  have hYpos : 1 ≤ Y.rank := one_le_rank_of_ne_zero_rect' (hne_of φ hφ)
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  let Φ := rectTwoSidedMul Yᴴ X
  let Ψ := rectTwoSidedMul X Yᴴ
  let W₁ : Submodule ℂ (Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ) := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_rect_eq S X Y
  have hW₁_rank : ∀ Q ∈ W₁, Q ≠ 0 → 1 < Q.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne; by_contra hle
    have hpos := one_le_rank_of_ne_zero_rect' hne
    obtain ⟨u, w, hu, hw, hQeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (Φ A) (by omega)
    apply hprev; rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d),
      fun h0 ↦ hu <| funext fun t ↦ by simpa using congrFun h0 (e.symm t),
      fun h0 ↦ hw <| funext fun s ↦ by simpa using congrFun h0 (e.symm s),
      fun M hM ↦ ?_⟩
    rw [← vecMulVec_trace_transpose_eq_as e u w M, ← hQeq]
    change (Yᴴ * A * X *
      (Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s))ᵀ).trace = 0
    rw [succShot_trace_eq_as e φ ψ A M]; exact horth (Fin.cons A M) (Fin.cases hA hM)
  have hW₁_le : Module.finrank ℂ W₁ ≤ (X.rank - 1) * (Y.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Yᴴ) (B := X) (t := 1)
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩) hW₁_rank
    rwa [Matrix.rank_conjTranspose, mul_comm] at h
  have hW₂_det : Module.finrank ℂ W₂ ≤ (X.rank - 2) * (Y.rank - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := Yᴴ) (t := 2)
      inf_le_right fun Z hZ hne ↦ by
        have hZW : Z ∈ W := hZ.1
        have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
        omega
    rwa [Matrix.rank_conjTranspose] at h
  have hineq : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 2) * (Y.rank - 2) := by
    omega
  have hx3 : 3 ≤ X.rank := by
    by_contra hlt; rw [show X.rank - 2 = 0 by omega, zero_mul, add_zero] at hineq
    zify [hXpos, hYpos] at hineq; nlinarith
  have hy3 : 3 ≤ Y.rank := by
    by_contra hlt; rw [show Y.rank - 2 = 0 by omega, mul_zero, add_zero] at hineq
    zify [hXpos, hYpos] at hineq; nlinarith
  have hquad : (4 : ℤ) ≤ ((X.rank : ℤ) - 3) * ((Y.rank : ℤ) - 3) := by
    zify [hXpos, hYpos, show 2 ≤ X.rank by omega, show 2 ≤ Y.rank by omega] at hineq; nlinarith
  have hx4 : 4 ≤ X.rank := by by_contra hlt; nlinarith
  have hy4 : 4 ≤ Y.rank := by by_contra hlt; nlinarith
  have hsum : 10 ≤ X.rank + Y.rank := by
    by_contra hlt; nlinarith [sq_nonneg ((X.rank : ℤ) - (Y.rank : ℤ))]
  have hprod : 25 ≤ X.rank * Y.rank := by zify; nlinarith
  have hlin : X.rank + Y.rank - 1 ≤ Module.finrank ℂ W₂ := by
    have hcod : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + Module.finrank ℂ W₂ := by omega
    zify [hXpos, hYpos, show 1 ≤ X.rank + Y.rank by omega] at hcod ⊢; nlinarith
  exact ⟨X, Y, hx4, hy4, hsum, hprod, hlin, Submodule.finrank_mono inf_le_left⟩

private lemma not_slice_five_five (hD : D ≤ 9) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {N : ℕ}
    {X Y : Matrix (Fin D) (Fin N) ℂ} (hX5 : X.rank = 5) (hY5 : Y.rank = 5)
    (h9 : 9 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat)) : False := by
  have h5D : 5 ≤ D := hX5 ▸ Matrix.rank_le_height X
  obtain ⟨B, hB, hBXne, hBXle⟩ :=
    exists_mem_wordSpan_one_mul_rect_rank_le K hPI (s := 3) X (by omega) (by rw [hX5]; omega)
  have hBXpos := one_le_rank_of_ne_zero_rect' hBXne
  have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
  rw [hX5, hY5] at hle; omega

/-- **All-shot zero-error vanishing through codimension \(9\) for \(D \le 9\) (without trace
preservation).** If \(D \le 9\), \(E_K\) is positivity-improving, and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 9\), then \(E_K\) transmits no \(k\)-shot zero-error bit for
any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_nine (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 9) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero_as (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨X, Y, _, _, hsum, hprod, hlin, hwle⟩ :=
        exists_reshaped_succShot_slice K hPI ih hbit
      have hadd := finrank_orth_add_confSpan_as K
      have hw9 : Module.finrank ℂ
          ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 9 := by omega
      have hsum10 : X.rank + Y.rank = 10 := by omega
      have hX5 : X.rank = 5 := by nlinarith
      have hY5 : Y.rank = 5 := by omega
      exact not_slice_five_five hD K hPI hX5 hY5 (by omega)

/-- **Regularized zero-error vanishing through codimension \(9\) for \(D \le 9\) (without trace
preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_nine (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 9) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_le_nine_of_codim_le_nine hD K hPI hcodim k hbit

/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_nine`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_le_nine_of_codim_le_nine (hD : D ≤ 9)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 9) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_nine hD (block K n) hPI hcodim

/-! ### Engine 2: Rank-one Kraus reduction and \(D = 6\) codimension-10 closures -/

/-- **Rank-one Kraus reduction \(D \to D - 1\) (all dimensions, without trace preservation).**
If \(E_K\) is positivity-improving and \(A \in S_1(K)\) has rank \(1\), then the orthogonal
projection \(P\) onto \(\ker A\) has rank \(D - 1\) and contains all of \(S(K)^\perp\) in its
supported slice \(W_P\). -/
theorem exists_orthProj_rank_sub_one_le_projSupported_of_rank_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {A : Mat} (hA : A ∈ wordSpan K 1) (hA1 : A.rank = 1) :
    ∃ P : Mat, Pᴴ = P ∧ P * P = P ∧ P.rank = D - 1 ∧
      (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ≤
        projSupportedSubmodule
          ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) P := by
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.ker A.mulVecLin)
  have hPdim : P.rank = D - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    omega
  refine ⟨P, hPh, hPidem, hPdim, fun Z hZ ↦ ?_⟩
  have hAZ0 : ∀ M ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), A * M = 0 :=
    fun M hM ↦ by
      by_contra hne
      have hgt := one_lt_rank_of_mem_orth_conjKrausSpan K hPI
        (mul_mem_orth_conjKrausSpan K hA hM) hne
      have hle : (A * M).rank ≤ 1 := (Matrix.rank_mul_le_left A M).trans_eq hA1
      omega
  have hPM : ∀ M ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), P * M = M :=
    fun M hM ↦ mul_eq_self_of_idem_range hPidem fun j ↦ by
      rw [hPrange]; change A *ᵥ M.col j = 0
      rw [← Matrix.mulVec_single_one M j, Matrix.mulVec_mulVec, hAZ0 M hM, Matrix.zero_mulVec]
  refine ⟨hZ, hPM Z hZ, ?_⟩
  have h1 := congrArg Matrix.conjTranspose (hPM Zᴴ (conjTranspose_mem_orth_confSpan_as K hZ))
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] using h1

/-- **Codimension at most \(8\) at \(D = 6\) from a rank-one Kraus operator (without trace
preservation).** -/
theorem finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hA1 : A.rank = 1) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 8 := by
  obtain ⟨P, _, _, hP5, hWle⟩ :=
    exists_orthProj_rank_sub_one_le_projSupported_of_rank_one K hPI hA hA1
  exact (Submodule.finrank_mono hWle).trans
    (finrank_projSupportedSubmodule_le_eight_of_rank_eq_five (by omega) K hPI hP5)

/-- **Regularized zero-error vanishing at \(D = 6\) from a rank-one Kraus operator (without trace
preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_one
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hA1 : A.rank = 1) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  have h8 := finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one K hPI hA hA1
  have hadd := finrank_orth_add_confSpan_as K
  exact not_hasRegularizedZeroErrorCapacity_of_codim_le_eight K hPI (by omega)

/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_one`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_exists_rank_one
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan (block K n) 1) (hA1 : A.rank = 1) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_one (block K n) hPI hA hA1

private lemma not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_mul_rank_le_two
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    (hcodim : 6 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10)
    (hmul2 : ∀ {N : ℕ} (M : Matrix (Fin 6) (Fin N) ℂ),
      M.rank = 5 → ∃ B ∈ wordSpan K 1, B * M ≠ 0 ∧ (B * M).rank ≤ 2)
    (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero_as (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨X, Y, _, _, hsum, hprod, hlin, hwle⟩ :=
        exists_reshaped_succShot_slice K hPI ih hbit
      have hadd := finrank_orth_add_confSpan_as K
      have hw10 : Module.finrank ℂ
          ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 10 := by omega
      have hXle6 : X.rank ≤ 6 := Matrix.rank_le_height X
      have hYle6 : Y.rank ≤ 6 := Matrix.rank_le_height Y
      have hX5' : 5 ≤ X.rank := by nlinarith
      have hY5' : 5 ≤ Y.rank := by nlinarith
      rcases (show (X.rank = 5 ∧ Y.rank = 5) ∨ (X.rank = 5 ∧ Y.rank = 6) ∨
          (X.rank = 6 ∧ Y.rank = 5) by omega) with ⟨hX5, hY5⟩ | ⟨hX5, hY6⟩ | ⟨hX6, hY5⟩
      · exact not_slice_five_five (by omega) K hPI hX5 hY5 (by omega)
      · obtain ⟨B, hB, hBXne, hBXle⟩ := hmul2 X hX5
        have hBXpos := one_le_rank_of_ne_zero_rect' hBXne
        have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one K hPI X Y hB
        rw [hX5, hY6] at hle; omega
      · obtain ⟨B, hB, hBYne, hBYle⟩ := hmul2 Y hY5
        have hBYpos := one_le_rank_of_ne_zero_rect' hBYne
        have hle := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one_right K hPI X Y hB
        rw [hX6, hY5] at hle; omega

/-- **All-shot zero-error vanishing through codimension \(10\) at \(D = 6\) for
\(\operatorname{krausRank}(K) \ge 13\) (without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    (hcodim : 6 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10)
    (hr : 13 ≤ krausRank K) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  by_cases h1 : ∃ A ∈ wordSpan K 1, A.rank = 1
  · obtain ⟨A, hA, hA1⟩ := h1
    have h8 :=
      finrank_orthogonal_confusabilitySpan_le_eight_of_eq_six_of_exists_rank_one K hPI hA hA1
    have hadd := finrank_orth_add_confSpan_as K
    exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI (by omega) k
  · push Not at h1
    refine not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_mul_rank_le_two K hPI hcodim
      (fun {N} M hM5 ↦ ?_) k
    obtain ⟨P, _, _, hPrank, hPrange⟩ :=
      exists_orthProj_onto_submodule (LinearMap.range M.mulVecLin)
    rw [Matrix.finrank_range_mulVecLin] at hPrank
    have hP5 : P.rank = 5 := hPrank.trans hM5
    let f : wordSpan K 1 →ₗ[ℂ] Matrix (Fin 6) (Fin 6) ℂ :=
      (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; rintro ⟨B, hB⟩ h0
      apply Subtype.ext; dsimp only; by_contra hBne
      have hBpos := one_le_rank_of_ne_zero_rect' hBne
      have hsum := rank_add_le_of_mul_eq_zero_rect (show B * P = 0 from h0)
      have hne1 := h1 B hB; omega
    have hdimL : 13 ≤ Module.finrank ℂ (LinearMap.range f) := by
      rw [LinearMap.finrank_range_of_inj hfinj]; exact hr
    by_contra hall; push Not at hall
    have hLrank : ∀ C ∈ LinearMap.range f, C ≠ 0 → 2 < C.rank := by
      rintro _ ⟨⟨B, hB⟩, rfl⟩ hne
      have hrank_eq := rank_mul_eq_of_range_eq hPrange B
      have hBMne : B * M ≠ 0 := fun h0 ↦ by
        have hpos := one_le_rank_of_ne_zero_rect' hne
        change 1 ≤ (B * P).rank at hpos
        rw [← hrank_eq, h0, Matrix.rank_zero] at hpos; omega
      have hgt := hall B hB hBMne; change 2 < (B * P).rank; omega
    have hLle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := P) (t := 2)
      (by rintro _ ⟨⟨B, _⟩, rfl⟩; exact ⟨B, by simp [f, rectTwoSidedMul]⟩) hLrank
    rw [rank_one_mat_as, hP5] at hLle; omega

/-- **Regularized zero-error vanishing through codimension \(10\) at \(D = 6\) for
\(\operatorname{krausRank}(K) \ge 13\) (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    (hcodim : 6 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10)
    (hr : 13 ≤ krausRank K) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank
    K hPI hcodim hr k hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : 6 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 10)
    (hr : 13 ≤ krausRank (block K n)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_thirteen_le_krausRank
    (block K n) hPI hcodim hr

/-- **Regularized zero-error vanishing through codimension \(10\) at \(D = 6\) from a
rank-at-most-two Kraus operator (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_exists_rank_le_two
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    (hcodim : 6 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 10)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan K 1) (hAne : A ≠ 0) (hA2 : A.rank ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  have hApos := one_le_rank_of_ne_zero_rect' hAne
  rcases (show A.rank = 1 ∨ A.rank = 2 by omega) with hA1 | hAeq2
  · exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_exists_rank_one K hPI hA hA1
  · rintro ⟨k, _, hbit⟩
    refine not_hasKShotZeroErrorBit_of_eq_six_of_codim_le_ten_of_mul_rank_le_two K hPI hcodim
      (fun {N} M hM5 ↦ ⟨A, hA, fun h0 ↦ ?_, (Matrix.rank_mul_le_left A M).trans hA2⟩) k hbit
    have hsum := rank_add_le_of_mul_eq_zero_rect h0; omega

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_exists_rank_le_two`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_eq_six_of_codim_le_ten_of_exists_rank_le_two
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : 6 ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 10)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ wordSpan (block K n) 1) (hAne : A ≠ 0)
    (hA2 : A.rank ≤ 2) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_eq_six_of_codim_le_ten_of_exists_rank_le_two
    (block K n) hPI hcodim hA hAne hA2

end Kraus

end
