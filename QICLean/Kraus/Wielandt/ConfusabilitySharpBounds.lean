/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound

/-!
# Sylvester-inertia Kraus-rank ceiling and sharp confusability-span bounds

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves two families of sharp
bounds linking \(r = \operatorname{krausRank}(K) = \dim_{\mathbb{C}} S_1(K)\) and
\(W = S(K)^\perp\):

1. **Sylvester-inertia Kraus-rank ceiling:** for any Hermitian \(H \in S(K)^\perp\) with \(p\)
   positive and \(q\) negative eigenvalues, \(\operatorname{krausRank}(K) \le D(D - \max(p, q))\).
   Hence \(S(K) \neq M_D(\mathbb{C}) \implies \operatorname{krausRank}(K) \le D(D - 2)\), and
   \(\operatorname{krausRank}(K) > D(D - 2) \implies S(K) = M_D(\mathbb{C})\) and
   \(C_0(E_K) = 0\).
2. **Right-multiplication kernel, adjoint-kernel refinement, sharp \(D = 4, 5\), and
   \(r \ge 2D + 3\):**
   * For any \(Z \in W\) of rank \(k\), \(\dim_{\mathbb{C}}\{B \in S_1(K) : B Z = 0\} \ge
     r - (D - 1)(k - 1)\). When \(k = 3\), \(r \ge 2D - 1\) yields a nonzero \(B \in S_1(K)\) with
     \(B Z = 0\) and \(\operatorname{rank}(B) \le D - 3\); when \(r \ge 2D + 3\), it yields
     \(\operatorname{rank}(B) \le D - 4\).
   * For any \(B \in S_1(K)\) of rank \(b\), restricting \(Z \mapsto B Z\) to
     \(K_B^\dagger = \{Z \in W : Z B^\dagger = 0\}\) gives
     \(\dim_{\mathbb{C}} W \le (b - 1)(D - 1) + \min\bigl((D - b - 2)(D - 2),\;
     (b - 1)(D - b - 1) + \mathbf{1}_{4 \le D - b}(D - b - 2)^2\bigr)\).
   * At \(D = 4\), every nonzero \(Z \in W\) has rank \(4\), forcing
     \(\dim_{\mathbb{C}} W \le 1\) and \(\dim_{\mathbb{C}} S(K) \ge 15\).
   * At \(D = 5\), splitting on rank-three elements in \(W\) gives
     \(\dim_{\mathbb{C}} W \le 6\) and \(\dim_{\mathbb{C}} S(K) \ge 19\).
   * When \(D \ge 4\) and \(r \ge 2D + 3\), \(\dim_{\mathbb{C}} W \le (D - 2)^2 - 3\), and at
     \(D = 6\) with \(r \ge 15\) the adjoint-kernel bound sharpens this to
     \(\dim_{\mathbb{C}} W \le 12\).

**Scope restriction (general dimension \(D \ge 6\)):** this module closes \(r > D(D - 2)\) in all
dimensions, sharpens \(\dim_{\mathbb{C}} S(K^{[n]})^\perp\) to \(\le 1\) at \(D = 4\),
\(\le 6\) at \(D = 5\), and \(\le 12\) at \(D = 6\) when \(r \ge 15\). Multi-shot vanishing for
\(k \ge 3\) when \(D \ge 6\) with irreducible non-commuting \(S(K^{[n]})^\perp\) of dimension at
least \(9\) and \(r \le D(D - 2)\), together with \(k = 2\) when \(D \ge 8\) and
\(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\), remains open; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.krausRank_le_mul_sub_max_inertia_of_isHermitian_orth`,
  `Kraus.krausRank_le_mul_sub_two_of_confusabilitySpan_ne_top`,
  `Kraus.confusabilitySpan_eq_top_of_mul_sub_two_lt_krausRank`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_mul_sub_two_lt_krausRank`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_mul_sub_two_lt_krausRank`:
  Sylvester-inertia ceiling and full-span / capacity-vanishing corollaries.
* `Kraus.finrank_ker_mulRight_wordSpan_one_ge`,
  `Kraus.exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three`,
  `Kraus.exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three`:
  right-multiplication kernel bound and rank-three annihilator extraction.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_adjoint_kernel`: adjoint-kernel refinement.
* `Kraus.rank_eq_four_of_mem_orthogonal_confusabilitySpan_of_eq_four`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_one_of_le_four`,
  `Kraus.fifteen_le_finrank_confusabilitySpan_of_eq_four`: sharp \(D = 4\) bounds.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_six_of_le_five`,
  `Kraus.nineteen_le_finrank_confusabilitySpan_of_eq_five`: sharpened \(D = 5\) bounds.
* `Kraus.finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_three_of_krausRank_ge`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_fifteen_le_krausRank`:
  high-Kraus-rank (\(r \ge 2D + 3\)) codimension sharpening.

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

/-! ### Shared private helpers -/

private lemma conjTranspose_mul_mem_confusabilitySpan {ι : Type*} (K : ι → Mat)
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

private lemma dotProduct_star_self_eq_norm_sq (v : Fin D → ℂ) :
    dotProduct (star v) v = ((∑ a : Fin D, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma finrank_orth_add_confusabilitySpan_eq {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D ^ 2 :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  omega

private lemma one_le_rank_of_ne_zero' {M : Mat} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat' : (1 : Mat).rank = D := by
  change Module.finrank ℂ (LinearMap.range (1 : Mat).mulVecLin) = D
  have htop : LinearMap.range (1 : Mat).mulVecLin = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma rank_add_le_of_mul_eq_zero {A B : Mat} (h : A * B = 0) :
    A.rank + B.rank ≤ D := by
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hB : B.rank ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono hle
  change Module.finrank ℂ (LinearMap.range A.mulVecLin) + B.rank ≤ D; omega

private lemma exists_proj_onto_ker (B : Mat) :
    ∃ P : Mat, P.rank = D - B.rank ∧ ∀ Z : Mat, B * Z = 0 → P * Z = Z := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker B.mulVecLin)
  let π := (LinearMap.ker B.mulVecLin).subtype.comp (Submodule.projectionOnto _ _ hC)
  let P : Mat := LinearMap.toMatrix' π
  have hP_fix : ∀ v ∈ LinearMap.ker B.mulVecLin, P *ᵥ v = v := fun v hv ↦ by
    change (LinearMap.toMatrix' π) *ᵥ (⟨v, hv⟩ : LinearMap.ker B.mulVecLin) = v
    simp [π, Submodule.projectionOnto_apply_left hC ⟨v, hv⟩]
  have hP_range : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin :=
    le_antisymm (by rintro _ ⟨v, rfl⟩; simp [P, π])
      fun v hv ↦ ⟨v, hP_fix v hv⟩
  have hP_rank : P.rank = D - B.rank := by
    change Module.finrank ℂ (LinearMap.range P.mulVecLin) =
      D - Module.finrank ℂ (LinearMap.range B.mulVecLin)
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn; rw [hP_range]; omega
  refine ⟨P, hP_rank, fun Z hBZ ↦ ?_⟩
  ext i j
  have hcol : Z.col j ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one Z j,
      Matrix.mulVec_mulVec, hBZ, Matrix.zero_mulVec]
  have h2 : (P * Z) i j = (P *ᵥ Z.col j) i := by
    rw [← Matrix.mulVec_single_one Z j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  rw [h2, congrFun (hP_fix (Z.col j) hcol) i]; rfl

private lemma finrank_eq_of_conjTranspose_iff {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let b := Module.finBasis ℂ U
  let f : Fin (Module.finrank ℂ U) → V := fun t ↦ ⟨(b t : Mat)ᴴ, hUV _ (b t).2⟩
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

private lemma conjTranspose_mem_orth_confusabilitySpan' {ι : Type*} (K : ι → Mat)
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

private def conjKrausSpan' {ι : Type*} (K : ι → Mat) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range fun i ↦ (K i)ᴴ)

private lemma one_lt_rank_of_mem_orth_conjKrausSpan' {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X : Mat} (hX : X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan' K))
    (hXne : X ≠ 0) :
    1 < X.rank := by
  by_contra hle
  have hpos : 1 ≤ X.rank := one_le_rank_of_ne_zero' hXne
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
    rw [dotProduct_star_self_eq_norm_sq] at hu0; exact_mod_cast hu0
  apply hu; funext a
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm a (Finset.mem_univ a)))

private lemma mul_mem_orth_conjKrausSpan' {ι : Type*} (K : ι → Mat)
    {B Z : Mat} (hB : B ∈ wordSpan K 1)
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    B * Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan' K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Y hY
  rw [Matrix.traceBilinForm_apply]
  induction hY using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← Matrix.mul_assoc]
      have hmem : (K i)ᴴ * B ∈ confusabilitySpan K :=
        conjTranspose_mul_mem_confusabilitySpan K
          (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) hB
      exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ ((K i)ᴴ * B) hmem
  | zero => simp
  | add _ _ _ _ hx hy => simp [Matrix.add_mul, hx, hy]
  | smul _ _ _ hx => simp [hx]

/-! ### Theorem A: Sylvester-inertia Kraus-rank ceiling -/

private lemma krausRank_le_mul_sub_of_weighted_norm_sq_zero {ι : Type*} (K : ι → Mat)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (f : Fin D → ℝ)
    (hquad : ∀ A ∈ wordSpan K 1,
      ∑ a : Fin D, f a * (∑ b : Fin D, ‖(A *ᵥ fun c ↦ (U : Mat) c a) b‖ ^ 2) = 0) :
    krausRank K ≤ D * (D - (Finset.univ.filter fun a : Fin D ↦ 0 < f a).card) := by
  classical
  let Spos : Finset (Fin D) := Finset.univ.filter fun a ↦ 0 < f a
  let Snonpos : Finset (Fin D) := Finset.univ.filter fun a ↦ ¬ (0 < f a)
  have hcard_add : Spos.card + Snonpos.card = D := by
    have hun : Spos ∪ Snonpos = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Spos, Snonpos,
        iff_true]
      exact em (0 < f a)
    have hdisj : Disjoint Spos Snonpos :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  let Φ : wordSpan K 1 →ₗ[ℂ] ({a : Fin D // a ∈ Snonpos} → (Fin D → ℂ)) :=
    { toFun := fun A a ↦ A.1 *ᵥ fun c ↦ (U : Mat) c a.1
      map_add' := fun A B ↦ by funext a b; simp [Matrix.add_mulVec]
      map_smul' := fun s A ↦ by funext a b; simp [Matrix.smul_mulVec] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨A, hA⟩ h0
    apply Subtype.ext; dsimp only
    have hnonpos : ∀ a ∈ Snonpos, A *ᵥ (fun c ↦ (U : Mat) c a) = 0 := fun a ha ↦
      congrFun h0 ⟨a, ha⟩
    have hq := hquad A hA
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin D ↦ 0 < f a)] at hq
    have hsum_nonpos : ∑ a ∈ Snonpos,
        f a * (∑ b : Fin D, ‖(A *ᵥ fun c ↦ (U : Mat) c a) b‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [hnonpos a ha]
    change (∑ a ∈ Spos, _) + (∑ a ∈ Snonpos, _) = 0 at hq
    rw [hsum_nonpos, add_zero] at hq
    have hpos_zero : ∀ a ∈ Spos, A *ᵥ (fun c ↦ (U : Mat) c a) = 0 := fun a ha ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        mul_nonneg (le_of_lt (Finset.mem_filter.mp hx).2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hq a ha
      have hsq0 : ∑ b : Fin D, ‖(A *ᵥ fun c ↦ (U : Mat) c a) b‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (Finset.mem_filter.mp ha).2)
      funext b
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 b (Finset.mem_univ b)))
    have hall : ∀ a : Fin D, A *ᵥ (fun c ↦ (U : Mat) c a) = 0 := fun a ↦ by
      by_cases hp : 0 < f a
      · exact hpos_zero a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)
      · exact hnonpos a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)
    have hAU : A * (U : Mat) = 0 := by
      ext b a
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hall a) b
    have hUUh : (U : Mat) * (U : Mat)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    calc A = A * ((U : Mat) * (U : Mat)ᴴ) := by rw [hUUh, Matrix.mul_one]
      _ = (A * (U : Mat)) * (U : Mat)ᴴ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hAU, Matrix.zero_mul]
  have hle : krausRank K ≤
      Module.finrank ℂ ({a : Fin D // a ∈ Snonpos} → (Fin D → ℂ)) :=
    LinearMap.finrank_le_finrank_of_injective hΦ_inj
  have hcod : Module.finrank ℂ ({a : Fin D // a ∈ Snonpos} → (Fin D → ℂ)) =
      Snonpos.card * D := by
    simp [Module.finrank_pi_fintype]
  rw [hcod, mul_comm, show Snonpos.card = D - Spos.card by omega] at hle
  exact hle

/-- **Sylvester-inertia Kraus-rank ceiling (all dimensions, without trace preservation).**
For any finite Kraus family \(K\) on \(M_D(\mathbb{C})\) and any Hermitian matrix
\(H \in S(K)^\perp\) having \(p\) strictly positive and \(q\) strictly negative eigenvalues,
\(\operatorname{krausRank}(K) \le D(D - \max(p, q))\). -/
theorem krausRank_le_mul_sub_max_inertia_of_isHermitian_orth
    {ι : Type*} (K : ι → Mat) {H : Mat} (hH : H.IsHermitian)
    (hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0) :
    krausRank K ≤ D * (D - max
      (Finset.univ.filter fun a : Fin D ↦ 0 < hH.eigenvalues a).card
      (Finset.univ.filter fun a : Fin D ↦ hH.eigenvalues a < 0).card) := by
  classical
  let U : Matrix.unitaryGroup (Fin D) ℂ := hH.eigenvectorUnitary
  let e : Fin D → Fin D → ℂ := fun a c ↦ (U : Mat) c a
  have hHeq : H =
      ∑ a : Fin D, ((hH.eigenvalues a : ℝ) : ℂ) • vecMulVec (e a) (star (e a)) := by
    have hspec : H = (U : Mat) *
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues) * (U : Mat)ᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    conv_lhs => rw [hspec]
    ext b c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hquad : ∀ A ∈ wordSpan K 1,
      ∑ a : Fin D, hH.eigenvalues a * (∑ b : Fin D, ‖(A *ᵥ e a) b‖ ^ 2) = 0 := by
    intro A hA
    have htr0 : (Aᴴ * A * H).trace = 0 :=
      hHorth (Aᴴ * A) (conjTranspose_mul_mem_confusabilitySpan K hA hA)
    rw [hHeq] at htr0
    have htr : ∀ a : Fin D, (Aᴴ * A * vecMulVec (e a) (star (e a))).trace =
        ((∑ b : Fin D, ‖(A *ᵥ e a) b‖ ^ 2 : ℝ) : ℂ) := fun a ↦ by
      rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct_star_self_eq_norm_sq]
    simp only [Finset.mul_sum, Matrix.mul_smul, trace_sum, Matrix.trace_smul, smul_eq_mul,
      htr] at htr0
    have hcast : ((∑ a : Fin D, hH.eigenvalues a *
        (∑ b : Fin D, ‖(A *ᵥ e a) b‖ ^ 2) : ℝ) : ℂ) = 0 := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using htr0
    exact_mod_cast hcast
  have hpos := krausRank_le_mul_sub_of_weighted_norm_sq_zero K U hH.eigenvalues hquad
  have hneg_raw := krausRank_le_mul_sub_of_weighted_norm_sq_zero K U
    (fun a ↦ -hH.eigenvalues a) (fun A hA ↦ by
      simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hquad A hA)
  have hneg : krausRank K ≤
      D * (D - (Finset.univ.filter fun a : Fin D ↦ hH.eigenvalues a < 0).card) := by
    simpa only [Left.neg_pos_iff] using hneg_raw
  rcases max_choice
      (Finset.univ.filter fun a : Fin D ↦ 0 < hH.eigenvalues a).card
      (Finset.univ.filter fun a : Fin D ↦ hH.eigenvalues a < 0).card with h | h <;>
    rw [h]
  · exact hpos
  · exact hneg

/-- **Kraus-rank ceiling for non-full confusability span (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(S(K) \neq M_D(\mathbb{C})\), then \(\operatorname{krausRank}(K) \le D(D - 2)\). -/
theorem krausRank_le_mul_sub_two_of_confusabilitySpan_ne_top {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (hne : confusabilitySpan K ≠ ⊤) :
    krausRank K ≤ D * (D - 2) := by
  classical
  have hexZ : ∃ Z : Mat,
      Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ∧ Z ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    refine Matrix.eq_top_of_trace_separating fun Z hZ ↦ hall Z ?_
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro X hX; rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact hZ X hX
  obtain ⟨Z, hZmem, hZne⟩ := hexZ
  obtain ⟨H, hHmem, hHH, hHne⟩ :=
    exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan K hZmem hZne
  have hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mp hHmem
  have h4 := four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
    K hPI hHH hHne hHorth
  have hbound := krausRank_le_mul_sub_max_inertia_of_isHermitian_orth K hHH hHorth
  let U : Mat := hHH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHH.eigenvectorUnitary.2
  have hspec : H =
      U * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hHH.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hHH.spectral_theorem
  have hrank_le_diag :
      H.rank ≤ (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hHH.eigenvalues)).rank := by
    conv_lhs => rw [hspec]
    exact (Matrix.rank_mul_le_left _ Uᴴ).trans (Matrix.rank_mul_le_right U _)
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hrank_le_diag
  let Spos := Finset.univ.filter fun a : Fin D ↦ 0 < hHH.eigenvalues a
  let Sneg := Finset.univ.filter fun a : Fin D ↦ hHH.eigenvalues a < 0
  have hunion :
      (Finset.univ.filter fun a : Fin D ↦
        (RCLike.ofReal (K := ℂ) ∘ hHH.eigenvalues) a ≠ 0) = Spos ∪ Sneg := by
    ext a; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_ne_zero, true_and]
    rw [or_comm, ← ne_iff_lt_or_gt]
  rw [hunion, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)] at hrank_le_diag
  have hmax2 : 2 ≤ max Spos.card Sneg.card := by
    change H.rank ≤ Spos.card + Sneg.card at hrank_le_diag; omega
  exact hbound.trans (Nat.mul_le_mul_left D (Nat.sub_le_sub_left hmax2 D))

/-- **Full confusability span above the Kraus-rank threshold \(D(D - 2)\) (all dimensions, without
trace preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(\operatorname{krausRank}(K) > D(D - 2)\), then \(S(K) = M_D(\mathbb{C})\). -/
theorem confusabilitySpan_eq_top_of_mul_sub_two_lt_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hr : D * (D - 2) < krausRank K) :
    confusabilitySpan K = ⊤ := by
  by_contra hne
  have hle := krausRank_le_mul_sub_two_of_confusabilitySpan_ne_top K hPI hne
  omega

/-- **Regularized zero-error vanishing above Kraus rank \(D(D - 2)\) (all dimensions, without
trace preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(\operatorname{krausRank}(K) > D(D - 2)\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_mul_sub_two_lt_krausRank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hr : D * (D - 2) < krausRank K) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) :=
  not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top K
    (confusabilitySpan_eq_top_of_mul_sub_two_lt_krausRank K hPI hr)

/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_mul_sub_two_lt_krausRank`: if
\(E_K^n\) is positivity-improving and \(\operatorname{krausRank}(K^{[n]}) > D(D - 2)\), then
\(C_0(E_K^n) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_mul_sub_two_lt_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hr : D * (D - 2) < krausRank (block K n)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_mul_sub_two_lt_krausRank (block K n) hPI hr

/-! ### Theorem B: Right-multiplication kernel, adjoint-kernel bound, and sharp \(D = 4, 5\) -/

/-- **Right-multiplication kernel bound in \(S_1(K)\) (all dimensions, without trace
preservation).** For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(Z \in S(K)^\perp\), the kernel of \(B \mapsto B Z\) on \(S_1(K)\) has dimension at least
\(\operatorname{krausRank}(K) - (D - 1)(\operatorname{rank}(Z) - 1)\). -/
theorem finrank_ker_mulRight_wordSpan_one_ge {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    krausRank K - (D - 1) * (Z.rank - 1) ≤
      Module.finrank ℂ
        (LinearMap.ker ((LinearMap.mulRight ℂ Z).domRestrict (wordSpan K 1))) := by
  let g : wordSpan K 1 →ₗ[ℂ] Mat := (LinearMap.mulRight ℂ Z).domRestrict (wordSpan K 1)
  have hrn : Module.finrank ℂ (LinearMap.range g) + Module.finrank ℂ (LinearMap.ker g) =
      krausRank K := LinearMap.finrank_range_add_finrank_ker g
  have hrange_le : LinearMap.range g ≤ LinearMap.range (rectTwoSidedMul (1 : Mat) Z) := by
    rintro _ ⟨⟨B, _⟩, rfl⟩
    exact ⟨B, by simp [g, rectTwoSidedMul]⟩
  have hrange_rank : ∀ M ∈ LinearMap.range g, M ≠ 0 → 1 < M.rank := by
    rintro _ ⟨⟨B, hB⟩, rfl⟩ hne
    exact one_lt_rank_of_mem_orth_conjKrausSpan' K hPI (mul_mem_orth_conjKrausSpan' K hB hZ) hne
  have hrange_bound : Module.finrank ℂ (LinearMap.range g) ≤ (D - 1) * (Z.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := Z) (t := 1)
      hrange_le hrange_rank
    rwa [rank_one_mat'] at h
  change krausRank K - (D - 1) * (Z.rank - 1) ≤ Module.finrank ℂ (LinearMap.ker g)
  omega

/-- **Rank-three right-annihilator extraction in \(S_1(K)\) (without trace preservation).**
For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), every matrix
\(Z \in S(K)^\perp\) of rank \(3\) is left-annihilated by a nonzero \(B \in S_1(K)\) of rank
at most \(D - 3\). -/
theorem exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hZ3 : Z.rank = 3) :
    ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B * Z = 0 ∧ B.rank ≤ D - 3 := by
  have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
  have hD3 : 3 ≤ D := hZ3 ▸ Matrix.rank_le_height Z
  let g : wordSpan K 1 →ₗ[ℂ] Mat := (LinearMap.mulRight ℂ Z).domRestrict (wordSpan K 1)
  have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ
  rw [hZ3] at hker
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker g) := by
    change krausRank K - (D - 1) * (3 - 1) ≤ Module.finrank ℂ (LinearMap.ker g) at hker
    omega
  have hne_bot : LinearMap.ker g ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hker_pos; omega
  obtain ⟨⟨B, hB⟩, hBker, hBne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hBne : B ≠ 0 := fun h0 ↦ hBne_sub (Subtype.ext h0)
  have hBZ : B * Z = 0 := hBker
  have hBrank : B.rank ≤ D - 3 := by
    have hsum := rank_add_le_of_mul_eq_zero hBZ; omega
  exact ⟨B, hB, hBne, hBZ, hBrank⟩

/-- **High-Kraus-rank (\(r \ge 2D + 3\)) rank-three right-annihilator extraction (without trace
preservation).** If \(E_K\) is positivity-improving with \(\operatorname{krausRank}(K) \ge 2D + 3\)
and \(Z \in S(K)^\perp\) has rank \(3\), then some nonzero \(B \in S_1(K)\) satisfies
\(B Z = 0\) and \(\operatorname{rank}(B) \le D - 4\). -/
theorem exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hr : 2 * D + 3 ≤ krausRank K) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hZ3 : Z.rank = 3) :
    ∃ B ∈ wordSpan K 1, B ≠ 0 ∧ B * Z = 0 ∧ B.rank ≤ D - 4 := by
  have hD4 : 4 ≤ D := by
    by_contra hlt
    have htop := confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three' (by omega) K hPI
    have hZ0 : Z = 0 := (Matrix.trace_mul_right_eq_zero_iff Z).mp fun X ↦ by
      rw [Matrix.trace_mul_comm]
      exact (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ X (htop ▸ Submodule.mem_top)
    rw [hZ0, Matrix.rank_zero] at hZ3; omega
  let g : wordSpan K 1 →ₗ[ℂ] Mat := (LinearMap.mulRight ℂ Z).domRestrict (wordSpan K 1)
  have hker := finrank_ker_mulRight_wordSpan_one_ge K hPI hZ
  rw [hZ3] at hker
  have hker5 : 5 ≤ Module.finrank ℂ (LinearMap.ker g) := by
    change krausRank K - (D - 1) * (3 - 1) ≤ Module.finrank ℂ (LinearMap.ker g) at hker
    omega
  obtain ⟨Q, hQrank, hQZ⟩ := exists_proj_onto_ker Zᵀ
  have hQTrank : Qᵀ.rank = D - 3 := by
    rw [Matrix.rank_transpose, hQrank, Matrix.rank_transpose, hZ3]
  let Ksub : Submodule ℂ Mat := (LinearMap.ker g).map (wordSpan K 1).subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker g) :=
    Submodule.finrank_map_subtype_eq (wordSpan K 1) (LinearMap.ker g)
  have hKle : Ksub ≤ LinearMap.range (rectTwoSidedMul (1 : Mat) Qᵀ) := by
    rintro _ ⟨⟨B, _⟩, hBZ, rfl⟩
    refine ⟨B, ?_⟩
    have hZTB : Zᵀ * Bᵀ = 0 := by
      rw [← Matrix.transpose_mul, show B * Z = 0 from hBZ, Matrix.transpose_zero]
    have hPQ : B * Qᵀ = B := by
      have h1 := congrArg Matrix.transpose (hQZ Bᵀ hZTB)
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h1
    simpa [rectTwoSidedMul] using hPQ
  by_contra hall; push Not at hall
  have hKrank : ∀ M ∈ Ksub, M ≠ 0 → D - 4 < M.rank := by
    rintro _ ⟨⟨B, hB⟩, hBZ, rfl⟩ hne
    exact hall B hB hne hBZ
  have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := Qᵀ)
    (t := D - 4) hKle hKrank
  rw [hKfin, rank_one_mat', hQTrank] at hle
  have hmul : (D - (D - 4)) * (D - 3 - (D - 4)) = 4 := by
    rw [show D - (D - 4) = 4 by omega, show D - 3 - (D - 4) = 1 by omega]
  omega

/-- **Adjoint-kernel refinement of the low-rank Kraus element bound (all dimensions, without trace
preservation).** For a positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\) and any
\(B \in S_1(K)\) with \(b = \operatorname{rank}(B)\),
\(\dim_{\mathbb{C}} S(K)^\perp \le (b - 1)(D - 1) + \min\bigl((D - b - 2)(D - 2),\;
(b - 1)(D - b - 1) + \mathbf{1}_{4 \le D - b}(D - b - 2)^2\bigr)\). -/
theorem finrank_orthogonal_confusabilitySpan_le_adjoint_kernel {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {B : Mat} (hB : B ∈ wordSpan K 1) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (B.rank - 1) * (D - 1) +
        min ((D - B.rank - 2) * (D - 2))
          ((B.rank - 1) * (D - B.rank - 1) +
            if 4 ≤ D - B.rank then (D - B.rank - 2) ^ 2 else 0) := by
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  let f : W →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict W
  have hrn : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ W := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : LinearMap.range f ≤ LinearMap.range (rectTwoSidedMul B (1 : Mat)) := by
    rintro _ ⟨⟨Z, _⟩, rfl⟩; exact ⟨Z, by simp [f, rectTwoSidedMul]⟩
  have hrange_rank : ∀ M ∈ LinearMap.range f, M ≠ 0 → 1 < M.rank := by
    rintro _ ⟨⟨Z, hZW⟩, rfl⟩ hne
    exact one_lt_rank_of_mem_orth_conjKrausSpan' K hPI (mul_mem_orth_conjKrausSpan' K hB hZW) hne
  have hrange_bound : Module.finrank ℂ (LinearMap.range f) ≤ (B.rank - 1) * (D - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := (1 : Mat)) (t := 1)
      hrange_le hrange_rank
    rwa [rank_one_mat'] at h
  obtain ⟨P, hPrank, hPZ⟩ := exists_proj_onto_ker B
  let KB : Submodule ℂ Mat := (LinearMap.ker f).map W.subtype
  have hKB_fin : Module.finrank ℂ KB = Module.finrank ℂ (LinearMap.ker f) :=
    Submodule.finrank_map_subtype_eq W (LinearMap.ker f)
  have hKB_mem : ∀ Z, Z ∈ KB ↔ Z ∈ W ∧ B * Z = 0 := fun Z ↦ by
    simp only [KB, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f, LinearMap.mulLeft_apply]
    exact ⟨by rintro ⟨⟨Z, hZW⟩, hBZ, rfl⟩; exact ⟨hZW, hBZ⟩,
      fun ⟨hZW, hBZ⟩ ↦ ⟨⟨Z, hZW⟩, hBZ, rfl⟩⟩
  have hker_bound1 : Module.finrank ℂ (LinearMap.ker f) ≤ (D - B.rank - 2) * (D - 2) := by
    have hKle : KB ≤ LinearMap.range (rectTwoSidedMul P (1 : Mat)) := by
      intro Z hZ
      exact ⟨Z, by simpa [rectTwoSidedMul] using hPZ Z ((hKB_mem Z).mp hZ).2⟩
    have hKrank : ∀ M ∈ KB, M ≠ 0 → 2 < M.rank := fun M hM hne ↦ by
      have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp ((hKB_mem M).mp hM).1)
      omega
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := (1 : Mat)) (t := 2)
      hKle hKrank
    rwa [hKB_fin, hPrank, rank_one_mat'] at h
  let KBadj : Submodule ℂ Mat :=
    { carrier := {Z | Z ∈ W ∧ Z * Bᴴ = 0}
      add_mem' := fun {Z₁ Z₂} h1 h2 ↦
        ⟨W.add_mem h1.1 h2.1, by rw [Matrix.add_mul, h1.2, h2.2, add_zero]⟩
      zero_mem' := ⟨W.zero_mem, by simp⟩
      smul_mem' := fun c {Z} hZ ↦
        ⟨W.smul_mem c hZ.1, by rw [Matrix.smul_mul, hZ.2, smul_zero]⟩ }
  have hKBadj_fin : Module.finrank ℂ KBadj = Module.finrank ℂ KB :=
    finrank_eq_of_conjTranspose_iff
      (fun M hM ↦ by
        obtain ⟨hMW, hBM⟩ := (hKB_mem M).mp hM
        exact ⟨conjTranspose_mem_orth_confusabilitySpan' K hMW, by
          rw [← Matrix.conjTranspose_mul, hBM, Matrix.conjTranspose_zero]⟩)
      (fun M hM ↦ (hKB_mem Mᴴ).mpr ⟨conjTranspose_mem_orth_confusabilitySpan' K hM.1, by
        have h := congrArg Matrix.conjTranspose hM.2
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_zero] using h⟩)
  let f' : KBadj →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ B).domRestrict KBadj
  have hrn' : Module.finrank ℂ (LinearMap.range f') + Module.finrank ℂ (LinearMap.ker f') =
      Module.finrank ℂ KBadj := LinearMap.finrank_range_add_finrank_ker f'
  have hPh_fix : ∀ Z ∈ KBadj, Z * Pᴴ = Z := fun Z hZ ↦ by
    have hBZh : B * Zᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose hZ.2
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] using h
    have h1 := congrArg Matrix.conjTranspose (hPZ Zᴴ hBZh)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h1
  have hrange'_bound : Module.finrank ℂ (LinearMap.range f') ≤
      (B.rank - 1) * (D - B.rank - 1) := by
    have hle' : LinearMap.range f' ≤ LinearMap.range (rectTwoSidedMul B Pᴴ) := by
      rintro _ ⟨⟨Z, hZ⟩, rfl⟩
      exact ⟨Z, by simp [f', rectTwoSidedMul, Matrix.mul_assoc, hPh_fix Z hZ]⟩
    have hrank' : ∀ M ∈ LinearMap.range f', M ≠ 0 → 1 < M.rank := by
      rintro _ ⟨⟨Z, hZ⟩, rfl⟩ hne
      exact one_lt_rank_of_mem_orth_conjKrausSpan' K hPI (mul_mem_orth_conjKrausSpan' K hB hZ.1) hne
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := B) (B := Pᴴ) (t := 1)
      hle' hrank'
    rwa [Matrix.rank_conjTranspose, hPrank] at h
  let J : Submodule ℂ Mat := (LinearMap.ker f').map KBadj.subtype
  have hJ_fin : Module.finrank ℂ J = Module.finrank ℂ (LinearMap.ker f') :=
    Submodule.finrank_map_subtype_eq KBadj (LinearMap.ker f')
  have hJ_mem : ∀ Z, Z ∈ J ↔ Z ∈ W ∧ B * Z = 0 ∧ Z * Bᴴ = 0 := fun Z ↦ by
    simp only [J, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, f', LinearMap.mulLeft_apply]
    exact ⟨by rintro ⟨⟨Z, hZW, hZB⟩, hBZ, rfl⟩; exact ⟨hZW, hBZ, hZB⟩,
      fun ⟨hZW, hBZ, hZB⟩ ↦ ⟨⟨Z, hZW, hZB⟩, hBZ, rfl⟩⟩
  have hJ_le : J ≤ LinearMap.range (rectTwoSidedMul P Pᴴ) := by
    intro Z hZ
    obtain ⟨hZW, hBZ, hZB⟩ := (hJ_mem Z).mp hZ
    refine ⟨Z, ?_⟩
    change P * Z * Pᴴ = Z
    rw [hPZ Z hBZ, hPh_fix Z ⟨hZW, hZB⟩]
  have hker'_bound : Module.finrank ℂ (LinearMap.ker f') ≤
      if 4 ≤ D - B.rank then (D - B.rank - 2) ^ 2 else 0 := by
    split_ifs with h4
    · have hJrank : ∀ M ∈ J, M ≠ 0 → 2 < M.rank := fun M hM hne ↦ by
        have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp ((hJ_mem M).mp hM).1)
        omega
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := P) (B := Pᴴ) (t := 2)
        hJ_le hJrank
      rw [hJ_fin, Matrix.rank_conjTranspose, hPrank, ← sq] at h
      exact h
    · have hJbot : J = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro Z hZ; by_contra hZne
        have hJ_adj : ∀ M ∈ J, Mᴴ ∈ J := fun M hM ↦ by
          obtain ⟨hMW, hBM, hMB⟩ := (hJ_mem M).mp hM
          refine (hJ_mem Mᴴ).mpr ⟨conjTranspose_mem_orth_confusabilitySpan' K hMW, ?_, ?_⟩
          · have h := congrArg Matrix.conjTranspose hMB
            simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_zero] using h
          · rw [← Matrix.conjTranspose_mul, hBM, Matrix.conjTranspose_zero]
        have hZh : Zᴴ ∈ J := hJ_adj Z hZ
        let H₁ : Mat := Z + Zᴴ
        let H₂ : Mat := Complex.I • (Z - Zᴴ)
        have hH : ∃ H ∈ J, H.IsHermitian ∧ H ≠ 0 := by
          by_cases h10 : H₁ = 0
          · refine ⟨H₂, J.smul_mem _ (J.sub_mem hZ hZh),
              by simp [Matrix.IsHermitian, H₂, Complex.conj_I, neg_smul, ← smul_neg],
              fun h20 ↦ ?_⟩
            apply hZne
            have hsub : Z - Zᴴ = 0 := (smul_eq_zero.mp h20).resolve_left Complex.I_ne_zero
            have h2 : (2 : ℂ) • Z = 0 := by
              have : (2 : ℂ) • Z = H₁ + (Z - Zᴴ) := by simp only [H₁, two_smul]; abel
              rw [this, h10, hsub, add_zero]
            exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
          · exact ⟨H₁, J.add_mem hZ hZh, by simp [Matrix.IsHermitian, H₁, add_comm], h10⟩
        obtain ⟨H, hHJ, hHH, hHne⟩ := hH
        have hH4 :=
          four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
            K hPI hHH hHne ((LinearMap.BilinForm.mem_orthogonal_iff).mp ((hJ_mem H).mp hHJ).1)
        obtain ⟨C, hC⟩ := hJ_le hHJ
        have hHle : H.rank ≤ D - B.rank := by
          rw [← hC]; change (P * C * Pᴴ).rank ≤ D - B.rank
          rw [Matrix.mul_assoc]
          exact (Matrix.rank_mul_le_left P (C * Pᴴ)).trans_eq hPrank
        omega
      rw [← hJ_fin, hJbot, finrank_bot]
  have hker_bound2 : Module.finrank ℂ (LinearMap.ker f) ≤
      (B.rank - 1) * (D - B.rank - 1) +
        if 4 ≤ D - B.rank then (D - B.rank - 2) ^ 2 else 0 := by omega
  have hker_min := le_min hker_bound1 hker_bound2
  change Module.finrank ℂ W ≤ _
  omega

/-- **No rank-three element in \(S(K)^\perp\) at \(D = 4\) (without trace preservation).**
For every positivity-improving finite Kraus family \(K\) on \(M_4(\mathbb{C})\), every nonzero
matrix \(Z \in S(K)^\perp\) is invertible (\(\operatorname{rank}(Z) = 4\)). -/
theorem rank_eq_four_of_mem_orthogonal_confusabilitySpan_of_eq_four
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K))
    (hZne : Z ≠ 0) :
    Z.rank = 4 := by
  have hge3 : 3 ≤ Z.rank := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
  have hle4 : Z.rank ≤ 4 := Matrix.rank_le_height Z
  by_contra hne4
  have hZ3 : Z.rank = 3 := by omega
  obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ hZ3
  have hB1 : B.rank = 1 := by
    have := one_le_rank_of_ne_zero' hBne; omega
  have hWle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel K hPI hB
  rw [hB1] at hWle
  have hW0 : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K)) = 0 := by
    simpa using hWle
  have hWbot : (Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K) = ⊥ :=
    Submodule.finrank_eq_zero.mp hW0
  exact hZne (by rwa [hWbot, Submodule.mem_bot] at hZ)

/-- **Exact sharp codimension ceiling for \(D \le 4\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 4\)
satisfies \(\dim_{\mathbb{C}} S(K)^\perp \le 1\). -/
theorem finrank_orthogonal_confusabilitySpan_le_one_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 1 := by
  by_cases hD3 : D ≤ 3
  · have htop := confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three' hD3 K hPI
    have hadd := finrank_orth_add_confusabilitySpan_eq K
    have hfin : Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
      rw [htop, finrank_top, Module.finrank_matrix]; simp [sq]
    omega
  · have hD4 : D = 4 := by omega
    subst hD4
    have h := finrank_le_mul_sub_of_forall_rank_gt (m := 4) (n := 4) (r := 3)
      ((Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K))
      fun Z hZ hZne ↦ by
        rw [rank_eq_four_of_mem_orthogonal_confusabilitySpan_of_eq_four K hPI hZ hZne]
        omega
    simpa using h

/-- **Exact sharp confusability-span lower bound at \(D = 4\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_4(\mathbb{C})\) satisfies
\(\dim_{\mathbb{C}} S(K) \ge 15\). -/
theorem fifteen_le_finrank_confusabilitySpan_of_eq_four
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) :
    15 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le_one_of_le_four (le_refl 4) K hPI
  have hadd := finrank_orth_add_confusabilitySpan_eq K
  omega

private lemma finrank_orth_le_sub_three_sq_of_no_rank_three {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hno3 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z.rank ≠ 3) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 3) * (D - 3) :=
  finrank_le_mul_sub_of_forall_rank_gt (m := D) (n := D) (r := 3) _ fun Z hZ hZne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
    have hne3 := hno3 Z hZ; omega

/-- **Sharpened codimension ceiling for \(D \le 5\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 5\)
satisfies \(\dim_{\mathbb{C}} S(K)^\perp \le 6\). -/
theorem finrank_orthogonal_confusabilitySpan_le_six_of_le_five (hD : D ≤ 5)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤ 6 := by
  by_cases hD4 : D ≤ 4
  · exact (finrank_orthogonal_confusabilitySpan_le_one_of_le_four hD4 K hPI).trans (by omega)
  · have hD5 : D = 5 := by omega
    subst hD5
    by_cases hex3 : ∃ Z ∈ (Matrix.traceBilinForm (Fin 5)).orthogonal (confusabilitySpan K),
        Z.rank = 3
    · obtain ⟨Z, hZ, hZ3⟩ := hex3
      obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
        exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ hZ3
      have hBpos := one_le_rank_of_ne_zero' hBne
      have hWle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel K hPI hB
      rcases (show B.rank = 1 ∨ B.rank = 2 by omega) with hB1 | hB2
      · rw [hB1] at hWle; norm_num at hWle; omega
      · rw [hB2] at hWle; norm_num at hWle; omega
    · push Not at hex3
      exact (finrank_orth_le_sub_three_sq_of_no_rank_three K hPI hex3).trans (by norm_num)

/-- **Sharpened confusability-span lower bound at \(D = 5\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_5(\mathbb{C})\) satisfies
\(\dim_{\mathbb{C}} S(K) \ge 19\). -/
theorem nineteen_le_finrank_confusabilitySpan_of_eq_five
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) :
    19 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le_six_of_le_five (le_refl 5) K hPI
  have hadd := finrank_orth_add_confusabilitySpan_eq K; omega

/-- **High-Kraus-rank (\(r \ge 2D + 3\)) codimension sharpening (without trace preservation).**
For \(D \ge 4\) and any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with
\(\operatorname{krausRank}(K) \ge 2D + 3\),
\(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2 - 3\). -/
theorem finrank_orthogonal_confusabilitySpan_le_sub_two_sq_sub_three_of_krausRank_ge
    (hD : 4 ≤ D) {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 2 * D + 3 ≤ krausRank K) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 2) ^ 2 - 3 := by
  have hsq : 3 ≤ (D - 2) ^ 2 := by
    have : 2 ^ 2 ≤ (D - 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  by_cases hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), Z.rank = 3
  · obtain ⟨Z, hZ, hZ3⟩ := hex3
    obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
      exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three K hPI hr hZ hZ3
    have hBpos := one_le_rank_of_ne_zero' hBne
    have hWle := finrank_orthogonal_confusabilitySpan_le_of_mem_wordSpan_one K hPI hB
    have halg : (B.rank - 1) * (D - 1) + (D - B.rank - 2) * (D - 2) ≤ (D - 2) ^ 2 - 3 := by
      rw [Nat.sub_sub]
      zify [hBpos, show 1 ≤ D by omega, show B.rank + 2 ≤ D by omega,
        show 2 ≤ D by omega, hsq]
      have hB4 : (B.rank : ℤ) + 4 ≤ (D : ℤ) := by omega
      nlinarith
    exact hWle.trans halg
  · push Not at hex3
    have h := finrank_orth_le_sub_three_sq_of_no_rank_three K hPI hex3
    have halg : (D - 3) * (D - 3) ≤ (D - 2) ^ 2 - 3 := by
      zify [show 3 ≤ D by omega, show 2 ≤ D by omega, hsq]; nlinarith
    exact h.trans halg

/-- **Sharpened \(D = 6\) codimension ceiling for \(\operatorname{krausRank}(K) \ge 15\)
(without trace preservation).** If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and
\(\operatorname{krausRank}(K) \ge 15\), then \(\dim_{\mathbb{C}} S(K)^\perp \le 12\). -/
theorem finrank_orthogonal_confusabilitySpan_le_twelve_of_eq_six_of_fifteen_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) (hr : 15 ≤ krausRank K) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) ≤ 12 := by
  by_cases hex3 :
      ∃ Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K), Z.rank = 3
  · obtain ⟨Z, hZ, hZ3⟩ := hex3
    obtain ⟨B, hB, hBne, _, hBrank_le⟩ :=
      exists_mem_wordSpan_one_rank_le_sub_four_of_rank_eq_three K hPI (by omega) hZ hZ3
    have hBpos := one_le_rank_of_ne_zero' hBne
    have hWle := finrank_orthogonal_confusabilitySpan_le_adjoint_kernel K hPI hB
    rcases (show B.rank = 1 ∨ B.rank = 2 by omega) with hB1 | hB2
    · rw [hB1] at hWle; norm_num at hWle; omega
    · rw [hB2] at hWle; norm_num at hWle; omega
  · push Not at hex3
    exact (finrank_orth_le_sub_three_sq_of_no_rank_three K hPI hex3).trans (by norm_num)

end Kraus

end
