/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim

/-!
# Rank-avoiding matrix subspace bounds and two-shot zero-error vanishing

This file develops an elementary complex eigenvector bound on subspaces of rectangular matrices
whose nonzero elements have rank strictly exceeding \(r\), compresses two-sided matrix ranges
rank-preservingly, and applies the resulting inequalities to the trace-orthogonal complement
\(S(K)^\perp\) of the confusability span \(S(K)\) of any positivity-improving Kraus family \(K\)
(without assuming trace preservation):

1. **Rectangular rank-avoiding subspace bound:** over \(\mathbb{C}\), if \(1 \le m\),
   \(1 \le r < n\), and every nonzero matrix \(M \in U \subseteq M_{m \times n}(\mathbb{C})\)
   satisfies \(\operatorname{rank}(M) > r\), then \(\dim_{\mathbb{C}} U \le m(n - r) - 1\)
   (and symmetrically \(\dim_{\mathbb{C}} U \le n(m - r) - 1\) when \(1 \le n\) and
   \(1 \le r < m\)).
2. **Rank-preserving compression of two-sided ranges:** every subspace
   \(U \subseteq \operatorname{ran}(C \mapsto A C B)\) of \(M_D(\mathbb{C})\) whose nonzero
   elements have rank exceeding \(r\) embeds rank-preservingly into
   \(M_{\operatorname{rank}(A) \times \operatorname{rank}(B)}(\mathbb{C})\), giving
   \(\dim_{\mathbb{C}} U \le \operatorname{rank}(A)(\operatorname{rank}(B) - r) - 1\) and
   \(\dim_{\mathbb{C}} U \le \operatorname{rank}(B)(\operatorname{rank}(A) - r) - 1\).
3. **Universal confusability-span lower bound:** for \(D \ge 3\) and any positivity-improving
   Kraus family \(K\) on \(M_D(\mathbb{C})\),
   \(\dim_{\mathbb{C}} S(K)^\perp \le D(D - 2) - 1\) and \(\dim_{\mathbb{C}} S(K) \ge 2D + 1\).
4. **Two-shot witness rank five, unconditional \(D \le 4\) vanishing, and codimension-12
   vanishing:** any nonzero reshaped two-shot zero-error witnesses \(X, Y \in M_D(\mathbb{C})\)
   for a positivity-improving Kraus family satisfy \(\operatorname{rank}(X) \ge 5\) and
   \(\operatorname{rank}(Y) \ge 5\). Consequently, no positivity-improving channel with
   \(D \le 4\) or with \(\operatorname{codim}_{\mathbb{C}} S(K) \le 12\) transmits a two-shot
   zero-error bit.

**Scope restriction (general dimension \(D \ge 5\)):** the two-shot vanishing theorems proved here
close \(k = 2\) unconditionally for \(D \le 4\) and through \(\operatorname{codim}_{\mathbb{C}}
S(K^{[n]}) \le 12\) in every dimension (without trace preservation), while
`ConfusabilityDeterminantalBound.lean` and `ConfusabilityMultiShotBound.lean` extend this to
unconditional two-shot vanishing for \(D \le 6\) and \(\operatorname{codim}_{\mathbb{C}}
S(K^{[n]}) \le 23\) and unconditional all-shot vanishing for \(D \le 4\) and
\(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \le 8\). Multi-shot vanishing for \(k \ge 3\) when
\(D \ge 5\) with non-commuting \(S(K^{[n]})^\perp\) of dimension at least \(9\), as well as
\(k = 2\) when \(D \ge 7\) and \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\), remains
open; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_le_of_forall_rank_gt`, `Kraus.finrank_le_of_forall_rank_gt_right`: elementary
  dimension bounds for complex rectangular matrix subspaces avoiding rank at most \(r\).
* `Kraus.exists_rank_preserving_submodule_of_le_range_rectTwoSidedMul`: rank-preserving
  compression of any subspace inside a rectangular two-sided range
  \(\operatorname{ran}(C \mapsto A C B)\) into \(M_{\operatorname{rank}(A) \times
  \operatorname{rank}(B)}(\mathbb{C})\).
* `Kraus.finrank_le_of_le_range_mulLeft_mulRight`,
  `Kraus.finrank_le_of_le_range_mulLeft_mulRight_right`: rank-avoiding dimension bounds inside
  two-sided matrix ranges \(\{A C B\}\).
* `Kraus.finrank_orthogonal_confusabilitySpan_le`,
  `Kraus.two_mul_add_one_le_finrank_confusabilitySpan`: universal upper bound
  \(D(D - 2) - 1\) on \(\dim_{\mathbb{C}} S(K)^\perp\) and lower bound \(2D + 1\) on
  \(\dim_{\mathbb{C}} S(K)\) for \(D \ge 3\).
* `Kraus.five_le_rank_of_twoShot_ortho`: two-shot reshaped witnesses satisfy
  \(\operatorname{rank}(X) \ge 5\) and \(\operatorname{rank}(Y) \ge 5\).
* `Kraus.not_hasKShotZeroErrorBit_two_of_le_four`,
  `Kraus.not_hasKShotZeroErrorBit_two_pow_of_le_four`: unconditional two-shot vanishing for
  \(D \le 4\).
* `Kraus.not_hasKShotZeroErrorBit_two_of_codim_le_twelve`,
  `Kraus.not_hasKShotZeroErrorBit_two_pow_of_codim_le_twelve`: two-shot vanishing through
  codimension twelve in all dimensions.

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

/-! ### Elementary rank-avoiding dimension bounds for complex matrix subspaces -/

private lemma finrank_span_range_le {m k : ℕ} (g : Fin k → (Fin m → ℂ)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range g)) ≤ k := by
  classical
  refine (finrank_span_le_card (Set.range g)).trans ?_
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le g).trans_eq (Fintype.card_fin k)

/-- **Rectangular rank-avoiding matrix subspace bound.** Over \(\mathbb{C}\), if \(1 \le m\),
\(1 \le r < n\), and every nonzero matrix in \(U \subseteq M_{m \times n}(\mathbb{C})\) has rank
strictly greater than \(r\), then \(\dim_{\mathbb{C}} U \le m(n - r) - 1\). -/
theorem finrank_le_of_forall_rank_gt {m n r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hrn : r < n)
    (U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hU : ∀ M ∈ U, M ≠ 0 → r < M.rank) :
    Module.finrank ℂ U ≤ m * (n - r) - 1 := by
  by_contra hlt
  have hpos : 1 ≤ m * (n - r) := Nat.mul_pos (by omega) (by omega)
  have hge : m * (n - r) ≤ Module.finrank ℂ U := by omega
  let π : U →ₗ[ℂ] Matrix (Fin m) (Fin (n - r)) ℂ :=
    { toFun := fun M i j ↦ M.1 i ⟨j.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨M, hM⟩ hπM
    apply Subtype.ext; dsimp only
    by_contra hMne
    have hcol_zero : ∀ j : Fin n, j.1 < n - r → M.col j = 0 := fun j hj ↦ by
      funext i
      exact congrFun (congrFun hπM i) ⟨j.1, hj⟩
    let g : Fin r → (Fin m → ℂ) := fun t ↦ M.col ⟨(n - r) + t.1, by omega⟩
    have hspan : Submodule.span ℂ (Set.range M.col) ≤ Submodule.span ℂ (Set.range g) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.1 < n - r
      · rw [hcol_zero j hj]; exact Submodule.zero_mem _
      · refine Submodule.subset_span ⟨⟨j.1 - (n - r), by omega⟩, ?_⟩
        simp only [g]; congr 1; ext; dsimp only; omega
    have hrank_le : M.rank ≤ r := by
      rw [Matrix.rank_eq_finrank_span_cols]
      exact (Submodule.finrank_mono hspan).trans (finrank_span_range_le g)
    exact absurd (hU M hM hMne) (by omega)
  have hfin_cod : Module.finrank ℂ (Matrix (Fin m) (Fin (n - r)) ℂ) = m * (n - r) := by
    rw [Module.finrank_matrix]; simp
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [LinearMap.finrank_range_of_inj hπ_inj, hfin_cod]; exact hge
  let e : U ≃ₗ[ℂ] Matrix (Fin m) (Fin (n - r)) ℂ :=
    LinearEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
  let ι : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin m) (Fin (n - r)) ℂ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ if j.1 = 0 then v i else 0
      map_add' := fun _ _ ↦ by
        ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext i j
        simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let L : Module.End ℂ (Fin m → ℂ) :=
    { toFun := fun v ↦ (e.symm (ι v)).1.col ⟨n - r, by omega⟩
      map_add' := fun _ _ ↦ by funext i; simp [Matrix.col_apply, map_add]
      map_smul' := fun _ _ ↦ by funext i; simp [Matrix.col_apply] }
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let M : Matrix (Fin m) (Fin n) ℂ := (e.symm (ι v)).1
  have hMU : M ∈ U := (e.symm (ι v)).2
  have hM_pref : ∀ (i : Fin m) (j : Fin (n - r)),
      M i ⟨j.1, by omega⟩ = if j.1 = 0 then v i else 0 := fun i j ↦
    congrFun (congrFun (e.apply_symm_apply (ι v)) i) j
  have hM_col0 : M.col ⟨0, by omega⟩ = v := by
    funext i; simpa [Matrix.col_apply] using hM_pref i ⟨0, by omega⟩
  have hMne : M ≠ 0 := fun h0 ↦ hv.2 (by rw [← hM_col0, h0]; rfl)
  have hM_col_nr : M.col ⟨n - r, by omega⟩ = μ • v := by
    simpa [L, M] using hv.apply_eq_smul
  let g : Fin r → (Fin m → ℂ) := fun t ↦
    if ht : t.1 = 0 then v else M.col ⟨(n - r) + t.1, by omega⟩
  have hv_mem : v ∈ Submodule.span ℂ (Set.range g) :=
    Submodule.subset_span ⟨⟨0, by omega⟩, by simp [g]⟩
  have hspan : Submodule.span ℂ (Set.range M.col) ≤ Submodule.span ℂ (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases h0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, hM_col0]; exact hv_mem
    · by_cases hlt' : j.1 < n - r
      · have hcol0 : M.col j = 0 := by
          funext i; simpa [Matrix.col_apply, h0] using hM_pref i ⟨j.1, hlt'⟩
        rw [hcol0]; exact Submodule.zero_mem _
      · by_cases heq : j.1 = n - r
        · have hj : j = ⟨n - r, by omega⟩ := Fin.ext heq
          rw [hj, hM_col_nr]; exact Submodule.smul_mem _ μ hv_mem
        · refine Submodule.subset_span ⟨⟨j.1 - (n - r), by omega⟩, ?_⟩
          have hpos' : j.1 - (n - r) ≠ 0 := by omega
          simp only [g, hpos', ↓reduceDIte]
          congr 1; ext; dsimp only; omega
  have hrank_le : M.rank ≤ r := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono hspan).trans (finrank_span_range_le g)
  exact absurd (hU M hMU hMne) (by omega)

/-- **Transpose companion of `finrank_le_of_forall_rank_gt`.** Over \(\mathbb{C}\), if
\(1 \le n\), \(1 \le r < m\), and every nonzero matrix in
\(U \subseteq M_{m \times n}(\mathbb{C})\) has rank strictly greater than \(r\), then
\(\dim_{\mathbb{C}} U \le n(m - r) - 1\). -/
theorem finrank_le_of_forall_rank_gt_right {m n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrm : r < m)
    (U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hU : ∀ M ∈ U, M ≠ 0 → r < M.rank) :
    Module.finrank ℂ U ≤ n * (m - r) - 1 := by
  let e := Matrix.transposeLinearEquiv (Fin m) (Fin n) ℂ ℂ
  rw [← LinearEquiv.finrank_map_eq e U]
  refine finrank_le_of_forall_rank_gt hn hr hrm (U.map e.toLinearMap) ?_
  rintro _ ⟨M, hMU, rfl⟩ hne
  have hMne : M ≠ 0 := fun h0 ↦ hne (by simp [e, h0])
  simpa [e, Matrix.rank_transpose] using hU M hMU hMne

/-! ### Rank-preserving compression of two-sided matrix ranges -/

private lemma exists_rect_col_factor_of_rank {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    ∃ (P : Matrix (Fin p) (Fin A.rank) ℂ) (PL : Matrix (Fin A.rank) (Fin p) ℂ),
      P * (PL * A) = A := by
  let R := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℂ R := Module.finBasisOfFinrankEq ℂ R rfl
  let P : Matrix (Fin p) (Fin A.rank) ℂ := Matrix.of fun i α ↦ (b α : Fin p → ℂ) i
  have hP_mulVec : ∀ y : Fin A.rank → ℂ,
      P *ᵥ y = ∑ α : Fin A.rank, y α • (b α : Fin p → ℂ) := fun y ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  have hP_ker : LinearMap.ker P.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hP_mulVec] at hy
    have hsum : ∑ α : Fin A.rank, y α • b α = 0 := Subtype.ext (by simpa using hy)
    funext α
    exact Fintype.linearIndependent_iff.mp b.linearIndependent y hsum α
  obtain ⟨g, hg⟩ := P.mulVecLin.exists_leftInverse_of_injective hP_ker
  let PL : Matrix (Fin A.rank) (Fin p) ℂ := LinearMap.toMatrix' g
  have hPL_apply : ∀ v : Fin p → ℂ, PL *ᵥ v = g v := fun v ↦ by simp [PL]
  refine ⟨P, PL, ?_⟩
  ext i j
  let w : R := ⟨A *ᵥ Pi.single j (1 : ℂ), ⟨Pi.single j 1, rfl⟩⟩
  let y : Fin A.rank → ℂ := fun α ↦ b.repr w α
  have hPy : P *ᵥ y = A *ᵥ Pi.single j (1 : ℂ) := by
    rw [hP_mulVec]
    have hsum := congrArg Subtype.val (b.sum_repr w)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, y, w] using hsum
  have hvec : (P * (PL * A)) *ᵥ Pi.single j (1 : ℂ) = A *ᵥ Pi.single j (1 : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hPy, hPL_apply]
    have hgy : g (P *ᵥ y) = y := congrArg (fun f ↦ f y) hg
    rw [hgy]
  simpa [Matrix.mulVec_single_one] using congrFun hvec i

/-- **Rank-preserving compression of rectangular two-sided matrix ranges.** Every complex subspace
\(U \subseteq \operatorname{ran}(C \mapsto A C B)\) of \(M_{p \times s}(\mathbb{C})\) whose
nonzero elements have rank exceeding \(t\) compresses injectively to a subspace
\(V \subseteq M_{\operatorname{rank}(A) \times \operatorname{rank}(B)}(\mathbb{C})\) of the same
dimension whose nonzero elements also have rank exceeding \(t\). -/
theorem exists_rank_preserving_submodule_of_le_range_rectTwoSidedMul {p q r s t : ℕ}
    {A : Matrix (Fin p) (Fin q) ℂ} {B : Matrix (Fin r) (Fin s) ℂ}
    {U : Submodule ℂ (Matrix (Fin p) (Fin s) ℂ)}
    (hU_le : U ≤ LinearMap.range (rectTwoSidedMul A B))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → t < M.rank) :
    ∃ V : Submodule ℂ (Matrix (Fin A.rank) (Fin B.rank) ℂ),
      Module.finrank ℂ V = Module.finrank ℂ U ∧ ∀ M ∈ V, M ≠ 0 → t < M.rank := by
  obtain ⟨P, PL, hP⟩ := exists_rect_col_factor_of_rank A
  obtain ⟨Q, QL, hQ⟩ := exists_rect_col_factor_of_rank Bᵀ
  let eB : Fin B.rank ≃ Fin (Bᵀ).rank := finCongr (Matrix.rank_transpose B).symm
  let R : Matrix (Fin B.rank) (Fin s) ℂ := Qᵀ.submatrix eB id
  let RR : Matrix (Fin s) (Fin B.rank) ℂ := QLᵀ.submatrix id eB
  have hRR_mul : RR * R = (Q * QL)ᵀ := by
    ext i j
    simp only [RR, R, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    rw [eB.sum_comp fun β ↦ QL β i * Q j β]
    exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  have hB : B * (RR * R) = B := by
    rw [hRR_mul]
    have ht := congrArg Matrix.transpose hQ
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using ht
  let f : Matrix (Fin p) (Fin s) ℂ →ₗ[ℂ] Matrix (Fin A.rank) (Fin B.rank) ℂ :=
    rectTwoSidedMul PL RR
  have hrec : ∀ Z ∈ U, P * f Z * R = Z := fun Z hZU ↦ by
    obtain ⟨C, rfl⟩ := hU_le hZU
    change P * (PL * (A * C * B) * RR) * R = A * C * B
    calc P * (PL * (A * C * B) * RR) * R
        = (P * (PL * A)) * C * (B * (RR * R)) := by simp only [Matrix.mul_assoc]
      _ = A * C * B := by rw [hP, hB]
  have hfinj : Function.Injective (f.domRestrict U) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨Z, hZU⟩ h0
    apply Subtype.ext; simp only [Submodule.coe_zero]
    rw [← hrec Z hZU, show f Z = 0 from h0, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨U.map f, ?_, ?_⟩
  · have hrange : LinearMap.range (f.domRestrict U) = U.map f := by
      ext N; simp [Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj hfinj]
  · rintro _ ⟨Z, hZU, rfl⟩ hne
    have hZne : Z ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hle : Z.rank ≤ (f Z).rank := by
      have h := (Matrix.rank_mul_le_left (P * f Z) R).trans (Matrix.rank_mul_le_right P (f Z))
      rwa [hrec Z hZU] at h
    exact (hU_rank Z hZU hZne).trans_le hle

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- **Rank-avoiding dimension bound inside a two-sided matrix range.** If
\(U \subseteq \operatorname{ran}(C \mapsto A C B)\) in \(M_D(\mathbb{C})\) satisfies
\(\operatorname{rank}(M) > r\) for every nonzero \(M \in U\), with \(1 \le \operatorname{rank}(A)\)
and \(1 \le r < \operatorname{rank}(B)\), then
\(\dim_{\mathbb{C}} U \le \operatorname{rank}(A)(\operatorname{rank}(B) - r) - 1\). -/
theorem finrank_le_of_le_range_mulLeft_mulRight {A B : Mat} {r : ℕ}
    (ha : 1 ≤ A.rank) (hr : 1 ≤ r) (hrb : r < B.rank)
    {U : Submodule ℂ Mat}
    (hU_le : U ≤ LinearMap.range ((LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B)))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → r < M.rank) :
    Module.finrank ℂ U ≤ A.rank * (B.rank - r) - 1 := by
  have hEq : (LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B) = rectTwoSidedMul A B :=
    LinearMap.ext fun C ↦ by simp [rectTwoSidedMul, Matrix.mul_assoc]
  obtain ⟨V, hVfin, hVrank⟩ :=
    exists_rank_preserving_submodule_of_le_range_rectTwoSidedMul (hEq ▸ hU_le) hU_rank
  rw [← hVfin]
  exact finrank_le_of_forall_rank_gt ha hr hrb V hVrank

/-- **Symmetric rank-avoiding dimension bound inside a two-sided matrix range.** If
\(U \subseteq \operatorname{ran}(C \mapsto A C B)\) in \(M_D(\mathbb{C})\) satisfies
\(\operatorname{rank}(M) > r\) for every nonzero \(M \in U\), with \(1 \le \operatorname{rank}(B)\)
and \(1 \le r < \operatorname{rank}(A)\), then
\(\dim_{\mathbb{C}} U \le \operatorname{rank}(B)(\operatorname{rank}(A) - r) - 1\). -/
theorem finrank_le_of_le_range_mulLeft_mulRight_right {A B : Mat} {r : ℕ}
    (hb : 1 ≤ B.rank) (hr : 1 ≤ r) (hra : r < A.rank)
    {U : Submodule ℂ Mat}
    (hU_le : U ≤ LinearMap.range ((LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B)))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → r < M.rank) :
    Module.finrank ℂ U ≤ B.rank * (A.rank - r) - 1 := by
  have hEq : (LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B) = rectTwoSidedMul A B :=
    LinearMap.ext fun C ↦ by simp [rectTwoSidedMul, Matrix.mul_assoc]
  obtain ⟨V, hVfin, hVrank⟩ :=
    exists_rank_preserving_submodule_of_le_range_rectTwoSidedMul (hEq ▸ hU_le) hU_rank
  rw [← hVfin]
  exact finrank_le_of_forall_rank_gt_right hb hr hra V hVrank

/-! ### Universal confusability-span lower bound -/

/-- **Universal upper bound on \(\dim_{\mathbb{C}} S(K)^\perp\) for \(D \ge 3\).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \ge 3\)
(without assuming trace preservation),
\(\dim_{\mathbb{C}} S(K)^\perp \le D(D - 2) - 1\). -/
theorem finrank_orthogonal_confusabilitySpan_le (hD : 3 ≤ D)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      D * (D - 2) - 1 := by
  refine finrank_le_of_forall_rank_gt (m := D) (n := D) (r := 2) (by omega) (by norm_num)
    (by omega) _ fun Z hZ hZne ↦ ?_
  have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
  omega

/-- **Universal lower bound on the confusability span for \(D \ge 3\).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \ge 3\)
(without assuming trace preservation), \(\dim_{\mathbb{C}} S(K) \ge 2D + 1\). -/
theorem two_mul_add_one_le_finrank_confusabilitySpan (hD : 3 ≤ D)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    2 * D + 1 ≤ Module.finrank ℂ (confusabilitySpan K) := by
  have horth := finrank_orthogonal_confusabilitySpan_le hD K hPI
  have hfin := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D * D := by rw [Module.finrank_matrix]; simp
  have hle : Module.finrank ℂ (confusabilitySpan K) ≤ D * D :=
    htot ▸ Submodule.finrank_le (confusabilitySpan K)
  have hmul : D * (D - 2) + 2 * D = D * D := by
    have h := Nat.mul_sub_left_distrib D D 2
    have h2 : 2 * D ≤ D * D := by nlinarith
    omega
  have hpos : 1 ≤ D * (D - 2) := Nat.mul_pos (by omega) (by omega)
  omega

/-! ### Two-shot witness rank five, unconditional \(D \le 4\) vanishing, and codimension twelve -/

private lemma exists_reshaped_twoShot_ortho {ι : Type*} [Fintype ι]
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

/-- **Two-shot reshaped witness rank bound (all dimensions, without trace preservation).**
If \(E_K\) is positivity-improving and nonzero matrices \(X, Y \in M_D(\mathbb{C})\) satisfy
\(\operatorname{tr}(Y^\dagger A X B^T) = 0\) for all \(A, B \in S(K)\), then
\(\operatorname{rank}(X) \ge 5\) and \(\operatorname{rank}(Y) \ge 5\). -/
theorem five_le_rank_of_twoShot_ortho {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0) :
    5 ≤ X.rank ∧ 5 ≤ Y.rank := by
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  have hex_B : ∃ B ∈ S, X * Bᵀ * Yᴴ ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨a, c₀, hac₀⟩ : ∃ a c₀, X a c₀ ≠ 0 := by
      by_contra h; push Not at h; exact hXne (Matrix.ext h)
    obtain ⟨b, d₀, hbd₀⟩ : ∃ b d₀, Y b d₀ ≠ 0 := by
      by_contra h; push Not at h; exact hYne (Matrix.ext h)
    let Z₀ : Mat := vecMulVec (fun c ↦ X a c) (star fun d ↦ Y b d)
    have hZ₀ne : Z₀ ≠ 0 := fun h0 ↦ by
      have hent := congrFun (congrFun h0 c₀) d₀
      simp only [Z₀, vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at hent
      exact mul_ne_zero hac₀ (star_ne_zero.mpr hbd₀) hent
    have hZ₀orth : ∀ B ∈ S, (B * Z₀).trace = 0 := fun B hB ↦ by
      have heq : (B * Z₀).trace = (X * Bᵀ * Yᴴ) a b := by
        rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.conjTranspose_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [heq, hall B hB, Matrix.zero_apply]
    have hge3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZ₀ne hZ₀orth
    have hle1 : Z₀.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _; omega
  obtain ⟨B₀, hB₀S, hB₀ne⟩ := hex_B
  have hB₀orth : ∀ A ∈ S, (A * (X * B₀ᵀ * Yᴴ)).trace = 0 := fun A hA ↦ by
    have hcyc : (A * (X * B₀ᵀ * Yᴴ)).trace = (Yᴴ * A * X * B₀ᵀ).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    exact hcyc.trans (horth A hA B₀ hB₀S)
  have hB₀_rank : 3 ≤ (X * B₀ᵀ * Yᴴ).rank :=
    rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hB₀ne hB₀orth
  have hX_ge3 : 3 ≤ X.rank :=
    hB₀_rank.trans (by rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_left X (B₀ᵀ * Yᴴ))
  have hY_ge3 : 3 ≤ Y.rank :=
    hB₀_rank.trans
      ((Matrix.rank_mul_le_right (X * B₀ᵀ) Yᴴ).trans_eq (Matrix.rank_conjTranspose Y))
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
  let W₁ : Submodule ℂ Mat := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_eq S X Y
  have hW₁_le_range : W₁ ≤ LinearMap.range Φ := by
    rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩
  have hW₁_rank : ∀ Z ∈ W₁, Z ≠ 0 → 2 < Z.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne
    have hTne : (Φ A)ᵀ ≠ 0 := fun h0 ↦
      hne (by rw [← Matrix.transpose_transpose (Φ A), h0]; simp)
    have hTorth : ∀ B ∈ S, (B * (Φ A)ᵀ).trace = 0 := fun B hB ↦ by
      have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [ht]; change (Yᴴ * (A * X) * Bᵀ).trace = 0
      rw [← Matrix.mul_assoc Yᴴ A X]; exact horth A hA B hB
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hTne hTorth
    rw [Matrix.rank_transpose] at h3; omega
  have hW₂_rank : ∀ Z ∈ W₂, Z ≠ 0 → 2 < Z.rank := fun Z hZ hne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1)
    omega
  have hYh_rank : Yᴴ.rank = Y.rank := Matrix.rank_conjTranspose Y
  have hW₁_le_Y : Module.finrank ℂ W₁ ≤ X.rank * (Y.rank - 2) - 1 := by
    have h := finrank_le_of_le_range_mulLeft_mulRight_right (A := Yᴴ) (B := X) (r := 2)
      (by omega) (by norm_num) (by omega) hW₁_le_range hW₁_rank
    rwa [hYh_rank] at h
  have hW₁_le_X : Module.finrank ℂ W₁ ≤ Y.rank * (X.rank - 2) - 1 := by
    have h := finrank_le_of_le_range_mulLeft_mulRight (A := Yᴴ) (B := X) (r := 2)
      (by omega) (by norm_num) (by omega) hW₁_le_range hW₁_rank
    rwa [hYh_rank] at h
  have hW₂_le_Y : Module.finrank ℂ W₂ ≤ X.rank * (Y.rank - 2) - 1 := by
    have h := finrank_le_of_le_range_mulLeft_mulRight (A := X) (B := Yᴴ) (r := 2)
      (by omega) (by norm_num) (by omega) inf_le_right hW₂_rank
    rwa [hYh_rank] at h
  have hW₂_le_X : Module.finrank ℂ W₂ ≤ Y.rank * (X.rank - 2) - 1 := by
    have h := finrank_le_of_le_range_mulLeft_mulRight_right (A := X) (B := Yᴴ) (r := 2)
      (by omega) (by norm_num) (by omega) inf_le_right hW₂_rank
    rwa [hYh_rank] at h
  have hposX : 1 ≤ Y.rank * (X.rank - 2) := Nat.mul_pos (by omega) (by omega)
  have hposY : 1 ≤ X.rank * (Y.rank - 2) := Nat.mul_pos (by omega) (by omega)
  have hmulX : Y.rank * (X.rank - 2) + 2 * Y.rank = X.rank * Y.rank := by
    have h := Nat.mul_sub_left_distrib Y.rank X.rank 2
    have h2 : 2 * Y.rank ≤ Y.rank * X.rank := by nlinarith
    rw [mul_comm Y.rank X.rank] at h h2; omega
  have hmulY : X.rank * (Y.rank - 2) + 2 * X.rank = X.rank * Y.rank := by
    have h := Nat.mul_sub_left_distrib X.rank Y.rank 2
    have h2 : 2 * X.rank ≤ X.rank * Y.rank := by nlinarith
    omega
  have hsumX : X.rank * Y.rank + 2 ≤ 2 * (Y.rank * (X.rank - 2)) := by omega
  have hsumY : X.rank * Y.rank + 2 ≤ 2 * (X.rank * (Y.rank - 2)) := by omega
  constructor <;> nlinarith

/-- **Unconditional two-shot zero-error vanishing for \(D \le 4\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 4\)
transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  have h5 := (five_le_rank_of_twoShot_ortho K hPI hXne hYne horth).1
  have hle : X.rank ≤ D := Matrix.rank_le_width X
  omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_le_four`: if \(D \le 4\) and \(E_K^n\)
is positivity-improving, then \(E_K^n\) transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_le_four hD (block K n) hPI

/-- **Two-shot zero-error vanishing through codimension twelve (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 12\), then \(E_K\) transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_codim_le_twelve {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 12) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  obtain ⟨hX5, hY5⟩ := five_le_rank_of_twoShot_ortho K hPI hXne hYne horth
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  have hW_fin : Module.finrank ℂ W ≤ 12 := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin D)) S
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    change Module.finrank ℂ W = Module.finrank ℂ Mat - Module.finrank ℂ S at h1; omega
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
  let W₁ : Submodule ℂ Mat := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_eq S X Y
  let transEquiv := Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hW₁_le_WT : W₁ ≤ W.map transEquiv.toLinearMap := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨(Φ A)ᵀ, ?_, Matrix.transpose_transpose (Φ A)⟩
    change (Φ A)ᵀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB
    rw [Matrix.traceBilinForm_apply]
    have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [ht]; change (Yᴴ * (A * X) * Bᵀ).trace = 0
    rw [← Matrix.mul_assoc Yᴴ A X]; exact horth A hA B hB
  have hW₁_le : Module.finrank ℂ W₁ ≤ Module.finrank ℂ W :=
    (Submodule.finrank_mono hW₁_le_WT).trans_eq (LinearEquiv.finrank_map_eq transEquiv W)
  have hW₂_le : Module.finrank ℂ W₂ ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono inf_le_left
  have h25 : 25 ≤ X.rank * Y.rank := by nlinarith
  omega

/-- Blocked-power form of `not_hasKShotZeroErrorBit_two_of_codim_le_twelve`: if \(E_K^n\) is
positivity-improving and \(D^2 \le \dim_{\mathbb{C}} S(K^{[n]}) + 12\), then \(E_K^n\) transmits
no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_codim_le_twelve {ι : Type*} [Fintype ι]
    (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 12) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_codim_le_twelve (block K n) hPI hcodim

end Kraus

end
