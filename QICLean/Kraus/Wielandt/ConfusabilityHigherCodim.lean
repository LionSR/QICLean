/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Algebra.Matrix.TraceFormDuality
import QICLean.Kraus.Wielandt.ConfusabilitySpan
import QICLean.Spectral.LowEnergy.Basis.Construction

/-!
# Higher-codimension confusability obstructions and two-shot vanishing

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) in arbitrary
dimension \(D\), this file proves two general-dimension results on the trace-orthogonal
complement \(S(K)^\perp\) of the confusability span \(S(K)\):

1. **Universal rank obstruction in \(S(K)^\perp\):** if \(E_K\) is positivity-improving
   (without assuming trace preservation), every nonzero \(Z \in S(K)^\perp\) satisfies
   \(\operatorname{rank}(Z) \ge 3\).
2. **All-shot regularized vanishing for simultaneously unitarily diagonalizable or commuting
   \(S(K)^\perp\):** if \(K\) is trace-preserving and \(S(K)^\perp\) is simultaneously
   unitarily diagonalizable—in particular whenever the Hermitian matrices in \(S(K)^\perp\)
   pairwise commute, covering \(\dim_{\mathbb{C}} S(K) \ge D^2 - 1\) and abelian orthogonal
   complements of dimension up to \(D - 1\)—then \(C_0(E_K) = 0\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.rank_ge_three_of_mem_orthogonal_confusabilitySpan`: rank-three
  obstruction in \(S(K)^\perp\).
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_commute_orth_confusabilitySpan`: all-shot
  regularized vanishing for simultaneously unitarily diagonalizable and commuting \(S(K)^\perp\).
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_codim_le_one`: codimension-at-most-one
  regularized vanishing in every dimension.
* `Kraus.rectTwoSidedMul`, `Kraus.finrank_map_add_finrank_inf_range_rect_eq`,
  `Kraus.finrank_map_add_finrank_inf_range_eq`: rectangular two-sided matrix multiplication and
  exact two-sided rank-nullity identities.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Shared orthogonality, rank decomposition, and spread-map helpers -/

/-- Every \(D \times D\) complex matrix of rank \(k\) decomposes as
\(\sum_{\alpha} |u_\alpha\rangle\langle v_\alpha|\) with \((u_\alpha)\) and \((v_\alpha)\)
both linearly independent. -/
private lemma exists_sum_vecMulVec_of_rank (Z : Mat) :
    ∃ u v : Fin Z.rank → Fin D → ℂ,
      LinearIndependent ℂ u ∧ LinearIndependent ℂ v ∧
        Z = ∑ α : Fin Z.rank, vecMulVec (u α) (star (v α)) := by
  classical
  let R := LinearMap.range Z.mulVecLin
  let b : Module.Basis (Fin Z.rank) ℂ R :=
    Module.finBasisOfFinrankEq ℂ R (Matrix.finrank_range_mulVecLin Z)
  let u : Fin Z.rank → Fin D → ℂ := fun α ↦ (b α : Fin D → ℂ)
  have hcol_mem : ∀ j : Fin D, Z.col j ∈ R := fun j ↦ ⟨Pi.single j (1 : ℂ), by ext a; simp⟩
  let w : Fin Z.rank → Fin D → ℂ := fun α j ↦ b.repr ⟨Z.col j, hcol_mem j⟩ α
  let v : Fin Z.rank → Fin D → ℂ := fun α ↦ star (w α)
  have hu : LinearIndependent ℂ u :=
    b.linearIndependent.map' (Submodule.subtype R) (Submodule.ker_subtype R)
  have hw : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]; intro c hc α₀
    let φ : R →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ ∑ α : Fin Z.rank, c α * b.repr x α
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s x ↦ by
          simp only [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by ring }
    have hφ_col : ∀ j : Fin D, φ ⟨Z.col j, hcol_mem j⟩ = 0 := fun j ↦ by
      simpa [φ, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc j
    have hφ_all : ∀ x : R, φ x = 0 := by
      rintro ⟨y, z, rfl⟩
      have hy : (⟨Z.mulVecLin z, ⟨z, rfl⟩⟩ : R) =
          ∑ j : Fin D, z j • (⟨Z.col j, hcol_mem j⟩ : R) := by
        apply Subtype.ext; ext a
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hy, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [LinearMap.map_smul, hφ_col j, smul_zero]
    simpa [φ, b.repr_self, Finsupp.single_apply] using hφ_all (b α₀)
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff] at hw ⊢; intro c hc α
    have hstar : ∑ β : Fin Z.rank, star (c β) • w β = 0 := by
      simpa [v, star_sum, star_smul] using congrArg star hc
    exact star_eq_zero.mp (hw (fun β ↦ star (c β)) hstar α)
  refine ⟨u, v, hu, hv, ?_⟩
  ext a j
  have ha := congrFun (congrArg Subtype.val (b.sum_repr ⟨Z.col j, hcol_mem j⟩).symm) a
  simp only [Matrix.col_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, vecMulVec_apply, v, w, star_star] at ha ⊢
  rw [ha]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- The one-step Kraus spread linear map \(c \mapsto \sum_i c_i K_i x\). -/
private def spreadMap {ι : Type*} [Fintype ι] (K : ι → Mat) (x : Fin D → ℂ) :
    (ι → ℂ) →ₗ[ℂ] (Fin D → ℂ) where
  toFun c := ∑ i : ι, c i • (K i *ᵥ x)
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s c := by simp [Finset.smul_sum, smul_smul]

private lemma range_spreadMap_eq_top {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {x : Fin D → ℂ} (hx : x ≠ 0) :
    LinearMap.range (spreadMap K x) = ⊤ := by
  classical
  have hspread : vectorSpreadSpan K x 1 = ⊤ :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
      (by simpa only [pow_one] using hPI) x hx
  rw [eq_top_iff, ← hspread, vectorSpreadSpan, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact ⟨Pi.single (w 0) (1 : ℂ), by simp [spreadMap, evalWord, List.ofFn_succ]⟩

private lemma not_ker_spreadMap_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {v₀ v₁ : Fin D → ℂ} (hv₀ : v₀ ≠ 0) (hlin : ∀ μ : ℂ, v₁ - μ • v₀ ≠ 0)
    (hker : LinearMap.ker (spreadMap K v₀) ≤ LinearMap.ker (spreadMap K v₁)) :
    False := by
  obtain ⟨R, hR⟩ :=
    (spreadMap K v₀).exists_rightInverse_of_surjective (range_spreadMap_eq_top K hPI hv₀)
  let T : Module.End ℂ (Fin D → ℂ) := (spreadMap K v₁).comp R
  have hT_factor : ∀ c : ι → ℂ, T (spreadMap K v₀ c) = spreadMap K v₁ c := fun c ↦ by
    have hd : spreadMap K v₁ (R (spreadMap K v₀ c) - c) = 0 := hker <| by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hR, LinearMap.id_apply, sub_self]
    exact sub_eq_zero.mp (map_sub (spreadMap K v₁) _ _ ▸ hd)
  have : Nontrivial (Fin D → ℂ) := ⟨⟨v₀, 0, hv₀⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨e, he⟩ := hμ.exists_hasEigenvector
  let S : Module.End ℂ (Fin D → ℂ) := T - μ • LinearMap.id
  have hS_ne_top : LinearMap.range S ≠ ⊤ := fun htop ↦
    he.2 (((LinearMap.injective_iff_surjective (f := S)).mpr (LinearMap.range_eq_top.mp htop))
      (by simp [S, he.apply_eq_smul]))
  have hLw_le : LinearMap.range (spreadMap K (v₁ - μ • v₀)) ≤ LinearMap.range S := by
    rintro _ ⟨c, rfl⟩; refine ⟨spreadMap K v₀ c, ?_⟩
    dsimp only [S]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hT_factor]
    simp only [spreadMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sub,
      Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  exact hS_ne_top (top_unique (range_spreadMap_eq_top K hPI (hlin μ) ▸ hLw_le))

/-- The stacked spread map \(c \mapsto (\alpha \mapsto \sum_i c_i K_i v_\alpha)\). -/
private def stackedSpreadMap {ι : Type*} [Fintype ι] {k : ℕ}
    (K : ι → Mat) (v : Fin k → Fin D → ℂ) :
    (ι → ℂ) →ₗ[ℂ] (Fin k → Fin D → ℂ) where
  toFun c α := spreadMap K (v α) c
  map_add' c d := by funext α; exact (spreadMap K (v α)).map_add c d
  map_smul' s c := by funext α; exact (spreadMap K (v α)).map_smul s c

private lemma finrank_range_stackedSpreadMap_ge_of_rank_two {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {v : Fin 2 → Fin D → ℂ} (hv : LinearIndependent ℂ v) :
    D + 1 ≤ Module.finrank ℂ (LinearMap.range (stackedSpreadMap K v)) := by
  set A := stackedSpreadMap K v
  let p₀ : LinearMap.range A →ₗ[ℂ] (Fin D → ℂ) :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ Fin D → ℂ) (0 : Fin 2)).comp
      (LinearMap.range A).subtype
  have hv₀ : v 0 ≠ 0 := hv.ne_zero 0
  have hp₀_range : LinearMap.range p₀ = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp
      (range_spreadMap_eq_top K hPI hv₀ ▸ Submodule.mem_top (x := y))
    exact ⟨⟨A c, ⟨c, rfl⟩⟩, hc⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker p₀
  rw [hp₀_range, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrn
  by_contra hlt
  have hker_bot : LinearMap.ker p₀ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hker_le : LinearMap.ker (spreadMap K (v 0)) ≤ LinearMap.ker (spreadMap K (v 1)) := by
    intro c hc
    have hmem : (⟨A c, ⟨c, rfl⟩⟩ : LinearMap.range A) ∈ LinearMap.ker p₀ := hc
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact congrFun (congrArg Subtype.val hmem) 1
  have hlin : ∀ μ : ℂ, v 1 - μ • v 0 ≠ 0 := fun μ h0 ↦ by
    have hsum : ∑ α : Fin 2, (![-μ, 1] : Fin 2 → ℂ) α • v α = 0 := by
      rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg, add_comm] using h0
    have h1 := Fintype.linearIndependent_iff.mp hv ![-μ, 1] hsum 1
    simp at h1
  exact not_ker_spreadMap_le K hPI hv₀ hlin hker_le

/-! ### Universal non-Hermitian rank-three and Hermitian rank-four obstructions -/

/-- **Universal non-Hermitian rank-three obstruction in \(S(K)^\perp\) (all dimensions).**
For any finite Kraus family \(K\) whose channel \(E_K\) is positivity-improving (without
assuming trace preservation), every nonzero matrix \(Z \in M_D(\mathbb{C})\) trace-orthogonal
to the confusability span \(S(K)\) has rank at least three. -/
theorem rank_ge_three_of_mem_orthogonal_confusabilitySpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZne : Z ≠ 0)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    3 ≤ Z.rank := by
  by_contra hlt
  have hrank_pos : 0 < Z.rank := by
    by_contra h0
    have hbot : LinearMap.range Z.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin Z).trans (by omega))
    apply hZne; ext a j
    have hz : Z *ᵥ Pi.single j (1 : ℂ) = 0 := by
      have hm : Z *ᵥ Pi.single j (1 : ℂ) ∈ (⊥ : Submodule ℂ (Fin D → ℂ)) :=
        hbot ▸ LinearMap.mem_range_self Z.mulVecLin (Pi.single j 1)
      rwa [Submodule.mem_bot] at hm
    simpa [Matrix.mulVec_single_one] using congrFun hz a
  obtain ⟨u, v, hu, hv, hZeq⟩ := exists_sum_vecMulVec_of_rank Z
  let A := stackedSpreadMap K v
  let B := stackedSpreadMap K u
  have horth_AB : ∀ c d : ι → ℂ,
      ∑ α : Fin Z.rank, dotProduct (star (A c α)) (B d α) = 0 := by
    intro c d
    have hpair : ∀ i j : ι,
        ∑ α : Fin Z.rank, dotProduct (star (K i *ᵥ v α)) (K j *ᵥ u α) = 0 := fun i j ↦ by
      have h0 := hZorth (confusabilityKraus K (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
      rw [hZeq] at h0
      simpa only [confusabilityKraus, Finset.mul_sum, trace_sum,
        trace_conjTranspose_mul_mul_vecMulVec] using h0
    have hexp : ∀ α : Fin Z.rank,
        dotProduct (star (A c α)) (B d α) =
          ∑ i : ι, ∑ j : ι, star (c i) * d j * dotProduct (star (K i *ᵥ v α)) (K j *ᵥ u α) :=
      fun α ↦ by
        simp only [A, B, stackedSpreadMap, spreadMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [← Finset.mul_sum, hpair i j, mul_zero]
  have hinf : LinearMap.range A ⊓ LinearMap.range B = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩; rw [Submodule.mem_bot]
    have hsum0 : ∑ α : Fin Z.rank, dotProduct (star (A c α)) (A c α) = 0 := by
      simpa only [hd] using horth_AB c d
    have hre : ∑ α : Fin Z.rank, ∑ a : Fin D, ‖A c α a‖ ^ 2 = 0 := by
      have h1 : ∀ α : Fin Z.rank,
          dotProduct (star (A c α)) (A c α) = ((∑ a : Fin D, ‖A c α a‖ ^ 2 : ℝ) : ℂ) :=
        fun α ↦ by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum] at hsum0; exact_mod_cast hsum0
    funext α a
    have hα := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre α (Finset.mem_univ α)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hα a (Finset.mem_univ a)))
  have hsum_le : Module.finrank ℂ (LinearMap.range A) +
      Module.finrank ℂ (LinearMap.range B) ≤ Z.rank * D := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
    rw [hinf, finrank_bot, add_zero] at hsup
    have hle := Submodule.finrank_le (LinearMap.range A ⊔ LinearMap.range B)
    have hdim : Module.finrank ℂ (Fin Z.rank → Fin D → ℂ) = Z.rank * D := by
      simp [Module.finrank_pi_fintype]
    omega
  rcases (show Z.rank = 1 ∨ Z.rank = 2 by omega) with hk1 | hk2
  · have hproj_ge : ∀ w : Fin Z.rank → Fin D → ℂ, w ⟨0, hrank_pos⟩ ≠ 0 →
        D ≤ Module.finrank ℂ (LinearMap.range (stackedSpreadMap K w)) := by
      intro w hw0
      let M := stackedSpreadMap K w
      let p : LinearMap.range M →ₗ[ℂ] (Fin D → ℂ) :=
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin Z.rank ↦ Fin D → ℂ) ⟨0, hrank_pos⟩).comp
          (LinearMap.range M).subtype
      have hsurj : LinearMap.range p = ⊤ := by
        rw [eq_top_iff]; intro y _
        obtain ⟨c, hc⟩ := LinearMap.mem_range.mp
          (range_spreadMap_eq_top K hPI hw0 ▸ Submodule.mem_top (x := y))
        exact ⟨⟨M c, ⟨c, rfl⟩⟩, hc⟩
      have hle := p.finrank_range_le
      rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hle; exact hle
    have hDpos : 0 < D := by
      obtain ⟨a, _⟩ := Function.ne_iff.mp (hv.ne_zero ⟨0, hrank_pos⟩); exact a.pos
    have hA_ge := hproj_ge v (hv.ne_zero ⟨0, hrank_pos⟩)
    have hB_ge := hproj_ge u (hu.ne_zero ⟨0, hrank_pos⟩)
    have hle1 : Module.finrank ℂ (LinearMap.range A) +
        Module.finrank ℂ (LinearMap.range B) ≤ D := by simpa [hk1] using hsum_le
    dsimp only [A, B] at hle1; omega
  · let e : Fin 2 ≃ Fin Z.rank := finCongr hk2.symm
    let reidx : (Fin Z.rank → Fin D → ℂ) ≃ₗ[ℂ] (Fin 2 → Fin D → ℂ) :=
      LinearEquiv.funCongrLeft ℂ (Fin D → ℂ) e
    have hreidx_ge : ∀ w : Fin Z.rank → Fin D → ℂ, LinearIndependent ℂ w →
        D + 1 ≤ Module.finrank ℂ (LinearMap.range (stackedSpreadMap K w)) := by
      intro w hw
      have hcomp : stackedSpreadMap K (w ∘ e) = reidx.toLinearMap.comp (stackedSpreadMap K w) := by
        ext c α a; rfl
      have hfin : Module.finrank ℂ (LinearMap.range (stackedSpreadMap K (w ∘ e))) =
          Module.finrank ℂ (LinearMap.range (stackedSpreadMap K w)) := by
        rw [hcomp, LinearMap.range_comp, LinearEquiv.finrank_map_eq]
      exact hfin ▸ finrank_range_stackedSpreadMap_ge_of_rank_two K hPI (hw.comp e e.injective)
    have hA_ge := hreidx_ge v hv
    have hB_ge := hreidx_ge u hu
    have hle2 : Module.finrank ℂ (LinearMap.range A) +
        Module.finrank ℂ (LinearMap.range B) ≤ 2 * D := by simpa [hk2] using hsum_le
    dsimp only [A, B] at hle2; omega

/-! ### Simultaneously unitarily diagonalizable and commuting orthogonal complements -/

/-- **Regularized zero-error vanishing for simultaneously unitarily diagonalizable
\(S(K)^\perp\) (all dimensions).** If \(K\) is a trace-preserving finite Kraus family on
\(M_D(\mathbb{C})\) and a single unitary \(U\) diagonalizes every matrix trace-orthogonal to
\(S(K)\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    {U : Matrix.unitaryGroup (Fin D) ℂ}
    (hdiag : ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ a b : Fin D, a ≠ b → ((U : Mat)ᴴ * Z * (U : Mat)) a b = 0) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let Um : Mat := U
  have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  let KU : ι → Mat := fun i ↦ K i * Um
  have hTPU : IsTP KU := by
    unfold IsTP
    calc ∑ i : ι, (KU i)ᴴ * KU i = Umᴴ * (∑ i : ι, (K i)ᴴ * K i) * Um := by
          simp only [KU, Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul,
            Matrix.mul_assoc]
      _ = 1 := by rw [hTP, Matrix.mul_one, hUhU]
  have hconj_mem : ∀ X ∈ confusabilitySpan K, Umᴴ * X * Um ∈ confusabilitySpan KU := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        have heq : Umᴴ * confusabilityKraus K (i, j) * Um = confusabilityKraus KU (i, j) := by
          simp [confusabilityKraus, KU, Matrix.mul_assoc]
        exact heq ▸ Submodule.subset_span ⟨(i, j), rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
        simp only [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx =>
        simp only [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hoffU : ∀ a b : Fin D, a ≠ b → Matrix.single a b (1 : ℂ) ∈ confusabilitySpan KU := by
    intro a b hab
    have hmem : Um * Matrix.single a b (1 : ℂ) * Umᴴ ∈ confusabilitySpan K := by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
        traceBilinForm_isRefl (confusabilitySpan K), LinearMap.BilinForm.mem_orthogonal_iff]
      intro Z hZ
      have hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ
      rw [Matrix.traceBilinForm_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Umᴴ Z, ← Matrix.mul_assoc (Umᴴ * Z),
        Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      exact hdiag Z hZorth b a hab.symm
    have hrec : Umᴴ * (Um * Matrix.single a b (1 : ℂ) * Umᴴ) * Um = Matrix.single a b (1 : ℂ) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUhU,
        Matrix.one_mul, Matrix.mul_one]
    exact hrec ▸ hconj_mem _ hmem
  rintro ⟨k, _, hbit⟩
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow KU k).mp
      (hasKShotZeroErrorBit_rightMul_unitary K U k hbit)
  obtain ⟨N, hNS, hne⟩ := exists_tensorPow_dotProduct_ne_zero_of_one_mem_of_offDiag_mem
    (one_mem_confusabilitySpan_of_isTP KU hTPU) hoffU hφ hψ
  exact hne (horth N hNS)

/-- Simultaneous unitary diagonalization of any pairwise commuting family of Hermitian matrices
on \(M_D(\mathbb{C})\). -/
lemma exists_unitary_diag_of_commute_hermitian
    (F : Set Mat) (hH : ∀ A ∈ F, A.IsHermitian)
    (hcomm : ∀ A ∈ F, ∀ B ∈ F, A * B = B * A) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      ∀ A ∈ F, ∀ a b : Fin D, a ≠ b → ((U : Mat)ᴴ * A * (U : Mat)) a b = 0 := by
  classical
  let τ : F → EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D) :=
    fun A ↦ (Matrix.toEuclideanLin A.val).toContinuousLinearMap
  have hT : ∀ A : F, IsSelfAdjoint (τ A) := fun A ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH A.val A.property))
  have hτcomm : ∀ A B : F, Commute (τ A) (τ B) := fun A B ↦ by
    ext x i
    simp [τ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hcomm A.val A.property B.val B.property]
  obtain ⟨b₀, hb₀⟩ := LowEnergyBasis.exists_orthonormalBasis_joint_eigenvectors τ hT hτcomm
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := D))
  let b : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) := b₀.reindex e
  let Um : Mat := (EuclideanSpace.basisFun (Fin D) ℂ).toBasis.toMatrix b.toBasis
  have hUm_unit : Um ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    (EuclideanSpace.basisFun (Fin D) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp hUm_unit
  have hU_entry : ∀ i j, Um i j = b j i := fun i j ↦ by simp [Um, Module.Basis.toMatrix_apply]
  refine ⟨⟨Um, hUm_unit⟩, fun A hAF a c hac ↦ ?_⟩
  choose μ hμ using fun j : Fin D ↦ hb₀ ⟨A, hAF⟩ (e.symm j)
  have hAU : A * Um = Um * Matrix.diagonal μ := by
    ext i j
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin D) ↦ v.ofLp i) (hμ j)
    simp only [τ, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hU_entry, b, OrthonormalBasis.reindex_apply]
    rw [h, mul_comm]
  have hdiag : Umᴴ * A * Um = Matrix.diagonal μ := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  rw [hdiag, Matrix.diagonal_apply_ne _ hac]

/-- **Regularized zero-error vanishing for commuting \(S(K)^\perp\) (all dimensions).**
If \(K\) is a trace-preserving finite Kraus family on \(M_D(\mathbb{C})\) whose Hermitian
matrices in \(S(K)^\perp\) pairwise commute, then \(S(K)^\perp\) is simultaneously unitarily
diagonalizable and \(C_0(E_K) = 0\). This extends codimension-one vanishing to arbitrary
commuting orthogonal complements (of dimension up to \(D - 1\)). -/
theorem not_hasRegularizedZeroErrorCapacity_of_commute_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    (hcomm : ∀ Z₁ Z₂ : Mat, Z₁.IsHermitian → Z₂.IsHermitian →
      (∀ X ∈ confusabilitySpan K, (X * Z₁).trace = 0) →
      (∀ X ∈ confusabilitySpan K, (X * Z₂).trace = 0) →
      Z₁ * Z₂ = Z₂ * Z₁) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let F : Set Mat :=
    {H : Mat | H.IsHermitian ∧ ∀ X ∈ confusabilitySpan K, (X * H).trace = 0}
  obtain ⟨U, hU⟩ := exists_unitary_diag_of_commute_hermitian F (fun _ h ↦ h.1)
    (fun _ h1 _ h2 ↦ hcomm _ _ h1.1 h2.1 h1.2 h2.2)
  refine not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan
    K hTP (U := U) fun Z hZ a b hab ↦ ?_
  have hZh : ∀ X ∈ confusabilitySpan K, (X * Zᴴ).trace = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mp
      (conjTranspose_mem_orthogonal_confusabilitySpan K
        ((LinearMap.BilinForm.mem_orthogonal_iff).mpr hZ))
  let H₁ : Mat := Z + Zᴴ
  let H₂ : Mat := Complex.I • (Z - Zᴴ)
  have hH₁F : H₁ ∈ F := ⟨by simp [Matrix.IsHermitian, H₁, add_comm], fun X hX ↦ by
    simp [H₁, Matrix.mul_add, hZ X hX, hZh X hX]⟩
  have hH₂F : H₂ ∈ F := ⟨by
    simp [Matrix.IsHermitian, H₂, Complex.conj_I, neg_smul, ← smul_neg], fun X hX ↦ by
      simp [H₂, Matrix.mul_sub, hZ X hX, hZh X hX]⟩
  have hdecomp : Z = (1 / 2 : ℂ) • H₁ + (-(Complex.I / 2)) • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hdecomp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU H₁ hH₁F a b hab, hU H₂ hH₂F a b hab,
    mul_zero, add_zero]

/-- **Codimension-at-most-one regularized zero-error vanishing (all dimensions).**
If a trace-preserving Kraus family \(K\) on \(M_D(\mathbb{C})\) has confusability span of
dimension at least \(D^2 - 1\), then \(E_K\) has zero regularized zero-error classical capacity:
\(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_codim_le_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    (hdim : D ^ 2 - 1 ≤ Module.finrank ℂ (confusabilitySpan K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  have hW : Module.finrank ℂ W ≤ 1 := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    dsimp only [W]; omega
  obtain ⟨V, hV⟩ := finrank_le_one_iff.mp hW
  refine not_hasRegularizedZeroErrorCapacity_of_commute_orth_confusabilitySpan K hTP
    fun Z₁ Z₂ _ _ h₁ h₂ ↦ ?_
  obtain ⟨c₁, hc₁⟩ := hV ⟨Z₁, LinearMap.BilinForm.mem_orthogonal_iff.mpr h₁⟩
  obtain ⟨c₂, hc₂⟩ := hV ⟨Z₂, LinearMap.BilinForm.mem_orthogonal_iff.mpr h₂⟩
  have h₁ : c₁ • (V : Mat) = Z₁ := congrArg Subtype.val hc₁
  have h₂ : c₂ • (V : Mat) = Z₂ := congrArg Subtype.val hc₂
  rw [← h₁, ← h₂]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_comm c₁ c₂]

/-! ### Rectangular two-sided multiplication and rank-nullity -/

/-- Rectangular two-sided matrix multiplication \(C \mapsto A C B\) from
\(M_{q \times r}(\mathbb{C})\) to \(M_{p \times s}(\mathbb{C})\). -/
def rectTwoSidedMul {p q r s : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin q) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin s) ℂ where
  toFun C := A * C * B
  map_add' C₁ C₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c C := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- On square matrices, `(LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B)` coincides with
`rectTwoSidedMul A B`. -/
theorem mulLeft_comp_mulRight_eq_rectTwoSidedMul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    (LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B) = rectTwoSidedMul A B :=
  LinearMap.ext fun C ↦ by simp [rectTwoSidedMul, Matrix.mul_assoc]

private lemma finrank_range_rectTwoSidedMul {p q r s : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin s) ℂ) :
    Module.finrank ℂ (LinearMap.range (rectTwoSidedMul A B)) = A.rank * B.rank := by
  let e₁ : Matrix (Fin q) (Fin r) ℂ ≃ₗ[ℂ] (Fin q × Fin r → ℂ) :=
    { toFun := fun C x ↦ C x.1 x.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by funext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₂ : Matrix (Fin p) (Fin s) ℂ ≃ₗ[ℂ] (Fin p × Fin s → ℂ) :=
    { toFun := fun C x ↦ C x.1 x.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by funext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconj : e₂.toLinearMap.comp (rectTwoSidedMul A B) =
      (A ⊗ₖ Bᵀ).mulVecLin.comp e₁.toLinearMap := by
    apply LinearMap.ext; intro C; funext ⟨i, j⟩
    change (A * C * B) i j = ((A ⊗ₖ Bᵀ) *ᵥ fun x ↦ C x.1 x.2) (i, j)
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : Module.finrank ℂ (LinearMap.range (rectTwoSidedMul A B)) =
      Module.finrank ℂ (LinearMap.range (e₂.toLinearMap.comp (rectTwoSidedMul A B))) := by
    conv_rhs => rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  have h2 : LinearMap.range ((A ⊗ₖ Bᵀ).mulVecLin.comp e₁.toLinearMap) =
      LinearMap.range (A ⊗ₖ Bᵀ).mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e₁.surjective)
  rw [h1, hconj, h2, Matrix.finrank_range_mulVecLin, Matrix.rank_kronecker, Matrix.rank_transpose]

/-- **Exact rectangular rank-nullity identity.** For any subspace
\(S \subseteq M_m(\mathbb{C})\) with trace-orthogonal complement \(W = S^\perp\) and any
rectangular matrices \(X, Y \in M_{m \times n}(\mathbb{C})\), the two-sided multiplication
\(\Phi(A) = Y^\dagger A X\) and its trace-bilinear adjoint \(\Psi(C) = X C Y^\dagger\) satisfy
\(\dim_{\mathbb{C}} \Phi(S) + \dim_{\mathbb{C}}(W \cap \operatorname{ran}\Psi) =
\operatorname{rank}(X)\operatorname{rank}(Y)\). -/
theorem finrank_map_add_finrank_inf_range_rect_eq {m n : ℕ}
    (S : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ))
    (X Y : Matrix (Fin m) (Fin n) ℂ) :
    let Φ := rectTwoSidedMul Yᴴ X
    let Ψ := rectTwoSidedMul X Yᴴ
    let W : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ) :=
      (Matrix.traceBilinForm (Fin m)).orthogonal S
    Module.finrank ℂ (S.map Φ) +
        Module.finrank ℂ (W ⊓ LinearMap.range Ψ : Submodule ℂ _) =
      X.rank * Y.rank := by
  intro Φ Ψ W
  let Bform := Matrix.traceBilinForm (Fin m)
  have hNondeg : Bform.Nondegenerate := Matrix.traceBilinForm_nondegenerate
  have hRefl : Bform.IsRefl := traceBilinForm_isRefl
  have hadj : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin n) (Fin n) ℂ),
      (Ψ C * A).trace = (C * Φ A).trace := fun A C ↦ by
    change (X * C * Yᴴ * A).trace = (C * (Yᴴ * A * X)).trace
    calc (X * C * Yᴴ * A).trace
        = (X * (C * Yᴴ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (C * Yᴴ * A * X).trace := Matrix.trace_mul_comm _ _
      _ = (C * (Yᴴ * A * X)).trace := by simp only [Matrix.mul_assoc]
  have horth_rangeΨ : Bform.orthogonal (LinearMap.range Ψ) = LinearMap.ker Φ := by
    ext A; rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
    constructor
    · intro h
      refine (Matrix.trace_mul_right_eq_zero_iff (Φ A)).mp fun C ↦ ?_
      rw [Matrix.trace_mul_comm, ← hadj A C]; exact h (Ψ C) ⟨C, rfl⟩
    · rintro hA _ ⟨C, rfl⟩
      rw [Matrix.traceBilinForm_apply, hadj A C, hA, Matrix.mul_zero, Matrix.trace_zero]
  have horth_kerΦ : Bform.orthogonal (LinearMap.ker Φ) = LinearMap.range Ψ := by
    rw [← horth_rangeΨ, LinearMap.BilinForm.orthogonal_orthogonal hNondeg hRefl]
  have hW₂_eq : W ⊓ LinearMap.range Ψ = Bform.orthogonal (S ⊔ LinearMap.ker Φ) := by
    ext Z
    simp only [W, Bform, ← horth_kerΦ, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro ⟨h1, h2⟩ M hM
      obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Submodule.mem_sup.mp hM
      rw [map_add, LinearMap.add_apply, h1 M₁ hM₁, h2 M₂ hM₂, add_zero]
    · intro h
      exact ⟨fun M hM ↦ h M (Submodule.mem_sup_left hM),
        fun M hM ↦ h M (Submodule.mem_sup_right hM)⟩
  have h1 : Module.finrank ℂ (S.map Φ) +
      Module.finrank ℂ (S ⊓ LinearMap.ker Φ : Submodule ℂ _) = Module.finrank ℂ S := by
    have hr := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict S)
    have hrange : LinearMap.range (Φ.domRestrict S) = S.map Φ := by
      ext Z; simp [Submodule.mem_map]
    have hker : (LinearMap.ker (Φ.domRestrict S)).map S.subtype = S ⊓ LinearMap.ker Φ := by
      ext Z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨by rintro ⟨⟨z, hz⟩, h0, rfl⟩; exact ⟨hz, h0⟩,
        fun ⟨hz, h0⟩ ↦ ⟨⟨Z, hz⟩, h0, rfl⟩⟩
    rw [hrange, ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (Φ.domRestrict S)),
      hker] at hr
    exact hr
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker Φ)
  have h3 : Module.finrank ℂ (W ⊓ LinearMap.range Ψ : Submodule ℂ _) +
      Module.finrank ℂ (S ⊔ LinearMap.ker Φ : Submodule ℂ _) =
      Module.finrank ℂ (Matrix (Fin m) (Fin m) ℂ) := by
    have ho := LinearMap.BilinForm.finrank_orthogonal hNondeg (S ⊔ LinearMap.ker Φ)
    have hle := Submodule.finrank_le (S ⊔ LinearMap.ker Φ)
    rw [hW₂_eq]; omega
  have h4 := LinearMap.finrank_range_add_finrank_ker Φ
  have hΦ_rank : Module.finrank ℂ (LinearMap.range Φ) = X.rank * Y.rank := by
    rw [finrank_range_rectTwoSidedMul Yᴴ X, Matrix.rank_conjTranspose, mul_comm]
  omega

/-! ### Two-shot zero-error vanishing up to codimension seven -/

/-- Exact rank-sum identity for a subspace \(S \subseteq M_D(\mathbb{C})\) and two-sided
multiplication \(\Phi(A) = Y^\dagger A X\) with trace adjoint \(\Psi(C) = X C Y^\dagger\):
\(\dim_{\mathbb{C}}(\Phi(S)) + \dim_{\mathbb{C}}(S^\perp \cap \operatorname{ran} \Psi) =
\operatorname{rank}(X)\operatorname{rank}(Y)\). -/
lemma finrank_map_add_finrank_inf_range_eq (S : Submodule ℂ Mat) (X Y : Mat) :
    let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
    let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
    let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
    Module.finrank ℂ (S.map Φ) + Module.finrank ℂ (W ⊓ LinearMap.range Ψ : Submodule ℂ Mat) =
      X.rank * Y.rank := by
  intro Φ Ψ W
  change Module.finrank ℂ (S.map ((LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X))) +
      Module.finrank ℂ (W ⊓ LinearMap.range ((LinearMap.mulLeft ℂ X).comp
        (LinearMap.mulRight ℂ Yᴴ)) : Submodule ℂ Mat) = X.rank * Y.rank
  rw [mulLeft_comp_mulRight_eq_rectTwoSidedMul, mulLeft_comp_mulRight_eq_rectTwoSidedMul]
  exact finrank_map_add_finrank_inf_range_rect_eq S X Y

end Kraus

end
