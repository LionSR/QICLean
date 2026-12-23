/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.Spectral.Eigenvalue.KyFanNorm
public import QICLean.Entropy.VonNeumann.Entropy
public import QICLean.Entropy.VonNeumann.Bipartite
public import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace
public import QICLean.Entropy.StrongSubadditivity.Basic
public import QICLean.ManyBody.Sites.RegionMatrix

/-!
# Mixed-state regional entropy, mutual information, and viable spectral tails

For any density matrix `ρ` supported on a subspace `G` across a finite bipartition `α ≃ σ × β`,
spectral decomposition writes `ρ` as a convex combination of pure states in `G`. Every `δ`-viable
regional subspace `S ⊆ ℂ^σ` of dimension at most `R` therefore captures at least `1 - δ` of the
reduced trace mass `tr(P_S ρ_σ)`, whence Ky Fan's principle bounds the leading `R`-eigenvalue sum
below by `1 - δ` and the spectral tail beyond `R` above by `δ`.

For mixed states on finite systems of sites, this file also records the complement partial-trace
identification, regional subadditivity across disjoint unions, and the identification of the cut
bipartition mutual information with the matrix mutual information.

## Main results

* `Submodule.starProjectionMatrix_prodExt`: the orthogonal projection matrix onto the coordinate
  extension `S ⊗ ℂ^β` is `P_S ⊗ 1_β`.
* `Submodule.mixed_cut_spectral_probability`: mixed-state Ky Fan lower bound and spectral-tail
  upper bound from a viable regional subspace.
* `ManyBody.regionMatrix_compl_eq_partialTraceLeft`: the regional reduction on `Aᶜ` is the
  reindexed left partial trace of the cut along `A`.
* `ManyBody.regionMatrix_vonNeumannEntropy_congr_region`: equal regions have equal mixed-state
  regional von Neumann entropy.
* `ManyBody.regionMatrix_vonNeumannEntropy_union_le`: subadditivity `S(ρ_{R ∪ T}) ≤ S(ρ_R) +
  S(ρ_T)` for disjoint regions `R, T` and any density matrix `ρ`.
* `ManyBody.mutualInformation_cutEquiv_eq`: identification of the bipartite mutual information
  across `ManyBody.cutEquiv` with `S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ)`.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 3, Lemma 3.1, and Chapter 8,
  Section 8.2, Eq. (8.15).
* I. Arad, Z. Landau, U. Vazirani, and T. Vidick, arXiv:1602.08828v2, proof of Theorem
  `thm:al-dg`, lines 1080–1099, and Section 6.
-/

@[expose] public section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix Kronecker

namespace Submodule

/-- The orthogonal projection matrix onto the coordinate extension `S ⊗ ℂ^β ⊆ ℂ^{σ × β}` is the
Kronecker product `P_S ⊗ 1_β`. -/
theorem starProjectionMatrix_prodExt
    {σ β : Type*} [Fintype σ] [Fintype β] [DecidableEq σ] [DecidableEq β]
    (S : Submodule ℂ (EuclideanSpace ℂ σ)) :
    (prodExt S β).starProjectionMatrix = S.starProjectionMatrix ⊗ₖ (1 : Matrix β β ℂ) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_starProjectionMatrix]
  refine LinearMap.ext fun w ↦ ?_
  set u := Matrix.toEuclideanLin (S.starProjectionMatrix ⊗ₖ (1 : Matrix β β ℂ)) w
  have hslice (b : β) : (WithLp.toLp 2 fun a ↦ u (a, b) : EuclideanSpace ℂ σ) =
      S.starProjection (WithLp.toLp 2 fun a ↦ w (a, b)) := by
    ext a
    calc ((S.starProjectionMatrix ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ WithLp.ofLp w) (a, b)
        = (S.starProjectionMatrix *ᵥ (fun a' ↦ w (a', b))) a := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
      _ = (S.starProjection (WithLp.toLp 2 fun a' ↦ w (a', b))) a :=
          congrArg (fun x : EuclideanSpace ℂ σ ↦ x a) (LinearMap.congr_fun
            (toEuclideanLin_starProjectionMatrix S) (WithLp.toLp 2 fun a' ↦ w (a', b)))
  exact (prodExt S β).eq_starProjection_of_mem_of_inner_eq_zero
    (fun b ↦ by rw [hslice b]; exact S.starProjection_apply_mem _) fun z hz ↦ by
    rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    calc ∑ a : σ, ⟪(w - u) (a, b), z (a, b)⟫_ℂ
        = ⟪(WithLp.toLp 2 fun a ↦ w (a, b)) - S.starProjection (WithLp.toLp 2 fun a ↦ w (a, b)),
            (WithLp.toLp 2 fun a ↦ z (a, b) : EuclideanSpace ℂ σ)⟫_ℂ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [← congrArg (fun x : EuclideanSpace ℂ σ ↦ x a) (hslice b)]
      _ = 0 := S.starProjection_inner_eq_zero _ _ (hz b)

private theorem trace_mul_re_eq_sum_eigenbasis_inner
    {α : Type*} [Fintype α] [DecidableEq α] {ρ Q : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    (Q * ρ).trace.re = ∑ k : α,
      (⟪hρ.eigenvectorBasis k, Matrix.toEuclideanLin Q (hρ.eigenvectorBasis k)⟫_ℂ).re *
        hρ.eigenvalues k := by
  rw [hρ.trace_mul_re_eq_sum_eigenbasis Q]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply congrArg (fun z : ℂ ↦ z.re * hρ.eigenvalues k)
  rw [PiLp.inner_apply]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hρ.eigenvectorUnitary_apply,
    Finset.sum_mul, RCLike.inner_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- **Mixed-state viable-subspace Ky Fan and spectral-tail bound.**
For any density matrix `ρ` supported on `G`, every `δ`-viable regional subspace `S` of dimension
at most `R` captures at least `1 - δ` of the reduced trace mass, bounding the leading
`R`-eigenvalue sum below by `1 - δ` and the tail beyond `R` above by `δ`.

Supporting ALVV, arXiv:1602.08828v2, proof of Theorem `thm:al-dg`, lines 1080–1099, and
Wolf, Chapter 3, Lemma 3.1, and Chapter 8, Section 8.2, Eq. (8.15). -/
theorem mixed_cut_spectral_probability
    {α σ β : Type*} [Fintype α] [Fintype σ] [Fintype β]
    [DecidableEq α] [DecidableEq σ] [DecidableEq β]
    (c : α ≃ σ × β)
    (Tm : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] (EuclideanSpace ℂ σ ⊗[ℂ] EuclideanSpace ℂ β))
    (hTm : ∀ ψ, (euclideanTensorEquiv σ β).symm (Tm ψ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ c ψ)
    (G : Submodule ℂ (EuclideanSpace ℂ α))
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hsupp : LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G) :
    let ρσ := Matrix.partialTraceRight (ρ.submatrix c.symm c.symm)
    let hρσ : ρσ.PosSemidef := (hρ.submatrix c.symm).partialTraceRight
    let p := hρσ.isHermitian.eigenvalues₀
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      vonNeumannEntropy ρσ hρσ.isHermitian = Entropy.probabilityEntropy p ∧
      ∀ (δ : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ σ)) (R : ℕ),
        Module.finrank ℂ S ≤ R →
        IsViable δ S (G.map Tm.toLinearEquiv.toLinearMap) →
        1 - δ ≤ hρσ.isHermitian.kyFanNorm R ∧
        (∑ a ∈ Finset.univ.filter
          (fun a : Fin (Fintype.card σ) ↦ R ≤ a.val), p a) ≤ δ := by
  intro ρσ hρσ p
  have hρσ1 : ρσ.trace = 1 := by
    dsimp only [ρσ]
    rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv, hρ1]
  have hdesc (a : Fin (Fintype.card σ)) : hρσ.isHermitian.descEigenvalue a.val = p a := by
    simp only [Matrix.IsHermitian.descEigenvalue, dite_eq_left a.isLt, p]
  refine ⟨fun a ↦ by rw [← hdesc a]; exact hρσ.descEigenvalue_nonneg a.val, ?_,
    vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀ hρσ.isHermitian, ?_⟩
  · simp_rw [← hdesc]
    rw [Fin.sum_univ_eq_sum_range, hρσ.isHermitian.sum_descEigenvalue_card]
    exact posSemidef_trace_one_eigenvalues_sum_one hρσ hρσ1
  intro δ S R hSR hV
  let eCut : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (σ × β) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ c
  have hTmEq : Tm = eCut.trans (euclideanTensorEquiv σ β) := by
    ext ψ
    simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply] using
      congrArg (euclideanTensorEquiv σ β) (hTm ψ)
  have hClose : IsCloseTo δ (prodExt S β) (G.map eCut.toLinearEquiv.toLinearMap) :=
    (isCloseTo_prodExt_iff_isViable S _).mpr
      (by rwa [show (G.map eCut.toLinearEquiv.toLinearMap).map
        (euclideanTensorEquiv σ β).toLinearEquiv.toLinearMap =
        G.map Tm.toLinearEquiv.toLinearMap by ext z; simp [hTmEq]])
  let P : Matrix σ σ ℂ := S.starProjectionMatrix
  let Q : Matrix α α ℂ := (P ⊗ₖ (1 : Matrix β β ℂ)).submatrix c c
  have htraceEq : (P * ρσ).trace = (Q * ρ).trace := by
    rw [Matrix.trace_mul_comm P ρσ]
    dsimp only [ρσ]
    rw [Matrix.trace_partialTraceRight_mul]
    rw [← (show Q.submatrix c.symm c.symm = P ⊗ₖ (1 : Matrix β β ℂ) by simp [Q]),
      Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv, Matrix.trace_mul_comm]
  have hinnerRe (v : EuclideanSpace ℂ α) :
      (⟪v, Matrix.toEuclideanLin Q v⟫_ℂ).re =
        ‖(prodExt S β).starProjection (eCut v)‖ ^ 2 := by
    have hQapply : eCut (Matrix.toEuclideanLin Q v) = (prodExt S β).starProjection (eCut v) := by
      have hprod : Matrix.toEuclideanLin (P ⊗ₖ (1 : Matrix β β ℂ)) (eCut v) =
          (prodExt S β).starProjection (eCut v) := by
        rw [← starProjectionMatrix_prodExt S, toEuclideanLin_starProjectionMatrix]
        rfl
      rw [← hprod]
      ext ⟨a, b⟩
      change (Q *ᵥ WithLp.ofLp v) (c.symm (a, b)) =
        ((P ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ WithLp.ofLp (eCut v)) (a, b)
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
      exact (Equiv.sum_comp c.symm fun x ↦ (P ⊗ₖ (1 : Matrix β β ℂ)) (a, b) (c x) * v x).symm.trans
        (Finset.sum_congr rfl fun x _ ↦ by simp [eCut])
    rw [← eCut.inner_map_map, hQapply, ← Complex.conj_re, inner_conj_symm]
    simpa only [RCLike.re_to_complex, norm_coe, starProjection_apply] using
      (prodExt S β).re_inner_starProjection_eq_normSq (eCut v)
  have htraceLower : 1 - δ ≤ (P * ρσ).trace.re := by
    rw [htraceEq, trace_mul_re_eq_sum_eigenbasis_inner hρ.isHermitian]
    calc 1 - δ = ∑ k : α, (1 - δ) * hρ.isHermitian.eigenvalues k := by
          rw [← Finset.mul_sum, posSemidef_trace_one_eigenvalues_sum_one hρ hρ1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
        rw [hinnerRe]
        by_cases hk0 : hρ.isHermitian.eigenvalues k = 0
        · simp [hk0]
        · have hvG : hρ.isHermitian.eigenvectorBasis k ∈ G := by
            have heig : Matrix.toEuclideanLin ρ (hρ.isHermitian.eigenvectorBasis k) =
                (hρ.isHermitian.eigenvalues k : ℂ) • hρ.isHermitian.eigenvectorBasis k := by
              ext i
              simpa [Matrix.toLpLin_apply, Complex.real_smul] using
                congrFun (hρ.isHermitian.mulVec_eigenvectorBasis k) i
            simpa only [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hk0 :
              (hρ.isHermitian.eigenvalues k : ℂ) ≠ 0), one_smul] using
              G.smul_mem ((hρ.isHermitian.eigenvalues k : ℂ)⁻¹)
                (hsupp ⟨hρ.isHermitian.eigenvectorBasis k, heig⟩)
          have hproj := isCloseTo_iff.mp hClose
            (eCut (hρ.isHermitian.eigenvectorBasis k)) ⟨_, hvG, rfl⟩
          rw [eCut.norm_map, hρ.isHermitian.eigenvectorBasis.orthonormal.1 k, one_pow,
            mul_one] at hproj
          exact mul_le_mul_of_nonneg_right hproj (hρ.eigenvalues_nonneg k)
  have hmass : 1 - δ ≤ hρσ.isHermitian.kyFanNorm R := htraceLower.trans (by
    by_cases hlt : Module.finrank ℂ S < Fintype.card σ
    · have hPstar := S.isStarProjection_starProjectionMatrix
      have hPtr : P.trace.re = (Module.finrank ℂ S : ℝ) := by
        simp [P, trace_starProjectionMatrix]
      exact (hρσ.isHermitian.trace_mul_re_le_kyFanNorm hlt hPstar.isSelfAdjoint
        hPstar.isIdempotentElem.eq hPtr).trans (hρσ.kyFanNorm_mono hSR)
    · have hcardLe : Fintype.card σ ≤ Module.finrank ℂ S := le_of_not_gt hlt
      have hStop : S = ⊤ := eq_top_of_finrank_eq (le_antisymm
        (by simpa [finrank_euclideanSpace] using finrank_le S)
        (by simpa [finrank_euclideanSpace] using hcardLe))
      have hP1 : P = 1 := Matrix.toEuclideanLin.injective (by
        rw [toEuclideanLin_starProjectionMatrix, hStop, starProjection_top, Matrix.toLpLin_one]
        rfl)
      rw [hP1, Matrix.one_mul,
        hρσ.isHermitian.kyFanNorm_eq_trace_re_of_card_le (hcardLe.trans hSR)])
  refine ⟨hmass, ?_⟩
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card σ) ↦ R ≤ a.val),
    hρσ.isHermitian.eigenvalues₀ a) ≤ δ
  rw [hρσ.isHermitian.sum_eigenvalues₀_filter_le, hρσ1]
  simpa only [Complex.one_re] using (sub_le_comm.mp hmass)

end Submodule

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (β : V → Type*) [∀ v, Fintype (β v)]

/-- Reducing a matrix on `V` to the complement `Aᶜ` is the left partial trace in the cut along `A`,
reindexed from complement configurations of `A` to region configurations of `Aᶜ`. -/
theorem regionMatrix_compl_eq_partialTraceLeft
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ) (A : Finset V) :
    regionMatrix ρ Aᶜ =
      (Matrix.partialTraceLeft (ρ.submatrix (cutEquiv β A).symm (cutEquiv β A).symm)).reindex
        (complementEquiv β A) (complementEquiv β A) := by
  let f := (complementEquiv β Aᶜ).trans (configurationCongr β (compl_compl A))
  have hcut (x : RegionConfig β Aᶜ) (c : ComplConfig β Aᶜ) :
      (cutEquiv β Aᶜ).symm (x, c) =
        (cutEquiv β A).symm (f c, (complementEquiv β A).symm x) := by
    funext v
    by_cases hv : v ∈ A
    · rw [cutEquiv_symm_apply_not_mem _ _ (Finset.notMem_compl.mpr hv),
        cutEquiv_symm_apply_mem _ _ hv]
      simp [f, configurationCongr_apply, complementEquiv]
    · rw [cutEquiv_symm_apply_mem _ _ (Finset.mem_compl.mpr hv),
        cutEquiv_symm_apply_not_mem _ _ hv]
      rfl
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, regionMatrix_apply,
    Matrix.partialTraceLeft_apply, hcut]
  exact f.sum_comp fun c ↦
    ρ ((cutEquiv β A).symm (c, _)) ((cutEquiv β A).symm (c, _))

variable [∀ v, DecidableEq (β v)]

/-- Equal regions have equal mixed-state regional von Neumann entropy. -/
theorem regionMatrix_vonNeumannEntropy_congr_region
    {ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ} (hρ : ρ.IsHermitian)
    {R T : Finset V} (h : R = T) :
    vonNeumannEntropy (regionMatrix ρ R)
        (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv β R).symm)) =
      vonNeumannEntropy (regionMatrix ρ T)
        (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv β T).symm)) := by
  subst h
  rfl

/-- **Mixed-state regional subadditivity.**
For any density matrix `ρ` and any two disjoint regions `R, T`,
`S(ρ_{R ∪ T}) ≤ S(ρ_R) + S(ρ_T)`.

Derived from `Entropy.subadditivity` via the disjoint-union product identification
`regionUnionEquiv`; supports ALVV, arXiv:1602.08828v2, Section 6. -/
theorem regionMatrix_vonNeumannEntropy_union_le
    {ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (R T : Finset V) (hRT : Disjoint R T) :
    vonNeumannEntropy (regionMatrix ρ (R ∪ T))
        (regionMatrix_posSemidef β hρ (R ∪ T)).isHermitian ≤
      vonNeumannEntropy (regionMatrix ρ R)
          (regionMatrix_posSemidef β hρ R).isHermitian +
        vonNeumannEntropy (regionMatrix ρ T)
          (regionMatrix_posSemidef β hρ T).isHermitian := by
  let e := (regionUnionEquiv (β := β) hRT).symm
  have hsub := Entropy.subadditivity _ ((regionMatrix_posSemidef β hρ (R ∪ T)).submatrix e)
    (by rw [Matrix.trace_submatrix_equiv, trace_regionMatrix, hρ1])
  rw [vonNeumannEntropy_congr (partialTraceRight_regionMatrix_union β ρ R T hRT) _
      (regionMatrix_posSemidef β hρ R).isHermitian,
    vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union β ρ R T hRT) _
      (regionMatrix_posSemidef β hρ T).isHermitian] at hsub
  rwa [vonNeumannEntropy_submatrix_equiv e _
    (regionMatrix_posSemidef β hρ (R ∪ T)).isHermitian] at hsub

/-- **Cut-bipartition mutual information identity.**
For any Hermitian matrix `ρ` and any region `A`, the bipartite quantum mutual information of `ρ`
reindexed across `(A, Aᶜ)` equals `S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ)`.

Source: Wolf, *Quantum Channels & Operations*, Chapters 1 and 8 (matching
`Entropy.mutualInformation_submatrix_prod_equiv`). -/
theorem mutualInformation_cutEquiv_eq
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ) (hρ : ρ.IsHermitian) (A : Finset V) :
    let eA := (Fintype.equivFin (RegionConfig β A)).symm
    let eB := (Fintype.equivFin (ComplConfig β A)).symm
    let e := (eA.prodCongr eB).trans (cutEquiv β A).symm
    _root_.mutualInformation (ρ.submatrix e e) (hρ.submatrix e) =
      vonNeumannEntropy (regionMatrix ρ A)
          (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv β A).symm)) +
        vonNeumannEntropy (regionMatrix ρ Aᶜ)
          (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv β Aᶜ).symm)) -
        vonNeumannEntropy ρ hρ := by
  intro eA eB e
  let ω := ρ.submatrix (cutEquiv β A).symm (cutEquiv β A).symm
  have hω : ω.IsHermitian := hρ.submatrix (cutEquiv β A).symm
  have hmi := Entropy.mutualInformation_submatrix_prod_equiv eA eB ω hω
  rw [vonNeumannEntropy_submatrix_equiv (cutEquiv β A).symm ρ hρ] at hmi
  have hcomplMat := regionMatrix_compl_eq_partialTraceLeft β ρ A
  rwa [← (vonNeumannEntropy_congr (hcomplMat.trans (Matrix.reindex_apply _ _ _)) _
      ((Matrix.isHermitian_submatrix_equiv _).mpr
        (Matrix.partialTraceLeft_isHermitian hω))).trans
      (vonNeumannEntropy_submatrix_equiv _ _ _)] at hmi

end ManyBody
