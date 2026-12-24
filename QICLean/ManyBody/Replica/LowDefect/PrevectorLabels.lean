/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectProjection
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectMass
public import QICLean.ManyBody.Entropy.RegionEntropy
public import QICLean.Entropy.Typical.PureCompression
public import QICLean.ManyBody.Replica.Bell.PrevectorRoughUpper

/-!
# The vector `pre_k` and its auxiliary labels

The vector `pre_k = π_R^{λ_k}(Ω ⊗ Bell_{CR})^{⊗k}` of the norm comparisons, in the
configuration coordinates of `k` copies of a finite product system with two auxiliary sites,
and the one sequence of labels which serves every estimate on it.

* `ManyBody.NormComparison.prevector`: the vector `pre_k`.
* `ManyBody.NormComparison.exists_prevector_labels`: the common labels.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
`07-comparators.tex`, lines 87–140, revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. The proofs are written from the
manuscript; no Lean declaration of the accompanying development is reused.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix TensorPower PermutationRepresentation
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
  symmDiff
namespace ManyBody.NormComparison

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (β : ι → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

/-- The one-copy sites `V = phys ⊗ C ⊗ R`: the label `some none` is the auxiliary system
`C`, the label `none` is `R`, and both have dimension `d`
(`07-comparators.tex`, lines 87–95). -/
abbrev siteSpace (d : ℕ) : Option (Option ι) → Type :=
  addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)

/-- The vector `pre_k = π_R^{λ_k}(Ω ⊗ Bell_{CR})^{⊗k}` of `comparator:prevector`, with
`Bell_{CR} = d^{-1/2} ∑_i |i⟩_C|i⟩_R` and the Schur-label projection on the `R` copies
(`07-comparators.tex`, lines 87–90 and 133–140), in the configuration coordinates of
`k` copies of `V`. -/
def prevector (Ω : EuclideanSpace ℂ ((v : ι) → β v)) (d : ℕ)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (k : ℕ) :
    EuclideanSpace ℂ (TensorPower.Config k (siteSpace β d)) :=
  WithLp.toLp 2 (replicaPrevector Ω d k (ell k) ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k)

open Classical in
/-- The common auxiliary labels of `comparator:prevector` (`07-comparators.tex`,
lines 130–142 and 240–281) for a finite product system: one label sequence, selected by
the normalized typical Schmidt vector, for which every `pre_k` with `k > 0` is nonzero,
symmetric and of norm at most one, has physical mean energy exactly `E₀`, and carries the
label `λ_k` on both auxiliary systems. The selected labels retain an inverse-polynomial
mass and the logarithmic dimension `k S' + o(k)`. -/
theorem exists_prevector_labels
    (H : Matrix ((v : ι) → β v) ((v : ι) → β v) ℂ)
    (Ω : EuclideanSpace ℂ ((v : ι) → β v)) (E₀ : ℝ)
    (hΩ : ‖Ω‖ = 1) (hE : H *ᵥ Ω.ofLp = (E₀ : ℂ) • Ω.ofLp)
    (X : Finset ι) (E : Finset (ManyBody.RegionConfig β X))
    (hz : 0 < (ManyBody.regionState_posSemidef X Ω).isHermitian.spectralRestrictionMass
      E) :
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ω
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
      (∀ k : ℕ, 0 < k →
        let ξ := prevector β Ω E.card ell k
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 ∧
          symProj (copyPerm ((o : Option (Option ι)) → siteSpace β E.card o) k) *ᵥ ξ = ξ ∧
          globalReplicaMeanHamiltonian β (Fin E.card) (Fin E.card) H k *ᵥ ξ =
            (E₀ : ℂ) • ξ.ofLp ∧
          labelProj (subsystemPerm k (siteSpace β E.card) {some none}) (ell k) *ᵥ ξ = ξ ∧
          labelProj (subsystemPerm k (siteSpace β E.card) {none}) (ell k) *ᵥ ξ = ξ) ∧
      (∀ᶠ k : ℕ in atTop,
        (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
          ‖WithLp.toLp 2
            (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
              (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
              labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
              (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                (Fin k → Fin E.card) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
      Asymptotics.IsLittleO atTop
        (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) *
          vonNeumannEntropy (partialTraceLeft (vecMulVec ψ (star ψ)))
            (posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian)
        (fun k : ℕ ↦ (k : ℝ)) := by
  intro ΩX ψ
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((Equiv.prodComm E (ManyBody.ComplConfig β X)).trans
        ((Equiv.refl (ManyBody.ComplConfig β X)).prodCongr
          (Finset.equivFin E)))).norm_map
      (compressedTypicalPureState ΩX E)).trans
      (norm_compressedTypicalPureState ΩX E hz)
  obtain ⟨ell, hpre, hmass, hdim⟩ :=
    exists_label_sequence_replicaPrevector Ω hΩ ψ hψ H E₀ hE
  refine ⟨ell, fun k hk ↦ ?_, hmass, hdim⟩
  intro ξ
  let d := E.card
  let eₖ := globalReplicaCopiesEquiv β (Fin d) (Fin d) k
  let u := replicaPrevector Ω d k (ell k)
  obtain ⟨hne, hnorm, henergy, hC, hR, hsym⟩ := hpre k hk
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eₖ.symm
  have hξ : ξ = U (WithLp.toLp 2 u) := rfl
  have hξne : ξ ≠ 0 := fun h ↦ hne
    (U.injective (((hξ.symm.trans h).trans U.map_zero.symm)))
  have hξnorm : ‖ξ‖ ≤ 1 :=
    (congrArg norm hξ).trans_le ((U.norm_map (WithLp.toLp 2 u)).trans_le hnorm)
  have htransport
      (K : Matrix ((Fin k → (v : ι) → β v) × ((Fin k → Fin d) × (Fin k → Fin d)))
        ((Fin k → (v : ι) → β v) × ((Fin k → Fin d) × (Fin k → Fin d))) ℂ)
      (c : ℂ) (hu : K *ᵥ u = c • u) :
      K.submatrix eₖ eₖ *ᵥ ξ = c • ξ.ofLp := by
    exact congrArg
      (fun v : EuclideanSpace ℂ (TensorPower.Config k (siteSpace β d)) ↦ v.ofLp)
      ((toEuclideanLin_reindex_piLpCongrLeft eₖ.symm K
        (WithLp.toLp 2 u)).trans
        ((congrArg U (show toEuclideanLin K (WithLp.toLp 2 u) =
            c • WithLp.toLp 2 u from WithLp.ofLp_injective 2 hu)).trans
          (U.map_smul c (WithLp.toLp 2 u))))
  have hjoint : symProj (replicaJointCopyPerm ((v : ι) → β v) (Fin d) (Fin d) k) *ᵥ u = u :=
    symProj_mulVec_of_mem _ fun σ ↦ by
      rw [permOp_replicaJointCopyPerm]
      exact hsym σ
  obtain ⟨hbridgeC, hbridgeR⟩ :=
    labelProj_globalReplicaCopiesEquiv_auxiliary β (Fin d) (Fin d) k (ell k) (ell k)
  refine ⟨hξne, hξnorm, ?_, htransport _ (E₀ : ℂ) henergy, ?_, ?_⟩
  · rw [← symProj_replicaJointCopyPerm_submatrix_globalReplicaCopiesEquiv
      β (Fin d) (Fin d) k]
    simpa only [one_smul] using
      htransport (symProj (replicaJointCopyPerm ((v : ι) → β v) (Fin d) (Fin d) k)) 1
        (by simpa only [one_smul] using hjoint)
  · rw [← hbridgeC]
    simpa only [one_smul] using htransport _ 1 (by simpa only [one_smul] using hC)
  · rw [← hbridgeR]
    simpa only [one_smul] using htransport _ 1 (by simpa only [one_smul] using hR)

end ManyBody.NormComparison
