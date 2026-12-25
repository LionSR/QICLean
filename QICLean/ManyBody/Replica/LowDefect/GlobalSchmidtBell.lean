/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.Bell.ReplicaPrevector
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectProjection
public import QICLean.Analysis.OperatorMean.FiniteTree
public import QICLean.Analysis.Real.LogRankRounding
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectMass
public import QICLean.ManyBody.Replica.Metric.Metric
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.Spectral.Filter.PositiveReplacement
import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean
import QICLean.ManyBody.Replica.LowDefect.PrevectorLabels

/-!
# A common Schmidt--Bell label sequence in physical-site coordinates

The main result is `ManyBody.exists_global_schmidtBellPrevector`. An actual
spectral restriction of a reduced density chooses the labels. The initial
vector is constructed from the original physical eigenvector and the uniform
auxiliary pair. Configuration reindexing preserves its exact energy, symmetry
and the two literal auxiliary projection equations.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`05-replicas.tex`, lines 46–80 (the symmetric-group labels and their
projectors), and `07-comparators.tex`, `comparator:prevector` and
`comparator:high-label`, lines 130–147 and 240–281, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

noncomputable section
open Matrix TensorPower PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

open Classical in
/-- A unit exact eigenvector and an actual selected spectral set determine
one Schmidt--Bell label sequence and the corresponding initial vector in
canonical physical-site coordinates. The selected typical vector chooses
labels; its energy is not asserted.
Source: area-law manuscript, `07-comparators.tex`, `comparator:prevector`
and `comparator:high-label`, lines 130–147 and 240–281; `08-scanner.tex`,
lines 50–59, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The two auxiliary operators are their literal coordinate transports,
before identification with singleton site-label projectors. -/
theorem exists_global_schmidtBellPrevector
    {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (Ω : EuclideanSpace ℂ (ι → Fin q)) (E₀ : ℝ)
    (hΩ : ‖Ω‖ = 1) (hE : H *ᵥ Ω.ofLp = (E₀ : ℂ) • Ω.ofLp)
    (X : Finset ι) (E : Finset (ManyBody.RegionConfig (fun _ : ι => Fin q) X)) :
    let β := fun _ : ι => Fin q
    let split := ManyBody.cutEquiv β X
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split Ω
    0 < Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E →
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x =>
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
      (∀ k : ℕ, 0 < k →
        let d := E.card
        let eₖ := TensorPower.globalReplicaCopiesEquiv β (Fin d) (Fin d) k
        let ξ := WithLp.toLp 2
          (TensorPower.replicaPrevector Ω d k (ell k) ∘ eₖ)
        let L := PermutationRepresentation.labelProj
          (TensorPower.copyPerm (Fin d) k) (ell k)
        let I := (1 : Matrix (Fin k → ι → Fin q) (Fin k → ι → Fin q) ℂ)
        let Pe := PermutationRepresentation.symProj
          (TensorPower.copyPerm
            ((v : Option (Option ι)) →
              TensorPower.addedSiteSpace (TensorPower.addedSiteSpace β (Fin d))
                (Fin d) v) k)
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 ∧
          (((((k : ℝ)⁻¹ • Matrix.replicaHamiltonian H k) ⊗ₖ
            (1 : Matrix ((Fin k → Fin d) × (Fin k → Fin d))
              ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)).submatrix eₖ eₖ) *ᵥ ξ =
            (E₀ : ℂ) • ξ.ofLp) ∧
          Pe *ᵥ ξ = ξ.ofLp ∧
          ((I ⊗ₖ (L ⊗ₖ (1 : Matrix (Fin k → Fin d)
            (Fin k → Fin d) ℂ))).submatrix eₖ eₖ) *ᵥ ξ = ξ.ofLp ∧
          ((I ⊗ₖ ((1 : Matrix (Fin k → Fin d)
            (Fin k → Fin d) ℂ) ⊗ₖ L)).submatrix eₖ eₖ) *ᵥ ξ = ξ.ofLp) ∧
      (∀ᶠ k : ℕ in Filter.atTop,
        (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
          ‖WithLp.toLp 2
            (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
              (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
              PermutationRepresentation.labelProj
                (TensorPower.copyPerm (Fin E.card) k) (ell k)) *ᵥ
              (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                (Fin k → Fin E.card) => ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) *
          vonNeumannEntropy
            (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
            (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian)
        (fun k : ℕ => (k : ℝ)) := by
  classical
  intro β split ΩX hz ψ
  have hz' : 0 < (regionState_posSemidef X Ω).isHermitian.spectralRestrictionMass E := by
    convert hz using 2
    exact regionState_eq_partialTraceRight_cutVector X Ω
  have h := NormComparison.exists_prevector_labels (fun _ : ι ↦ Fin q) H Ω E₀ hΩ hE X E hz'
  exact h.imp fun ell h ↦ ⟨fun k hk ↦
    let ⟨hbridgeC, hbridgeR⟩ := labelProj_globalReplicaCopiesEquiv_auxiliary
      (fun _ : ι ↦ Fin q) (Fin E.card) (Fin E.card) k (ell k) (ell k)
    ⟨(h.1 k hk).1, (h.1 k hk).2.1, (h.1 k hk).2.2.2.1, (h.1 k hk).2.2.1,
      hbridgeC ▸ (h.1 k hk).2.2.2.2.1, hbridgeR ▸ (h.1 k hk).2.2.2.2.2⟩, h.2⟩

end ManyBody

end
