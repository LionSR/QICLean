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
public import QICLean.ManyBody.Hamiltonian.Constraint.CrossingBudget
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectMass
public import QICLean.ManyBody.Replica.Metric.Metric
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.Spectral.Filter.PositiveReplacement
import QICLean.ManyBody.Replica.LowDefect.RegionalRoughLowerNorm
import QICLean.Representation.Bell.LabelDimensionRemainder
import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean
import QICLean.ManyBody.Replica.Bell.PrevectorRoughUpper
import QICLean.ManyBody.Hamiltonian.Constraint.FiniteSetTruncationGap
import QICLean.ManyBody.Replica.CompressedSite.CompressedTypicalLabelMass

/-!
# The rough lower comparison for one selected Schmidt--Bell sequence

The original physical eigenvector and one positive-mass spectral restriction
choose a single common auxiliary label sequence. The same sequence retains
the mass in the selected label and its dimension asymptotic and supplies the
initial vector for every band product below. The lower comparison uses the original
Hamiltonian and the normalized inverse-power vector of that same product.

At each fixed band count the logarithmic remainder is independent of the
symmetric coordinates, regions and mean tree. Its convergence follows from
the dimension asymptotic of the same labels. Neither the comparison value
nor its energy defect is required to converge.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
07-comparators.tex, comparator:prevector, comparator:high-label and
comparator:rough-lower, lines 130--169, 240--281 and 585--651;
08-scanner.tex, scanner:bootstrap-comparison, lines 755--769, revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a.

The configurations of the physical sites and both auxiliary sites are retained.
Identification with the regions and geometric mean at a scan point is a
separate application.

It also contains the following results.

* `ManyBody.exists_global_schmidtBellPrevector`: a common Schmidt--Bell label sequence in
  physical-site coordinates.
* `ManyBody.eventually_suppliedGlobalSchmidtBellPrevector_rough_upper`: the rough upper
  comparison for supplied physical labels.
-/

@[expose] public section

section GlobalSchmidtBellPrevector

/-!
## A common Schmidt--Bell label sequence in physical-site coordinates

An actual spectral restriction of a reduced density chooses the labels. The
initial vector is constructed from the original physical eigenvector and the
uniform auxiliary pair. Configuration reindexing preserves its exact energy,
symmetry and the two literal auxiliary projection equations.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`05-replicas.tex`, lines 46–80 (the symmetric-group labels and their
projectors), and `07-comparators.tex`, `comparator:prevector` and
`comparator:high-label`, lines 130–147 and 240–281, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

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
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((Equiv.prodComm E (ManyBody.ComplConfig β X)).trans
        ((Equiv.refl (ManyBody.ComplConfig β X)).prodCongr
          (Finset.equivFin E)))).norm_map
      (compressedTypicalPureState ΩX E)).trans
      (norm_compressedTypicalPureState ΩX E hz)
  obtain ⟨ell, hpre, hmass, hdim⟩ :=
    exists_label_sequence_replicaPrevector Ω hΩ ψ hψ H E₀ hE
  refine ⟨ell, ?_, hmass, hdim⟩
  intro k hk d eₖ ξ L I Pe
  let u := replicaPrevector Ω d k (ell k)
  obtain ⟨hne, hnorm, henergy, hC, hR, hsym⟩ := hpre k hk
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eₖ.symm
  have hξ : ξ = U (WithLp.toLp 2 u) := rfl
  have hξne : ξ ≠ 0 := fun h => hne
    (U.injective (((hξ.symm.trans h).trans U.map_zero.symm)))
  have hξnorm : ‖ξ‖ ≤ 1 :=
    (congrArg norm hξ).trans_le ((U.norm_map (WithLp.toLp 2 u)).trans_le hnorm)
  have htransport
      (K : Matrix ((Fin k → ι → Fin q) × ((Fin k → Fin d) × (Fin k → Fin d)))
        ((Fin k → ι → Fin q) × ((Fin k → Fin d) × (Fin k → Fin d))) ℂ)
      (c : ℂ) (hu : K *ᵥ u = c • u) :
      K.submatrix eₖ eₖ *ᵥ ξ = c • ξ.ofLp := by
    exact congrArg
      (fun v : EuclideanSpace ℂ
        (TensorPower.Config k (addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d))) => v.ofLp)
      ((toEuclideanLin_reindex_piLpCongrLeft eₖ.symm K
        (WithLp.toLp 2 u)).trans
        ((congrArg U (show toEuclideanLin K (WithLp.toLp 2 u) =
            c • WithLp.toLp 2 u from WithLp.ofLp_injective 2 hu)).trans
          (U.map_smul c (WithLp.toLp 2 u))))
  have hjoint : symProj (replicaJointCopyPerm (ι → Fin q) (Fin d) (Fin d) k) *ᵥ u = u :=
    symProj_mulVec_of_mem _ fun σ => by
      rw [permOp_replicaJointCopyPerm]
      exact hsym σ
  have hsite : Pe *ᵥ ξ = ξ.ofLp := by
    change symProj (copyPerm ((v : Option (Option ι)) →
      addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d) v) k) *ᵥ ξ = ξ.ofLp
    rw [← symProj_replicaJointCopyPerm_submatrix_globalReplicaCopiesEquiv
      β (Fin d) (Fin d) k]
    simpa only [one_smul] using
      htransport (symProj (replicaJointCopyPerm (ι → Fin q) (Fin d) (Fin d) k)) 1
        (by simpa only [one_smul] using hjoint)
  refine ⟨hξne, hξnorm,
    htransport _ (E₀ : ℂ) henergy, hsite, ?_, ?_⟩
  · simpa only [one_smul] using htransport
      ((1 : Matrix (Fin k → ι → Fin q) (Fin k → ι → Fin q) ℂ) ⊗ₖ
        (L ⊗ₖ (1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ))) 1
      (by simpa only [one_smul] using hC)
  · simpa only [one_smul] using htransport
      ((1 : Matrix (Fin k → ι → Fin q) (Fin k → ι → Fin q) ℂ) ⊗ₖ
        ((1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) ⊗ₖ L)) 1
      (by simpa only [one_smul] using hR)

end ManyBody

end

end GlobalSchmidtBellPrevector

section GlobalSchmidtBellRoughLower

noncomputable section
open Matrix TensorPower PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace ManyBody

open Classical in
/-- One selected label sequence gives the physical rough lower comparison
and a common vanishing remainder at every fixed band count. Positive selected
mass, rather than a separate cardinality or nonempty assumption, supplies the
auxiliary dimension. The selected vector determines the labels; its energy is
not asserted. All energy expressions use the original physical Hamiltonian
and the normalized inverse-power vector of the specified band product.
Source: 07-comparators.tex, comparator:prevector, comparator:high-label and
comparator:rough-lower, lines 130--169, 240--281 and 585--651;
08-scanner.tex, scanner:bootstrap-comparison, lines 755--769, adc7f124. -/
theorem exists_global_schmidtBellPrevector_rough_lower
    {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (Ω : EuclideanSpace ℂ (ι → Fin q)) (E₀ gap : ℝ)
    (hΩ : ‖Ω‖ = 1) (hE : H *ᵥ Ω.ofLp = (E₀ : ℂ) • Ω.ofLp)
    (hgap : (H - (E₀ : ℂ) • 1 -
      (gap : ℂ) • (1 - vecMulVec Ω.ofLp (star Ω.ofLp))).PosSemidef)
    (hgap_pos : 0 < gap)
    (X : Finset ι)
    (E : Finset (ManyBody.RegionConfig (fun _ : ι => Fin q) X)) :
    let β := fun _ : ι => Fin q
    let split := ManyBody.cutEquiv β X
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split Ω
    0 < Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E →
    let d := E.card
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x =>
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let S' := vonNeumannEntropy
      (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
      let ε : ℕ → ℝ := fun k => -2 * (Real.log (ell k).dim - (k : ℝ) * S')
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
      (∀ᶠ k : ℕ in atTop,
        (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
          ‖WithLp.toLp 2
            (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
              (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
              PermutationRepresentation.labelProj
                (TensorPower.copyPerm (Fin E.card) k) (ell k)) *ᵥ
              (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                (Fin k → Fin E.card) => ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
      Asymptotics.IsLittleO atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * S')
        (fun k : ℕ => (k : ℝ)) ∧
      (∀ k : ℕ,
        2 * (k : ℝ) * S' - ε k = Real.log (ell k).dim + Real.log (ell k).dim) ∧
      Tendsto (fun k : ℕ => ε k / (k : ℝ)) atTop (𝓝 0) ∧
      ∀ (K : ℕ), 8 ≤ K →
        ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
          let a := 4 / (K : ℝ)
          let t := 2 / (K : ℝ)
          let r : ℕ → ℝ := fun k =>
            Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε k
          let ρ : ℕ → ℝ := fun k =>
            ((K : ℝ) / 2 * (2 * |r k| + Cf * Real.log ((k : ℝ) + 2) +
              2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
          Tendsto ρ atTop (𝓝 0) ∧
          ∀ (k n : ℕ), 0 < k →
            ∀ (Z : Matrix (TensorPower.Config k ι₀) (Fin n) ℂ),
            Zᴴ * Z = 1 →
            Z * Zᴴ = symProj (copyPerm ((x : Option (Option ι)) → ι₀ x) k) →
            ∀ (J : Type) [Fintype J] [DecidableEq J]
              (Q Y : J → Fin K → Finset ι),
            (∀ j g, Disjoint (Q j g) (Y j g)) →
            (∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) →
            ∀ T : MeanTree J,
            let eₖ := globalReplicaCopiesEquiv β (Fin d) (Fin d) k
            let ξ := WithLp.toLp 2 (replicaPrevector Ω d k (ell k) ∘ eₖ)
            let W := replicaMetric ι₀ t k
            let L := fun j g => insert (some none) ((Q j g).image fun x => some (some x))
            let F := fun j g => insert none
              (((Q j g ∪ Y j g)ᶜ).image fun x => some (some x))
            let Bmid := fun j g => (Y j g).image fun x => some (some x)
            let A := fun j g =>
              ((W (L j g))⁻¹ * (W (F j g))⁻¹ * W (Bmid j g)) ^ 2
            let B := fun j g => Zᴴ * A j g * Z
            let M := (List.ofFn fun g => T.eval (B · g)).prod
            let w := toEuclideanLin (M ^ (-(1 / 4 : ℝ))) (toEuclideanLin Zᴴ ξ)
            let φ := (‖w‖⁻¹ : ℂ) • w
            let v := toEuclideanLin Z φ
            let δ := ((star v ⬝ᵥ
              (globalReplicaMeanHamiltonian β (Fin d) (Fin d) H k *ᵥ v)).re - E₀) / gap
            w ≠ 0 ∧ ‖v‖ = 1 ∧ 0 ≤ δ ∧
              ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                4 * S' - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                    3 * (δ / τ) * max 0 (2 * S') - ρ k ≤
                  -Real.log (‖w‖ ^ 2) / (k : ℝ) := by
  classical
  intro β split ΩX hz d ι₀ ψ S'
  obtain ⟨ell, hpre, hmass, hdim⟩ :=
    exists_global_schmidtBellPrevector H Ω E₀ hΩ hE X E hz
  have hcard : E.card ≠ 0 :=
    (Finset.nonempty_of_sum_ne_zero (s := E) hz.ne').card_ne_zero
  have : NeZero d := ⟨hcard⟩
  have : ∀ x : ι, Nonempty (β x) := fun _ => ⟨(0 : Fin q)⟩
  -- Recast the dimension asymptotic in terms of the selected entropy `S'`.
  have hdim' : Asymptotics.IsLittleO atTop
      (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * S')
      (fun k : ℕ => (k : ℝ)) := hdim
  refine ⟨ell, ?_⟩
  intro ε
  -- The scaled label error is sublinear: `ε k / k → 0`.
  have hratio : Tendsto (fun k : ℕ => ε k / (k : ℝ)) atTop (𝓝 0) := by
    have h2 := hdim'.tendsto_div_nhds_zero.const_mul (-2 : ℝ)
    rw [mul_zero] at h2
    refine h2.congr (fun k => ?_)
    change (-2 : ℝ) * ((Real.log (ell k).dim - (k : ℝ) * S') / (k : ℝ)) =
        (-2 * (Real.log (ell k).dim - (k : ℝ) * S')) / (k : ℝ)
    ring
  refine ⟨hpre, hmass, hdim', ?_, hratio, ?_⟩
  · -- The energy bookkeeping identity is pure algebra in the definition of `ε`.
    intro k
    change 2 * (k : ℝ) * S' - (-2 * (Real.log (ell k).dim - (k : ℝ) * S')) =
        Real.log (ell k).dim + Real.log (ell k).dim
    ring
  · -- The fixed-band rough lower comparison comes from the channel-generic
    -- estimate, with the two auxiliary labels identified in physical-copy
    -- coordinates and the remainder shown sublinear.
    intro K hK
    obtain ⟨c, Cf, hc, hCf, hbound⟩ :=
      exists_replicaMetric_symProj_bandProduct_rough_lower_norm_three β d K hK
    refine ⟨c, Cf, hc, hCf, ?_, ?_⟩
    · -- The explicit logarithmic remainder is sublinear since `ε k / k → 0`.
      refine (Matrix.MeanTree.tendsto_rough_lower_remainder_div_nat
        ((K : ℝ) / 2) (1 / 2) (2 / (K : ℝ)) c Cf hratio).congr (fun k => ?_)
      rw [show (2 : ℝ) * (2 / (K : ℝ)) * ε k = 4 / (K : ℝ) * ε k from by ring]
      ring
    · intro k n hk Z hZ hZZ J _ _ Q Y hdisj hnest T eₖ ξ W L F Bmid A B M w φ v δ
      obtain ⟨hξne, hξnorm, _henergy, hPe, hCeq, hReq⟩ := hpre k hk
      obtain ⟨hbridgeC, hbridgeR⟩ :=
        labelProj_globalReplicaCopiesEquiv_auxiliary β (Fin d) (Fin d) k (ell k) (ell k)
      have hCeq' : labelProj (subsystemPerm k ι₀ {some none}) (ell k) *ᵥ ξ = ξ :=
        (congrArg (fun M => M *ᵥ ξ) hbridgeC.symm).trans hCeq
      have hReq' : labelProj (subsystemPerm k ι₀ {none}) (ell k) *ᵥ ξ = ξ :=
        (congrArg (fun M => M *ᵥ ξ) hbridgeR.symm).trans hReq
      have hle : 2 * (k : ℝ) * S' - ε k ≤
          Real.log (ell k).dim + Real.log (ell k).dim :=
        le_of_eq (by
          change 2 * (k : ℝ) * S' - (-2 * (Real.log (ell k).dim - (k : ℝ) * S')) =
            Real.log (ell k).dim + Real.log (ell k).dim
          ring)
      exact hbound k n hk H Ω.ofLp E₀ gap hgap hΩ hgap_pos Z hZ hZZ
        J Q Y hdisj hnest T (ell k) S' (ε k) hle ξ hξne hξnorm hPe hCeq' hReq'

end ManyBody

end

end GlobalSchmidtBellRoughLower

section GlobalSchmidtBellRoughUpper

/-!
## The rough upper comparison for supplied physical labels

The label sequence and its selected auxiliary mass are supplied by the
physical prevector construction. At each fixed band count, the same labels
give the rough upper estimate with a vanishing logarithmic remainder.
The initial vector retains the original physical state, and the compressed
band product retains the supplied symmetric coordinates and mean tree.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, lines 130–169, 240–281 and 332–381;
`08-scanner.tex`, lines 755–769, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section
open Matrix TensorPower PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology symmDiff

namespace ManyBody

open Classical in
/-- The rough upper comparison for the original physical prevector and the
supplied common labels. The mass premise is the auxiliary-mass conclusion
of the global prevector construction. The remainder is uniform in the
symmetric coordinates, band regions, mean tree and entropy bounds.
Source: `07-comparators.tex`, `comparator:rough-upper`, lines 130–169,
240–281 and 332–381; `08-scanner.tex`, lines 755–769, adc7f124. -/
theorem eventually_suppliedGlobalSchmidtBellPrevector_rough_upper
    {q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Finite J]
    (Ω : EuclideanSpace ℂ (ι → Fin q)) (hΩ : ‖Ω‖ = 1)
    (X : Finset ι)
    (E : Finset (ManyBody.RegionConfig (fun _ : ι ↦ Fin q) X))
    (regions : List (Finset ι))
    (hnested : regions.Pairwise fun D D' ↦ D ⊆ D' ∨ D' ⊆ D)
    (hdisjoint : ∀ D ∈ regions, Disjoint X D)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    (K : ℕ) (hK : 8 ≤ K) :
    let β := fun _ : ι ↦ Fin q
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.cutEquiv β X) Ω
    let z := Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
    0 < z →
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin E.card) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
    let d := E.card
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (Real.bellOverlapRemainder E.card c K) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop,
        ∀ (n : ℕ) (Z : Matrix (TensorPower.Config k ι₀) (Fin n) ℂ),
        Zᴴ * Z = 1 →
        Z * Zᴴ = symProj (copyPerm ((o : Option (Option ι)) → ι₀ o) k) →
        ∀ (U Y : J → Fin K → Finset ι),
        (∀ j g, Disjoint (U j g) (Y j g)) →
        (∀ j j' g h, g < h → U j g ∪ Y j g ⊆ U j' h) →
        (∀ j g, Disjoint X (U j g ∪ Y j g)) →
        ∀ (T : MeanTree J) (Bsh Bexc : ℝ),
        (∀ D ∈ regions, ManyBody.regionEntropy Ω D ≤ Bsh) →
        (∀ j g (Q : Finset ι), Q = U j g ∨ Q = U j g ∪ Y j g →
          ∃ D ∈ regions, (D ⊆ Q ∨ Q ⊆ D) ∧
            1 + Real.log (Fintype.card (ManyBody.RegionConfig β (D ∆ Q))) ≤ Bexc) →
        let eₖ := globalReplicaCopiesEquiv β (Fin d) (Fin d) k
        let ξ := WithLp.toLp 2 (replicaPrevector Ω d k (ell k) ∘ eₖ)
        let W := replicaMetric ι₀ (2 / (K : ℝ)) k
        let L := fun j g ↦ insert (some none)
          ((X ∪ U j g).image fun x ↦ some (some x))
        let F := fun j g ↦ insert none
          (((X ∪ (U j g ∪ Y j g))ᶜ).image fun x ↦ some (some x))
        let Bmid := fun j g ↦ (Y j g).image fun x ↦ some (some x)
        let A := fun j g ↦ ((W (L j g))⁻¹ * (W (F j g))⁻¹ * W (Bmid j g)) ^ 2
        let M := (List.ofFn fun g ↦ T.eval (fun j ↦ Zᴴ * A j g * Z)).prod
        let w := toEuclideanLin (M ^ (-(1 / 4 : ℝ))) (toEuclideanLin Zᴴ ξ)
        0 < ‖w‖ ^ 2 ∧ -Real.log (‖w‖ ^ 2) / (k : ℝ) ≤
          2 * Real.log (d : ℝ) - Real.log z +
            4 * (Bsh / z + Bexc) + Real.bellOverlapRemainder d c K k := by
  classical
  intro β ΩX z hz ψ hmass
  have hzQ :
      0 < (ManyBody.regionState_posSemidef X Ω).isHermitian.spectralRestrictionMass E :=
    hz
  have hu :=
    ManyBody.eventually_suppliedReplicaPrevector_rough_upper
      (S := J) β Ω X E hΩ hzQ
  specialize hu regions
  specialize hu hnested hdisjoint ell (t := 2 / (K : ℝ))
    (div_pos zero_lt_two (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) hK)))
  obtain ⟨c, hc, hu⟩ := hu (hmass.mono fun k hk ↦ by
    simpa only [Nat.cast_pow, one_div,
      TensorPower.norm_sq_labelProj_compressedTypicalSite_prod β X k Ω E (ell k)] using! hk)
  refine ⟨c, hc, Real.tendsto_bellOverlapRemainder E.card c K,
    hu.mono fun k hk n Z hZ hZZ U Y hUY hnest hXY T Bsh Bexc hsh hmatch ↦ ?_⟩
  have hY : ∀ j g, Y j g \ X = Y j g := fun j g ↦
    Finset.sdiff_eq_self_of_disjoint
      ((hXY j g).mono_right Finset.subset_union_right).symm
  have hcoef : 8 * (1 / 4 : ℝ) * (2 / (K : ℝ)) * (K : ℝ) = 4 := by
    field_simp [ne_of_gt (show (0 : ℝ) < K from
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) hK))]
    norm_num
  simpa only [hY, hcoef] using!
    (hk n Z hZ hZZ K U Y hUY hnest hXY T Bsh Bexc hsh hmatch (1 / 4) (by norm_num))

end ManyBody

end

end GlobalSchmidtBellRoughUpper

section

noncomputable section

open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Filter QuantumCircuit

namespace ManyBody

open Classical in
/-- The finite-set truncation's exact ground vector determines one selected
Schmidt--Bell label sequence and its initial vector in the original site
coordinates. The energy equation belongs to the truncated Hamiltonian.
The spectral restriction is used only to choose the label sequence.
Source: area-law manuscript, `03-quasilocal.tex`, `prop:truncation`,
lines 405–433; `07-comparators.tex`, `comparator:prevector` and
`comparator:high-label`, lines 130–147 and 240–281; `08-scanner.tex`,
lines 50–59, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The two auxiliary projections are their literal transported operators;
identification with the site-label projectors is a separate result. -/
theorem exists_finiteSetTruncation_schmidtBellPrevector_of_gap
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {J Δ Kb μ C₀ : ℝ}
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hKb : 0 ≤ Kb) (hμ : 0 ≤ μ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
        (G : SimpleGraph ι) (X : κ → Finset ι) (a : κ → ι), (∀ k, a k ∈ X k) →
        ∀ (h : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ), (∀ k, (h k).IsHermitian) →
        (∀ k, h k ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (X k : Finset ι)) →
        (∀ k, ∀ x ∈ X k, ∀ z ∈ X k, G.edist x z ≤ R) →
        (∀ k, (X k).card ≤ vR) →
        (∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ X j), ‖h j‖ ≤ b₀) →
        (∀ x (d : ℕ),
          ((Finset.univ.filter fun y => G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg) →
        (∀ x (d : ℕ), ((ManyBody.graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2) →
        (∀ x, ((Finset.univ.filter fun i => a i = x).card : ℝ) ≤ μ) →
        (∀ k, ‖h k‖ ≤ J) →
        ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (ι → Fin q)), ‖Ω‖ = 1 →
        (∑ k, h k) *ᵥ WithLp.ofLp Ω = (E₀ : ℂ) • WithLp.ofLp Ω →
        ((∑ k, h k) - (E₀ : ℂ) • 1 -
          (Δ : ℂ) • (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
        ∀ n : ℝ, 2 ≤ n → ∀ S₀ : Finset ι, (S₀.card : ℝ) ≤ C₀ * n ^ 2 →
        let cs := SpectralFilter.positiveNormalization 1 (Δ / 2) J
        let g := Δ / cs
        let k := fun i =>
          SpectralFilter.positiveConstraint cs
            (SpectralFilter.centeredFilter 1 (Δ / 2) (∑ j, h j) Ω (h i))
        let r₀ := ⌈C₁ * Real.log n ^ 2⌉₊
        let ε := min (n ^ (-1000 : ℝ)) (g / 4)
        let Ht := ∑ i, truncatedConstraint q G S₀ r₀ (a i) (k i)
        (∀ i, truncatedConstraint q G S₀ r₀ (a i) (k i) ∈
          ManyBody.supportedOperators (fun _ ↦ Fin q)
              (designatedSupport G S₀ r₀ (a i) : Finset ι)) ∧
        (∀ i, 0 ≤ truncatedConstraint q G S₀ r₀ (a i) (k i) ∧
          truncatedConstraint q G S₀ r₀ (a i) (k i) ≤ 1) ∧
        ‖Ht - ∑ i, k i‖ ≤ ε ∧
        ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (ι → Fin q)), ‖Ω₀‖ = 1 ∧
          Ht *ᵥ WithLp.ofLp Ω₀ = (e : ℂ) • WithLp.ofLp Ω₀ ∧ 0 ≤ e ∧ e ≤ ε ∧
          (Ht - (e : ℂ) • 1 - ((g / 2 : ℝ) : ℂ) •
            (1 - Matrix.vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))).PosSemidef ∧
          (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
              (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
            Real.sqrt (2 * ε / g) ∧
          let β := fun _ : ι => Fin q
          ∀ X : Finset ι,
            let split := ManyBody.cutEquiv β X
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split Ω₀
            ∀ E : Finset (ManyBody.RegionConfig β X),
              0 < Matrix.IsHermitian.spectralRestrictionMass
                (Matrix.posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E →
              let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x =>
                Matrix.compressedTypicalPureState ΩX E
                  ((Finset.equivFin E).symm x.2, x.1)
              ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
                (∀ k : ℕ, 0 < k →
                  let d := E.card
                  let eₖ := TensorPower.globalReplicaCopiesEquiv β (Fin d) (Fin d) k
                  let ξ := WithLp.toLp 2
                    (TensorPower.replicaPrevector Ω₀ d k (ell k) ∘ eₖ)
                  let L := PermutationRepresentation.labelProj
                    (TensorPower.copyPerm (Fin d) k) (ell k)
                  let I := (1 : Matrix (Fin k → ι → Fin q) (Fin k → ι → Fin q) ℂ)
                  let Pe := PermutationRepresentation.symProj
                    (TensorPower.copyPerm
                      ((v : Option (Option ι)) →
                        TensorPower.addedSiteSpace (TensorPower.addedSiteSpace β (Fin d))
                          (Fin d) v) k)
                  ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 ∧
                    (((((k : ℝ)⁻¹ • Matrix.replicaHamiltonian Ht k) ⊗ₖ
                      (1 : Matrix ((Fin k → Fin d) × (Fin k → Fin d))
                        ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)).submatrix eₖ eₖ) *ᵥ ξ =
                      (e : ℂ) • ξ.ofLp) ∧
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
  obtain ⟨C₁, hC₁, htr⟩ := exists_finiteSetTruncation_of_gap R vR b₀ Kg kg
    hJ hΔ hKb hμ hC₀
  refine ⟨C₁, hC₁, ?_⟩
  intro q _ ι _ _ κ _ G X a ha h hHerm hSupport hDiam hCard hBudget hGrowth hBall hMult hJh
    E₀ Ω hΩ hHΩ hgap n hn S₀ hS₀n cs g k r₀ ε Ht
  obtain ⟨hSupp, hPos, hErr, e, Ω₀, hΩ₀, hE₀, he0, heε, hGap₀, hPhase, hDist⟩ :=
    htr G X a ha h hHerm hSupport hDiam hCard hBudget hGrowth hBall hMult hJh
      E₀ Ω hΩ hHΩ hgap n hn S₀ hS₀n
  refine ⟨hSupp, hPos, hErr, e, Ω₀, hΩ₀, hE₀, he0, heε, hGap₀, hPhase, hDist, ?_⟩
  intro β X split ΩX E hz ψ
  exact exists_global_schmidtBellPrevector Ht Ω₀ e hΩ₀ hE₀ X E hz

end ManyBody
end

end
