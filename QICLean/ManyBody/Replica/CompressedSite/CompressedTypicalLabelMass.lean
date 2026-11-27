/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Representation.Permutation.PermutationRepresentation
import QICLean.ManyBody.Replica.CompressedSite.CompressedTypicalAuxiliaryCoordinates
import QICLean.Representation.Permutation.LabelProjectors
import QICLean.Representation.SchurWeyl.HighLabelWindow
import QICLean.ManyBody.Entropy.Typical.CompressedTypicalSiteCoordinates
import QICLean.ManyBody.Replica.CompressedTypicalCommonRetainedMass

/-!
# The same auxiliary-label mass in actual compressed-site coordinates

The auxiliary-site permutation action is transported by the actual exterior
coordinate equivalence. Its central label projector consequently becomes
the projector on the same auxiliary copies, with the physical copies fixed.
The coordinate isometry preserves the projected norm. Applied to the literal
compressed selected vector, this gives exactly the mass in the existing
Schmidt–Bell label-sequence theorem, for every fixed label.

## Main results

* `ManyBody.exists_label_sequence_compressedTypicalSite_mass_regionEntropy_asymptotic`,
  `ManyBody.exists_label_sequence_commonLabelCutoff_compressedTypical_bell_vector`: an auxiliary
  label sequence and common-cutoff Bell vectors.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `07-comparators.tex`, lines 255–281 and 332–354,
  source commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

section CompressedTypicalLabelMass

open scoped BigOperators Matrix Kronecker
open Matrix PermutationRepresentation

universe u

noncomputable section

namespace TensorPower

variable {V : Type*} [Fintype V] [DecidableEq V]
section GeneralAuxiliary

variable (β : V → Type u) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable (X : Finset V) (R : Type u) [Fintype R] [DecidableEq R] (k : ℕ)

/-- In the actual exterior coordinates, the central auxiliary label acts on
the same auxiliary copies and fixes the physical copies. The intertwining is
derived from the literal subsystem action. -/
theorem labelProj_compressedSite_submatrix
    (l : IrrepLabel (Equiv.Perm (Fin k))) :
    (labelProj (subsystemPerm k (ManyBody.compressedSiteSpace β X R) {none}) l).submatrix
        (exteriorCopyEquiv β X R k).symm (exteriorCopyEquiv β X R k).symm =
      (1 : Matrix (Fin k → ManyBody.ComplConfig β X)
        (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
          labelProj (copyPerm R k) l := by
  exact groupAlgebraRep_submatrix_of_prod_action
    (subsystemPerm k (ManyBody.compressedSiteSpace β X R) {none})
    (copyPerm R k) (exteriorCopyEquiv β X R k)
    (exteriorCopyEquiv_subsystemPerm_none β X R k) (IrrepLabel.centralIdem l)

/-- The actual sitewise auxiliary-label mass equals the ordinary auxiliary
projection mass of the same tensor-power vector in physical-first coordinates.
No normalization, nonzero mass, or symmetry hypothesis is required. -/
theorem norm_sq_labelProj_compressedSite_prod
    (χ : R × ManyBody.ComplConfig β X → ℂ)
    (l : IrrepLabel (Equiv.Perm (Fin k))) :
    ‖toEuclideanLin
        (labelProj (subsystemPerm k (ManyBody.compressedSiteSpace β X R) {none}) l)
        (WithLp.toLp 2 (fun x : Config k (ManyBody.compressedSiteSpace β X R) ↦
          ∏ j, χ (Equiv.piOptionEquivProd (x j))))‖ ^ 2 =
      ‖WithLp.toLp 2
        (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm R k) l) *ᵥ
          (fun x : (Fin k → ManyBody.ComplConfig β X) × (Fin k → R) ↦
            ∏ j, χ (x.2 j, x.1 j)))‖ ^ 2 := by
  let e := exteriorCopyEquiv β X R k
  let Q := labelProj (subsystemPerm k (ManyBody.compressedSiteSpace β X R) {none}) l
  let v : Config k (ManyBody.compressedSiteSpace β X R) → ℂ :=
    fun x ↦ ∏ j, χ (Equiv.piOptionEquivProd (x j))
  let w : (Fin k → ManyBody.ComplConfig β X) × (Fin k → R) → ℂ :=
    fun x ↦ ∏ j, χ (x.2 j, x.1 j)
  have hw : v ∘ e.symm = w := by
    funext x
    exact exteriorCopyEquiv_prod β X R k χ x
  have hmul : Q.submatrix e.symm e.symm *ᵥ w = (Q *ᵥ v) ∘ e.symm := by
    rw [← hw, Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hn : ‖WithLp.toLp 2 ((Q *ᵥ v) ∘ e.symm)‖ = ‖WithLp.toLp 2 (Q *ᵥ v)‖ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map
      (WithLp.toLp 2 (Q *ᵥ v))
  change ‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 = _
  rw [← labelProj_compressedSite_submatrix β X R k l]
  change ‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 =
    ‖WithLp.toLp 2 (Q.submatrix e.symm e.symm *ᵥ w)‖ ^ 2
  rw [hmul, hn]

end GeneralAuxiliary

variable (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable (X : Finset V) (k : ℕ)

/-- The auxiliary projection mass of the actual compressed selected state is
exactly the mass appearing in the Schmidt–Bell theorem, with the same label.
In particular, a label sequence already chosen there can be retained without
any reselection. The equality also holds for zero copies and zero selected mass.

Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 255–281 and 332–354. -/
theorem norm_sq_labelProj_compressedTypicalSite_prod
    (Ω : EuclideanSpace ℂ ((v : V) → β v))
    (E : Finset (ManyBody.RegionConfig β X))
    (l : IrrepLabel (Equiv.Perm (Fin k))) :
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ω
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      Matrix.compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    ‖toEuclideanLin
        (labelProj (subsystemPerm k
          (ManyBody.compressedSiteSpace β X (Fin E.card)) {none}) l)
        (WithLp.toLp 2
          (fun x : Config k (ManyBody.compressedSiteSpace β X (Fin E.card)) ↦
            ∏ j, ψ ((fun v ↦ x j (some v)), x j none)))‖ ^ 2 =
      ‖WithLp.toLp 2
        (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin E.card) k) l) *ᵥ
          (fun x : (Fin k → ManyBody.ComplConfig β X) × (Fin k → Fin E.card) ↦
            ∏ j, ψ (x.1 j, x.2 j)))‖ ^ 2 := by
  intro ΩX ψ
  exact norm_sq_labelProj_compressedSite_prod β X (Fin E.card) k
    (fun x ↦ ψ (x.2, x.1)) l

end TensorPower

end

end CompressedTypicalLabelMass

section CompressedTypicalLabelSequence

/-!
## An auxiliary label sequence and common-cutoff Bell vectors

The entropy-window selection is applied to the actual normalized compressed
selected vector. Transporting its auxiliary projection into site coordinates
preserves its mass. Thus one sequence has both an inverse-polynomial mass
bound and the entropy asymptotics of its logarithmic representation dimension.
For a fixed nested family of physical regions, the same sequence also gives
a unit vector in the selected Bell range, the auxiliary-label range and every
regional cutoff range. Its squared overlap is the actual mass of the common
projection, before normalization. This construction does not include the
low-defect projection or the original physical prevector.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, lines 255–281 and 332–354, at
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open Filter Topology
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder
open Matrix PermutationRepresentation TensorPower

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

open Classical in
/-- One sequence of auxiliary Schur labels simultaneously has the required
mass in the actual compressed-site coordinates and the logarithmic-dimension
asymptotics of the actual selected auxiliary density. Singular marginals are
allowed. Source: `07-comparators.tex`, `comparator:high-label`, lines 255–281.
This statement constructs no low-defect projection or prevector. -/
theorem exists_label_sequence_compressedTypicalSite_mass_regionEntropy_asymptotic
    (Ω : EuclideanSpace ℂ ((v : V) → β v)) (X : Finset V)
    (E : Finset (RegionConfig β X))
    (hz : 0 < (regionState_posSemidef X Ω).isHermitian.spectralRestrictionMass E) :
    let ι := compressedSiteSpace β X (Fin E.card)
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ω
    let ψ : ComplConfig β X × Fin E.card → ℂ := fun x ↦
      Matrix.compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Ψ : (k : ℕ) → EuclideanSpace ℂ (TensorPower.Config k ι) := fun _ ↦
      WithLp.toLp 2 (fun x ↦ ∏ j, ψ ((fun v ↦ x j (some v)), x j none))
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
      (∀ᶠ k : ℕ in atTop,
        1 / (2 * (((k + 1 : ℕ) : ℝ) ^ (E.card ^ 2))) ≤
          ‖toEuclideanLin (labelProj (subsystemPerm k ι {none}) (ell k)) (Ψ k)‖ ^ 2) ∧
      Asymptotics.IsLittleO atTop
        (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) *
          vonNeumannEntropy (partialTraceLeft (vecMulVec ψ (star ψ)))
            (posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian)
        (fun k : ℕ ↦ (k : ℝ)) := by
  classical
  intro ι ΩX ψ Ψ
  have hsite := norm_compressedTypicalSiteState β Ω X E hz
  let e := (Equiv.piOptionEquivProd (β := ι)).trans
    (Equiv.prodComm (Fin E.card) (ComplConfig β X))
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 := by
    change ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e)
      (WithLp.toLp 2 (fun x ↦ ψ (fun v ↦ x (some v), x none)))‖ = 1
    exact ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map _).trans hsite
  obtain ⟨ell, hmass, hdim⟩ :=
    TensorPower.exists_label_sequence_pure_norm_entropy_asymptotic ψ hψ
  refine ⟨ell, ?_, hdim⟩
  filter_upwards [hmass] with k hk
  rw [TensorPower.norm_sq_labelProj_compressedTypicalSite_prod β X k Ω E (ell k)]
  simpa only [one_div, Nat.cast_pow, Fintype.card_fin] using hk

open Classical in
/-- One actual auxiliary-label sequence has the entropy asymptotics of the
selected density and eventually admits a normalized Bell vector in all
prescribed common regional cutoffs. Its overlap is the literal retained mass.
Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 255–298
and 332–354. This constructs the rough common-cutoff vector; the low-defect
projection and the source prevector require further arguments. -/
theorem exists_label_sequence_commonLabelCutoff_compressedTypical_bell_vector
    (Ω : EuclideanSpace ℂ ((v : V) → β v)) (X : Finset V)
    (E : Finset (RegionConfig β X)) (hΩ : ‖Ω‖ = 1)
    (hz : 0 < (regionState_posSemidef X Ω).isHermitian.spectralRestrictionMass E)
    (regions : List (Finset V))
    (hnested : regions.Pairwise fun B C ↦ B ⊆ C ∨ C ⊆ B)
    (hdisjoint : ∀ B ∈ regions, Disjoint X B)
    :
    let ι := compressedSiteSpace β X (Fin E.card)
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ω
    let ψ : ComplConfig β X × Fin E.card → ℂ := fun x ↦
      Matrix.compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Ψ : (k : ℕ) → EuclideanSpace ℂ (TensorPower.Config k ι) := fun k ↦
      WithLp.toLp 2 (fun x : TensorPower.Config k ι ↦ ∏ j, ψ ((fun v ↦ x j (some v)), x j none))
    let a := compressedRegionalThreshold β Ω X E
    let post : (k : ℕ) →
        EuclideanSpace ℂ
            ((Fin k → RegionConfig β X × E) × TensorPower.Config k ι) := fun k ↦
      WithLp.toLp 2 (fun x ↦
        (∏ j, selectedBellVector ΩX E (x.1 j)) * Ψ k x.2)
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
      Asymptotics.IsLittleO atTop
        (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) *
          vonNeumannEntropy (partialTraceLeft (vecMulVec ψ (star ψ)))
            (posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian)
        (fun k : ℕ ↦ (k : ℝ)) ∧
    let q : ℕ → ℝ := fun k ↦
      ‖toEuclideanLin (labelProj (subsystemPerm k ι {none}) (ell k)) (Ψ k)‖ ^ 2
    let r : ℕ → ℝ := fun k ↦
      ‖toEuclideanLin
        (commonLabelCutoff ι k (regions.map (exteriorRegion X)) (a k) *
          labelProj (subsystemPerm k ι {none}) (ell k)) (Ψ k)‖ ^ 2
    ∀ᶠ k : ℕ in atTop,
      let e := Equiv.arrowProdEquivProdArrow (Fin k)
        (fun _ ↦ RegionConfig β X × E) (fun _ ↦ (f : Option {v // v ∉ X}) → ι f)
      ∃ φ : EuclideanSpace ℂ ((Fin k → RegionConfig β X × E) × TensorPower.Config k ι),
        ‖φ‖ = 1 ∧
        (fun x ↦ φ (e x)) ∈ invariantSubspace
          (copyPerm ((RegionConfig β X × E) × ((f : Option {v // v ∉ X}) → ι f)) k) ∧
        toEuclideanLin
          ((piKronecker fun _ : Fin k ↦ selectedBellProjection ΩX E) ⊗ₖ
            (1 : Matrix (TensorPower.Config k ι) (TensorPower.Config k ι) ℂ)) φ = φ ∧
        toEuclideanLin
          ((1 : Matrix (Fin k → RegionConfig β X × E)
            (Fin k → RegionConfig β X × E) ℂ) ⊗ₖ
              labelProj (subsystemPerm k ι {none}) (ell k)) φ = φ ∧
        (∀ B ∈ regions,
          toEuclideanLin
            ((1 : Matrix (Fin k → RegionConfig β X × E)
              (Fin k → RegionConfig β X × E) ℂ) ⊗ₖ
                labelCutoff (subsystemPerm k ι (exteriorRegion X B))
                  (a k (exteriorRegion X B))) φ = φ) ∧
        ‖⟪φ, toEuclideanLin
          ((1 : Matrix (Fin k → RegionConfig β X × E)
            (Fin k → RegionConfig β X × E) ℂ) ⊗ₖ
              labelProj (subsystemPerm k ι {none}) (ell k)) (post k)⟫_ℂ‖ ^ 2 = r k ∧
        q k / 2 ≤ r k ∧
        1 / (4 * (((k + 1 : ℕ) : ℝ) ^ (E.card ^ 2))) ≤ r k := by
  classical
  intro ι ΩX ψ Ψ a post
  obtain ⟨ell, hmass, hdim⟩ :=
    exists_label_sequence_compressedTypicalSite_mass_regionEntropy_asymptotic β Ω X E hz
  refine ⟨ell, hdim, ?_⟩
  exact (eventually_exists_commonLabelCutoff_compressedTypical_bell_vector
    β Ω X E hΩ hz regions hnested hdisjoint ell) hmass

end ManyBody

end

end CompressedTypicalLabelSequence
