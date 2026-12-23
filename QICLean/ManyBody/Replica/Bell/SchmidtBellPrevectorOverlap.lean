/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Bell.SchmidtBellSitePin
public import Mathlib.Analysis.Matrix.Hermitian
public import QICLean.ManyBody.Replica.Bell.SchmidtBellWitnessCoordinates
public import QICLean.ManyBody.Replica.Configuration.RegionalFiveFactorCoordinates

/-!
# The overlap with a supplied-label physical prevector

The selected Bell projection sends the original regrouped prevector to the
post vector with its supplied auxiliary label and the exact coefficient
`(sqrt z / E.card)^k`. For any supplied vector fixed by that Bell projection,
self-adjointness transfers this identity to the inner product. The coefficient
is not conjugated because the complex inner product is linear in its second
argument.

The same state, selected spectral set and irreducible label are retained.
No label sequence or common-cutoff vector is chosen. The overlap statement
requires positive selected mass and the displayed Bell-range equation, with
no normalization or symmetry hypothesis on the supplied vector. Every copy
number, including zero, is covered.

## Main results

* `ManyBody.schmidtBellSitePrevector_enumerate_C`: enumerating the selected auxiliary register in
  the prevector.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `07-comparators.tex`, lines 240–254, 283–290 and
  346–354, `comparator:bell-pin` and `comparator:rough-overlap`, manuscript
  revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section SchmidtBellPrevectorOverlap

open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder
open Matrix PermutationRepresentation TensorPower

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable (X : Finset V) (E : Finset (RegionConfig β X)) (k : ℕ)

local notation "A" => RegionConfig β X
local notation "B" => ComplConfig β X
local notation "ι" => compressedSiteSpace β X (Fin E.card)
local notation "M" => (Fin k → A × E) × TensorPower.Config k ι

local instance schmidtBellOverlapConfigurationDecidableEq : DecidableEq
    (RegionConfig β X) :=
  Fintype.decidablePiFintype

-- Without it, instance search fails on `DecidableEq M` (the product with `TensorPower.Config k ι`).
local instance : DecidableEq (TensorPower.Config k ι) := inferInstance

variable (Ω : EuclideanSpace ℂ (RegionConfig β X × ComplConfig β X))

/-- The original physical prevector in the actual selected-Bell and exterior
site coordinates, using only the fixed enumeration and copy regrouping.
Source: `07-comparators.tex`, lines 240–254 and 283–290. -/
def schmidtBellSitePrevector (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    EuclideanSpace ℂ M :=
  let r := (((Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ A)
    (fun _ ↦ Fin E.card)).prodCongr
      (Equiv.prodComm (Fin k → Fin E.card) (Fin k → B))).trans
    (Equiv.prodProdProdComm (Fin k → A) (Fin k → Fin E.card)
      (Fin k → B) (Fin k → Fin E.card))).trans
    ((Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ A) (fun _ ↦ B)).symm.prodCongr
      (Equiv.refl ((Fin k → Fin E.card) × (Fin k → Fin E.card))))
  WithLp.toLp 2 (replicaPrevector Ω E.card k ell ∘
    (r ∘ schmidtBellSiteEquiv β X E k))

local notation "z" => Matrix.IsHermitian.spectralRestrictionMass
  (Matrix.PosSemidef.isHermitian (Matrix.PosSemidef.partialTraceRight
    (Matrix.posSemidef_vecMulVec_self_star Ω))) E

/-- A vector in the actual selected Bell range has an exact inner product
with the original prevector. The scalar is not conjugated, since the complex
inner product is linear in its second argument.
Source: `07-comparators.tex`, lines 283–290 and 346–354. -/
theorem inner_schmidtBellSitePrevector (hz : 0 < z)
    (ell : IrrepLabel (Equiv.Perm (Fin k))) (φ : EuclideanSpace ℂ M)
    (hφ : toEuclideanLin
      ((piKronecker fun _ : Fin k ↦ selectedBellProjection Ω E) ⊗ₖ
        (1 : Matrix (TensorPower.Config k ι) (TensorPower.Config k ι) ℂ)) φ = φ) :
    let post : EuclideanSpace ℂ M := WithLp.toLp 2
      (fun x ↦ (∏ j, selectedBellVector Ω E (x.1 j)) *
        ∏ j, compressedTypicalPureState Ω E
          ((Finset.equivFin E).symm (x.2 j none), fun v ↦ x.2 j (some v)))
    ⟪φ, schmidtBellSitePrevector β X E k Ω ell⟫_ℂ =
      (((Real.sqrt z : ℂ) / (E.card : ℂ)) ^ k) *
        ⟪φ, toEuclideanLin
          ((1 : Matrix (Fin k → A × E) (Fin k → A × E) ℂ) ⊗ₖ
            labelProj (subsystemPerm k ι {none}) ell) post⟫_ℂ := by
  intro post
  let P := (piKronecker fun _ : Fin k ↦ selectedBellProjection Ω E) ⊗ₖ
    (1 : Matrix (TensorPower.Config k ι) (TensorPower.Config k ι) ℂ)
  let Q := (1 : Matrix (Fin k → A × E) (Fin k → A × E) ℂ) ⊗ₖ
    labelProj (subsystemPerm k ι {none}) ell
  let c : ℂ := ((Real.sqrt z : ℂ) / (E.card : ℂ)) ^ k
  have hBell : (piKronecker fun _ : Fin k ↦ selectedBellProjection Ω E).IsHermitian :=
    (isStarProjection_piKronecker_selectedBellProjection Ω E k hz).isSelfAdjoint.isHermitian
  have hP : P.IsHermitian := by
    change (piKronecker (fun _ : Fin k ↦ selectedBellProjection Ω E) ⊗ₖ
      (1 : Matrix (TensorPower.Config k ι) (TensorPower.Config k ι) ℂ))ᴴ = _
    rw [conjTranspose_kronecker, hBell.eq, conjTranspose_one]
  have hpin := selectedBellProjection_replicaPrevector_site β X E k Ω hz ell
  change toEuclideanLin P (schmidtBellSitePrevector β X E k Ω ell) =
    c • toEuclideanLin Q post at hpin
  change ⟪φ, schmidtBellSitePrevector β X E k Ω ell⟫_ℂ =
    c * ⟪φ, toEuclideanLin Q post⟫_ℂ
  calc
    ⟪φ, schmidtBellSitePrevector β X E k Ω ell⟫_ℂ =
        ⟪toEuclideanLin P φ, schmidtBellSitePrevector β X E k Ω ell⟫_ℂ := by rw [hφ]
    _ = ⟪φ, toEuclideanLin P (schmidtBellSitePrevector β X E k Ω ell)⟫_ℂ :=
      (isSymmetric_toEuclideanLin_iff.mpr hP) φ _
    _ = c * ⟪φ, toEuclideanLin Q post⟫_ℂ := by rw [hpin, inner_smul_right]

end ManyBody

end

end SchmidtBellPrevectorOverlap

section SchmidtBellEnumeratedPrevector

/-!
## Enumerating the selected auxiliary register in the prevector

The supplied Schmidt--Bell prevector uses the selected index set itself as
the left auxiliary register. Enumerating that register identifies this
vector with the original prevector whose two auxiliary registers are both
indexed by the same finite interval. The physical state, selected set and
irreducible label are unchanged.

The equality holds for an arbitrary physical vector and every copy number.
It requires neither normalization nor positive selected mass, and includes
an empty selected set. Splitting the physical coordinates and enumerating
the auxiliary register are the only changes of coordinates.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `07-comparators.tex`, lines 130--147,
  240--254 and 283--290, `comparator:prevector` and `comparator:bell-pin`,
  manuscript revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open Matrix TensorPower PermutationRepresentation

noncomputable section

namespace ManyBody

/-- Enumerating only the selected C register identifies the supplied
Schmidt--Bell prevector with the original global prevector. The physical
state, selected set and irreducible label are unchanged. No normalization
or positive-mass hypothesis is required for this coordinate identity.

Source: area-law manuscript, `07-comparators.tex`, lines 130--147,
240--254 and 283--290, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem schmidtBellSitePrevector_enumerate_C
    {V : Type} [Fintype V] [DecidableEq V]
    (β : V → Type) [∀ v, Fintype (β v)]
    (Ω : EuclideanSpace ℂ ((v : V) → β v))
    (X : Finset V) (E : Finset (RegionConfig β X)) (k : ℕ)
    (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ω
    let ιE := addedSiteSpace (addedSiteSpace β E) (Fin E.card)
    let ιF := addedSiteSpace (addedSiteSpace β (Fin E.card)) (Fin E.card)
    let changeSite : ∀ o : Option (Option V), ιF o ≃ ιE o := fun o ↦
      match o with
      | none => Equiv.refl (Fin E.card)
      | some none => (Finset.equivFin E).symm
      | some (some v) => Equiv.refl (β v)
    let e := Equiv.piCongrRight fun _ : Fin k ↦ Equiv.piCongrRight changeSite
    let τ := schmidtBellWitnessEquiv β X E k
    (schmidtBellSitePrevector β X E k ΩX ell).ofLp ∘ τ ∘ e =
      replicaPrevector Ω E.card k ell ∘
        globalReplicaCopiesEquiv β (Fin E.card) (Fin E.card) k := by
  intro ΩX ιE ιF changeSite e τ
  funext x
  change replicaPrevector ΩX E.card k ell
      ((fun j ↦ cutEquiv β X (fun v ↦ x j (some (some v)))),
        ((fun j ↦ (Finset.equivFin E) ((Finset.equivFin E).symm (x j (some none)))),
          (fun j ↦ x j none))) =
    replicaPrevector Ω E.card k ell
      ((fun j v ↦ x j (some (some v))),
        ((fun j ↦ x j (some none)), (fun j ↦ x j none)))
  simp only [replicaPrevector, ΩX,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  dsimp only [ιF, addedSiteSpace] at x
  simp only [(Finset.equivFin E).apply_symm_apply, (cutEquiv β X).symm_apply_apply]

end ManyBody

end

end SchmidtBellEnumeratedPrevector
