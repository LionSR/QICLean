/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Bell.SchmidtBellEnumeratedCompression
public import QICLean.ManyBody.Replica.Label.SubsystemTransport
public import QICLean.ManyBody.Replica.Bell.SchmidtBellPhysicalWitness
public import QICLean.ManyBody.Replica.Bell.PinnedCompressedPowers
public import QICLean.Analysis.Real.LogRankRounding

/-!
# The rough upper bound in enumerated physical coordinates

Enumerating the selected auxiliary register carries the upper comparison to
the original physical prevector with two auxiliary registers of equal dimension.
The symmetric coordinates, their column space and the label sequence are fixed.
The weights use the full one-copy dimension on both sides.

It also contains the following results.

* `ManyBody.bellPhysicalRoughUpperConfigDecidableEq`,
  `ManyBody.eventually_suppliedSchmidtBell_rough_upper`: the rough upper comparison for the supplied
  Schmidt--Bell prevector.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `07-comparators.tex`, lines 80--110, 130--163,
  240--254, 283--308 and 332--381, manuscript revision
  `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open Filter Topology Matrix PermutationRepresentation TensorPower
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder symmDiff
open scoped MatrixOrder Matrix.Norms.L2Operator

section PhysicalRoughUpper

/-!
## The rough upper comparison for the supplied Schmidt--Bell prevector

Fix the original physical state, a positive-mass spectral selection, the
supplied auxiliary-label sequence, and a finite nested family of regions.
The actual auxiliary-mass estimate gives an upper bound on the negative
logarithm of the norm of the original prevector under the inverse metric.
The metric and the vector use the same supplied symmetric coordinates.

The polynomial constant and eventual threshold are chosen before the band
families, cutoff bounds, mean tree and inverse-power exponent. The displayed
remainder is uniform in these choices when the number of bands is fixed.
The auxiliary register on the selected spectral space is indexed by that
space itself. Its identification with an enumerated register is separate.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `07-comparators.tex`, lines 153--163, 283--308,
332--381 and 659--667, `comparator:rough-upper`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section

namespace ManyBody

variable {V : Type} [Fintype V] [DecidableEq V]
variable (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable (Ω : EuclideanSpace ℂ ((v : V) → β v)) (X : Finset V)
variable (E : Finset (RegionConfig β X))

local notation "A" => RegionConfig β X
local notation "B" => ComplConfig β X
local notation "ι₀" => addedSiteSpace (addedSiteSpace β E) (Fin E.card)
local notation "ιe" => compressedSiteSpace β X (Fin E.card)
local notation "z" => Matrix.IsHermitian.spectralRestrictionMass
  (Matrix.PosSemidef.isHermitian (regionState_posSemidef X Ω)) E

local instance bellPhysicalRoughUpperConfigDecidableEq (k : ℕ) :
    DecidableEq (TensorPower.Config k ι₀) := Fintype.decidablePiFintype

open Classical in
/-- The rough upper estimate for the original supplied-label prevector and
actual compressed band metric. The auxiliary-mass premise belongs to the
same state, spectral selection and label sequence. The polynomial constant
and eventual threshold are independent of the subsequent matrix mean tree,
band families and cutoff bounds. Source: area-law manuscript,
`07-comparators.tex`, `comparator:rough-upper`, lines 153--163,
283--308, 332--381 and 659--667. -/
theorem eventually_suppliedSchmidtBell_rough_upper {S : Type*} [Finite S]
    (hΩ : ‖Ω‖ = 1) (hz : 0 < z)
    (regions : List (Finset V))
    (hnested : regions.Pairwise fun D D' ↦ D ⊆ D' ∨ D' ⊆ D)
    (hdisjoint : ∀ D ∈ regions, Disjoint X D)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    {t : ℝ} (ht : 0 < t) :
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ω
    let ψ : B × Fin E.card → ℂ := fun x ↦
      Matrix.compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Ψ : (k : ℕ) → EuclideanSpace ℂ (TensorPower.Config k ιe) := fun _ ↦
      WithLp.toLp 2 (fun x ↦ ∏ j, ψ ((fun v ↦ x j (some v)), x j none))
    let q : ℕ → ℝ := fun k ↦
      ‖toEuclideanLin (labelProj (subsystemPerm k ιe {none}) (ell k)) (Ψ k)‖ ^ 2
    (∀ᶠ k : ℕ in atTop,
      1 / (2 * (((k + 1 : ℕ) : ℝ) ^ (E.card ^ 2))) ≤ q k) →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (n : ℕ) (Z : Matrix (TensorPower.Config k ι₀) (Fin n) ℂ),
      Zᴴ * Z = 1 →
      Z * Zᴴ = symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) →
      ∀ (K : ℕ) (U Y : S → Fin K → Finset V),
      (∀ j g, Disjoint (U j g) (Y j g)) →
      (∀ j j' g h, g < h → U j g ∪ Y j g ⊆ U j' h) →
      (∀ j g, Disjoint X (U j g ∪ Y j g)) →
      ∀ (T : Matrix.MeanTree S) (Bsh Bexc : ℝ),
      (∀ D ∈ regions, regionEntropy Ω D ≤ Bsh) →
      (∀ j g (Q : Finset V), Q = U j g ∨ Q = U j g ∪ Y j g →
        ∃ D ∈ regions, (D ⊆ Q ∨ Q ⊆ D) ∧
          1 + Real.log (Fintype.card (RegionConfig β (D ∆ Q))) ≤ Bexc) →
      ∀ s : ℝ, 2 * s ∈ Set.Icc (0 : ℝ) 1 →
      let τ := schmidtBellWitnessEquiv β X E k
      let v : EuclideanSpace ℂ (TensorPower.Config k ι₀) := WithLp.toLp 2
        (schmidtBellSitePrevector β X E k ΩX (ell k) ∘ τ)
      let extRegion := fun Q : Finset V ↦ (Q \ X).image fun x ↦ some (some x)
      let W := replicaMetric ι₀ t k
      let Q := fun j g ↦ insert (some none)
        ((X ∪ U j g).image fun x ↦ some (some x))
      let F := fun j g ↦ insert none
        (((X ∪ (U j g ∪ Y j g))ᶜ).image fun x ↦ some (some x))
      let H := fun j g ↦ ((W (Q j g))⁻¹ * (W (F j g))⁻¹ * W (extRegion (Y j g))) ^ 2
      let M := (List.ofFn fun g ↦ T.eval (fun j ↦ Zᴴ * H j g * Z)).prod
      let Nsq := ‖toEuclideanLin (M ^ (-s)) (toEuclideanLin Zᴴ v)‖ ^ 2
      0 < Nsq ∧ -Real.log Nsq / (k : ℝ) ≤
        2 * Real.log (E.card : ℝ) - Real.log z +
          8 * s * t * (K : ℝ) * (Bsh / z + Bexc) +
          Real.bellOverlapRemainder E.card c K k := by
  classical
  intro ΩX ψ Ψ q hmass
  obtain ⟨hsite, hb, hw⟩ :=
    eventually_exists_suppliedSchmidtBell_physicalWitness
      (S := S) β Ω X E hΩ hz regions hnested hdisjoint ell hmass
  obtain ⟨c, hc, hC⟩ :=
    letI : ∀ o, Nonempty (ι₀ o) := hsite
    exists_replicaMetric_compressed_bell_inverse_norm_bound
      (S := S) β X E (Fin E.card) ht
  refine ⟨c, hc, (hw.and (eventually_ge_atTop 1)).mono (fun k ⟨hw, hk⟩ ↦ ?_)⟩
  obtain ⟨Φ, hΦ, _, _, _, hover, hcuts⟩ := hw
  intro n Z hZ hZZ K U Y hUY hnest hXY T Bsh Bexc hsh hmatch s hs
    τ v extRegion W Q F H M Nsq
  have hu := hC k n Z hZ hZZ K U Y hUY hnest (selectedBellVector ΩX E) hb
    T ((k : ℝ) * (Bsh / z + Bexc)) Φ v hΦ
    (hcuts K U Y Bsh Bexc hsh hXY hmatch) s hs
  refine Real.neg_log_div_le_of_bell_overlap_bound E.card K k
    (Fin.pos_iff_nonempty.mpr (hsite none)) hk z c t (Bsh / z + Bexc) s Nsq
    hz hc hs ?_
  simpa only [mul_assoc (4 * t * (K : ℝ)) (k : ℝ) (Bsh / z + Bexc)] using
    hover.trans hu

end ManyBody

end

end PhysicalRoughUpper

section PrevectorRoughUpper

noncomputable section

namespace ManyBody

variable {V : Type} [Fintype V] [DecidableEq V]
variable (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable (Ω : EuclideanSpace ℂ ((v : V) → β v)) (X : Finset V)
variable (E : Finset (RegionConfig β X))

local notation "A" => RegionConfig β X
local notation "B" => ComplConfig β X
local notation "ι₀" => addedSiteSpace (addedSiteSpace β (Fin E.card)) (Fin E.card)
local notation "ιe" => compressedSiteSpace β X (Fin E.card)
local notation "z" => Matrix.IsHermitian.spectralRestrictionMass
  (Matrix.PosSemidef.isHermitian (regionState_posSemidef X Ω)) E

local instance replicaPrevectorRoughUpperConfigDecidableEq (k : ℕ) :
    DecidableEq (TensorPower.Config k ι₀) := Fintype.decidablePiFintype

local instance replicaPrevectorRoughUpperSelectedConfigDecidableEq (k : ℕ) :
    DecidableEq (TensorPower.Config k (addedSiteSpace (addedSiteSpace β E) (Fin E.card))) :=
  Fintype.decidablePiFintype

open Classical in
/-- The rough upper estimate in the original physical and enumerated auxiliary
coordinates. The supplied symmetric isometry keeps the same column space,
and the common-label prevector is not selected again. The constant and
threshold precede the band families, mean tree and entropy bounds.
Source: area-law manuscript, `07-comparators.tex`, `comparator:rough-upper`,
lines 80--110, 130--163, 240--254, 283--308 and 332--381. -/
theorem eventually_suppliedReplicaPrevector_rough_upper {S : Type*} [Finite S]
    (hΩ : ‖Ω‖ = 1) (hz : 0 < z)
    (regions : List (Finset V))
    (hnested : regions.Pairwise fun D D' ↦ D ⊆ D' ∨ D' ⊆ D)
    (hdisjoint : ∀ D ∈ regions, Disjoint X D)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    {t : ℝ} (ht : 0 < t) :
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ω
    let ψ : B × Fin E.card → ℂ := fun x ↦
      Matrix.compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Ψ : (k : ℕ) → EuclideanSpace ℂ (TensorPower.Config k ιe) := fun _ ↦
      WithLp.toLp 2 (fun x ↦ ∏ j, ψ ((fun v ↦ x j (some v)), x j none))
    let q : ℕ → ℝ := fun k ↦
      ‖toEuclideanLin (labelProj (subsystemPerm k ιe {none}) (ell k)) (Ψ k)‖ ^ 2
    (∀ᶠ k : ℕ in atTop,
      1 / (2 * (((k + 1 : ℕ) : ℝ) ^ (E.card ^ 2))) ≤ q k) →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (n : ℕ) (Z : Matrix (TensorPower.Config k ι₀) (Fin n) ℂ),
      Zᴴ * Z = 1 →
      Z * Zᴴ = symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) →
      ∀ (K : ℕ) (U Y : S → Fin K → Finset V),
      (∀ j g, Disjoint (U j g) (Y j g)) →
      (∀ j j' g h, g < h → U j g ∪ Y j g ⊆ U j' h) →
      (∀ j g, Disjoint X (U j g ∪ Y j g)) →
      ∀ (T : Matrix.MeanTree S) (Bsh Bexc : ℝ),
      (∀ D ∈ regions, regionEntropy Ω D ≤ Bsh) →
      (∀ j g (Q : Finset V), Q = U j g ∨ Q = U j g ∪ Y j g →
        ∃ D ∈ regions, (D ⊆ Q ∨ Q ⊆ D) ∧
          1 + Real.log (Fintype.card (RegionConfig β (D ∆ Q))) ≤ Bexc) →
      ∀ s : ℝ, 2 * s ∈ Set.Icc (0 : ℝ) 1 →
      let v : EuclideanSpace ℂ (TensorPower.Config k ι₀) := WithLp.toLp 2
        (replicaPrevector Ω E.card k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin E.card) (Fin E.card) k)
      let extRegion := fun Q : Finset V ↦ (Q \ X).image fun x ↦ some (some x)
      let W := replicaMetric ι₀ t k
      let Q := fun j g ↦ insert (some none)
        ((X ∪ U j g).image fun x ↦ some (some x))
      let F := fun j g ↦ insert none
        (((X ∪ (U j g ∪ Y j g))ᶜ).image fun x ↦ some (some x))
      let H := fun j g ↦ ((W (Q j g))⁻¹ * (W (F j g))⁻¹ * W (extRegion (Y j g))) ^ 2
      let M := (List.ofFn fun g ↦ T.eval (fun j ↦ Zᴴ * H j g * Z)).prod
      let Nsq := ‖toEuclideanLin (M ^ (-s)) (toEuclideanLin Zᴴ v)‖ ^ 2
      0 < Nsq ∧ -Real.log Nsq / (k : ℝ) ≤
        2 * Real.log (E.card : ℝ) - Real.log z +
          8 * s * t * (K : ℝ) * (Bsh / z + Bexc) +
          Real.bellOverlapRemainder E.card c K k := by
  classical
  intro ΩX ψ Ψ q hmass
  obtain ⟨c, hc, hu⟩ := eventually_suppliedSchmidtBell_rough_upper
    (S := S) β Ω X E hΩ hz regions hnested hdisjoint ell ht hmass
  refine ⟨c, hc, hu.mono fun k hk n Z hZ hZZ K U Y hUY hnest hXY
    T Bsh Bexc hsh hmatch s hs ↦ ?_⟩
  let e : TensorPower.Config k ι₀ ≃
      TensorPower.Config k (addedSiteSpace (addedSiteSpace β E) (Fin E.card)) :=
    Equiv.piCongrRight fun _ : Fin k ↦ Equiv.piCongrRight fun o ↦
      match o with
      | none => Equiv.refl (Fin E.card)
      | some none => (Finset.equivFin E).symm
      | some (some v) => Equiv.refl (β v)
  let ZE := Z.submatrix e.symm (id : Fin n → Fin n)
  have hZE : ZEᴴ * ZE = 1 := by
    simpa only [ZE, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id] using hZ
  have hSymm :
      symProj (copyPerm ((o : Option (Option V)) →
        addedSiteSpace (addedSiteSpace β E) (Fin E.card) o) k) =
      (symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k)).submatrix e.symm e.symm := by
    simpa only [Matrix.reindex_apply] using
      (symProj_of_intertwine e
        (φ := copyPerm ((o : Option (Option V)) → ι₀ o) k)
        (ψ := copyPerm ((o : Option (Option V)) →
          addedSiteSpace (addedSiteSpace β E) (Fin E.card) o) k)
        (fun σ x ↦ funext fun j ↦ rfl))
  have hZEZ : ZE * ZEᴴ = symProj (copyPerm ((o : Option (Option V)) →
      addedSiteSpace (addedSiteSpace β E) (Fin E.card) o) k) := by
    simpa only [ZE, Matrix.conjTranspose_submatrix, Equiv.coe_refl] using
      ((Matrix.submatrix_mul_equiv Z Zᴴ e.symm (Equiv.refl (Fin n)) e.symm).trans
        (congrArg (fun P : Matrix (TensorPower.Config k ι₀) (TensorPower.Config k ι₀) ℂ ↦
          P.submatrix e.symm e.symm) hZZ)).trans hSymm.symm
  have hp :
      toEuclideanLin Zᴴ (WithLp.toLp 2
        (replicaPrevector Ω E.card k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin E.card) (Fin E.card) k)) =
      toEuclideanLin ZEᴴ (WithLp.toLp 2
        (schmidtBellSitePrevector β X E k ΩX (ell k) ∘
          schmidtBellWitnessEquiv β X E k)) := by
    simpa only [ZE, e, ΩX, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp] using!
      congrArg (WithLp.toLp 2)
        (schmidtBellSitePrevector_compressed_enumerate_C β Ω X E k n Z (ell k))
  have hNsq := congrArg₂
    (fun (P : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n)) ↦
      ‖toEuclideanLin (P ^ (-s)) u‖ ^ 2)
    (replicaMetric_compressed_bandProduct_enumerate_C β X E k n Z t K U Y T).2 hp
  exact Eq.mp (congrArg (fun r : ℝ ↦ 0 < r ∧ -Real.log r / (k : ℝ) ≤
    2 * Real.log (E.card : ℝ) - Real.log z +
      8 * s * t * (K : ℝ) * (Bsh / z + Bexc) +
      Real.bellOverlapRemainder E.card c K k) hNsq.symm)
    (hk n ZE hZE hZEZ K U Y hUY hnest hXY T Bsh Bexc hsh hmatch s hs)

end ManyBody

end

end PrevectorRoughUpper
