/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LogRankRounding
public import QICLean.Analysis.OperatorMean.FiniteTree
public import QICLean.ManyBody.Replica.Bell.SchmidtBellPrevectorOverlap
public import QICLean.ManyBody.Replica.Metric.Metric
public import QICLean.ManyBody.Sites.RegionState
import QICLean.ManyBody.Replica.Bell.SchmidtBellEnumeratedCompression
import QICLean.ManyBody.Replica.Bell.SchmidtBellPhysicalWitness
import QICLean.ManyBody.Replica.Bell.PinnedCompressedPowers

/-!
# The rough upper bound in enumerated physical coordinates

Enumerating the selected auxiliary register carries the upper comparison to
the original physical prevector with two auxiliary registers of equal dimension.
The symmetric coordinates, their column space and the label sequence are fixed.
The weights use the full one-copy dimension on both sides.

The auxiliary-mass estimate for the supplied label sequence gives one eventual
unit test vector. Its overlap with the prevector and the inverse-norm estimate
of the compressed band product bound the negative logarithm of the norm of the
filtered prevector.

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
  obtain ⟨hsite, hb, hw⟩ :=
    eventually_exists_suppliedSchmidtBell_physicalWitness
      (S := S) β Ω X E hΩ hz regions hnested hdisjoint ell hmass
  obtain ⟨c, hc, hC⟩ :=
    letI : ∀ o, Nonempty (addedSiteSpace (addedSiteSpace β E) (Fin E.card) o) := hsite
    exists_replicaMetric_compressed_bell_inverse_norm_bound
      (S := S) β X E (Fin E.card) ht
  refine ⟨c, hc, (hw.and (eventually_ge_atTop 1)).mono fun k ⟨hw, hk⟩ ↦ ?_⟩
  obtain ⟨Φ, hΦ, _, _, _, hover, hcuts⟩ := hw
  intro n Z hZ hZZ K U Y hUY hnest hXY T Bsh Bexc hsh hmatch s hs v extRegion W Q F H M Nsq
  obtain ⟨ZE, hZE, hZEZ, hM, hp⟩ :=
    exists_symmetric_isometry_enumerate_C β Ω X E k n Z hZ hZZ (ell k) t K U Y T
  have hu := hC k n ZE hZE hZEZ K U Y hUY hnest
    (selectedBellVector ΩX E) hb T ((k : ℝ) * (Bsh / z + Bexc)) Φ
    (WithLp.toLp 2 (schmidtBellSitePrevector β X E k ΩX (ell k) ∘
      schmidtBellWitnessEquiv β X E k)) hΦ
    (hcuts K U Y Bsh Bexc hsh hXY hmatch) s hs
  dsimp only at hu hM hp
  rw [← hM, ← hp] at hu
  refine Real.neg_log_div_le_of_bell_overlap_bound E.card K k
    (Fin.pos_iff_nonempty.mpr (hsite none)) hk z c t (Bsh / z + Bexc) s Nsq
    hz hc hs ?_
  simpa only [mul_assoc (4 * t * (K : ℝ)) (k : ℝ) (Bsh / z + Bexc)] using
    hover.trans hu

end ManyBody
