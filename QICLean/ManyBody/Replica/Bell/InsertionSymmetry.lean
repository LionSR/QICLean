/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Bell.InsertionCoordinates
public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.ManyBody.Replica.Metric.Metric
import QICLean.ManyBody.Replica.AddedSite.TensorInsertionNorm
import QICLean.ManyBody.Replica.AddedSite.TensorInsertionSymmetry
import QICLean.Representation.Permutation.TrivialLabel
import QICLean.ManyBody.Replica.Label.SubsystemTransport
import QICLean.Representation.TensorPower.SchurLabelCommutation

/-!
# Norm, copy symmetry, and the retained auxiliary label in physical Bell coordinates

The insertion is the literal tensor-power insertion of the Bell-coordinate
vector, with its rows transported to the original physical site family by
`bellInsertionCopyEquiv`. A unit inserted vector gives an isometry. The same
map intertwines simultaneous copy permutations and their averaging projections.
It also intertwines the original auxiliary R label with that of the retained
auxiliary R site, for every real function of the same irreducible label.

The coordinate spaces C and R are independent types: the original C coordinate
is bundled with the physical X coordinates, whereas R remains an exterior
site. No equality between these coordinate sets, supplied intertwining,
symmetry, or nonempty-coordinate hypothesis is used. Zero copies are included.

It also contains the following results.

* `TensorPower.isStarProjection_bellInsertion_symProj`: the symmetric projection after the actual
  Bell insertion.
* `TensorPower.labelObservable_mul_bellInsertion_symProj_far`: the far-region label on the
  Bell-inserted symmetric range.
* `TensorPower.replicaMetric_factor_mul_bellInsertion_symProj`: the metric factor on the
  Bell-inserted symmetric range.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `05-replicas.tex`, lines 14–27, and
  `07-comparators.tex`, lines 283–308 and 334–354, at manuscript revision
  `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open Matrix PermutationRepresentation

section InsertionSymmetry

universe u

noncomputable section

namespace TensorPower

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (β : V → Type u) (X : Finset V) (C R : Type u)

local notation "ι₀" => addedSiteSpace (addedSiteSpace β C) R
local notation "ιe" => ManyBody.compressedSiteSpace β X R
local notation "A" => ManyBody.RegionConfig β X × C
local notation "ι₁" => addedSiteSpace ιe A

omit [Fintype V] in
/-- Grouping each copy separately commutes with simultaneous copy permutations. -/
private theorem bellInsertionCopyEquiv_copyPerm (k : ℕ)
    (σ : Equiv.Perm (Fin k)) (x : Config k ι₀) :
    bellInsertionCopyEquiv β X C R k (copyPerm ((v : Option (Option V)) → ι₀ v) k σ x) =
      copyPerm ((v : Option (Option {v // v ∉ X})) → ι₁ v) k σ
        (bellInsertionCopyEquiv β X C R k x) := by
  funext j
  rfl

omit [Fintype V] in
/-- The original R site becomes the retained R site, not the bundled Bell site. -/
private theorem bellInsertionCopyEquiv_subsystemPerm_auxiliary (k : ℕ)
    (σ : Equiv.Perm (Fin k)) (x : Config k ι₀) :
    bellInsertionCopyEquiv β X C R k
      (subsystemPerm k ι₀ {none} σ x) =
      subsystemPerm k ι₁ {some none} σ (bellInsertionCopyEquiv β X C R k x) := by
  funext j o
  cases o with
  | none =>
    change ((fun v : X ↦ subsystemPerm k ι₀ {none} σ x j (some (some v))),
        subsystemPerm k ι₀ {none} σ x j (some none)) =
      if none ∈ ({some none} : Finset (Option (Option {v // v ∉ X}))) then
        (fun v : X ↦ x (σ⁻¹ j) (some (some v)), x (σ⁻¹ j) (some none)) else
        (fun v : X ↦ x j (some (some v)), x j (some none))
    rw [ite_eq_right (by simp)]
    apply Prod.ext
    · funext v
      simp [subsystemPerm_apply]
    · simp [subsystemPerm_apply]
  | some o =>
    cases o with
    | none =>
      change (if none ∈ ({none} : Finset (Option (Option V))) then
          x (σ⁻¹ j) none else x j none) =
        if some none ∈ ({some none} : Finset (Option (Option {v // v ∉ X}))) then
          x (σ⁻¹ j) none else x j none
      simp
    | some v =>
      change (if some (some (v : V)) ∈ ({none} : Finset (Option (Option V))) then
          x (σ⁻¹ j) (some (some v)) else x j (some (some v))) =
        if some (some v) ∈ ({some none} : Finset (Option (Option {v // v ∉ X}))) then
          x (σ⁻¹ j) (some (some v)) else x j (some (some v))
      simp

variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

local instance : DecidableEq (ManyBody.RegionConfig β X) :=
  Fintype.decidablePiFintype

-- `inferInstance` for `DecidableEq (Config k ι₁)` exceeds the instance size limit otherwise.
local instance : Fintype {v // v ∉ X} := inferInstance

omit [DecidableEq C] in
/-- The literal Bell insertion in original physical coordinates is an isometry
when its inserted one-copy vector is a unit vector.
Source: area-law manuscript, `07-comparators.tex`, lines 283–308. -/
theorem isIsometry_bellInsertion (k : ℕ) (b : A → ℂ)
    (hb : ‖WithLp.toLp 2 b‖ = 1) :
    let e := bellInsertionCopyEquiv β X C R k
    Matrix.IsIsometry ((addedSiteInsertion ιe A k b).submatrix e id) := by
  intro e
  exact Matrix.IsIsometry.reindex _
    (isIsometry_addedSiteInsertion ιe A k b hb) e.symm (Equiv.refl _)

/-- The actual Bell insertion intertwines simultaneous copy permutations of
its original physical and compressed exterior coordinates.
Source: area-law manuscript, `05-replicas.tex`, lines 14–27, and
`07-comparators.tex`, lines 283–308. -/
theorem permOp_copyPerm_mul_bellInsertion (k : ℕ)
    (σ : Equiv.Perm (Fin k)) (b : A → ℂ) :
    let e := bellInsertionCopyEquiv β X C R k
    let J := (addedSiteInsertion ιe A k b).submatrix e id
    permOp (copyPerm ((v : Option (Option V)) → ι₀ v) k) σ * J =
      J * permOp (copyPerm ((v : Option {v // v ∉ X}) → ιe v) k) σ := by
  intro e J
  have hpull : (permOp (copyPerm ((v : Option (Option {v // v ∉ X})) → ι₁ v) k) σ).submatrix
      e e = permOp (copyPerm ((v : Option (Option V)) → ι₀ v) k) σ := by
    rw [permOp_of_intertwine e
      (fun τ x ↦ (bellInsertionCopyEquiv_copyPerm β X C R k τ x).symm)]
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← hpull]
  change (permOp (copyPerm ((v : Option (Option {v // v ∉ X})) → ι₁ v) k) σ).submatrix e e *
    (addedSiteInsertion ιe A k b).submatrix e id = _
  rw [Matrix.submatrix_mul_equiv, permOp_copyPerm_mul_addedSiteInsertion]
  exact Matrix.submatrix_mul _ _ e id id Function.bijective_id

/-- The actual Bell insertion intertwines the averaging projections onto the
simultaneous-copy symmetric subspaces. No norm condition is required.
Source: area-law manuscript, `05-replicas.tex`, lines 14–27, and
`07-comparators.tex`, lines 283–308 and 334–354. -/
theorem symProj_mul_bellInsertion (k : ℕ) (b : A → ℂ) :
    let e := bellInsertionCopyEquiv β X C R k
    let J := (addedSiteInsertion ιe A k b).submatrix e id
    symProj (copyPerm ((v : Option (Option V)) → ι₀ v) k) * J =
      J * symProj (copyPerm ((v : Option {v // v ∉ X}) → ιe v) k) := by
  intro e J
  dsimp only [J, e]
  simp only [symProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
    Matrix.mul_sum, permOp_copyPerm_mul_bellInsertion β X C R]

/-- The auxiliary R observable intertwines through the actual Bell insertion
for the same arbitrary label function on both sides. The C coordinate belongs
to the inserted Bell vector and is not identified with R.
Source: area-law manuscript, `07-comparators.tex`, `comparator:bell-pin`,
lines 283–308 and 334–354. -/
theorem labelObservable_mul_bellInsertion_auxiliary (k : ℕ)
    (f : IrrepLabel (Equiv.Perm (Fin k)) → ℝ) (b : A → ℂ) :
    let e := bellInsertionCopyEquiv β X C R k
    let J := (addedSiteInsertion ιe A k b).submatrix e id
    labelObservable (subsystemPerm k ι₀ {none}) f * J =
      J * labelObservable (subsystemPerm k ιe {none}) f := by
  intro e J
  have hpull : (labelObservable (subsystemPerm k ι₁ {some none}) f).submatrix
      e e = labelObservable (subsystemPerm k ι₀ {none}) f := by
    rw [labelObservable_eq_groupAlgebraRep, labelObservable_eq_groupAlgebraRep,
      groupAlgebraRep_of_intertwine e
        (fun σ x ↦ (bellInsertionCopyEquiv_subsystemPerm_auxiliary β X C R k σ x).symm)]
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← hpull]
  change (labelObservable (subsystemPerm k ι₁ {some none}) f).submatrix e e *
    (addedSiteInsertion ιe A k b).submatrix e id = _
  have haux : ({none} : Finset (Option {v // v ∉ X})).image some = {some none} := by simp
  rw [← haux, Matrix.submatrix_mul_equiv,
    labelObservable_mul_addedSiteInsertion_exterior]
  exact Matrix.submatrix_mul _ _ e id id Function.bijective_id

end TensorPower

end

end InsertionSymmetry

section SymmetricPinProjection

/-!
## The symmetric projection after the actual Bell insertion

Insert a unit Bell-coordinate vector by the specified tensor-power insertion
in the original physical coordinates. Conjugating the exterior symmetry
projection by this actual isometry gives an orthogonal projection on the
original coordinate space. The two auxiliary coordinate types remain
distinct, and zero copies are included.

The assertion is obtained from the existing finite-group symmetry projection
and the existing conjugation theorem for star projections. It introduces no
new range construction or hypothesis asserting that the insertion is an
isometry.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `07-comparators.tex`, lines 283–308,
  `comparator:pinned-metric`, at revision
  `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

-/

universe u

noncomputable section

namespace TensorPower

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (β : V → Type u) (X : Finset V) (C R : Type u)
variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

omit [DecidableEq C] in
/-- The literal Bell insertion carries the exterior symmetric projection to
an orthogonal projection in the original physical coordinates. Its isometry
property is derived from the unit norm of the inserted vector.

Source: area-law manuscript, `07-comparators.tex`, lines 283–308,
`comparator:pinned-metric`. -/
theorem isStarProjection_bellInsertion_symProj (k : ℕ)
    (b : (ManyBody.RegionConfig β X × C) → ℂ) (hb : ‖WithLp.toLp 2 b‖ = 1) :
    let e := bellInsertionCopyEquiv β X C R k
    let J := (addedSiteInsertion (ManyBody.compressedSiteSpace β X R)
      (ManyBody.RegionConfig β X × C) k b).submatrix e id
    let Pe := symProj (copyPerm
      ((v : Option {v // v ∉ X}) → ManyBody.compressedSiteSpace β X R v) k)
    IsStarProjection (J * Pe * Jᴴ) := by
  intro e J Pe
  have hJ : Jᴴ * J = 1 := isIsometry_bellInsertion β X C R k b hb
  have hU : Jᴴ * (Jᴴ)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hJ
  simpa only [Matrix.conjTranspose_conjTranspose] using
    IsStarProjection.conjTranspose_mul_mul_of_mul_conjTranspose_eq_one
      ((exists_labelProj_eq_symProj (G := Equiv.Perm (Fin k))
        (X := Config k (ManyBody.compressedSiteSpace β X R))).elim (fun l hl ↦
          Eq.mp (congrArg IsStarProjection (hl (copyPerm
            ((v : Option {v // v ∉ X}) → ManyBody.compressedSiteSpace β X R v) k)))
            ⟨labelProj_mul_self _ l, (isHermitian_labelProj _ l).isSelfAdjoint⟩)) Jᴴ hU

end TensorPower

end

end SymmetricPinProjection

section PinnedMetricCoordinates

/-!
## The metric factor on the pinned symmetric range

On the inserted symmetric range, complementary labels identify the far region `R`
together with the physical complement of `X ∪ U` with the exterior part of `U`.
Consequently the original squared three-factor metric acts on this range as the product
involving the exterior `U`, `U ∪ Y`, and `Y` regions, with every replica metric defined on
the original full family (`07-comparators.tex`, lines 283–308, `comparator:pinned-metric`).
-/

universe u

noncomputable section

namespace TensorPower

/-- Append an invariant symmetry projection to a rectangular intertwining. -/
private theorem intertwine_mul_projection
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B P : Matrix n n ℂ} {J : Matrix m n ℂ}
    (h : A * J = J * B) (hP : Commute B P) :
    A * (J * P) = (J * P) * B := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hP.eq, ← Matrix.mul_assoc]

/-- Rectangular intertwinings multiply without any commutation assumption. -/
private theorem intertwine_mul
    {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m m ℂ} {A' B' : Matrix n n ℂ} {K : Matrix m n ℂ}
    (hA : A * K = K * A') (hB : B * K = K * B') :
    (A * B) * K = K * (A' * B') := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (β : V → Type u) (X : Finset V) (C R : Type u)
variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

local notation "ι₀" => addedSiteSpace (addedSiteSpace β C) R
local notation "ιe" => ManyBody.compressedSiteSpace β X R
local notation "B" => ManyBody.RegionConfig β X × C

/-- The far region consists of `R` and the physical complement of `X ∪ U`. -/
private theorem bellFarRegion_eq_compl (U : Finset V) :
    insert none (((X ∪ U)ᶜ).image fun v ↦ some (some v)) =
      (insert (some none) ((X ∪ U).image fun v ↦ some (some v)))ᶜ := by
  ext o
  cases o with
  | none => simp
  | some o => cases o <;> simp [Finset.mem_image]

/-- On the Bell-inserted symmetric range, the far-region label is the exterior-`U` label:
full-system complementarity transported through the Bell insertion for every `f`.

Source: area-law manuscript, `07-comparators.tex`, lines 299–308,
`comparator:pinned-metric`. -/
theorem labelObservable_mul_bellInsertion_symProj_far (k : ℕ) (U : Finset V)
    (f : IrrepLabel (Equiv.Perm (Fin k)) → ℝ) (b : B → ℂ) :
    let e := bellInsertionCopyEquiv β X C R k
    let J := (addedSiteInsertion ιe B k b).submatrix e id
    let Pe := symProj (copyPerm ((v : Option {v // v ∉ X}) → ιe v) k)
    labelObservable (subsystemPerm k ι₀
        (insert none (((X ∪ U)ᶜ).image fun v ↦ some (some v)))) f * (J * Pe) =
      (J * Pe) * labelObservable (subsystemPerm k ιe (ManyBody.exteriorRegion X U)) f := by
  intro e J Pe
  let P := insert (some none) ((X ∪ U).image fun v ↦ some (some v))
  let P₀ := symProj (copyPerm ((v : Option (Option V)) → ι₀ v) k)
  have hsym : P₀ * J = J * Pe := symProj_mul_bellInsertion β X C R k b
  have hcompl : labelObservable (subsystemPerm k ι₀ Pᶜ) f * P₀ =
      labelObservable (subsystemPerm k ι₀ P) f * P₀ := by
    simpa only [compl_compl, P₀] using
      labelObservable_subsystemPerm_mul_symProj_compl ι₀ k Pᶜ f
  rw [bellFarRegion_eq_compl X U]
  calc
    labelObservable (subsystemPerm k ι₀ Pᶜ) f * (J * Pe) =
        labelObservable (subsystemPerm k ι₀ P) f * (J * Pe) := by
      rw [← hsym, ← Matrix.mul_assoc, hcompl, Matrix.mul_assoc, hsym]
    _ = _ := intertwine_mul_projection
      (labelObservable_mul_bellInsertion_withPin β X C R k U f b)
      (commute_labelObservable_symProj ιe k (ManyBody.exteriorRegion X U) f)

/-- The original metric factor agrees on the Bell-inserted symmetric range with the exterior
`U`, `U ∪ Y`, `Y` product. All six replica metrics in this identity use the same full-system
family and hence the same weights. The far region is `R` together with the physical
complement of `X ∪ U ∪ Y`.

Source: area-law manuscript, `07-comparators.tex`, lines 299–308,
`comparator:pinned-metric`. -/
theorem replicaMetric_factor_mul_bellInsertion_symProj
    [∀ v, Nonempty (ι₀ v)] {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (U Y : Finset V) (b : B → ℂ) :
    let e := bellInsertionCopyEquiv β X C R k
    let J := (addedSiteInsertion ιe B k b).submatrix e id
    let Pe := symProj (copyPerm ((v : Option {v // v ∉ X}) → ιe v) k)
    let W := replicaMetric ι₀ t k
    let P := insert (some none) ((X ∪ U).image fun v ↦ some (some v))
    let F := insert none (((X ∪ (U ∪ Y))ᶜ).image fun v ↦ some (some v))
    let E := fun Q : Finset V ↦ (Q \ X).image fun v ↦ some (some v)
    ((W P)⁻¹ * (W F)⁻¹ * W (E Y)) ^ 2 * (J * Pe) =
      ((W (E U))⁻¹ * (W (E (U ∪ Y)))⁻¹ * W (E Y)) ^ 2 * (J * Pe) := by
  intro e J Pe W P F E
  let K := J * Pe
  let w : IrrepLabel (Equiv.Perm (Fin k)) → ℝ := replicaLabelWeight ι₀ t
  let w' := fun l ↦ (w l)⁻¹
  let L := fun Q f ↦ labelObservable (subsystemPerm k ιe (ManyBody.exteriorRegion X Q)) f
  have hinv (Q : Finset (Option (Option V))) : (W Q)⁻¹ =
      labelObservable (subsystemPerm k ι₀ Q) w' :=
    labelObservable_inv _ (fun l ↦ (replicaLabelWeight_pos ι₀ ht l).ne')
  have hext (Q : Finset V) (f : IrrepLabel (Equiv.Perm (Fin k)) → ℝ) :
      labelObservable (subsystemPerm k ι₀ (E Q)) f * K = K * L Q f :=
    intertwine_mul_projection
      (labelObservable_mul_bellInsertion_exterior β X C R k Q f b)
      (commute_labelObservable_symProj ιe k (ManyBody.exteriorRegion X Q) f)
  have hP : (W P)⁻¹ * K = K * L U w' := by
    rw [hinv]
    exact intertwine_mul_projection
      (labelObservable_mul_bellInsertion_withPin β X C R k U w' b)
      (commute_labelObservable_symProj ιe k (ManyBody.exteriorRegion X U) w')
  have hF : (W F)⁻¹ * K = K * L (U ∪ Y) w' := by
    rw [hinv]
    exact labelObservable_mul_bellInsertion_symProj_far β X C R k (U ∪ Y) w' b
  have hY : W (E Y) * K = K * L Y w := hext Y w
  have hU : (W (E U))⁻¹ * K = K * L U w' := by
    rw [hinv]
    exact hext U w'
  have hUY : (W (E (U ∪ Y)))⁻¹ * K = K * L (U ∪ Y) w' := by
    rw [hinv]
    exact hext (U ∪ Y) w'
  have horiginal := intertwine_mul (intertwine_mul hP hF) hY
  have hexterior := intertwine_mul (intertwine_mul hU hUY) hY
  have hsquareOriginal := intertwine_mul horiginal horiginal
  have hsquareExterior := intertwine_mul hexterior hexterior
  simpa only [pow_two] using hsquareOriginal.trans hsquareExterior.symm

end TensorPower

end

end PinnedMetricCoordinates
