/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.Isometry.IsometricCompression
public import QICLean.ManyBody.Replica.Metric.LaminarBandMetrics
public import QICLean.Analysis.OperatorMean.FiniteTree
public import QICLean.Analysis.Isometry.IsometricDomainExtension
public import QICLean.Algebra.Matrix.MatrixCyclicPathSum

/-!
# Cross-band commutation in fixed symmetric coordinates

The original band factors have positive compressions on the full copy
symmetric space. Cross-status nesting implies commutation of the compressed
factors from distinct bands. Consequently their weighted mean roots
commute, with the same fixed coordinate isometry for every band and tree.

The far-region metric is the original metric on the complement of the
near and middle regions. Its replacement by a laminar factor is derived
on the symmetric space. Every label weight retains the original full
system dimension.

It also contains the following results.

* `TensorPower.replicaBandLabelPreservationConfigDecidableEq`,
  `TensorPower.replicaMetric_normalized_symProj_bandProduct_mem_original_labels`: original labels
  after the common band-product mean.
* `TensorPower.replicaSymmetricMeanTreeProduct_decidableEqConfig`,
  `TensorPower.replicaMetric_symProj_meanTree_eq_product`: the common-tree product in fixed
  symmetric coordinates.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  `06-transport.tex`, `transport:means` and lines 268–276;
  `07-comparators.tex`, `comparator:nesting`, `comparator:metrics`,
  lines 20–37 and 80–110, at revision
  `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section SymmetricBandCommute

open Matrix PermutationRepresentation
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TensorPower

variable {F : Type*} [Fintype F] [DecidableEq F]
variable (ι : F → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable [∀ f, Nonempty (ι f)]
variable {J : Type*}

local instance replicaSymmetricBandCommuteConfigDecidableEq (k : ℕ) :
    DecidableEq (Config k ι) := Fintype.decidablePiFintype

/-- The actual original band factors have positive definite compressions
in any fixed isometric coordinates on the simultaneous symmetric space.
Their compressions commute across distinct bands, as a consequence of the
original cross-status nesting. No commutation premise is required.

Source: area-law manuscript, `06-transport.tex`, lines 268–276;
`07-comparators.tex`, `comparator:nesting` and `comparator:metrics`,
lines 20–37 and 80–110. -/
theorem replicaMetric_symProj_compressions_posDef_commute
    (k n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = symProj (copyPerm ((f : F) → ι f) k))
    {t : ℝ} (ht : 0 ≤ t) (K : ℕ)
    (Q Y : J → Fin K → Finset F)
    (hdisj : ∀ j g, Disjoint (Q j g) (Y j g))
    (hnest : ∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) :
    let A := fun j g ↦ ((replicaMetric ι t k (Q j g))⁻¹ *
      (replicaMetric ι t k (Q j g ∪ Y j g)ᶜ)⁻¹ *
        replicaMetric ι t k (Y j g)) ^ 2
    let D := fun j g ↦ ((replicaMetric ι t k (Q j g))⁻¹ *
      (replicaMetric ι t k (Q j g ∪ Y j g))⁻¹ *
        replicaMetric ι t k (Y j g)) ^ 2
    let B := fun j g ↦ Zᴴ * A j g * Z
    (∀ j g, (B j g).PosDef ∧ A j g * Z = Z * B j g ∧
      D j g * Z = Z * B j g) ∧
      ∀ j j' g h, g ≠ h → Commute (B j g) (B j' h) := by
  intro A D B
  obtain ⟨hD, hcomm⟩ :=
    replicaPinnedBands_posDef_commute ι ht k K Q Y hdisj hnest
  have hleaf (j : J) (g : Fin K) :
      (B j g).PosDef ∧ A j g * Z = Z * B j g ∧
        D j g * Z = Z * B j g := by
    obtain ⟨_, hDP, hAP⟩ := replicaMetric_factors_symProj ι ht k (Q j g) (Y j g)
    exact ((hD j g).compression_of_projection_intertwine hZ hZZ hAP hDP).2
  refine ⟨hleaf, ?_⟩
  intro j j' g h hgh
  exact Matrix.commute_of_isometric_intertwine hZ
    (hleaf j g).2.2 (hleaf j' h).2.2 (hcomm j j' g h hgh)

/-- Mean roots of distinct actual compressed bands commute in the same
fixed symmetric coordinates. The trees may differ; repeated terminal
labels and zero edge weights are allowed.

Source: area-law manuscript, `06-transport.tex`, `transport:means`
and lines 268–276; `07-comparators.tex`, `comparator:nesting`. -/
theorem replicaMetric_symProj_meanTree_roots_commute
    (k n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = symProj (copyPerm ((f : F) → ι f) k))
    {t : ℝ} (ht : 0 ≤ t) (K : ℕ)
    (Q Y : J → Fin K → Finset F)
    (hdisj : ∀ j g, Disjoint (Q j g) (Y j g))
    (hnest : ∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) :
    let A := fun j g ↦ ((replicaMetric ι t k (Q j g))⁻¹ *
      (replicaMetric ι t k (Q j g ∪ Y j g)ᶜ)⁻¹ *
        replicaMetric ι t k (Y j g)) ^ 2
    let B := fun j g ↦ Zᴴ * A j g * Z
    (∀ (g : Fin K) (T : Matrix.MeanTree J), (T.eval (B · g)).PosDef) ∧
      ∀ (g h : Fin K), g ≠ h → ∀ T T' : Matrix.MeanTree J,
        Commute (T.eval (B · g)) (T'.eval (B · h)) := by
  intro A B
  obtain ⟨hleaf, hcomm⟩ :=
    replicaMetric_symProj_compressions_posDef_commute ι k n Z hZ hZZ ht K Q Y hdisj hnest
  refine ⟨fun g T ↦ Matrix.MeanTree.posDef_eval (fun j ↦ (hleaf j g).1) T, ?_⟩
  intro g h hgh T T'
  exact Matrix.MeanTree.commute_eval_eval (fun j ↦ (hleaf j g).1)
    (fun j ↦ (hleaf j h).1) (fun j j' ↦ hcomm j j' g h hgh) T T'

end TensorPower

end

end SymmetricBandCommute

section SymmetricMeanTreeProduct

/-!
## The common-tree product in fixed symmetric coordinates

The actual mean of the compressed ordered multiband leaves equals the
ordered product of the compressed band means. Every band uses the same
weighted tree, exactly as in the comparator proposition. The compression
identity is derived from the original band intertwiners.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `07-comparators.tex`, `comparator:metrics`,
  lines 99–121, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open Matrix PermutationRepresentation
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TensorPower

variable {F : Type*} [Fintype F] [DecidableEq F]
variable (ι : F → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable [∀ f, Nonempty (ι f)] {J : Type*}

local instance replicaSymmetricMeanTreeProduct_decidableEqConfig (k : ℕ) :
    DecidableEq (Config k ι) := Fintype.decidablePiFintype

/-- For the original nested regional metrics, compression of an ordered
leaf product equals the product of the actual band compressions, and
the same weighted tree commutes with this product. No product identity
or commutation hypothesis is supplied: both follow from the original
regional geometry and the fixed symmetric isometry. -/
theorem replicaMetric_symProj_meanTree_eq_product
    (k n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = symProj (copyPerm ((f : F) → ι f) k))
    {t : ℝ} (ht : 0 ≤ t) (K : ℕ)
    (Q Y : J → Fin K → Finset F)
    (hdisj : ∀ j g, Disjoint (Q j g) (Y j g))
    (hnest : ∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) :
    let A := fun j g => ((replicaMetric ι t k (Q j g))⁻¹ *
      (replicaMetric ι t k (Q j g ∪ Y j g)ᶜ)⁻¹ *
        replicaMetric ι t k (Y j g)) ^ 2
    let B := fun j g => Zᴴ * A j g * Z
    (∀ j, Zᴴ * (List.ofFn (A j)).prod * Z = (List.ofFn (B j)).prod) ∧
      ∀ T : MeanTree J,
        T.eval (fun j => Zᴴ * (List.ofFn (A j)).prod * Z) =
          (List.ofFn fun g => T.eval (B · g)).prod := by
  intro A B
  obtain ⟨hleaf, hcomm⟩ :=
    replicaMetric_symProj_compressions_posDef_commute ι k n Z hZ hZZ ht K Q Y hdisj hnest
  have hprod (j : J) :
      (List.ofFn (A j)).prod * Z = Z * (List.ofFn (B j)).prod :=
    Matrix.listProd_ofFn_intertwine Z (fun g ↦ (hleaf j g).2.1)
  have hcompression (j : J) :
      Zᴴ * (List.ofFn (A j)).prod * Z = (List.ofFn (B j)).prod := by
    rw [Matrix.mul_assoc, hprod, ← Matrix.mul_assoc, hZ, one_mul]
  refine ⟨hcompression, ?_⟩
  intro T
  simp_rw [hcompression]
  exact MeanTree.eval_listProd_ofFn (fun j g => (hleaf j g).1) hcomm T

end TensorPower

end

end SymmetricMeanTreeProduct

section SymmetricBandLabelPreservation

/-!
## Original labels after the common band-product mean

The matrix below is the ordered product of the band roots of one common
weighted tree. Its leaves are the actual original regional metric factors,
compressed by a single isometry onto simultaneous copy symmetry. Positivity,
normalization, symmetry and preservation of the original single-site labels
are conclusions, rather than additional hypotheses on the final vector.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `05-replicas.tex`, lines 101--103; `06-transport.tex`, lines 388--401;
`07-comparators.tex`, lines 421--443, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section
open Matrix PermutationRepresentation
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TensorPower

variable {F : Type*} [Fintype F] [DecidableEq F]
variable (ι : F → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable [∀ f, Nonempty (ι f)]

local instance replicaBandLabelPreservationConfigDecidableEq (k : ℕ) :
    DecidableEq (Config k ι) := Fintype.decidablePiFintype

/-- The normalized inverse power of the actual common-tree band product
retains each original single-site label. The geometric hypotheses are the
cross-status nesting in `07-comparators.tex`, `comparator:nesting`; label
preservation is used in `comparator:defect-mass`, lines 421--443. -/
theorem replicaMetric_normalized_symProj_bandProduct_mem_original_labels
    (k n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = symProj (copyPerm ((f : F) → ι f) k))
    {t : ℝ} (ht : 0 ≤ t) {J : Type*} (G : ℕ)
    (Q Y : J → Fin G → Finset F)
    (hdisj : ∀ j g, Disjoint (Q j g) (Y j g))
    (hnest : ∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h)
    (T : Matrix.MeanTree J) :
    let Pe := symProj (copyPerm ((f : F) → ι f) k)
    let A := fun j g ↦ ((replicaMetric ι t k (Q j g))⁻¹ *
      (replicaMetric ι t k (Q j g ∪ Y j g)ᶜ)⁻¹ *
        replicaMetric ι t k (Y j g)) ^ 2
    let B := fun j g ↦ Zᴴ * A j g * Z
    let M := (List.ofFn (fun g ↦ T.eval (B · g))).prod
    M.PosDef ∧ ∀ (s : ℝ) (ξ : EuclideanSpace ℂ (Config k ι)),
      ξ ≠ 0 → Pe *ᵥ ξ = ξ →
      let w := Matrix.toEuclideanLin (M ^ (-s)) (Matrix.toEuclideanLin Zᴴ ξ)
      let v := Matrix.toEuclideanLin Z ((‖w‖⁻¹ : ℂ) • w)
      w ≠ 0 ∧ ‖v‖ = 1 ∧ Pe *ᵥ v = v ∧
        ∀ (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k))),
          labelProj (subsystemPerm k ι {a}) ell *ᵥ ξ = ξ →
          labelProj (subsystemPerm k ι {a}) ell *ᵥ v = v := by
  intro Pe A B M
  have hM : M.PosDef :=
    (replicaMetric_symProj_meanTree_roots_commute ι k n Z hZ hZZ ht G Q Y
      hdisj hnest).elim (fun hroot hcomm ↦
        Matrix.MeanTree.posDef_listProd_ofFn (fun g ↦ hroot g T)
          (fun g h hgh ↦ hcomm g h hgh T T))
  refine ⟨hM, fun s ξ hξ hPξ ↦ ?_⟩
  intro w v
  have hPZ : Pe * Z = Z := by
    dsimp only [Pe]
    rw [← hZZ, Matrix.mul_assoc, hZ, Matrix.mul_one]
  have hrecover : Z *ᵥ (Zᴴ *ᵥ ξ) = ξ :=
    (Matrix.mulVec_mulVec ξ.ofLp Z Zᴴ).trans
      ((congrArg (fun H ↦ H *ᵥ ξ.ofLp) hZZ).trans hPξ)
  have hcoords : Matrix.toEuclideanLin Zᴴ ξ ≠ 0 :=
    fun h ↦ hξ (WithLp.ofLp_injective 2
      (hrecover.symm.trans
        ((congrArg (fun η : Fin n → ℂ ↦ Z *ᵥ η)
          (congrArg WithLp.ofLp h)).trans (Matrix.mulVec_zero Z))))
  have hw : w ≠ 0 :=
    fun h ↦ hcoords (WithLp.ofLp_injective 2
      ((hM.rpow (-s)).mulVec_injective
        ((congrArg WithLp.ofLp h).trans (Matrix.mulVec_zero (M ^ (-s))).symm)))
  have hv : ‖v‖ = 1 :=
    (Matrix.norm_toLp_mulVec_of_isometry Z hZ ((‖w‖⁻¹ : ℂ) • w)).trans
      (norm_smul_inv_norm (𝕜 := ℂ) hw)
  have hPv : Pe *ᵥ v = v :=
    (Matrix.mulVec_mulVec (((‖w‖⁻¹ : ℂ) • w).ofLp) Pe Z).trans
      (congrArg (fun H ↦ H *ᵥ (((‖w‖⁻¹ : ℂ) • w).ofLp)) hPZ)
  have hsingle (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k)))
      (S : Finset F) (f : IrrepLabel (Equiv.Perm (Fin k)) → ℝ) :
      Commute (labelProj (subsystemPerm k ι {a}) ell)
        (labelObservable (subsystemPerm k ι S) f) :=
    Commute.sum_right Finset.univ _ _ fun ell' _ ↦
      (if ha : a ∈ S then
        commute_labelProj_subsystemPerm_of_subset ι k
          (Finset.singleton_subset_iff.mpr ha) ell ell'
      else
        commute_labelProj_subsystemPerm_of_disjoint ι k
          (Finset.disjoint_singleton_left.mpr ha) ell ell').smul_right (f ell' : ℂ)
  have hsinglePe (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
      Commute (labelProj (subsystemPerm k ι {a}) ell) Pe :=
    (exists_labelProj_eq_symProj (G := Equiv.Perm (Fin k)) (X := Config k ι)).elim
      (fun ell₀ hell₀ ↦ Eq.mp
        (congrArg (fun H ↦ Commute (labelProj (subsystemPerm k ι {a}) ell) H)
          ((congrArg (fun ψ ↦ labelProj ψ ell₀) (subsystemPerm_univ k ι)).trans
            (hell₀ (copyPerm ((f : F) → ι f) k))))
        (commute_labelProj_subsystemPerm_of_subset ι k (Finset.subset_univ _) ell ell₀))
  have hsingleZ (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
      labelProj (subsystemPerm k ι {a}) ell * Z =
        Z * (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z) :=
    ((Matrix.mul_assoc Z (Zᴴ * labelProj (subsystemPerm k ι {a}) ell) Z).symm.trans
      ((congrArg (fun H ↦ H * Z)
        (Matrix.mul_assoc Z Zᴴ (labelProj (subsystemPerm k ι {a}) ell)).symm).trans
        ((congrArg (fun H ↦ H * labelProj (subsystemPerm k ι {a}) ell * Z) hZZ).trans
          ((congrArg (fun H ↦ H * Z) (hsinglePe a ell).eq.symm).trans
            ((Matrix.mul_assoc (labelProj (subsystemPerm k ι {a}) ell) Pe Z).trans
              (congrArg (fun H ↦ labelProj (subsystemPerm k ι {a}) ell * H) hPZ)))))).symm
  have hsingleA (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k))) (j : J) (g : Fin G) :
      Commute (labelProj (subsystemPerm k ι {a}) ell) (A j g) := by
    simpa only [A, replicaMetric,
      labelObservable_inv (subsystemPerm k ι (Q j g))
        (fun l ↦ (replicaLabelWeight_pos ι ht l).ne'),
      labelObservable_inv (subsystemPerm k ι (Q j g ∪ Y j g)ᶜ)
        (fun l ↦ (replicaLabelWeight_pos ι ht l).ne')] using
      (((hsingle a ell (Q j g) (fun l ↦ (replicaLabelWeight ι t l)⁻¹)).mul_right
        (hsingle a ell (Q j g ∪ Y j g)ᶜ (fun l ↦ (replicaLabelWeight ι t l)⁻¹))).mul_right
          (hsingle a ell (Y j g) (replicaLabelWeight ι t))).pow_right 2
  have hsingleB (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k))) (j : J) (g : Fin G) :
      Commute (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z) (B j g) :=
    Matrix.commute_of_isometric_intertwine hZ (hsingleZ a ell)
      ((replicaMetric_symProj_compressions_posDef_commute ι k n Z hZ hZZ ht G Q Y
        hdisj hnest).1 j g).2.1 (hsingleA a ell j g)
  have hsingleM (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
      Commute (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z) M :=
    Commute.list_prod_right _ _ fun H hH ↦
      (List.mem_ofFn.mp hH).elim fun g hg ↦ hg ▸
        Matrix.MeanTree.commute_eval_right
          (fun j ↦ ((replicaMetric_symProj_compressions_posDef_commute ι k n Z hZ hZZ
            ht G Q Y hdisj hnest).1 j g).1)
          (fun j ↦ hsingleB a ell j g) T
  have hsingleCoords (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k)))
      (hlabel : labelProj (subsystemPerm k ι {a}) ell *ᵥ ξ = ξ) :
      (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z) *ᵥ (Zᴴ *ᵥ ξ) = Zᴴ *ᵥ ξ := by
    simp only [← Matrix.mulVec_mulVec, hrecover, hlabel]
  have hsingleW (a : F) (ell : IrrepLabel (Equiv.Perm (Fin k)))
      (hlabel : labelProj (subsystemPerm k ι {a}) ell *ᵥ ξ = ξ) :
      (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z) *ᵥ w = w :=
    (Matrix.mulVec_mulVec (Zᴴ *ᵥ ξ.ofLp)
      (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z) (M ^ (-s))).trans
      ((congrArg (fun H ↦ H *ᵥ (Zᴴ *ᵥ ξ.ofLp))
        (hM.commute_rpow_left (hsingleM a ell).symm (-s)).symm.eq).trans
        ((Matrix.mulVec_mulVec (Zᴴ *ᵥ ξ.ofLp) (M ^ (-s))
          (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z)).symm.trans
          (congrArg (fun η ↦ (M ^ (-s)) *ᵥ η) (hsingleCoords a ell hlabel))))
  exact ⟨hw, hv, hPv, fun a ell hlabel ↦
    (Matrix.mulVec_mulVec (((‖w‖⁻¹ : ℂ) • w).ofLp)
      (labelProj (subsystemPerm k ι {a}) ell) Z).trans
      ((congrArg (fun H ↦ H *ᵥ (((‖w‖⁻¹ : ℂ) • w).ofLp))
        (hsingleZ a ell)).trans
        ((Matrix.mulVec_mulVec (((‖w‖⁻¹ : ℂ) • w).ofLp) Z
          (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z)).symm.trans
          (congrArg (fun η : Fin n → ℂ ↦ Z *ᵥ η)
            ((Matrix.mulVec_smul (Zᴴ * labelProj (subsystemPerm k ι {a}) ell * Z)
              (‖w‖⁻¹ : ℂ) w.ofLp).trans
              (congrArg (fun η : Fin n → ℂ ↦ (‖w‖⁻¹ : ℂ) • η)
                (hsingleW a ell hlabel))))))⟩

end TensorPower

end

end SymmetricBandLabelPreservation
