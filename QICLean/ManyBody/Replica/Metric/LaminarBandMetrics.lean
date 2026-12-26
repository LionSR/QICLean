/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Metric.Metric
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.Order.PosSemidefCommute
import QICLean.Representation.TensorPower.SchurLabelCommutation

/-!
# Replica metrics for nested regional bands

The inner regions, disjoint bands, and their unions form a laminar family.
Their central replica metrics therefore give positive ordered products.
The same cross-status nesting makes factors from distinct bands commute.
On the simultaneous symmetric space, complementary subsystem labels
identify the original far-region factor with the laminar factor.

Every weight is evaluated with the original full local family. Neither a
cutoff nor a selected label is required for these operator identities.

Source: *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `05-replicas.tex`, Lemma 6.2; `06-transport.tex`,
lines 268–276; `07-comparators.tex`, `comparator:nesting` and
`comparator:pinned-metric`, lines 20–37, 299–308 and 367–378, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

noncomputable section
open Matrix PermutationRepresentation
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TensorPower

variable {F : Type*} [Fintype F] [DecidableEq F]
  (ι : F → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
  [∀ f, Nonempty (ι f)]

omit [Fintype F] in
/-- The regions of a band and those of a band around it are nested or disjoint. -/
private theorem subset_or_disjoint_of_union_subset {U Y U' Y' A B : Finset F}
    (h : U ∪ Y ⊆ U') (hd : Disjoint U' Y') (hA : A = U ∨ A = Y ∨ A = U ∪ Y)
    (hB : B = U' ∨ B = Y' ∨ B = U' ∪ Y') : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  have hA' : A ⊆ U' := by
    rcases hA with rfl | rfl | rfl
    exacts [Finset.subset_union_left.trans h, Finset.subset_union_right.trans h, h]
  rcases hB with rfl | rfl | rfl
  exacts [Or.inl hA', Or.inr (Or.inr (hd.mono_left hA')),
    Or.inl (hA'.trans Finset.subset_union_left)]

omit [Fintype F] in
/-- Successive disjoint bands form a laminar family, including their inner
regions and inner-region unions.

Source: area-law manuscript, `07-comparators.tex`, `comparator:nesting`
and lines 364–367. -/
theorem replicaBandRegions_subset_or_disjoint {K : ℕ} (U Y : Fin K → Finset F)
    (hdisj : ∀ g, Disjoint (U g) (Y g))
    (hnest : ∀ g h, g < h → U g ∪ Y g ⊆ U h)
    {g h : Fin K} {R S : Finset F}
    (hR : R = U g ∨ R = Y g ∨ R = U g ∪ Y g)
    (hS : S = U h ∨ S = Y h ∨ S = U h ∪ Y h) :
    R ⊆ S ∨ S ⊆ R ∨ Disjoint R S := by
  rcases lt_trichotomy g h with hgh | rfl | hhg
  · exact subset_or_disjoint_of_union_subset (hnest g h hgh) (hdisj h) hR hS
  · rcases hR with rfl | rfl | rfl <;> rcases hS with rfl | rfl | rfl
    all_goals first
      | exact Or.inl (Finset.Subset.refl _)
      | exact Or.inl Finset.subset_union_left
      | exact Or.inl Finset.subset_union_right
      | exact Or.inr (Or.inl Finset.subset_union_left)
      | exact Or.inr (Or.inl Finset.subset_union_right)
      | exact Or.inr (Or.inr (hdisj g))
      | exact Or.inr (Or.inr (hdisj g).symm)
  · rcases subset_or_disjoint_of_union_subset (hnest h g hhg) (hdisj g) hS hR with
      hSR | hRS | hd
    · exact Or.inr (Or.inl hSR)
    · exact Or.inl hRS
    · exact Or.inr (Or.inr hd.symm)

/-- The factors of two bands commute when their regions are pairwise nested or disjoint. -/
private theorem commute_pinnedFactor {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {U Y U' Y' : Finset F}
    (h : ∀ {A B : Finset F}, A = U ∨ A = Y ∨ A = U ∪ Y → B = U' ∨ B = Y' ∨ B = U' ∪ Y' →
      A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    Commute ((replicaMetric ι t k U)⁻¹ * (replicaMetric ι t k (U ∪ Y))⁻¹ * replicaMetric ι t k Y)
      ((replicaMetric ι t k U')⁻¹ * (replicaMetric ι t k (U' ∪ Y'))⁻¹ *
        replicaMetric ι t k Y') := by
  have hinv (Q : Finset F) : (replicaMetric ι t k Q)⁻¹ =
      labelObservable (subsystemPerm k ι Q) (fun l ↦ (replicaLabelWeight ι t l)⁻¹) :=
    labelObservable_inv _ (fun l ↦ (replicaLabelWeight_pos ι ht l).ne')
  simp only [hinv]
  refine .mul_left (.mul_left ?_ ?_) ?_ <;> refine .mul_right (.mul_right ?_ ?_) ?_ <;>
    refine commute_labelObservables_subsystemPerm_of_laminar ι k ?_ _ _ <;>
    exact h (by simp) (by simp)

/-- The actual ordered pinned leaf is positive definite. Positivity of each
metric, inverse, and product is derived from the replica weights and the
within-leaf region relations; no positivity certificate is supplied.

Source: OpenAI area-law manuscript, `07-comparators.tex`,
`comparator:pinned-metric`, and lines 367–378, where the positive leaf metrics
are combined by the matrix mean and spectral Jensen. -/
theorem posDef_replicaPinnedLeaf {t : ℝ} (ht : 0 ≤ t) (k K : ℕ)
    (U Y : Fin K → Finset F) (hdisj : ∀ g, Disjoint (U g) (Y g))
    (hnest : ∀ g h, g < h → U g ∪ Y g ⊆ U h) :
    (List.ofFn fun g : Fin K ↦
      ((replicaMetric ι t k (U g))⁻¹ *
        (replicaMetric ι t k (U g ∪ Y g))⁻¹ *
          replicaMetric ι t k (Y g)) ^ 2).prod.PosDef := by
  classical
  let W : Finset F → Matrix (Config k ι) (Config k ι) ℂ := replicaMetric ι t k
  let root : Fin K → Matrix (Config k ι) (Config k ι) ℂ := fun g ↦
    (W (U g))⁻¹ * (W (U g ∪ Y g))⁻¹ * W (Y g)
  have hrootComm (g h : Fin K) : Commute (root g) (root h) :=
    commute_pinnedFactor ι ht k (replicaBandRegions_subset_or_disjoint U Y hdisj hnest)
  have hroot (g : Fin K) : (root g).PosDef := by
    have hinv (Q : Finset F) : (W Q)⁻¹ = labelObservable (subsystemPerm k ι Q)
        (fun l ↦ (replicaLabelWeight ι t l)⁻¹) :=
      labelObservable_inv _ (fun l ↦ (replicaLabelWeight_pos ι ht l).ne')
    refine ((posDef_replicaMetric ι ht k (U g)).inv.mul_of_commute
      (posDef_replicaMetric ι ht k (U g ∪ Y g)).inv ?_).mul_of_commute
        (posDef_replicaMetric ι ht k (Y g)) (.mul_left ?_ ?_) <;>
      simp only [W, hinv] <;>
        refine commute_labelObservables_subsystemPerm_of_laminar ι k ?_ _ _ <;>
      exact replicaBandRegions_subset_or_disjoint U Y hdisj hnest (g := g) (h := g)
        (by simp) (by simp)
  let l := List.ofFn fun g : Fin K ↦ root g ^ 2
  have hpos : ∀ A ∈ l, A.PosSemidef :=
    List.forall_mem_ofFn_iff.mpr fun g ↦ (hroot g).posSemidef.pow 2
  have hcomm : l.Pairwise fun A B ↦ A * B = B * A := by
    apply List.pairwise_ofFn.mpr
    intro g h _
    exact ((hrootComm g h).pow_left 2 |>.pow_right 2).eq
  have hunit : IsUnit l.prod := List.prod_isUnit
    (List.forall_mem_ofFn_iff.mpr fun g ↦ (hroot g).isUnit.pow 2)
  exact (Matrix.posSemidef_list_prod hpos hcomm).posDef_iff_isUnit.mpr hunit

/-- The actual squared factor for one disjoint band is positive definite.
This is the one-band case of the positive pinned product leaf; all replica
weights are evaluated on the original full-system family.

Source: OpenAI area-law manuscript, `07-comparators.tex`,
`comparator:pinned-metric`, and lines 367–378. -/
theorem posDef_replicaPinnedFactor {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (U Y : Finset F) (hUY : Disjoint U Y) :
    (((replicaMetric ι t k U)⁻¹ * (replicaMetric ι t k (U ∪ Y))⁻¹ *
      replicaMetric ι t k Y) ^ 2).PosDef := by
  have h := posDef_replicaPinnedLeaf ι ht k 1
    (fun _ ↦ U) (fun _ ↦ Y) (fun _ ↦ hUY)
    (fun a b hab ↦ False.elim (by
      simp only [Subsingleton.elim a b, lt_self_iff_false] at hab))
  simpa using h

variable {J : Type*}

/-- The actual band inputs are positive definite, and inputs from different
bands commute even when their status labels differ.

Source: area-law manuscript, `06-transport.tex`, lines 268–276;
`07-comparators.tex`, `comparator:nesting` and `comparator:pinned-metric`,
lines 20–37 and 367–378. -/
theorem replicaPinnedBands_posDef_commute {t : ℝ} (ht : 0 ≤ t) (k K : ℕ)
    (U Y : J → Fin K → Finset F)
    (hdisj : ∀ j g, Disjoint (U j g) (Y j g))
    (hnest : ∀ j j' g h, g < h → U j g ∪ Y j g ⊆ U j' h) :
    let D := fun j g ↦ ((replicaMetric ι t k (U j g))⁻¹ *
      (replicaMetric ι t k (U j g ∪ Y j g))⁻¹ * replicaMetric ι t k (Y j g)) ^ 2
    (∀ j g, (D j g).PosDef) ∧
      ∀ j j' g h, g ≠ h → Commute (D j g) (D j' h) := by
  classical
  intro D
  have hforward (j j' : J) (g h : Fin K) (hgh : g < h) : Commute (D j g) (D j' h) :=
    ((commute_pinnedFactor ι ht k (subset_or_disjoint_of_union_subset (hnest j j' g h hgh)
      (hdisj j' h))).pow_left 2).pow_right 2
  refine ⟨fun j g ↦ posDef_replicaPinnedFactor ι ht k (U j g) (Y j g) (hdisj j g),
    fun j j' g h hgh ↦ ?_⟩
  rcases lt_or_gt_of_ne hgh with hlt | hgt
  · exact hforward j j' g h hlt
  · exact (hforward j' j h g hgt).symm

/-- The original far-region factor and its complementary laminar factor
have the same action on the actual symmetric space. No relation between Q
and Y is required for this algebraic identity; all weights belong to the
same original full-system family.

Source: area-law manuscript, `05-replicas.tex`, Lemma 6.2,
`replicas:metric`; `07-comparators.tex`, lines 299–308. -/
theorem replicaMetric_factors_symProj {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (Q Y : Finset F) :
    let Pe := symProj (copyPerm ((f : F) → ι f) k)
    let W := replicaMetric ι t k
    let A := ((W Q)⁻¹ * (W (Q ∪ Y)ᶜ)⁻¹ * W Y) ^ 2
    let D := ((W Q)⁻¹ * (W (Q ∪ Y))⁻¹ * W Y) ^ 2
    Commute A Pe ∧ Commute D Pe ∧ A * Pe = Pe * D := by
  intro Pe W A D
  let w : IrrepLabel (Equiv.Perm (Fin k)) → ℝ := replicaLabelWeight ι t
  have hinv (Z : Finset F) : (W Z)⁻¹ =
      labelObservable (subsystemPerm k ι Z) (fun l ↦ (w l)⁻¹) :=
    labelObservable_inv _ (fun l ↦ (replicaLabelWeight_pos ι ht l).ne')
  have hc (Z : Finset F) : Commute (W Z) Pe :=
    commute_labelObservable_symProj ι k Z w
  have hci (Z : Finset F) : Commute (W Z)⁻¹ Pe := by
    rw [hinv]
    exact commute_labelObservable_symProj ι k Z (fun l ↦ (w l)⁻¹)
  have hcompl (Z : Finset F) : (W Zᶜ)⁻¹ * Pe = (W Z)⁻¹ * Pe := by
    rw [hinv, hinv]
    simpa only [compl_compl] using
      labelObservable_subsystemPerm_mul_symProj_compl ι k Zᶜ (fun l ↦ (w l)⁻¹)
  have hQ : SemiconjBy Pe (W Q)⁻¹ (W Q)⁻¹ := (hci Q).symm
  have hY : SemiconjBy Pe (W Y) (W Y) := (hc Y).symm
  have hF : SemiconjBy Pe (W (Q ∪ Y))⁻¹ (W (Q ∪ Y)ᶜ)⁻¹ :=
    (hci (Q ∪ Y)).symm.eq.trans (hcompl (Q ∪ Y)).symm
  exact ⟨(((hci Q).mul_left (hci (Q ∪ Y)ᶜ)).mul_left (hc Y)).pow_left 2,
    (((hci Q).mul_left (hci (Q ∪ Y))).mul_left (hc Y)).pow_left 2,
    (((hQ.mul_right hF).mul_right hY).pow_right 2).eq.symm⟩


end TensorPower
