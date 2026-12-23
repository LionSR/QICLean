/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Bounds
public import QICLean.ManyBody.Entropy.Filter.ChainEnergy
public import QICLean.ManyBody.Sites.OperatorSchmidtRank
public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import QICLean.Analysis.Subspace.ViableSubspaceTensorTransport

/-!
# Operator Schmidt rank of ordered local products

Across a cut, each crossing occurrence contributes the square of the dimension
on its inside support. One-sided occurrences do not increase the rank bound.
The exponent counts occurrences, so repeated letters retain their multiplicities.
No commutation, positivity, state or spectral hypothesis is needed.

This is the word-decomposition step in LVV, arXiv:1307.5143v1, equation
e:decomp, lines 584–588, and AKLV, arXiv:1301.1162v1, Lemma l:agsp,
lines 646–653. Polynomial collection and the final polynomial rank estimates
are separate results.

**Local fix (paired indices):** The two local factors in the matrix-unit
expansion are indexed by the same pair. The independently indexed expression
printed at LVV line 584 would have rank at most one; the correction and a
positive-contraction example are recorded in
`docs/paper-gaps/lvv13_paired_matrix_decomposition.tex`.

Also includes the merged declarations for: Tensor coordinates of two disjoint regions.
-/

@[expose] public section

section SupportedOperatorSchmidtWordsSection

open scoped BigOperators Kronecker

namespace Entropy

open Classical in
/-- Weighted support bound for an ordered product. LVV,
arXiv:1307.5143v1, equation e:decomp, lines 584–588; AKLV,
arXiv:1301.1162v1, Lemma l:agsp, lines 646–653. -/
theorem operatorSchmidtRank_cutOperator_list_prod_le
    {V κ : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (A : Finset V) (X : κ → Finset V)
    (P : κ → Matrix (V → Fin q) (V → Fin q) ℂ)
    (hP : ∀ t, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (P t) (X t))
    (w : List κ) :
    Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) A ((w.map P).prod)) ≤
      q ^ (2 * (((w.filter (fun t => ¬ (X t ⊆ A ∨ Disjoint (X t) A))).map
        (fun t => (X t ∩ A).card)).sum)) := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.filter_nil, List.sum_nil,
      Nat.mul_zero, pow_zero]
    have h1 := one_mem (ManyBody.supportedOperators (fun _ : V ↦ Fin q) (∅ : Finset V))
    exact h1.operatorSchmidtRank_cutOperator_le_one (A := A) (Or.inl (Finset.empty_subset A))
  | cons t w ih =>
    simp only [List.map_cons, List.prod_cons, cutOperator_mul]
    by_cases hside : X t ⊆ A ∨ Disjoint (X t) A
    case neg =>
      simp only [List.filter_cons, decide_eq_true_eq, hside, not_false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons]
      have hhead : Matrix.operatorSchmidtRank (ManyBody.cutOperator A (P t)) ≤
          q ^ (2 * (X t ∩ A).card) := by
        simpa only [Finset.prod_const, ← pow_mul, Nat.mul_comm] using
          (hP t).operatorSchmidtRank_cutOperator_le (A := A)
      simpa only [← pow_add, Nat.mul_add] using
        (Matrix.operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul hhead ih)
    simp only [List.filter_cons, decide_eq_true_eq, hside, not_true_eq_false,
      ↓reduceIte]
    simpa only [one_mul] using
      (Matrix.operatorSchmidtRank_mul_le _ _).trans
        (Nat.mul_le_mul ((hP t).operatorSchmidtRank_cutOperator_le_one hside) ih)

end Entropy

end SupportedOperatorSchmidtWordsSection

section RegionTensorSplittingSection

open scoped TensorProduct

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual tensor coordinates of a disjoint union. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
noncomputable def unionTensorCoordinates (q : ℕ) (A B : Finset V) (h : Disjoint A B) :
    EuclideanSpace ℂ (↥(A ∪ B) → Fin q) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (A → Fin q) ⊗[ℂ] EuclideanSpace ℂ (B → Fin q) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (ManyBody.regionUnionEquiv (β := (fun _ : V ↦ Fin q)) h)).trans
      (Submodule.euclideanTensorEquiv _ _)

/-- The actual complement of the first region, split into the second region
and the exterior of their union. Supporting ALVV, arXiv:1602.08828v2,
Lemma `l:t`, lines 500–523. -/
noncomputable def exteriorTensorCoordinates (q : ℕ) (A B : Finset V) (h : Disjoint A B) :
    EuclideanSpace ℂ ({v // v ∉ A} → Fin q) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (B → Fin q) ⊗[ℂ] EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (ManyBody.complementUnionEquiv (fun _ : V ↦ Fin q) A B h)).trans
      (Submodule.euclideanTensorEquiv _ _)

/-- The exterior of the second region, with the original order of the
union retained. Supporting ALVV, arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
noncomputable def rightExteriorTensorCoordinates (q : ℕ) (A B : Finset V)
    (h : Disjoint A B) :
    EuclideanSpace ℂ ({v // v ∉ B} → Fin q) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (A → Fin q) ⊗[ℂ] EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((ManyBody.complementUnionEquiv (fun _ : V ↦ Fin q) B A h.symm).trans
      ((Equiv.refl _).prodCongr
        (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_comm])
          (Equiv.refl (Fin q)))))).trans
    (Submodule.euclideanTensorEquiv _ _)

/-- Product coordinates in the exterior of the second region. Supporting
ALVV, arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
lemma rightExteriorTensorCoordinates_symm_tmul_apply (q : ℕ) (A B : Finset V)
    (h : Disjoint A B) (x : EuclideanSpace ℂ (A → Fin q))
    (z : EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q)) (c : {v // v ∉ B} → Fin q) :
    let e := (ManyBody.complementUnionEquiv (fun _ : V ↦ Fin q) B A h.symm).trans
      ((Equiv.refl _).prodCongr
        (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_comm])
          (Equiv.refl (Fin q))))
    (rightExteriorTensorCoordinates q A B h).symm (x ⊗ₜ[ℂ] z) c =
      x (e c).1 * z (e c).2 :=
  Submodule.euclideanTensorEquiv_reindex_symm_tmul _ x z c

/-- The original vector in the actual region/exterior split is the product
of its two factors in configuration coordinates. Supporting ALVV,
arXiv:1602.08828v2, Definition `d:vs`, lines 433–440. -/
lemma regionTensorCoordinates_symm_tmul_apply (q : ℕ) (A : Finset V)
    (x : EuclideanSpace ℂ (A → Fin q)) (y : EuclideanSpace ℂ ({v // v ∉ A} → Fin q))
    (c : V → Fin q) :
    (regionTensorCoordinates q A).symm (x ⊗ₜ[ℂ] y) c =
      x (fun v ↦ c v) * y (fun v ↦ c v) := by
  exact Submodule.euclideanTensorEquiv_reindex_symm_tmul
    (ManyBody.cutEquiv (fun _ : V ↦ Fin q) A) x y c

omit [Fintype V] in
/-- Product coordinates in the actual union split. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
lemma unionTensorCoordinates_symm_tmul_apply (q : ℕ) (A B : Finset V)
    (h : Disjoint A B) (x : EuclideanSpace ℂ (A → Fin q))
    (y : EuclideanSpace ℂ (B → Fin q)) (c : ↥(A ∪ B) → Fin q) :
    (unionTensorCoordinates q A B h).symm (x ⊗ₜ[ℂ] y) c =
      x ((ManyBody.regionUnionEquiv (β := (fun _ : V ↦ Fin q)) h) c).1 *
        y ((ManyBody.regionUnionEquiv (β := (fun _ : V ↦ Fin q)) h) c).2 :=
  Submodule.euclideanTensorEquiv_reindex_symm_tmul _ x y c

/-- Product coordinates in the actual split complement. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
lemma exteriorTensorCoordinates_symm_tmul_apply (q : ℕ) (A B : Finset V)
    (h : Disjoint A B) (y : EuclideanSpace ℂ (B → Fin q))
    (z : EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q)) (c : {v // v ∉ A} → Fin q) :
    (exteriorTensorCoordinates q A B h).symm (y ⊗ₜ[ℂ] z) c =
      y ((ManyBody.complementUnionEquiv (fun _ : V ↦ Fin q) A B h) c).1 *
        z ((ManyBody.complementUnionEquiv (fun _ : V ↦ Fin q) A B h) c).2 :=
  Submodule.euclideanTensorEquiv_reindex_symm_tmul _ y z c

/-- The union/exterior split with its two regional factors kept separate.
Supporting ALVV, arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
noncomputable def threeRegionTensorCoordinates (q : ℕ) (A B : Finset V)
    (h : Disjoint A B) :
    EuclideanSpace ℂ (V → Fin q) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (A → Fin q) ⊗[ℂ] EuclideanSpace ℂ (B → Fin q)) ⊗[ℂ]
        EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q) :=
  (regionTensorCoordinates q (A ∪ B)).trans
    (TensorProduct.congrIsometry (unionTensorCoordinates q A B h)
      (LinearIsometryEquiv.refl ℂ _))

/-- Splitting the union, or first splitting the first region and then its
complement, gives exactly the same three tensor factors. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
lemma threeRegionTensorCoordinates_assoc (q : ℕ) (A B : Finset V) (h : Disjoint A B) :
    (threeRegionTensorCoordinates q A B h).trans
      (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (A → Fin q))
        (EuclideanSpace ℂ (B → Fin q)) (EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q))) =
      (regionTensorCoordinates q A).trans
        (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _)
          (exteriorTensorCoordinates q A B h)) := by
  let f := (threeRegionTensorCoordinates q A B h).trans
    (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (A → Fin q))
      (EuclideanSpace ℂ (B → Fin q)) (EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q)))
  let g := (regionTensorCoordinates q A).trans
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _)
      (exteriorTensorCoordinates q A B h))
  have hsymm : f.symm = g.symm := by
    apply LinearIsometryEquiv.ext
    intro t
    induction t with
    | tmul x yz =>
      induction yz with
      | tmul y z =>
        ext c
        simp [f, g, TensorProduct.congrIsometry_symm, threeRegionTensorCoordinates,
          regionTensorCoordinates_symm_tmul_apply, unionTensorCoordinates_symm_tmul_apply,
          exteriorTensorCoordinates_symm_tmul_apply, ManyBody.regionUnionEquiv,
          ManyBody.complementUnionEquiv, mul_assoc]
      | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | add v w hv hw => simp only [map_add, hv, hw]
  have hinv := congrArg LinearIsometryEquiv.symm hsymm
  simpa only [LinearIsometryEquiv.symm_symm] using hinv

/-- The second-region split gives the same actual three-factor coordinates,
after exchanging the two retained factors. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:t`, lines 500–523. -/
lemma threeRegionTensorCoordinates_comm_assoc (q : ℕ) (A B : Finset V)
    (h : Disjoint A B) :
    ((threeRegionTensorCoordinates q A B h).trans
      (TensorProduct.congrIsometry
        (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ (A → Fin q))
          (EuclideanSpace ℂ (B → Fin q))) (LinearIsometryEquiv.refl ℂ _))).trans
      (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (B → Fin q))
        (EuclideanSpace ℂ (A → Fin q)) (EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q))) =
      (regionTensorCoordinates q B).trans
        (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _)
          (rightExteriorTensorCoordinates q A B h)) := by
  let f := ((threeRegionTensorCoordinates q A B h).trans
    (TensorProduct.congrIsometry
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ (A → Fin q))
        (EuclideanSpace ℂ (B → Fin q))) (LinearIsometryEquiv.refl ℂ _))).trans
    (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (B → Fin q))
      (EuclideanSpace ℂ (A → Fin q)) (EuclideanSpace ℂ ({v // v ∉ A ∪ B} → Fin q)))
  let g := (regionTensorCoordinates q B).trans
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _)
      (rightExteriorTensorCoordinates q A B h))
  have hsymm : f.symm = g.symm := by
    apply LinearIsometryEquiv.ext
    intro t
    induction t with
    | tmul y xz =>
      induction xz with
      | tmul x z =>
        ext c
        have hconfig :
            Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_comm])
              (Equiv.refl (Fin q)) (fun v : {v // v ∉ B ∪ A} ↦ c v) =
                (fun v : {v // v ∉ A ∪ B} ↦ c v) := rfl
        simp [f, g, TensorProduct.congrIsometry_symm, threeRegionTensorCoordinates,
          regionTensorCoordinates_symm_tmul_apply, unionTensorCoordinates_symm_tmul_apply,
          rightExteriorTensorCoordinates_symm_tmul_apply, ManyBody.regionUnionEquiv,
          ManyBody.complementUnionEquiv, hconfig, mul_assoc, mul_left_comm]
      | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | add v w hv hw => simp only [map_add, hv, hw]
  have hinv := congrArg LinearIsometryEquiv.symm hsymm
  simpa only [LinearIsometryEquiv.symm_symm] using hinv

end Entropy

end RegionTensorSplittingSection
