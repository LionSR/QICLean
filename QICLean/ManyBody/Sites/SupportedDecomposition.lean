/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.BipartiteDecomposition
public import QICLean.ManyBody.Sites.Support
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.ContractionChain
import QICLean.Analysis.Norm.MatrixL2Contraction

/-!
# One-sided and product decompositions of supported operators across a cut

Let `𝓗 = ⊗_{v ∈ V} ℂ^{n_v}`. For a bipartition `B ⊔ Bᶜ = V`, an operator supported on `D` is
one-sided in the coordinates of the cut when `D ⊆ B` or `D ⊆ Bᶜ`. Otherwise, the matrix units
on `D ∩ B` write it as a sum of at most `d²` products `c ⊗ d'` with `‖c‖ ≤ 1` and `‖d'‖` at
most its norm, where `d = ∏_{v ∈ D ∩ B} n_v`.

Moved from `QICLean.ManyBody.Entropy.SupportedMarginalTails`, where the entropy estimates that use
these decompositions remain.

## Main results

* `ManyBody.IsSupportedOn.isOneSided_of_subset`, `ManyBody.IsSupportedOn.isOneSided_of_disjoint`.
* `ManyBody.IsSupportedOn.hasProductDecomposition`: the matrix-unit decomposition.

## References

* Two-dimensional area-law manuscript (September 24, 2026), Lemma 3.1 (`lem:tail`),
  `02-initial.tex`, lines 126–133.
-/

@[expose] public section

open Complex Matrix
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

section OneSided

variable {B : Finset V}

/-- A term supported inside `B` is, in cut coordinates, a matrix on `B` tensored with the
identity: its slice at any configuration `y₀` of `Bᶜ`. -/
theorem IsSupportedOn.cutOperator_eq_kronecker_one {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : ManyBody.IsSupportedOn X D) (hDB : D ⊆ B)
    (y₀ : (v : {v // v ∉ B}) → Fin (n v)) :
    ManyBody.cutOperator B X
        = (fun x x' ↦ ManyBody.cutOperator B X (x, y₀) (x', y₀)) ⊗ₖ (1 : Matrix _ _ ℂ) := by
  classical
  ext ⟨x, y⟩ ⟨x', y'⟩
  change ManyBody.cutOperator B X (x, y) (x', y') =
    ManyBody.cutOperator B X (x, y₀) (x', y₀) * (1 : Matrix _ _ ℂ) y y'
  simp only [reindex_apply, submatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hy
  · subst hy
    refine hX.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [ManyBody.cutEquiv_symm_apply_mem _ _ (hDB hv), ManyBody.cutEquiv_symm_apply_mem _ _
        (hDB hv)]
    · rw [ManyBody.cutEquiv_symm_apply_mem _ _ (hDB hv), ManyBody.cutEquiv_symm_apply_mem _ _
        (hDB hv)]
    · by_cases hvB : v ∈ B
      · simp only [ManyBody.cutEquiv_symm_apply_mem _ _ hvB]
      · simp only [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvB]
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp hy
    refine hX.1 _ _ ⟨w.val, fun h ↦ w.property (hDB h), ?_⟩
    rwa [ManyBody.cutEquiv_symm_apply_not_mem _ _ w.property,
      ManyBody.cutEquiv_symm_apply_not_mem _ _ w.property]

/-- A term supported inside `B` acts on the first cut factor only. -/
theorem IsSupportedOn.isOneSided_of_subset {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : ManyBody.IsSupportedOn X D) (hDB : D ⊆ B)
    (y₀ : (v : {v // v ∉ B}) → Fin (n v)) : Matrix.IsOneSided (ManyBody.cutOperator B X) :=
  Or.inl ⟨_, hX.cutOperator_eq_kronecker_one hDB y₀⟩

omit [Fintype V] in
/-- A term supported outside `B` is, in cut coordinates, the identity tensored with a matrix
on `Bᶜ`: its slice at any configuration `x₀` of `B`. -/
theorem IsSupportedOn.cutOperator_eq_one_kronecker {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : ManyBody.IsSupportedOn X D) (hDB : Disjoint D B)
    (x₀ : (v : {v // v ∈ B}) → Fin (n v)) :
    ManyBody.cutOperator B X
        = (1 : Matrix _ _ ℂ) ⊗ₖ (fun y y' ↦ ManyBody.cutOperator B X (x₀, y) (x₀, y')) := by
  classical
  ext ⟨x, y⟩ ⟨x', y'⟩
  have hnot : ∀ v ∈ D, v ∉ B := fun v hv hvB ↦ Finset.disjoint_left.mp hDB hv hvB
  change ManyBody.cutOperator B X (x, y) (x', y') =
    (1 : Matrix _ _ ℂ) x x' * ManyBody.cutOperator B X (x₀, y) (x₀, y')
  simp only [reindex_apply, submatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hx
  · subst hx
    refine hX.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ (hnot v hv), ManyBody.cutEquiv_symm_apply_not_mem
        _ _ (hnot v hv)]
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ (hnot v hv), ManyBody.cutEquiv_symm_apply_not_mem
        _ _ (hnot v hv)]
    · by_cases hvB : v ∈ B
      · simp only [ManyBody.cutEquiv_symm_apply_mem _ _ hvB]
      · simp only [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvB]
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
    refine hX.1 _ _ ⟨w.val, fun h ↦ hnot _ h w.property, ?_⟩
    rwa [ManyBody.cutEquiv_symm_apply_mem _ _ w.property,
      ManyBody.cutEquiv_symm_apply_mem _ _ w.property]

/-- A term supported outside `B` acts on the second cut factor only. -/
theorem IsSupportedOn.isOneSided_of_disjoint {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : ManyBody.IsSupportedOn X D) (hDB : Disjoint D B)
    (x₀ : (v : {v // v ∈ B}) → Fin (n v)) : Matrix.IsOneSided (ManyBody.cutOperator B X) :=
  Or.inr ⟨_, hX.cutOperator_eq_one_kronecker hDB x₀⟩

end OneSided

section Decomposition

variable {B D : Finset V}

/-- Configurations of `D ∩ B`. -/
abbrev InnerConfig (n : V → ℕ) (B D : Finset V) := (w : {v // v ∈ D ∧ v ∈ B}) → Fin (n w)

/-- Configurations of `B \ D`. -/
abbrev OuterConfig (n : V → ℕ) (B D : Finset V) := (w : {v // v ∉ D ∧ v ∈ B}) → Fin (n w)

/-- Glue configurations of `D ∩ B` and `B \ D` into a configuration of `B`. -/
def glueConfig (a : ManyBody.InnerConfig n B D) (q : ManyBody.OuterConfig n B D) :
    (v : {v // v ∈ B}) → Fin (n v) :=
  fun v ↦ if h : v.val ∈ D then a ⟨v.val, h, v.property⟩ else q ⟨v.val, h, v.property⟩

/-- Restriction of a configuration of `B` to `D ∩ B`. -/
def innerPart (x : (v : {v // v ∈ B}) → Fin (n v)) : ManyBody.InnerConfig n B D :=
  fun w ↦ x ⟨w.val, w.property.2⟩

/-- Restriction of a configuration of `B` to `B \ D`. -/
def outerPart (x : (v : {v // v ∈ B}) → Fin (n v)) : ManyBody.OuterConfig n B D :=
  fun w ↦ x ⟨w.val, w.property.2⟩

/-- The dimension of the configurations on the inside portion of a designated support.
Polynomial-PEPS manuscript, `03-patches.tex`, lines 302–309. -/
theorem card_innerConfig :
    Fintype.card (ManyBody.InnerConfig n B D) = ∏ v ∈ D ∩ B, n v := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype (D ∩ B) (by simp) n).symm

theorem card_innerConfig_le (hn : ∀ v ∈ D, 1 ≤ n v) :
    Fintype.card (ManyBody.InnerConfig n B D) ≤ ∏ v ∈ D, n v := by
  rw [ManyBody.card_innerConfig]
  exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_left
    fun v hv _ ↦ hn v hv

/-- **Matrix-unit decomposition across a cut.** An operator supported on `D` is, in cut
coordinates, a sum of at most `card (ManyBody.InnerConfig n B D)²` products `c ⊗ d'` with `‖c‖ ≤ 1`
    and
`‖d'‖ ≤ ‖X‖`. The factors are the matrix units on `D ∩ B`, tensored with the identity on
`B \ D`, and the corresponding compressions of `X`.
Area-law manuscript, proof of Lemma 3.1, `02-initial.tex`, lines 126–133;
Polynomial-PEPS manuscript, `03-patches.tex`, lines 302–319. -/
theorem IsSupportedOn.hasProductDecomposition_inner {X : Matrix
    (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ}
    (hX : ManyBody.IsSupportedOn X D) (σ₀ : (∀ v, Fin (n v))) {c₀ : ℝ}
    (hXn : ‖X‖ ≤ c₀) :
    Matrix.HasProductDecomposition (ManyBody.cutOperator B X) c₀ (Fintype.card
        (ManyBody.InnerConfig n B D) ^ 2) := by
  classical
  set q₀ : ManyBody.OuterConfig n B D :=
    ManyBody.outerPart ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) B) σ₀).1
  -- the pair of restrictions to `D ∩ B` and `B \ D` determines a configuration of `B`
  have hr : Function.Injective fun x : (v : {v // v ∈ B}) → Fin (n v) ↦
      (ManyBody.innerPart (D := D) x, ManyBody.outerPart (D := D) x) := fun x x' h ↦ by
    funext v
    by_cases hv : v.val ∈ D
    · exact congrFun (Prod.ext_iff.mp h).1 ⟨v, hv, v.property⟩
    · exact congrFun (Prod.ext_iff.mp h).2 ⟨v, hv, v.property⟩
  have hs (x₀ : (v : {v // v ∈ B}) → Fin (n v)) : Function.Injective
      fun y : (v : {v // v ∉ B}) → Fin (n v) ↦ (x₀, y) := Prod.mk_right_injective x₀
  set I := ManyBody.InnerConfig n B D × ManyBody.InnerConfig n B D
  set e := Fintype.equivFin I
  set c : I → Matrix ((v : {v // v ∈ B}) → Fin (n v)) ((v : {v // v ∈ B}) → Fin (n v)) ℂ :=
    fun p ↦ (single p.1 p.2 1 ⊗ₖ
        (1 : Matrix (ManyBody.OuterConfig n B D) (ManyBody.OuterConfig n B D) ℂ)).submatrix
      (fun x ↦ (ManyBody.innerPart x, ManyBody.outerPart x))
      fun x ↦ (ManyBody.innerPart x, ManyBody.outerPart x)
  set d : I → Matrix ((v : {v // v ∉ B}) → Fin (n v)) ((v : {v // v ∉ B}) → Fin (n v)) ℂ :=
    fun p ↦ (ManyBody.cutOperator B X).submatrix (fun y ↦ (ManyBody.glueConfig p.1 q₀, y))
      fun y ↦ (ManyBody.glueConfig p.2 q₀, y)
  refine ⟨Fintype.card I, fun k ↦ c (e.symm k), fun k ↦ d (e.symm k), ?_, ?_, fun k ↦ ?_⟩
  · simp [I, Fintype.card_prod, sq]
  · rw [Equiv.sum_comp e.symm (fun p ↦ c p ⊗ₖ d p)]
    ext ⟨x, y⟩ ⟨x', y'⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single (ManyBody.innerPart x, ManyBody.innerPart x')]
    · change _ = single _ _ (1 : ℂ) _ _ * (1 : Matrix _ _ ℂ) (ManyBody.outerPart x)
        (ManyBody.outerPart x') * ManyBody.cutOperator B X _ _
      rw [single_apply_same, one_mul, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      split_ifs with hq
      · refine hX.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_) <;>
          by_cases hvB : v ∈ B
        · simp [ManyBody.cutEquiv_symm_apply_mem _ _ hvB, ManyBody.glueConfig, hv,
            ManyBody.innerPart]
        · simp only [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvB]
        · simp [ManyBody.cutEquiv_symm_apply_mem _ _ hvB, ManyBody.glueConfig, hv,
            ManyBody.innerPart]
        · simp only [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvB]
        · have hxv : x ⟨v, hvB⟩ = x' ⟨v, hvB⟩ := congrFun hq ⟨v, hv, hvB⟩
          simp [ManyBody.cutEquiv_symm_apply_mem _ _ hvB, ManyBody.glueConfig, hv, hxv]
        · simp only [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvB]
      · obtain ⟨w, hw⟩ := Function.ne_iff.mp hq
        refine hX.1 _ _ ⟨w.val, w.property.1, ?_⟩
        rwa [ManyBody.cutEquiv_symm_apply_mem _ _ w.property.2,
          ManyBody.cutEquiv_symm_apply_mem _ _ w.property.2]
    · rintro ⟨a, b⟩ _ hab
      have h0 : single a b (1 : ℂ) (ManyBody.innerPart x) (ManyBody.innerPart x') = 0 :=
        single_apply_of_ne _ _ _ _ _ fun h ↦ hab (Prod.ext h.1 h.2)
      exact mul_eq_zero_of_left (mul_eq_zero_of_left h0 _) _
    · simp
  · have hc : ‖c (e.symm k)‖ ≤ 1 := (l2_opNorm_submatrix_le_of_injective _ hr hr).trans
      (l2_opNorm_kronecker_le_one (l2_opNorm_single_one _ _).le (IsStarProjection.one _).norm_le)
    have hd : ‖d (e.symm k)‖ ≤ ‖X‖ := (l2_opNorm_submatrix_le_of_injective _ (hs _) (hs _)).trans
      (Matrix.l2_opNorm_reindex _ _ X).le
    exact (mul_le_mul hc hd (norm_nonneg _) zero_le_one).trans (by rwa [one_mul])

/-- The full designated-support bound follows from the inside-support matrix-unit count.
Area-law manuscript, proof of Lemma 3.1, `02-initial.tex`, lines 126–133. -/
theorem IsSupportedOn.hasProductDecomposition {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    (hX : ManyBody.IsSupportedOn X D) (σ₀ : (∀ v, Fin (n v))) (hn : ∀ v ∈ D, 1 ≤
        n v) {c₀ : ℝ}
    (hXn : ‖X‖ ≤ c₀) :
    Matrix.HasProductDecomposition (ManyBody.cutOperator B X) c₀ ((∏ v ∈ D, n v) ^ 2) := by
  obtain ⟨M, c, d, hM, hdec, hcd⟩ := hX.hasProductDecomposition_inner (B := B) σ₀ hXn
  refine ⟨M, c, d, hM.trans ?_, hdec, hcd⟩
  exact Nat.pow_le_pow_left (ManyBody.card_innerConfig_le hn) 2

end Decomposition

end ManyBody
