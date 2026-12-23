/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.PartialTrace
public import QICLean.Channel.PartialTrace.TensorPowerPartialTrace
public import QICLean.Circuit.Party.Compression.SourceSampling.EndpointWord
public import QICLean.Circuit.Party.Compression.SourceReplacement.Columns
public import QICLean.Circuit.Party.Compression.SourceSampling.Samples

/-!
# Physical traces of sampled column contractions

For a product readout, the partial trace of each sampled column contraction
factors over the parties. At each party one traces only its local discarded
basis. The finite sum retains the original weights of the endpoint choices.

Source: polynomial-PEPS, Theorem 5.2, `04-compression.tex`, lines 565–588.
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker ComplexConjugate

namespace QuantumCircuit.Party

/-- The partial trace of a product readout of a weighted sum of product matrices is the weighted
sum of the products of the local partial traces. -/
private theorem partialTraceRight_weighted_readout
    {J P : Type} [Fintype J] [Fintype P] [DecidableEq P]
    {Phys Env X : P → Type} [∀ p, Fintype (Env p)] [∀ p, Fintype (X p)]
    (c : J → ℂ) (K : ∀ p, Matrix (Phys p × Env p) (X p) ℂ)
    (A : J → ∀ p, Matrix (X p) (X p) ℂ) :
    let e := Equiv.arrowProdEquivProdArrow P Phys Env
    partialTraceRight (reindex e e
      (piKronecker K * (∑ j, c j • piKronecker (A j)) * (piKronecker K)ᴴ)) =
      ∑ j, c j • piKronecker (fun p ↦ partialTraceRight (K p * A j p * (K p)ᴴ)) := by
  let e := Equiv.arrowProdEquivProdArrow P Phys Env
  let f := partialTraceRightLM ∘ₗ (reindexLinearEquiv ℂ ℂ e e).toLinearMap
  change f _ = _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) ?_
  simp only [conjTranspose_piKronecker, piKronecker_mul]
  exact partialTraceRight_piKronecker_submatrix _

namespace SourceCircuit

variable {P : Type} [Fintype P] [DecidableEq P] {X Y : P → Type}
  [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)] [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]
  (w : SourceCircuit X Y)

local notation "A" => fun _ : P ↦ true
local notation "Parties" => Option {_p : P // true = true}
local notation "R" => partialSlots A w
local notation "B" => partialSlotBases A w
local notation "Z" => blockSystem (affectedOwner A) (fun _ ↦ Unit)

omit [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
  [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] in
/-- The slot coordinates of an all-source column are its slot pairs and the unique exterior
coordinate. -/
private theorem slotColumnEquiv_allSourceColumnEquiv (a : ∀ i, (B).left i × (B).right i) :
    SourceInventory.slotColumnEquiv R B Z (allSourceColumnEquiv w a) =
      (a, default) := by
  change SourceInventory.slotColumnEquiv R B Z
      ((SourceInventory.slotColumnEquiv R B Z).symm ((Equiv.prodUnique _ _).symm a)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Multiplying a weighted sum of matrices on both sides multiplies each term. -/
private theorem weightedSum_contraction {I U V W : Type} [Fintype I] [Fintype U] [Fintype V]
    (c : I → ℂ) (L : Matrix W U ℂ) (A' : I → Matrix U V ℂ) (N : Matrix V W ℂ) :
    L * (∑ a, c a • A' a) * N = ∑ a, c a • (L * A' a * N) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The contraction of the ket and bra columns against independent averages at the slots
is a weighted sum of products of the local ket, endpoint, and bra matrices.
The weights and the sample labels may depend on the slot. Source:
Theorem 5.2, `04-compression.tex`, lines 565–588. -/
theorem partialSourceGlobalMatrix_mixed_endpointAverage
    (φ : ∀ p, EuclideanSpace ℂ (X p)) (ξ ζ : Choices A w)
    {J : Fin (R).length → Type} [∀ i, Fintype (J i)] (c : ∀ i, J i → ℂ)
    (L : ∀ i, J i → Matrix ((B).left i) ((B).left i) ℂ)
    (M : ∀ i, J i → Matrix ((B).right i) ((B).right i) ℂ) :
    partialSourceGlobalMatrix w φ ξ *
      piKronecker (fun i ↦ ∑ j, c i j • (L i j ⊗ₖ M i j)) *
      (partialSourceGlobalMatrix w φ ζ)ᴴ =
      ∑ a : ∀ i, J i, (∏ i, c i (a i)) • piKronecker (fun p ↦
        PartyCircuit.partyOp (partialSourceWord w φ ξ) p *
          PartyCircuit.partyOp (SourceInventory.endpointWord Z R B
            (fun i ↦ L i (a i)) (fun i ↦ M i (a i))) p *
          (PartyCircuit.partyOp (partialSourceWord w φ ζ) p)ᴴ) := by
  have hav := SourceInventory.sum_op_endpointWord Z R B c L M
  have hprod : (reindex (SourceInventory.slotColumnEquiv R B Z).symm
      (SourceInventory.slotColumnEquiv R B Z).symm
      (piKronecker (fun i ↦ ∑ j, c i j • (L i j ⊗ₖ M i j)) ⊗ₖ
        (1 : Matrix (Config Z) (Config Z) ℂ))).submatrix (allSourceColumnEquiv w)
        (allSourceColumnEquiv w) = piKronecker (fun i ↦ ∑ j, c i j • (L i j ⊗ₖ M i j)) := by
    ext a b
    simp [reindex_apply, submatrix_apply, slotColumnEquiv_allSourceColumnEquiv,
      kroneckerMap_apply]
  rw [← hprod, ← hav, Matrix.submatrix_sum]
  simp only [Matrix.submatrix_smul]
  refine (weightedSum_contraction _ _ _ _).trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine congrArg ((∏ i, c i (a i)) • ·) ?_
  exact partialSourceGlobalMatrix_mixed_word w φ ξ ζ _
    (SourceInventory.sources_endpointWord Z R B _ _)

/-- The physical partial trace after contracting finite endpoint averages and
applying a product readout. Each summand is the product of the physical
partial traces at the individual parties. Source:
Theorem 5.2, `04-compression.tex`, lines 565–588. -/
theorem partialTraceRight_mixed_endpointAverage
    {Phys Env : Parties → Type} [∀ p, Fintype (Env p)]
    (K : ∀ p, Matrix (Phys p × Env p) (blockSystem (affectedOwner A) Y p) ℂ)
    (φ : ∀ p, EuclideanSpace ℂ (X p)) (ξ ζ : Choices A w)
    {J : Fin (R).length → Type} [∀ i, Fintype (J i)] (c : ∀ i, J i → ℂ)
    (L : ∀ i, J i → Matrix ((B).left i) ((B).left i) ℂ)
    (M : ∀ i, J i → Matrix ((B).right i) ((B).right i) ℂ) :
    let e := Equiv.arrowProdEquivProdArrow Parties Phys Env
    partialTraceRight (reindex e e
      (piKronecker K * (w.partialSourceGlobalMatrix φ ξ *
        piKronecker (fun i ↦ ∑ j, c i j • (L i j ⊗ₖ M i j)) *
        (w.partialSourceGlobalMatrix φ ζ)ᴴ) * (piKronecker K)ᴴ)) =
      ∑ a : ∀ i, J i, (∏ i, c i (a i)) • piKronecker (fun p ↦ partialTraceRight
        (K p * (PartyCircuit.partyOp (partialSourceWord w φ ξ) p *
          PartyCircuit.partyOp (SourceInventory.endpointWord Z R B
            (fun i ↦ L i (a i)) (fun i ↦ M i (a i))) p *
          (PartyCircuit.partyOp (partialSourceWord w φ ζ) p)ᴴ) * (K p)ᴴ)) := by
  dsimp only
  rw [partialSourceGlobalMatrix_mixed_endpointAverage]
  exact partialTraceRight_weighted_readout _ K _

/-- A constant product weight leaves the sum and contributes its `n`-th power. -/
private theorem endpointAverage_constWeight {n : ℕ} {J V : Type} [Fintype J]
    [AddCommMonoid V] [Module ℂ V] (c : ℂ) (f : (Fin n → J) → V) :
    (∑ a : Fin n → J, (∏ _i : Fin n, c) • f a) = c ^ n • ∑ a, f a := by
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]

set_option maxHeartbeats 500000 in
-- Matching the sampled factors with the dependent slot bases takes additional elaboration.
/-- The sampled column contraction with product readout and local partial
traces, at one ket and one bra branch, in the bases of the affected parties. Source:
Theorem 5.2, `04-compression.tex`, lines 565–588. -/
theorem partialTraceRight_mixed_sampledSourceMatrix
    {Phys Env : Parties → Type} [∀ p, Fintype (Env p)]
    (K : ∀ p, Matrix (Phys p × Env p) (blockSystem (affectedOwner A) Y p) ℂ)
    (φ : ∀ p, EuclideanSpace ℂ (X p)) (ξ ζ : Choices A w)
    (k : ℕ)
    (lam : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      Fin (min (w.sourceDims e).1 (w.sourceDims e).2) → ℝ)
    (E : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      Matrix (w.leftBasis e) (Fin (min (w.sourceDims e).1 (w.sourceDims e).2)) ℂ)
    (F : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      Matrix (w.rightBasis e) (Fin (min (w.sourceDims e).1 (w.sourceDims e).2)) ℂ)
    (ω : SourceGaussianSamples w k) :
    let e := Equiv.arrowProdEquivProdArrow Parties Phys Env
    let s := fun i ↦ (partialSlotEquiv A w i).val
    let labels := fun i ↦ (partialSlotChoice A w ξ i, partialSlotChoice A w ζ i)
    let L := fun i j ↦ sampledEndpointLeft w k lam E (s i) (labels i) j ω
    let M := fun i j ↦ sampledEndpointRight w k lam F (s i) (labels i) j ω
    partialTraceRight (reindex e e
      (piKronecker K * (w.partialSourceGlobalMatrix φ ξ *
        (piKronecker (fun i ↦ sampledSourceMatrix w k lam E F (s i) (labels i).1 (labels i).2 ω) :
          Matrix (∀ i, (B).left i × (B).right i) (∀ i, (B).left i × (B).right i) ℂ) *
        (w.partialSourceGlobalMatrix φ ζ)ᴴ) * (piKronecker K)ᴴ)) =
      ((k : ℂ)⁻¹ ^ (R).length) • ∑ a : Fin (R).length → Fin k,
        piKronecker (fun p ↦ partialTraceRight
          (K p * (PartyCircuit.partyOp (partialSourceWord w φ ξ) p *
            PartyCircuit.partyOp (SourceInventory.endpointWord Z R B
              (fun i ↦ L i (a i)) (fun i ↦ M i (a i))) p *
            (PartyCircuit.partyOp (partialSourceWord w φ ζ) p)ᴴ) * (K p)ᴴ)) := by
  intro e s labels L M
  have hslot (i : Fin (R).length) :
      sampledSourceMatrix w k lam E F (s i) (labels i).1 (labels i).2 ω =
        ∑ j, (k : ℂ)⁻¹ • (L i j ⊗ₖ M i j) := by
    rw [sampledSourceMatrix_eq_endpoint_average, Finset.smul_sum]
  have hsum := partialTraceRight_mixed_endpointAverage w K φ ξ ζ
    (J := fun _ ↦ Fin k) (fun _ _ ↦ (k : ℂ)⁻¹) L M
  let C := ∀ i, (B).left i × (B).right i
  let read := fun T : Matrix C C ℂ ↦ partialTraceRight (reindex e e
    (piKronecker K * (w.partialSourceGlobalMatrix φ ξ * T *
      (w.partialSourceGlobalMatrix φ ζ)ᴴ) * (piKronecker K)ᴴ))
  have hm := congrArg (fun v : ∀ i : Fin (R).length,
      Matrix ((B).left i × (B).right i) ((B).left i × (B).right i) ℂ ↦
    read (piKronecker v)) (funext hslot)
  exact hm.trans (hsum.trans (endpointAverage_constWeight _ _))

end SourceCircuit

end QuantumCircuit.Party
