/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionMatrix
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.Entropy.VonNeumann.Entropy
public import QICLean.Entropy.Relative.LiebTraceExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

/-!
# Comparator Challenge: Global Markov property of quantum Gibbs states

Audit-ready Lean 4 comparator specification for Isaac H. Kim,
*Global Markov property of quantum Gibbs states* (`hexagon:2612.03328v1`, Section 2):

* **Theorem 1** (`thm:cmi`): `ManyBody.GlobalMarkov.gibbsState_conditionalMutualInformation_le`
* **Theorem 2** (`thm:arbitrary`):
  `ManyBody.GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add`
* **Theorem 3** (`thm:med`): `ManyBody.GlobalMarkov.med_freeEnergy_gap_le`

This file imports only pre-existing `QICLean` foundations (`ManyBody.Sites`,
`ManyBody.Dynamics.Interaction`, `Entropy.VonNeumann`, `Entropy.Relative`) and `Mathlib`.
All definitions below correspond one-to-one with Section 2 of the paper; Theorems 1–3 are
stated with `sorry` and verified mechanically against `Solution.lean` via:

```bash
lake comparator --config=comparator/GlobalMarkov/comparator.json
```
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace ManyBody

/-! ### Lattice geometry on a finite box `Λ ⊆ ℤ^D` -/

/-- A finite box `Λ = ∏_{k=1}^D ([a_k, b_k] ∩ ℤ)` in `ℤ^D`. -/
def integerBox {D : ℕ} (a b : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)

/-- The `ℓ¹` (nearest-neighbor graph) distance on `ℤ^D`, which coincides with the induced
graph distance on any finite box `integerBox a b`. -/
def l1Dist {D : ℕ} (x y : Fin D → ℤ) : ℕ :=
  ∑ k : Fin D, (x k - y k).natAbs

/-- The inner boundary `∂A` of a region `A ⊆ Λ`: sites in `A` with a nearest neighbor
in `Λ \ A`. -/
def boxBoundary {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) : Finset (integerBox a b) :=
  A.filter fun x ↦ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1

/-- Graph distance `dist(A, C) = min_{x ∈ A, y ∈ C} dist(x, y)` between two regions
(equal to `0` if either region is empty). -/
def regionDist {D : ℕ} {a b : Fin D → ℤ}
    (A C : Finset (integerBox a b)) : ℕ :=
  if h : (A ×ˢ C).Nonempty then
    (A ×ˢ C).inf' h fun p ↦ l1Dist p.1.val p.2.val
  else 0

namespace GlobalMarkov

/-! ### Tripartitions, local Hamiltonians, and quantum states -/

/-- A partition of a finite site set `V` into three pairwise disjoint regions `A, B, C`. -/
structure IsTripartition {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V) : Prop where
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_BC : Disjoint B C
  union_eq_univ : A ∪ B ∪ C = Finset.univ

/-- A local Hamiltonian `H = ∑_Z h_Z` on a finite box with self-adjoint terms of diameter
at most `r_H` and on-site interaction strength `sup_x ∑_{Z ∋ x} ‖h_Z‖ ≤ J` (operator norm). -/
structure IsLocalHamiltonian {D : ℕ} {a b : Fin D → ℤ}
    {X : integerBox a b → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (r_H : ℕ) (J : ℝ) (Φ : Interaction X S) : Prop where
  hermitian : ∀ i, (Φ.term i).IsHermitian
  diam_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H
  budget_le : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J

/-- A quantum state (density matrix): positive semidefinite with unit trace. -/
def IsDensityMatrix {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The quantum Gibbs state `σ = e^{-β H} / Tr(e^{-β H})` at inverse temperature `β`.
For Hermitian `H`, `e^{-β H}` is positive definite so its trace is real and positive. -/
noncomputable def gibbsState {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : Matrix α α ℂ :=
  let E := NormedSpace.exp (-(β : ℝ) • H)
  E.trace.re⁻¹ • E

/-- The Gibbs state of a Hermitian Hamiltonian is Hermitian. -/
theorem gibbsState_isHermitian {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).IsHermitian := by
  have hneg : (-(β : ℝ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have hexp : (NormedSpace.exp (-(β : ℝ) • H)).IsHermitian := hneg.posDef_exp.isHermitian
  rw [gibbsState, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hexp.eq]

/-! ### Conditional mutual information, free energy, and Markov entropy decomposition -/

/-- Regional von Neumann entropy `S(ρ|_R) = -Tr(ρ|_R log ρ|_R)` (natural logarithm). -/
noncomputable def regionEntropyOf {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (R : Finset V) : ℝ :=
  vonNeumannEntropy (regionMatrix ρ R)
    (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X R).symm))

/-- Conditional mutual information `I(A : C | B)_ρ = S(ρ|_{AB}) + S(ρ|_{BC}) - S(ρ|_B) - S(ρ)`. -/
noncomputable def mixedCMI {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (A B C : Finset V) : ℝ :=
  regionEntropyOf ρ hρ (A ∪ B) + regionEntropyOf ρ hρ (B ∪ C) -
    regionEntropyOf ρ hρ B - vonNeumannEntropy ρ hρ

/-- Free energy `F(ρ) = β Tr(ρ H) - S(ρ)` of a Hermitian matrix `ρ`. -/
noncomputable def freeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  β * (ρ * H).trace.re - vonNeumannEntropy ρ hρ

/-- Optimal free energy `F⋆ = inf_{ρ ∈ St} F(ρ)`. -/
noncomputable def optimalFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ),
    x = freeEnergy β H ρ hρ.1.isHermitian}

/-- Marginal `ω_{AB}|_B = Tr_A(ω_{AB})` of an operator on `A ∪ B`. -/
noncomputable def restrictRight {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {A B : Finset V} (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm (regionUnionEquiv (β := X) hAB).symm)

/-- Marginal `ω_{BC}|_B = Tr_C(ω_{BC})` of an operator on `B ∪ C`. -/
noncomputable def restrictLeft {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {B C : Finset V} (hBC : Disjoint B C)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  Matrix.partialTraceRight
    (ω_BC.submatrix (regionUnionEquiv (β := X) hBC).symm (regionUnionEquiv (β := X) hBC).symm)

/-- Expectation `ω(O) = Tr_R(ω · O_R)` of an operator `O = O_R ⊗ 1_{Rᶜ}` in a regional state
`ω` on `R`, computed via the product extension `ω ⊗ (1_{Rᶜ} / dim H_{Rᶜ})`. -/
noncomputable def regionExpect {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (R : Finset V) (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)
    (O : Matrix (Config X) (Config X) ℂ) : ℝ :=
  ((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * O).trace).re

/-- Consistency of density matrices `ω_{AB} ∈ St_{AB}` and `ω_{BC} ∈ St_{BC}`:
their marginals on `B` agree (`ω_{AB}|_B = ω_{BC}|_B`). -/
def IsConsistentMarginals {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    {A B C : Finset V} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) : Prop :=
  IsDensityMatrix ω_AB ∧ IsDensityMatrix ω_BC ∧ restrictRight hAB ω_AB = restrictLeft hBC ω_BC

/-- Markov entropy decomposition (MED) free energy
`F_{A:C|B}(ω_{AB}, ω_{BC}) = β (ω_{AB}(H_L) + ω_{BC}(H_R)) - (S(ω_{AB}) + S(ω_{BC}) - S(ω_B))`. -/
noncomputable def medFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hω_AB : ω_AB.IsHermitian) (hω_BC : ω_BC.IsHermitian) : ℝ :=
  β * (regionExpect (A ∪ B) ω_AB H_L + regionExpect (B ∪ C) ω_BC H_R) -
    (vonNeumannEntropy ω_AB hω_AB + vonNeumannEntropy ω_BC hω_BC -
      vonNeumannEntropy (restrictRight hAB ω_AB)
        (Matrix.partialTraceLeft_isHermitian (hω_AB.submatrix _)))

/-- Optimal MED free energy `F⋆_{A:C|B}` minimized over all consistent pairs `(ω_{AB}, ω_{BC})`. -/
noncomputable def optimalMedFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) : ℝ :=
  sInf {x : ℝ | ∃ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
    x = medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian}

/-! ### Main Theorems (Kim, `hexagon:2612.03328v1`, Theorems 1, 2, and 3) -/

/-- **Theorem 1** (`thm:cmi`, Decay of conditional mutual information).
There exist constants `M, c > 0` depending only on `D, d, r_H` such that for every finite box
`Λ ⊆ ℤ^D`, site Hilbert spaces of dimension at most `d`, tripartition `A, B, C` of `Λ`,
local Hamiltonian `H = ∑_Z h_Z` with range `≤ r_H` and on-site strength `≤ J`, and `β, J ≥ 0`,
`I(A : C | B)_σ ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem gibbsState_conditionalMutualInformation_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b))
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) →
        IsTripartition A B C →
        (hH : IsLocalHamiltonian r_H J Φ) →
        0 ≤ β → 0 ≤ J →
        mixedCMI (gibbsState β Φ.hamiltonian)
          (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH.hermitian)) A B C ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  sorry

/-- **Theorem 2** (`thm:arbitrary`, Conditional mutual information of arbitrary states).
With constants `M, c > 0` depending only on `D, d, r_H`, every state `ρ` on `Λ` satisfies
`I(A : C | B)_ρ ≤ D(ρ ‖ σ) + M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem conditionalMutualInformation_le_relativeEntropy_add (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b))
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) →
        IsTripartition A B C →
        IsLocalHamiltonian r_H J Φ →
        0 ≤ β → 0 ≤ J →
        ∀ (ρ : Matrix (Config X) (Config X) ℂ) (hρ : IsDensityMatrix ρ),
          mixedCMI ρ hρ.1.isHermitian A B C ≤
            quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
              M * (1 + β * J) * (boxBoundary A).card *
                (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  sorry

/-- **Theorem 3** (`thm:med`, Accuracy of the Markov entropy decomposition).
There exist constants `M, c > 0` depending only on `D, d, r_H` such that whenever
`dist(A, C) > r_H`, setting `H_L = ∑_{Z ⊆ AB} h_Z` and `H_R = H - H_L`,
`F⋆ - F⋆_{A:C|B} ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem med_freeEnergy_gap_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b))
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) →
        (hpart : IsTripartition A B C) →
        r_H < regionDist A C →
        IsLocalHamiltonian r_H J Φ →
        0 ≤ β → 0 ≤ J →
        let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
        let H_R := Φ.hamiltonian - H_L
        optimalFreeEnergy β Φ.hamiltonian -
          optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  sorry

end GlobalMarkov

end ManyBody
