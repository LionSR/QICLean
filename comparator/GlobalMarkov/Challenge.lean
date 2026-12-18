/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Dynamics.InteractionOperations
import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.Relative.LiebTraceExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval

/-!
# Comparator Challenge: Global Markov property of quantum Gibbs states

Audit-ready Lean 4 comparator specification for Isaac H. Kim,
*Global Markov property of quantum Gibbs states* (`hexagon:2612.03328v1`):

* **Theorem 1** (`thm:cmi`): `ManyBody.GlobalMarkov.gibbsState_conditionalMutualInformation_le`
* **Theorem 2** (`thm:arbitrary`):
  `ManyBody.GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add`
* **Theorem 3** (`thm:med`): `ManyBody.GlobalMarkov.med_freeEnergy_gap_le`

This file imports only pre-existing `QICLean` foundations (`ManyBody.Sites`,
`ManyBody.Dynamics.Interaction`, `Entropy.VonNeumann`, `Entropy.Relative`) and `Mathlib`,
declaring the paper-specific definitions below and stating Theorems 1–3 with `sorry`.
Verify mechanically against `Solution.lean` using Lean's built-in `lake comparator`:

```bash
lake comparator --config=comparator/GlobalMarkov/comparator.json
```
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace ManyBody

/-- A finite box `Λ = ∏_{k=1}^D ([a_k, b_k] ∩ ℤ)` in `ℤ^D`. -/
def integerBox {D : ℕ} (a b : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)

/-- The `ℓ¹` (nearest-neighbor graph) distance on `ℤ^D`. -/
def l1Dist {D : ℕ} (x y : Fin D → ℤ) : ℕ :=
  ∑ k : Fin D, (x k - y k).natAbs

/-- The inner boundary `∂A` of a region `A` in a finite box `Λ = integerBox a b`:
sites in `A` having a nearest neighbor in `Λ \ A`. -/
def boxBoundary {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) : Finset (integerBox a b) :=
  A.filter fun x ↦ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1

/-- Graph distance between two regions `A` and `C` (0 if either is empty). -/
def regionDist {D : ℕ} {a b : Fin D → ℤ}
    (A C : Finset (integerBox a b)) : ℕ :=
  if h : (A ×ˢ C).Nonempty then
    (A ×ˢ C).inf' h fun p ↦ l1Dist p.1.val p.2.val
  else 0

namespace GlobalMarkov

/-- A tripartition of the finite site set `V` into pairwise disjoint regions `A, B, C`
covering all sites. -/
def IsTripartition {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ

/-- The quantum Gibbs state `σ = e^{-β H} / Tr(e^{-β H})` at inverse temperature `β`. -/
noncomputable def gibbsState {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : Matrix α α ℂ :=
  (NormedSpace.exp (-(β : ℝ) • H)).trace.re⁻¹ • NormedSpace.exp (-(β : ℝ) • H)

/-- The Gibbs state of a Hermitian Hamiltonian is Hermitian. -/
theorem gibbsState_isHermitian {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).IsHermitian := by
  have hneg : (-(β : ℝ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have hexp : (NormedSpace.exp (-(β : ℝ) • H)).IsHermitian := hneg.posDef_exp.isHermitian
  rw [gibbsState, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hexp.eq]

/-- The free energy `F(ρ) = β Tr(ρ H) - S(ρ)` of a Hermitian matrix `ρ`. -/
noncomputable def freeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  β * (ρ * H).trace.re - vonNeumannEntropy ρ hρ

/-- The optimal free energy `F⋆ = inf_{ρ ∈ St} F(ρ)`. -/
noncomputable def optimalFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (ρ : Matrix α α ℂ) (hρ : ρ.PosSemidef),
    ρ.trace = 1 ∧ x = freeEnergy β H ρ hρ.isHermitian}

/-- Conditional mutual information `I(A : C | B)_ρ = S(ρ_{AB}) + S(ρ_{BC}) - S(ρ_B) - S(ρ)`
for an arbitrary Hermitian matrix `ρ` on a system of sites. -/
noncomputable def mixedCMI {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian)
    (A B C : Finset V) : ℝ :=
  vonNeumannEntropy (regionMatrix ρ (A ∪ B))
      (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X (A ∪ B)).symm)) +
    vonNeumannEntropy (regionMatrix ρ (B ∪ C))
      (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X (B ∪ C)).symm)) -
    vonNeumannEntropy (regionMatrix ρ B)
      (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X B).symm)) -
    vonNeumannEntropy ρ hρ

/-- Consistency of density matrices `ω_AB` on `A ∪ B` and `ω_BC` on `B ∪ C`: both are density
matrices and their reduced states on `B` agree. -/
def IsConsistentMarginals {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    {A B C : Finset V} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) : Prop :=
  ω_AB.PosSemidef ∧ ω_AB.trace = 1 ∧
  ω_BC.PosSemidef ∧ ω_BC.trace = 1 ∧
  Matrix.partialTraceLeft
      (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
        (regionUnionEquiv (β := X) hAB).symm) =
    Matrix.partialTraceRight
      (ω_BC.submatrix (regionUnionEquiv (β := X) hBC).symm
        (regionUnionEquiv (β := X) hBC).symm)

/-- The Markov entropy decomposition (MED) free energy `F_{A:C|B}(ω_AB, ω_BC)` for a split
Hamiltonian `H = H_L + H_R` with `H_L ∈ Alg_{AB}` and `H_R ∈ Alg_{BC}`. -/
noncomputable def medFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hω_AB : ω_AB.IsHermitian) (hω_BC : ω_BC.IsHermitian) : ℝ :=
  let ω_B := Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
      (regionUnionEquiv (β := X) hAB).symm)
  let eL := ((Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ *
    (place (A ∪ B) ω_AB * H_L).trace).re
  let eR := ((Fintype.card (ComplConfig X (B ∪ C)) : ℂ)⁻¹ *
    (place (B ∪ C) ω_BC * H_R).trace).re
  β * (eL + eR) -
    (vonNeumannEntropy ω_AB hω_AB + vonNeumannEntropy ω_BC hω_BC -
      vonNeumannEntropy ω_B
        (Matrix.partialTraceLeft_isHermitian (hω_AB.submatrix _)))

/-- The optimal MED free energy `F⋆_{A:C|B}` minimized over all consistent marginal pairs. -/
noncomputable def optimalMedFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) : ℝ :=
  sInf {x : ℝ | ∃ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
    x = medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.isHermitian hcons.2.2.1.isHermitian}

/-- **Theorem 1** (`thm:cmi`, Decay of conditional mutual information).
For any finite box `Λ ⊆ ℤ^D`, local Hilbert spaces of dimension at most `d`, tripartition
`A, B, C` of `Λ`, and local Hamiltonian `H = ∑_Z h_Z` with range `≤ r_H` and site norm budget
`≤ J`, the Gibbs state `σ = e^{-β H} / Z_β` satisfies
`I(A : C | B)_σ ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`
for constants `M, c > 0` depending only on `D, d, r_H`. -/
theorem gibbsState_conditionalMutualInformation_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (_hdim : ∀ x, Fintype.card (X x) ≤ d)
        (A B C : Finset (integerBox a b))
        (_hpart : IsTripartition A B C)
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (hHerm : ∀ i, (Φ.term i).IsHermitian)
        (_hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
        (β J : ℝ) (_hβ : 0 ≤ β) (_hJ : 0 ≤ J)
        (_hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J),
        mixedCMI (gibbsState β Φ.hamiltonian)
          (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hHerm)) A B C ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  sorry

/-- **Theorem 2** (`thm:arbitrary`, Conditional mutual information of arbitrary states).
Under the same assumptions and with the same constants `M, c > 0` depending only on `D, d, r_H`,
every state `ρ` on `Λ` satisfies
`I(A : C | B)_ρ ≤ D(ρ ‖ σ) + M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem conditionalMutualInformation_le_relativeEntropy_add (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (_hdim : ∀ x, Fintype.card (X x) ≤ d)
        (A B C : Finset (integerBox a b))
        (_hpart : IsTripartition A B C)
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (_hHerm : ∀ i, (Φ.term i).IsHermitian)
        (_hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
        (β J : ℝ) (_hβ : 0 ≤ β) (_hJ : 0 ≤ J)
        (_hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
        (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.PosSemidef) (_hρ1 : ρ.trace = 1),
        mixedCMI ρ hρ.isHermitian A B C ≤
          quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
            M * (1 + β * J) * (boxBoundary A).card *
              (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  sorry

/-- **Theorem 3** (`thm:med`, Accuracy of the Markov entropy decomposition).
There are constants `M, c > 0` depending only on `D, d, r_H` such that whenever
`dist(A, C) > r_H`, the Markov entropy decomposition free-energy relaxation error satisfies
`F⋆ - F⋆_{A:C|B} ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem med_freeEnergy_gap_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (_hdim : ∀ x, Fintype.card (X x) ≤ d)
        (A B C : Finset (integerBox a b))
        (hpart : IsTripartition A B C)
        (_hr_dist : r_H < regionDist A C)
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (_hHerm : ∀ i, (Φ.term i).IsHermitian)
        (_hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
        (β J : ℝ) (_hβ : 0 ≤ β) (_hJ : 0 ≤ J)
        (_hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J),
        let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
        let H_R := Φ.hamiltonian - H_L
        optimalFreeEnergy β Φ.hamiltonian -
          optimalMedFreeEnergy β H_L H_R hpart.1 hpart.2.2.1 ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  sorry

end GlobalMarkov

end ManyBody
