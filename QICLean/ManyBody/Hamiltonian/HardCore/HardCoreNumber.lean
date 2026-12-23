/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.PlacedConfiguration
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.Algebra.Matrix.MatrixAux
public import QICLean.Analysis.Norm.MatrixToEuclidean
public import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Hard-core qubit lowering and particle number

The lowering matrix of a qubit is `|0⟩⟨1|`, placed at each site with `ManyBody.placeAt`. Its
squared modulus is the occupation projection of the site. Their sum is the diagonal matrix
counting occupied qubits, and on its eigenspaces the squared norms of the lowerings add up to
the particle number times the squared norm. No gap and no bosonic commutation relation is
assumed.

These are ingredients of the tree example concerning equation `oibu` of Hastings,
arXiv:cond-mat/0508554v3, lines 1690–1694, described in the
tree-basis note
`docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.

Moved from TNLean, `TNLean/Lattice/TreeBasisCounterexample/HardCoreNumber.lean`. Changes:
namespace `ManyBody.HardCore` in place of `TNLean.Lattice.TreeBasisCounterexample`.

## Main definitions

* `ManyBody.HardCore.lowering`, `ManyBody.HardCore.numberOperator` — the lowering at a site and
  the particle number.
* `ManyBody.HardCore.IsParticleSector` — the eigenspaces of the particle number.

## Main results

* `ManyBody.HardCore.lowering_mulVec_zero_config` — a site lowering annihilates the all-zero
  occupation vector.
* `ManyBody.HardCore.numberOperator_eq_diagonal` — the particle number counts occupied qubits.
* `ManyBody.HardCore.sum_norm_lowering_sq_of_sector` — `∑_v ‖a_v φ‖² = m ‖φ‖²` on the sector of
  `m` particles.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace MatrixOrder ComplexOrder

namespace ManyBody.HardCore

/-- The actual qubit lowering matrix in the occupation basis `0,1`. -/
noncomputable def qubitLowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem qubitLowering_number : qubitLoweringᴴ * qubitLowering =
    diagonal (fun j : Fin 2 ↦ ((j : ℕ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitLowering, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower a qubit at one physical site. -/
noncomputable def lowering (v : ι) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  ManyBody.placeAt (X := fun _ ↦ Fin 2) v qubitLowering

/-- A site lowering annihilates the basis vector of the empty occupation configuration. -/
theorem lowering_mulVec_zero_config (v : ι) :
    (lowering v).mulVec (Pi.single (0 : ι → Fin 2) (1 : ℂ)) = 0 := by
  funext σ
  rw [Matrix.mulVec_single_one, Matrix.col_apply, lowering, ManyBody.placeAt_apply]
  change (if _ then qubitLowering (σ v) 0 else 0) = 0
  have hz : qubitLowering (σ v) 0 = 0 := by
    generalize σ v = i
    fin_cases i <;> simp [qubitLowering]
  simp [hz]

/-- The physical total particle number. -/
noncomputable def numberOperator : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  ∑ v : ι, (lowering v)ᴴ * lowering v

/-- Number of occupied qubits in a configuration. -/
def occupation (σ : ι → Fin 2) : ℕ := ∑ v, (σ v : ℕ)

theorem lowering_number (v : ι) : (lowering v)ᴴ * lowering v =
    diagonal (fun σ : ι → Fin 2 ↦ ((σ v : ℕ) : ℂ)) := by
  unfold lowering
  rw [← ManyBody.placeAt_conjTranspose, ← ManyBody.placeAt_mul, qubitLowering_number]
  ext σ τ
  rw [ManyBody.placeAt_apply, diagonal_apply, diagonal_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · refine absurd (funext fun u ↦ ?_) h
      by_cases hu : u = v
      · subst hu
        exact h2
      · exact h1 u hu
    · rfl
    · rfl

theorem numberOperator_eq_diagonal : (numberOperator : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) =
    diagonal (fun σ ↦ (occupation σ : ℂ)) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp [numberOperator, lowering_number, Matrix.sum_apply,
      occupation, Nat.cast_sum]
  · simp [numberOperator, lowering_number, Matrix.sum_apply, h]

theorem isStarProjection_lowering_number (v : ι) :
    IsStarProjection ((lowering v)ᴴ * lowering v) := by
  rw [lowering_number]
  apply isStarProjection_iff'.mpr
  constructor
  · rw [diagonal_mul_diagonal]
    congr 1
    funext σ
    have hv : (σ v : ℕ) = 0 ∨ (σ v : ℕ) = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]
  · simp only [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext σ
    simp

theorem norm_lowering_le_one (v : ι) : ‖lowering v‖ ≤ 1 := by
  have hp := IsStarProjection.norm_le _ (isStarProjection_lowering_number v)
  have he := CStarRing.norm_star_mul_self (x := lowering v)
  change ‖(lowering v)ᴴ * lowering v‖ = ‖lowering v‖ * ‖lowering v‖ at he
  nlinarith [norm_nonneg (lowering v)]

/-- Every physical qubit lowering is a contraction on state vectors. -/
theorem norm_lowering_apply_le (v : ι) (φ : EuclideanSpace ℂ (ι → Fin 2)) :
    ‖toEuclideanLin (lowering v) φ‖ ≤ ‖φ‖ := by
  have haction : ‖toEuclideanLin (lowering v) φ‖ ≤ ‖lowering v‖ * ‖φ‖ := by
    rw [← coe_toEuclideanCLM_eq_toEuclideanLin, ← l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm _ _
  exact haction.trans ((mul_le_mul_of_nonneg_right (norm_lowering_le_one v)
    (norm_nonneg φ)).trans_eq (one_mul _))

/-- A physical particle sector is the corresponding eigenspace of the actual number operator. -/
def IsParticleSector (m : ℕ) (φ : EuclideanSpace ℂ (ι → Fin 2)) : Prop :=
  toEuclideanLin numberOperator φ = (m : ℂ) • φ

theorem re_inner_numberOperator (φ : EuclideanSpace ℂ (ι → Fin 2)) :
    (⟪φ, toEuclideanLin numberOperator φ⟫_ℂ).re =
      ∑ v : ι, ‖toEuclideanLin (lowering v) φ‖ ^ 2 := by
  simp only [numberOperator, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [toEuclideanLin_mul_apply, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem sum_norm_lowering_sq_of_sector {m : ℕ} {φ : EuclideanSpace ℂ (ι → Fin 2)}
    (hφ : IsParticleSector m φ) :
    ∑ v : ι, ‖toEuclideanLin (lowering v) φ‖ ^ 2 = (m : ℝ) * ‖φ‖ ^ 2 := by
  rw [← re_inner_numberOperator, hφ, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

end ManyBody.HardCore
