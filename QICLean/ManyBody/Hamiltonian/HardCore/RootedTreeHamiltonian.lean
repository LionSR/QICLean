/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeSpectrum
public import QICLean.ManyBody.Hamiltonian.HardCore.HardCoreNumber
public import QICLean.ManyBody.Hamiltonian.HardCore.PositiveLift
import QICLean.ManyBody.Hamiltonian.HardCore.HardCoreSectorGap

/-!
# The Hastings tree Hamiltonian and its high particle sectors

The Hamiltonian is the hard-core lift of the vertex incidence Gram matrix,
equivalently the sum of the squares of the weighted lowering differences.
The coefficient gap and depth-mode tail give uniform positive energy in
every sector with at least two particles.

Source: Sections 2 and 3 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.

## Main definitions

* `ManyBody.HardCore.RootedTree.Configuration` — the qubit occupation basis on the tree vertices.
* `ManyBody.HardCore.RootedTree.hastingsEdgeLowering` — the weighted edge lowering difference
  `a_c - (1 / 128) • a_{p(c)}`.
* `ManyBody.HardCore.RootedTree.hastingsHamiltonian` — the hard-core quadratic lift of the vertex
  incidence Gram matrix.

## Main results

* `ManyBody.HardCore.RootedTree.hastingsHamiltonian_eq_sum_edges` — sum-of-squares expansion over
  tree edges.
* `ManyBody.HardCore.RootedTree.hastingsHamiltonian_posSemidef` — positive semidefiniteness.
* `ManyBody.HardCore.RootedTree.hastingsHamiltonian_sector_energy_ge` — uniform `735/2048` energy
  lower bound on every sector with at least two particles.
* `ManyBody.HardCore.RootedTree.hastingsHamiltonian_mulVec_vacuum` — the vacuum is a zero-energy
  state.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace ManyBody.HardCore.RootedTree

/-- The occupation basis on all vertices of the Hastings tree. -/
abbrev Configuration (L : ℕ) := Site 256 L → Fin 2

/-- The edge lowering difference for the Hastings weight `1/128`. -/
noncomputable def hastingsEdgeLowering {L : ℕ} (e : Edge 256 L) :
    Matrix (Configuration L) (Configuration L) ℂ :=
  lowering (child e) - (1 / 128 : ℂ) • lowering (parent e)

/-- The Hamiltonian obtained from the vertex Gram matrix by the hard-core lift. -/
noncomputable def hastingsHamiltonian (L : ℕ) :
    Matrix (Configuration L) (Configuration L) ℂ :=
  quadraticLift lowering (hastingsVertexGram L)

private theorem incidenceModeOperator_eq_hastingsEdgeLowering {L : ℕ} (e : Edge 256 L) :
    modeOperator lowering (incidenceMatrix (1 / 128 : ℂ) e) = hastingsEdgeLowering e := by
  classical
  simp only [modeOperator, incidenceMatrix, hastingsEdgeLowering, sub_smul,
    Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The lift is the sum of the positive squares of the edge lowerings. -/
theorem hastingsHamiltonian_eq_sum_edges (L : ℕ) :
    hastingsHamiltonian L =
      ∑ e : Edge 256 L, (hastingsEdgeLowering e)ᴴ * hastingsEdgeLowering e := by
  unfold hastingsHamiltonian hastingsVertexGram
  rw [quadraticLift_gram]
  simp only [incidenceModeOperator_eq_hastingsEdgeLowering]

/-- The tree Hamiltonian is positive semidefinite. -/
theorem hastingsHamiltonian_posSemidef (L : ℕ) : (hastingsHamiltonian L).PosSemidef :=
  posSemidef_quadraticLift lowering (hastingsVertexGram_posSemidef L)

private theorem hastingsComplexMode_star (L : ℕ) :
    star (hastingsComplexMode L) = hastingsComplexMode L := by
  ext v
  simp [hastingsComplexMode]

private theorem hastingsComplexMode_norm_sq (L : ℕ) (v : Site 256 L) :
    ‖hastingsComplexMode L v‖ ^ 2 = hastingsMode v ^ 2 := by
  rw [hastingsComplexMode, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The Hamiltonian has energy at least `735/2048` in each sector with at least two particles. -/
theorem hastingsHamiltonian_sector_energy_ge (L : ℕ) {m : ℕ} (hm : 2 ≤ m)
    {φ : EuclideanSpace ℂ (Configuration L)} (hφ : IsParticleSector m φ) :
    (735 / 2048 : ℝ) * ‖φ‖ ^ 2 ≤ (⟪φ, toEuclideanLin (hastingsHamiltonian L) φ⟫_ℂ).re := by
  apply hardCore_sector_energy_ge (hastingsComplexMode L) root ?_ ?_ ?_ hm hφ
  · have hp := Matrix.le_iff.mp (hastingsVertexGram_gap L)
    simpa only [hastingsComplexMode_star, RCLike.real_smul_eq_coe_smul (K := ℂ)] using! hp
  · simpa only [hastingsComplexMode_norm_sq] using sum_hastingsMode_sq (L := L)
  · simpa only [hastingsComplexMode_norm_sq] using hastingsMode_tail_sq_le (L := L)

/-- The vacuum is a zero-energy state of the tree Hamiltonian. -/
theorem hastingsHamiltonian_mulVec_vacuum (L : ℕ) :
    (hastingsHamiltonian L).mulVec (Pi.single (0 : Configuration L) (1 : ℂ)) = 0 := by
  rw [hastingsHamiltonian_eq_sum_edges, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, hastingsEdgeLowering, Matrix.sub_mulVec, Matrix.smul_mulVec,
    lowering_mulVec_zero_config, lowering_mulVec_zero_config, smul_zero, sub_self,
    Matrix.mulVec_zero]

end ManyBody.HardCore.RootedTree
