/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Ising
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.LinearAlgebra.Matrix.Permutation
import QICLean.ManyBody.Sites.ConfigurationMap
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# A central spin with Ising interactions

A commuting two-body interaction on a star detects the whole row sum
of the couplings to distant sites. The centre spin is flipped by a
single-site Pauli observable.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.Ising

variable {V : Type*} [Fintype V] [DecidableEq V] {x : V} {D S : Finset V} {J : V → ℝ}
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

/-- Pauli X at the central spin. -/
noncomputable def spinFlip (x : V) : Op := Equiv.Perm.permMatrix ℂ (flipAt x)

theorem spinFlip_apply (x : V) (σ τ : Ω) :
    spinFlip x σ τ = if flipAt x σ = τ then 1 else 0 := by
  simp [spinFlip, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem spinFlip_mem (x : V) : spinFlip x ∈ supportedOperators Spins {x} := by
  refine QuantumCircuit.IsLocalPerm.permMatrix_mem_supportedOperators (σ := flipAt x) ?_
  constructor
  · intro σ v hv
    simp only [mem_singleton] at hv
    simp [flipAt, hv]
  intro σ τ h v hv
  simp [flipAt, h v hv]

theorem spinFlip_isHermitian (x : V) : (spinFlip x).IsHermitian := by
  rw [IsHermitian, spinFlip, conjTranspose_permMatrix]
  rfl

@[simp] theorem norm_spinFlip (x : V) : ‖spinFlip x‖ = 1 := by
  have h : spinFlip x ∈ unitary Op := Equiv.Perm.permMatrix_mem_unitaryGroup (flipAt x)
  exact CStarRing.norm_of_mem_unitary h

/-- The bonds `-J(y) Zₓ Zᵧ` indexed by `y ∈ D`. -/
noncomputable def starInteraction (x : V) (D : Finset V) (J : V → ℝ) :
    Interaction Spins (fun y : D ↦ {x, y.val}) where
  term y := bond x y.val (J y)
  mem _ := bond_mem _ _ _

theorem starInteraction_isHermitian (x : V) (D : Finset V) (J : V → ℝ) (i : D) :
    ((starInteraction x D J).term i).IsHermitian := bond_isHermitian _ _ _

theorem starInteraction_commute (x : V) (D : Finset V) (J : V → ℝ) (i j : D) :
    Commute ((starInteraction x D J).term i) ((starInteraction x D J).term j) := by
  unfold Commute SemiconjBy
  simp only [starInteraction, bond, diagonal_mul_diagonal]
  congr 1
  ext
  exact mul_comm _ _

/-- Pairwise majorization and the row sum suffice for the full decay
norm, including equal sites and arbitrary disconnected components. -/
theorem starInteraction_hasDecayBound {G : SimpleGraph V} {F : ℕ∞ → ℝ}
    (hF : ∀ d, 0 ≤ F d) (hs : ∑ y ∈ D, |J y| ≤ F 0)
    (hJ : ∀ y ∈ D, |J y| ≤ F (G.edist x y)) :
    HasDecayBound G (fun y : D ↦ {x, y.val})
      (fun y ↦ ‖(starInteraction x D J).term y‖) F 1 := by
  intro a b
  simp only [one_mul, starInteraction, norm_bond]
  by_cases he : a = b
  · subst b
    rw [SimpleGraph.edist_self]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _).trans ?_
    exact (sum_attach D (fun y ↦ |J y|)).le.trans hs
  let L := univ.filter fun y : D ↦ a ∈ ({x, y.val} : Finset V) ∧ b ∈ ({x, y.val} : Finset V)
  change ∑ y ∈ L, |J y| ≤ F (G.edist a b)
  rcases L.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, sum_empty]
    exact hF _
  have hemp (z : D) (hz : z ∈ L) : (a = x ∧ b = z.val) ∨ (a = z.val ∧ b = x) := by
    simp only [L, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hz
    grind
  have hL : L = {y} := by
    ext z
    rw [mem_singleton]
    refine ⟨fun hz ↦ Subtype.ext ?_, fun h ↦ h.symm ▸ hy⟩
    have := hemp y hy
    have := hemp z hz
    grind
  rw [hL, sum_singleton]
  rcases hemp y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hJ _ y.property
  rw [SimpleGraph.edist_comm]
  exact hJ _ y.property

/-- Classical energy as a function of a configuration. -/
noncomputable def starEnergy (x : V) (D : Finset V) (J : V → ℝ) (σ : Ω) : ℝ :=
  ∑ y ∈ D, -J y * sign x y σ

theorem starInteraction_hamiltonian (x : V) (D : Finset V) (J : V → ℝ) :
    (starInteraction x D J).hamiltonian = diagonal fun σ ↦ (starEnergy x D J σ : ℂ) := by
  unfold LocalInteraction.hamiltonian
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp only [Matrix.sum_apply, starInteraction, bond, diagonal_apply_eq, starEnergy,
      Complex.ofReal_sum]
    exact sum_attach D (fun y ↦ ((-J y * sign x y σ : ℝ) : ℂ))
  simp [Matrix.sum_apply, starInteraction, bond, diagonal_apply_ne _ h]

end ManyBody.Ising
