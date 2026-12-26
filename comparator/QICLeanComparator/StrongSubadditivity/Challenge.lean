/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Strong subadditivity of the von Neumann entropy

For a density matrix `ρ` on a tripartite system `A ⊗ B ⊗ C` of finite dimension, with reduced
matrices `ρ_AB`, `ρ_BC` and `ρ_B`, the von Neumann entropies satisfy
`S(ρ) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`. Equivalently, the conditional mutual information
`I(A : C | B)` is nonnegative. The three systems are given by arbitrary finite sets of basis labels.

Source: E. H. Lieb and M. B. Ruskai, *Proof of the strong subadditivity of quantum-mechanical
entropy*, J. Math. Phys. 14, 1938 (1973).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace StrongSubadditivity

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The **von Neumann entropy** `S(ρ) = -∑ᵢ λᵢ log λᵢ` of a Hermitian matrix with eigenvalues `λᵢ`
(natural logarithm, `0 log 0 = 0`). For a density matrix it is `-tr (ρ log ρ)`. -/
noncomputable def entropy {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

/-- A **density matrix**: positive semidefinite with trace one. -/
def IsDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The reduced matrix `ρ_AB = tr_C ρ`. -/
def reduceAB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q ↦ ∑ c, ρ (p.1, p.2, c) (q.1, q.2, c)

/-- The reduced matrix `ρ_BC = tr_A ρ`. -/
def reduceBC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  Matrix.of fun p q ↦ ∑ a, ρ (a, p) (a, q)

/-- The reduced matrix `ρ_B = tr_{AC} ρ`. -/
def reduceB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b b' ↦ ∑ a, ∑ c, ρ (a, b, c) (a, b', c)

omit [Fintype A] [Fintype B] in
/-- The reduced matrix `ρ_AB` of a Hermitian matrix is Hermitian. -/
theorem reduceAB_isHermitian {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.IsHermitian) :
    (reduceAB ρ).IsHermitian := by
  ext p q
  simp only [reduceAB, conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun c _ ↦ hρ.apply _ _

omit [Fintype B] [Fintype C] in
/-- The reduced matrix `ρ_BC` of a Hermitian matrix is Hermitian. -/
theorem reduceBC_isHermitian {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.IsHermitian) :
    (reduceBC ρ).IsHermitian := by
  ext p q
  simp only [reduceBC, conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ hρ.apply _ _

omit [Fintype B] in
/-- The reduced matrix `ρ_B` of a Hermitian matrix is Hermitian. -/
theorem reduceB_isHermitian {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.IsHermitian) :
    (reduceB ρ).IsHermitian := by
  ext p q
  simp only [reduceB, conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ hρ.apply _ _

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **Strong subadditivity of the von Neumann entropy** (Lieb–Ruskai). Every density matrix `ρ` on
a finite-dimensional tripartite system satisfies `S(ρ) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`. -/
theorem entropy_add_entropy_le (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    entropy hρ.1.isHermitian + entropy (reduceB_isHermitian hρ.1.isHermitian) ≤
      entropy (reduceAB_isHermitian hρ.1.isHermitian) +
        entropy (reduceBC_isHermitian hρ.1.isHermitian) := by
  sorry

end StrongSubadditivity
