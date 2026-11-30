/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Hamiltonian.HardCore.HardCoreNumber
import QICLean.ManyBody.Hamiltonian.HardCore.PositiveLift

/-!
# Number conservation of hard-core quadratic lifts

A lowering lowers the occupation number by one, so a lowering followed by
a raising conserves it. The matrix therefore splits into independent number
sectors. Coordinate restriction to a sector preserves the eigenvalue
equation, including its zero-eigenvalue case.

Source: Sections 2 and 3 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

open Matrix

namespace ManyBody.HardCore

variable {ι : Type*} [Fintype ι]

section MatrixConservation

variable [DecidableEq ι]

/-- A nonzero lowering coefficient requires one fewer particle at its output. -/
theorem occupation_eq_add_one_of_lowering_apply_ne_zero (v : ι)
    {σ τ : ι → Fin 2} (hnz : lowering v σ τ ≠ 0) :
    occupation τ = occupation σ + 1 := by
  rw [lowering, ManyBody.placeAt_apply] at hnz
  by_cases hoff : ∀ u, u ≠ v → σ u = τ u
  · rw [ite_eq_left hoff] at hnz
    have hbit : σ v = 0 ∧ τ v = 1 := by
      generalize σ v = i at hnz ⊢
      generalize τ v = j at hnz ⊢
      fin_cases i <;> fin_cases j <;> simp_all [qubitLowering]
    have hs := Finset.sum_erase_add (s := Finset.univ) (fun u ↦ (σ u : ℕ)) (Finset.mem_univ v)
    have ht := Finset.sum_erase_add (s := Finset.univ) (fun u ↦ (τ u : ℕ)) (Finset.mem_univ v)
    have hsum : (∑ u ∈ Finset.univ.erase v, (σ u : ℕ)) =
        ∑ u ∈ Finset.univ.erase v, (τ u : ℕ) :=
      Finset.sum_congr rfl fun u hu ↦ congrArg Fin.val (hoff u (Finset.ne_of_mem_erase hu))
    change (∑ u ∈ Finset.univ.erase v, (σ u : ℕ)) + (σ v : ℕ) = occupation σ at hs
    change (∑ u ∈ Finset.univ.erase v, (τ u : ℕ)) + (τ v : ℕ) = occupation τ at ht
    rw [hbit.1] at hs
    rw [hbit.2] at ht
    omega
  · exact (hnz (ite_eq_right hoff)).elim

/-- A matrix preserves occupation if it has no coefficients between distinct number sectors. -/
def PreservesOccupation (A : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : Prop :=
  ∀ σ τ, occupation σ ≠ occupation τ → A σ τ = 0

/-- Every product of a raising and a lowering preserves occupation. -/
theorem preservesOccupation_lowering_adjoint_mul (u v : ι) :
    PreservesOccupation ((lowering u)ᴴ * lowering v) := by
  intro σ τ hστ
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  rw [Matrix.conjTranspose_apply]
  by_cases hu : lowering u η σ = 0
  · simp [hu]
  by_cases hv : lowering v η τ = 0
  · simp [hv]
  exact (hστ ((occupation_eq_add_one_of_lowering_apply_ne_zero u hu).trans
    (occupation_eq_add_one_of_lowering_apply_ne_zero v hv).symm)).elim

/-- The hard-core quadratic lift has no matrix entries between different number sectors. -/
theorem preservesOccupation_quadraticLift (A : Matrix ι ι ℂ) :
    PreservesOccupation (quadraticLift lowering A) := by
  intro σ τ hστ
  change (∑ u, ∑ v, A u v • ((lowering u)ᴴ * lowering v)) σ τ = 0
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
    rw [preservesOccupation_lowering_adjoint_mul u v σ τ hστ, smul_zero]

/-- A matrix preserving occupation commutes with the number operator. -/
theorem PreservesOccupation.commute_numberOperator
    {A : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hA : PreservesOccupation A) :
    Commute A (numberOperator : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) := by
  change A * numberOperator = numberOperator * A
  rw [numberOperator_eq_diagonal]
  ext σ τ
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hστ : occupation σ = occupation τ
  · rw [hστ, mul_comm]
  · simp [hA σ τ hστ]

end MatrixConservation

/-- The coordinate projection onto configurations with `m` occupied sites. -/
def numberSectorPart (m : ℕ) (x : (ι → Fin 2) → ℂ) : (ι → Fin 2) → ℂ :=
  fun σ ↦ if occupation σ = m then x σ else 0

/-- A sector projection is nonzero if it retains a nonzero coordinate. -/
theorem numberSectorPart_ne_zero_of_apply_ne_zero
    {x : (ι → Fin 2) → ℂ} {σ : ι → Fin 2} (h : x σ ≠ 0) :
    numberSectorPart (occupation σ) x ≠ 0 := by
  intro hzero
  exact h (by simpa [numberSectorPart] using congrFun hzero σ)

/-- Every nonzero vector has a nonzero component in some number sector. -/
theorem exists_numberSectorPart_ne_zero {x : (ι → Fin 2) → ℂ} (h : x ≠ 0) :
    ∃ m, numberSectorPart m x ≠ 0 := by
  have hex : ∃ σ, x σ ≠ 0 := by
    by_contra! hz
    exact h (funext hz)
  obtain ⟨σ, hσ⟩ := hex
  exact ⟨occupation σ, numberSectorPart_ne_zero_of_apply_ne_zero hσ⟩

/-- The all-zero configuration is the only configuration with no particles. -/
theorem occupation_eq_zero_iff (σ : ι → Fin 2) : occupation σ = 0 ↔ σ = 0 := by
  constructor
  · intro h
    funext v
    apply Fin.ext
    change (σ v : ℕ) = 0
    have hsum : (σ v : ℕ) ≤ occupation σ :=
      Finset.single_le_sum (f := fun u ↦ (σ u : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)
    omega
  · rintro rfl
    simp [occupation]

/-- The zero-particle component is the vacuum times its input amplitude. -/
theorem numberSectorPart_zero (x : (ι → Fin 2) → ℂ) :
    numberSectorPart 0 x = x 0 • (open scoped Classical in Pi.single (0 : ι → Fin 2) (1 : ℂ)) := by
  classical
  funext σ
  by_cases hσ : σ = 0
  · subst σ
    simp [numberSectorPart, occupation]
  · have hocc : occupation σ ≠ 0 := fun h ↦ hσ ((occupation_eq_zero_iff σ).mp h)
    simp [numberSectorPart, hocc, Pi.single_eq_of_ne hσ]

variable [DecidableEq ι]

/-- The restriction to a number sector is a number-operator eigenvector equation. -/
theorem numberOperator_mulVec_numberSectorPart (m : ℕ) (x : (ι → Fin 2) → ℂ) :
    (numberOperator : Matrix (ι → Fin 2) (ι → Fin 2) ℂ).mulVec (numberSectorPart m x) =
      (m : ℂ) • numberSectorPart m x := by
  rw [numberOperator_eq_diagonal]
  funext σ
  rw [Matrix.mulVec_diagonal]
  by_cases hσ : occupation σ = m <;>
    simp [numberSectorPart, hσ]

/-- The projected vector belongs to the physical `m`-particle eigenspace. -/
theorem isParticleSector_numberSectorPart (m : ℕ) (x : (ι → Fin 2) → ℂ) :
    IsParticleSector m (WithLp.toLp 2 (numberSectorPart m x)) := by
  unfold IsParticleSector
  apply WithLp.ofLp_injective 2
  exact numberOperator_mulVec_numberSectorPart m x

/-- A number-conserving matrix commutes with coordinate projection onto each sector. -/
theorem PreservesOccupation.mulVec_numberSectorPart
    {A : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hA : PreservesOccupation A)
    (m : ℕ) (x : (ι → Fin 2) → ℂ) :
    A.mulVec (numberSectorPart m x) = numberSectorPart m (A.mulVec x) := by
  funext σ
  change (∑ τ, A σ τ * (if occupation τ = m then x τ else 0)) =
    if occupation σ = m then ∑ τ, A σ τ * x τ else 0
  by_cases hσ : occupation σ = m
  · rw [ite_eq_left hσ]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hτ : occupation τ = m
    · rw [ite_eq_left hτ]
    · simp only [hA σ τ (fun hστ ↦ hτ (hστ.symm.trans hσ)), zero_mul]
  · rw [ite_eq_right hσ]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : occupation τ = m
    · rw [hA σ τ (fun hστ ↦ hσ (hστ.trans hτ)), zero_mul]
    · rw [ite_eq_right hτ, mul_zero]

/-- Restricting an eigenvector of a number-conserving matrix retains its eigenvalue. -/
theorem PreservesOccupation.mulVec_numberSectorPart_of_eigen
    {A : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hA : PreservesOccupation A)
    {x : (ι → Fin 2) → ℂ} {μ : ℂ} (hx : A.mulVec x = μ • x) (m : ℕ) :
    A.mulVec (numberSectorPart m x) = μ • numberSectorPart m x := by
  rw [hA.mulVec_numberSectorPart, hx]
  funext σ
  by_cases hσ : occupation σ = m <;> simp [numberSectorPart, hσ]

end ManyBody.HardCore
