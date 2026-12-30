/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DrivenSegment

/-!
# Propagation to equal integrated length

Compute the commutator in the frame at a median of the integrated
interaction strength. The two observables then travel for half the
original cost, one of them under the reversed drive.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.DrivenInteraction

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem norm_commutator_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    ‖U * A * Uᴴ * (U * B * Uᴴ) - U * B * Uᴴ * (U * A * Uᴴ)‖ = ‖A * B - B * A‖ := by
  have h (M N : Matrix n n ℂ) :
      U * M * Uᴴ * (U * N * Uᴴ) = U * (M * N) * Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * M) Uᴴ,
      ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.mul_one,
      Matrix.mul_assoc U M]
  rw [h, h, ← Matrix.sub_mul, ← Matrix.mul_sub, ← star_eq_conjTranspose,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hU]

variable (P : DrivenInteraction G X T F)

/-- Commutator at an arbitrary intermediate point, with the earlier part reversed. -/
theorem norm_commutator_segment {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (A B : Op) :
    ‖P.evolve A * B - B * P.evolve A‖ =
      ‖(P.segment hu ⟨zero_le_one, le_rfl⟩).evolve A *
        (P.segment hu ⟨le_rfl, zero_le_one⟩).evolve B -
        (P.segment hu ⟨le_rfl, zero_le_one⟩).evolve B *
        (P.segment hu ⟨zero_le_one, le_rfl⟩).evolve A‖ := by
  rw [← norm_commutator_conj (P.unitary hu) (P.evolve A) B]
  simp only [evolve, path_segment_one, P.initial, Matrix.one_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Split a drive into two equal-cost pieces for a commutator estimate. -/
theorem exists_half_length :
    ∃ Q R : DrivenInteraction G X T F, Q.length = P.length / 2 ∧ R.length = P.length / 2 ∧
      ∀ A B : Op, ‖P.evolve A * B - B * P.evolve A‖ =
        ‖Q.evolve A * R.evolve B - R.evolve B * Q.evolve A‖ := by
  obtain ⟨u, hu, h₁, h₂⟩ := Real.exists_speed_midpoint P.continuous_speed P.nonneg
  exact ⟨P.segment hu ⟨zero_le_one, le_rfl⟩, P.segment hu ⟨le_rfl, zero_le_one⟩,
    (P.length_segment hu _).trans h₁, (P.length_segment hu _).trans h₂,
    P.norm_commutator_segment hu⟩

end ManyBody.DrivenInteraction
