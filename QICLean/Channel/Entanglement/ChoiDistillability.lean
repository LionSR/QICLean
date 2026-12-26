/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ChoiCertificate
public import QICLean.Channel.Entanglement.FiniteCopyDistillability
public import QICLean.Channel.Entanglement.MaxEntangledOverlap
import QICLean.Channel.Entanglement.BellOverlapBound
import QICLean.Channel.Entanglement.ReverseBlockCriterion
import QICLean.Channel.Entanglement.TwoQubitDistillability

/-!
# Bell overlap and finite-copy bounds from a Choi certificate

A single Choi witness for a rectangular product preparation gives a uniform
Bell-overlap bound, hence finite-copy undistillability by recurrence.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open Matrix

namespace QuantumInfo

/-- The three positive forms and the seed-kernel equation of the Choi criterion. -/
structure ChoiWitness {ι ο : Type*} [Fintype ι] [Fintype ο] [DecidableEq ο]
    (J Q : Matrix (ι × ο) (ι × ο) ℂ) (u : ι → ℂ) : Prop where
  add_pos : (J + Q).PosSemidef
  sub_pos : (J - Q).PosSemidef
  partialTranspose_pos : (partialTransposeLeft Q).PosSemidef
  kernel : (J - Q) * conjVecTensorId ο u = 0

section ProductPreparation

variable {A B D E : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {L : Matrix A A ℂ →ₗ[ℂ] Matrix D D ℂ}
  {M : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ}
  {C : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (D × E) (D × E) ℂ}
  {Q : Matrix ((A × B) × (D × E)) ((A × B) × (D × E)) ℂ}
  {u : A × B → ℂ} {ρ : Matrix (D × E) (D × E) ℂ} {c : ℝ}

/-- An input-first Choi witness for a product preparation gives the all-copy Bell bound. -/
theorem bellOverlap_separableOperation_le_of_choiWitness
    (hL : IsCPMap L) (hM : IsCPMap M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hc : 0 ≤ c) (hρ : ρ = (c : ℂ) • C (vecMulVec u (star u)))
    (hQ : ChoiWitness (rectangularChoi C) Q u)
    (n : ℕ) (Λ : SeparableOperation (Fin n → D) (Fin n → E) (Fin 2) (Fin 2)) :
    maxEntangledOverlap 2 (Λ.map (bipartiteCopies n ρ)) ≤
      ((1 + Real.sqrt 2) / 4) * (Λ.map (bipartiteCopies n ρ)).trace.re := by
  obtain ⟨_, _, hadd, hsub, hcop, hu⟩ :=
    exists_map_of_choiCertificate hQ.add_pos hQ.sub_pos hQ.partialTranspose_pos hQ.kernel
  exact bellOverlap_separableOperation_le hL hM hC hadd hsub hcop hu hc hρ n Λ

/-- The uniform cap from a Choi witness rules out finite-copy distillation via recurrence. -/
theorem finiteCopyUndistillable_of_choiWitness
    (hL : IsCPMap L) (hM : IsCPMap M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hc : 0 ≤ c) (hρ : ρ = (c : ℂ) • C (vecMulVec u (star u)))
    (hQ : ChoiWitness (rectangularChoi C) Q u) :
    IsFiniteCopyUndistillable ρ := by
  -- `J(C) = ((J(C) + Q) + (J(C) - Q)) / 2 ≥ 0`, so `C` is completely positive.
  have hJ : (rectangularChoi C).PosSemidef := by
    have h := (hQ.add_pos.add hQ.sub_pos).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have heq : (1 / 2 : ℝ) • (rectangularChoi C + Q + (rectangularChoi C - Q)) =
        rectangularChoi C := by
      module
    rwa [heq] at h
  have hpos : ρ.PosSemidef := by
    rw [hρ]
    exact (((isCPMap_iff_rectangularChoi_posSemidef C).mpr hJ).map_posSemidef
      (posSemidef_vecMulVec_self_star u)).smul (by exact_mod_cast hc)
  apply isFiniteCopyUndistillable_of_uniform_bellOverlap_cap hpos
    (c := (1 + Real.sqrt 2) / 4)
  · nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · exact fun n _ Λ ↦ bellOverlap_separableOperation_le_of_choiWitness hL hM hC hc hρ hQ n Λ

end ProductPreparation
end QuantumInfo
