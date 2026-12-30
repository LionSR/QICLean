/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTSwitch

/-!
# A two-step PPT channel with overlapping input and output

Only the first input and the intermediate sector must be disjoint.
The terminal embedding can reuse any part of the whole ambient space.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Two PPT channels can be executed in succession by two applications of a
single PPT channel. The output is not required to be disjoint from either
of the other sectors. -/
theorem exists_pptChannel_two_steps (hd : 0 < d)
    (hE : IsChannel E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsChannel F) (hF' : IsCompletelyCopositiveMap F)
    {U : Matrix (Fin d) (Fin a) ℂ} {V : Matrix (Fin d) (Fin b) ℂ}
    {W : Matrix (Fin d) (Fin c) ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) (hz : Uᴴ * V = 0) :
    ∃ L : Mat d →ₗ[ℂ] Mat d, IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      (∀ X, L (singleKrausMap U X) = singleKrausMap V (E X)) ∧
      (∀ X, L (singleKrausMap V X) = singleKrausMap W (F X)) := by
  obtain ⟨ρ, hρ, ht⟩ := exists_posSemidef_trace_one hd
  let P := U * Uᴴ + V * Vᴴ
  have hP := isOrthogonalProjection_two_frames hu hv hz
  let M := filteredBranch E V Uᴴ + filteredBranch F W Vᴴ
  have hcp : IsCPMap M :=
    (filteredBranch_isCPMap hE.cp).add (filteredBranch_isCPMap hF.cp)
  have hco : IsCompletelyCopositiveMap M :=
    (filteredBranch_isCompletelyCopositiveMap hE').add
      (filteredBranch_isCompletelyCopositiveMap hF')
  have htr (X) : trace (M X) = trace (P * X) := by
    dsimp only [M, P]
    rw [LinearMap.add_apply, trace_add, filteredBranch_trace hE.tp hv,
      filteredBranch_trace hF.tp hw, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      Matrix.add_mul, trace_add]
  have hz' : Vᴴ * U = 0 := by simpa using congrArg conjTranspose hz
  refine ⟨supportCompletion M P ρ,
    supportCompletion_isChannel M P ρ hcp hP.1 hP.2 htr hρ ht,
    supportCompletion_isCompletelyCopositiveMap hco P hρ, fun X => ?_, fun X => ?_⟩
  · have hg : P * U = U := by
      simp only [P, Matrix.add_mul, Matrix.mul_assoc, hu, hz', Matrix.mul_zero,
        Matrix.mul_one, add_zero]
    rw [supportCompletion_singleKrausMap M hP ρ hg]
    simp only [M, LinearMap.add_apply, filteredBranch_apply, singleKrausMap_retract hu,
      singleKrausMap_disjoint hz', map_zero, add_zero]
  · have hg : P * V = V := by
      simp only [P, Matrix.add_mul, Matrix.mul_assoc, hv, hz, Matrix.mul_zero,
        Matrix.mul_one, zero_add]
    rw [supportCompletion_singleKrausMap M hP ρ hg]
    simp only [M, LinearMap.add_apply, filteredBranch_apply, singleKrausMap_retract hv,
      singleKrausMap_disjoint hz, map_zero, zero_add]

/-- Lossless simulation for PPT channels. Both the encoding and the
output embedding are isometric, with no postselection probability. -/
theorem exists_pptChannel_isometric_square (hd : 0 < d) (hab : a + b ≤ d) (hc : c ≤ d)
    (hE : IsChannel E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsChannel F) (hF' : IsCompletelyCopositiveMap F) :
    ∃ (L : Mat d →ₗ[ℂ] Mat d) (U : Matrix (Fin d) (Fin a) ℂ) (W : Matrix (Fin d) (Fin c) ℂ),
      IsChannel L ∧ IsCompletelyCopositiveMap L ∧ Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧
      ∀ X, L (L (singleKrausMap U X)) = singleKrausMap W (F (E X)) := by
  obtain ⟨U, V, hu, hv, hz⟩ := exists_fin_orthogonal_frames hab
  obtain ⟨W, hw⟩ := exists_fin_isometry hc
  obtain ⟨L, hl, hl', h₁, h₂⟩ :=
    exists_pptChannel_two_steps hd hE hE' hF hF' hu hv hw hz
  exact ⟨L, U, W, hl, hl', hu, hw, fun X => by rw [h₁, h₂]⟩

end Matrix
