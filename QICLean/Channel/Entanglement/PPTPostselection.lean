/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PartialMeasurement

/-!
# Sharing the input with both output sectors

When the input is large it is cheaper to reserve disjoint sectors for
the two outputs. A partial measurement, undone on the initial input,
allows the input space to have full dimension.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- A two-step simulation in dimension `max a (b+c)` by a trace-preserving
PPT channel, with one input and one output filter. The filters may
amplify norms. -/
theorem exists_pptChannel_filtered_square (hb : 0 < b) (ha : a ≤ d) (hbc : b + c ≤ d)
    (hE : IsChannel E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsChannel F) (hF' : IsCompletelyCopositiveMap F) :
    ∃ (L : Mat d →ₗ[ℂ] Mat d) (R : Matrix (Fin d) (Fin a) ℂ) (Z : Matrix (Fin c) (Fin d) ℂ),
      IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      ∀ X, singleKrausMap Z (L (L (singleKrausMap R X))) = F (E X) := by
  obtain ⟨V, W, hv, hw, hz⟩ := exists_fin_orthogonal_frames hbc
  obtain ⟨U, hu⟩ := exists_fin_isometry ha
  obtain ⟨A, hA, hA', hU⟩ := exists_pptChannel_extension hb hE hE' hu
  obtain ⟨D, G, hG, hD⟩ := exists_noClick_filter hv
  let Y := (4 / 5 : ℂ) • W
  let Z := (5 / 4 : ℂ) • Wᴴ
  let L := filteredBranch A V D + filteredBranch F Y Vᴴ
  have hcp : IsCPMap L :=
    (filteredBranch_isCPMap hA.cp).add (filteredBranch_isCPMap hF.cp)
  have hco : IsCompletelyCopositiveMap L :=
    (filteredBranch_isCompletelyCopositiveMap hA').add
      (filteredBranch_isCompletelyCopositiveMap hF')
  have htr : IsTracePreservingMap L := by
    intro X
    dsimp only [L, Y]
    rw [filteredBranch_smul_left, LinearMap.add_apply, trace_add,
      filteredBranch_trace hA.tp hv, filteredBranch_trace hF.tp hw,
      ← trace_add, ← Matrix.add_mul, hD, Matrix.one_mul]
  have hZY : Z * Y = 1 := by
    simp only [Z, Y, Matrix.smul_mul, Matrix.mul_smul, hw, smul_smul]
    norm_num
  have hZV : Z * V = 0 := by
    have : Wᴴ * V = 0 := by simpa using congrArg conjTranspose hz
    simp only [Z, Matrix.smul_mul, this, smul_zero]
  have hVY : Vᴴ * Y = 0 := by simp [Y, Matrix.mul_smul, hz]
  refine ⟨L, G * U, Z, ⟨hcp, htr⟩, hco, fun X => ?_⟩
  have hf : singleKrausMap Vᴴ (L (singleKrausMap (G * U) X)) = E X := by
    dsimp only [L]
    rw [LinearMap.add_apply, map_add, filteredBranch_apply, filteredBranch_apply,
      singleKrausMap_retract hv, singleKrausMap_disjoint hVY, add_zero,
      ← LinearMap.comp_apply (singleKrausMap D), singleKrausMap_comp,
      ← Matrix.mul_assoc, hG, Matrix.one_mul, hU]
  exact (compress_filtered_sum hZV hZY _).trans (congrArg F hf)

end Matrix
