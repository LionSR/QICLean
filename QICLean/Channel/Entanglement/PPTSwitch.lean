/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.CoordinateEmbedding

/-!
# Filtering a PPT channel on both sides

An isometric output does not change the trace effect of an input
filter. This lets two branches share a trace budget on a common space.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Embed the output in a common space and apply a filter to the input. -/
noncomputable def filteredBranch (E : Mat a →ₗ[ℂ] Mat b)
    (V : Matrix (Fin d) (Fin b) ℂ) (R : Matrix (Fin a) (Fin d) ℂ) :
    Mat d →ₗ[ℂ] Mat d :=
  (singleKrausMap V).comp (E.comp (singleKrausMap R))

variable {U : Matrix (Fin d) (Fin a) ℂ} {V : Matrix (Fin d) (Fin b) ℂ}
  {R : Matrix (Fin a) (Fin d) ℂ}

/-- Both filters act by single Kraus matrices. -/
theorem filteredBranch_apply (X : Mat d) :
    filteredBranch E V R X = singleKrausMap V (E (singleKrausMap R X)) := rfl

/-- Filtering preserves complete positivity. -/
theorem filteredBranch_isCPMap (hE : IsCPMap E) :
    IsCPMap (filteredBranch E V R) :=
  (singleKrausMap_isCPMap V).comp (hE.comp (singleKrausMap_isCPMap R))

/-- Filtering preserves complete copositivity. -/
theorem filteredBranch_isCompletelyCopositiveMap (hE : IsCompletelyCopositiveMap E) :
    IsCompletelyCopositiveMap (filteredBranch E V R) :=
  (singleKrausMap_isCPMap V).comp_isCompletelyCopositiveMap
    (hE.comp_isCPMap (singleKrausMap_isCPMap R))

/-- With an isometric output, the effect depends only on the input filter. -/
theorem filteredBranch_trace (hE : IsTracePreservingMap E) (hv : Vᴴ * V = 1)
    (R : Matrix (Fin a) (Fin d) ℂ) (X : Mat d) :
    trace (filteredBranch E V R X) = trace (Rᴴ * R * X) := by
  rw [filteredBranch_apply, trace_singleKrausMap_eq_trace_effect, hv, Matrix.one_mul,
    hE, trace_singleKrausMap_eq_trace_effect]

/-- A PPT channel on a sector extends to a PPT channel on the full
input space without changing the output for any supported operator. -/
theorem exists_pptChannel_extension (hb : 0 < b)
    (hE : IsChannel E) (hE' : IsCompletelyCopositiveMap E) (hu : Uᴴ * U = 1) :
    ∃ S : Mat d →ₗ[ℂ] Mat b, IsChannel S ∧ IsCompletelyCopositiveMap S ∧
      ∀ X, S (singleKrausMap U X) = E X := by
  obtain ⟨ρ, hρ, ht⟩ := exists_posSemidef_trace_one hb
  let S := E.comp (singleKrausMap Uᴴ)
  have hP := isOrthogonalProjection_frame hu
  have htr (X) : trace (S X) = trace (U * Uᴴ * X) := by
    rw [show S X = E (singleKrausMap Uᴴ X) from rfl, hE.tp,
      trace_singleKrausMap_eq_trace_effect, conjTranspose_conjTranspose]
  have hk := singleKrausMap_isCPMap Uᴴ
  refine ⟨supportCompletion S (U * Uᴴ) ρ,
    supportCompletion_isChannel S _ ρ (hE.cp.comp hk) hP.1 hP.2 htr hρ ht,
    supportCompletion_isCompletelyCopositiveMap (hE'.comp_isCPMap hk) _ hρ, fun X => ?_⟩
  have hf : U * Uᴴ * U = U := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [supportCompletion_singleKrausMap S hP ρ hf]
  exact congrArg E (singleKrausMap_retract hu X)

end Matrix
