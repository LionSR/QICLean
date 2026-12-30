/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ReplacementComposition
public import QICLean.Channel.Positive.TraceMemoryCoefficient
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Exact trace memory after replacement noise

The size of the surviving branch multiplies the actual coefficient
of the clean composite. Noncommuting steps and nonunital channels
are allowed.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- On the entire traceless Hermitian subspace, scaling the action
by a scalar scales the trace-memory coefficient by its modulus. -/
theorem traceMemoryCoefficient_eq_of_traceless_smul {G : Mat a →ₗ[ℂ] Mat b}
    {z : ℂ} (h : ∀ H : Mat a, H.IsHermitian → H.trace = 0 → G H = z • E H) :
    traceMemoryCoefficient G = ‖z‖ * traceMemoryCoefficient E := by
  apply le_antisymm
  · refine (traceMemoryCoefficient_isLeast G).2
      ⟨mul_nonneg (norm_nonneg _) (traceMemoryCoefficient_nonneg _), fun H hh ht => ?_⟩
    rw [h H hh ht, traceNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (traceNorm_map_le_traceMemoryCoefficient E hh ht)
      (norm_nonneg _)
  · by_cases hz : z = 0
    · simpa [hz] using traceMemoryCoefficient_nonneg G
    have hp := norm_pos_iff.mpr hz
    rw [mul_comm, ← le_div_iff₀ hp]
    refine (traceMemoryCoefficient_isLeast E).2
      ⟨div_nonneg (traceMemoryCoefficient_nonneg _) hp.le, fun H hh ht => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ ‖z‖, ← traceNorm_smul,
      ← h H hh ht]
    exact traceNorm_map_le_traceMemoryCoefficient G hh ht

/-- Trace-memory equality for arbitrary reset compositions. -/
theorem IsResetDecomposition.traceMemory {S : Mat a →ₗ[ℂ] Mat b} {p w : ℝ}
    (h : IsResetDecomposition S E p w) :
    traceMemoryCoefficient S = p * traceMemoryCoefficient E := by
  obtain ⟨_, _, hp, htr, _⟩ := h
  rw [traceMemoryCoefficient_eq_of_traceless_smul (E := E) (z := (p : ℂ))
    (fun X _ => htr X), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]

/-- A single reset has exactly this coefficient even for a signed
interpolation and an arbitrary preparation matrix. -/
theorem traceMemoryCoefficient_withReset (E : Mat a →ₗ[ℂ] Mat b) (ρ : Mat b) (p : ℝ) :
    traceMemoryCoefficient (withReset E ρ p) = |p| * traceMemoryCoefficient E := by
  rw [traceMemoryCoefficient_eq_of_traceless_smul (E := E) (z := (p : ℂ)) (by
    intro X _ ht
    rw [withReset_apply, ht, zero_smul, smul_zero, add_zero]),
    Complex.norm_real, Real.norm_eq_abs]

end Matrix
