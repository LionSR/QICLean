/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Model.OperationalDistillability

/-!
# Rate-level criteria for strict superadditivity

PPT states have zero distillable entanglement for every protocol class contained in the
closure of separable trace-preserving channels. For arbitrary finite local bases, PPT
is expressed as positivity of `Matrix.partialTransposeFst`.

Positivity of distillable entanglement is equivalent to the existence of a positive
achievable rate. The final criterion is conditional on such a rate for a joint state;
it supplies neither a rate bridge from finite-copy distillability nor a flag protocol.
-/

open Matrix QuantumInfo
open scoped ENNReal NNReal ComplexOrder

namespace QuantumCircuit

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Positive distillable entanglement means that some strictly positive rate is achievable.
This does not follow just by unfolding operational single-pair distillability. -/
theorem distillableEntanglement_pos_iff
    {P : BipartiteProtocolClass} {ρ : Matrix (A × B) (A × B) ℂ} :
    0 < distillableEntanglement P ρ ↔
      ∃ r : ℝ≥0, 0 < r ∧ IsAchievableDistillationRate P ρ r := by
  rw [pos_iff_ne_zero, ne_eq, distillableEntanglement_eq_zero_iff]
  push Not
  rfl

/-- PPT implies zero asymptotic distillable entanglement on arbitrary finite local bases.
State positivity and normalization are separate from the PPT hypothesis. -/
theorem distillableEntanglement_eq_zero_of_partialTransposeFst_posSemidef
    {P : BipartiteProtocolClass} (hP : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hppt : (Matrix.partialTransposeFst ρ).PosSemidef) :
    distillableEntanglement P ρ = 0 :=
  distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hP hρ htr
    (isFiniteCopyUndistillable_of_partialTransposeFst_posSemidef hppt)

/-- The `Matrix.IsPPT` specialization, whose API uses `Fin` local bases. -/
theorem distillableEntanglement_eq_zero_of_isPPT
    {dA dB : ℕ} {P : BipartiteProtocolClass}
    (hP : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hppt : Matrix.IsPPT ρ) :
    distillableEntanglement P ρ = 0 :=
  distillableEntanglement_eq_zero_of_partialTransposeFst_posSemidef hP hρ htr hppt

/-- A positive achievable rate on the tensor product of two zero-rate factors
violates additivity. The achievable-rate hypothesis must be discharged separately;
operational single-pair distillability alone is not substituted for it. -/
theorem sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable
    {C D : Type}
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {P : BipartiteProtocolClass}
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρ : distillableEntanglement P ρ = 0)
    (hσ : distillableEntanglement P σ = 0)
    {r : ℝ≥0} (hr : 0 < r)
    (hach : IsAchievableDistillationRate P (bipartiteTensor ρ σ) r) :
    distillableEntanglement P ρ + distillableEntanglement P σ <
      distillableEntanglement P (bipartiteTensor ρ σ) := by
  rw [hρ, hσ, zero_add]
  exact distillableEntanglement_pos_iff.mpr ⟨r, hr, hach⟩

end QuantumCircuit
