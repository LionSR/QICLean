/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.DepolarizingMixture
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.Choi.JamiolkowskiSpectrum
import Mathlib.Tactic.Module

/-!
# Resetting to a fixed point of a channel

If the prepared state is stationary, every history with at least one
reset has exactly the same output. Thus the power of a reset mixture
is another mixture with transmission probability raised to that power.
We also record the monotonicity of the breaking property along powers.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {d k : ℕ} {T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  {ρ : Matrix (Fin d) (Fin d) ℂ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Powers of a channel on any finite index type are channels. -/
theorem _root_.IsChannel.pow {α : Type*} [Fintype α] {S : Module.End ℂ (Matrix α α ℂ)}
    (hS : IsChannel S) (n : ℕ) : IsChannel (S ^ n) := by
  induction n with
  | zero => exact isChannel_id
  | succ n ih =>
    rw [pow_succ']
    exact isChannel_comp ih hS

/-- A CP map with at most one input level is a trace preparation.
Thus nonbreaking already implies a nontrivial input dimension. -/
theorem two_le_input_of_not_entanglementBreaking {b : ℕ}
    {E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
    (hE : IsCPMap E) (hn : ¬ IsEntanglementBreaking E) : 2 ≤ d := by
  by_contra h
  have he : E = tracePrepareMap (E 1) := by
    apply LinearMap.ext
    intro X
    rw [tracePrepareMap_apply, ← map_smul]
    apply congrArg E
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · exact Subsingleton.elim _ _
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.trace]
  apply hn
  rw [he]
  exact tracePrepareMap_isEntanglementBreaking (hE.map_posSemidef PosSemidef.one)


/-- A fixed point stays fixed after adding a reset to that state. -/
theorem withReset_fixed (hs : T ρ = ρ) (ht : ρ.trace = 1) (p : ℝ) :
    withReset T ρ p ρ = ρ := by
  rw [withReset_apply, ht, hs, one_smul, ← add_smul]
  simp

/-- Only the no-reset probability survives. No positivity or interval
assumption on the scalar is needed for this algebraic identity. -/
theorem withReset_pow_of_fixed (hT : IsTracePreservingMap T)
    (hs : T ρ = ρ) (ht : ρ.trace = 1) (p : ℝ) (n : ℕ) :
    (withReset T ρ p) ^ n = withReset (T ^ n) ρ (p ^ n) := by
  induction n with
  | zero => simp [withReset]
  | succ n ih =>
    have hf : (T ^ n) ρ = ρ := by
      clear ih
      induction n with
      | zero => rfl
      | succ n h => rw [pow_succ', mul_apply_eq_comp, h, hs]
    rw [pow_succ, pow_succ T, ih]
    apply LinearMap.ext
    intro X
    rw [mul_apply_eq_comp, withReset_apply, withReset_apply, withReset_apply,
      mul_apply_eq_comp, map_add, map_smul, map_smul, map_smul, hf]
    simp only [trace_add, trace_smul, hT X, ht, pow_succ, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    module

/-- Postcomposing a reset mixture with a map fixing the output state
passes that map through to the transmitted branch. -/
theorem comp_withReset_of_fixed (hs : T ρ = ρ) (S : Module.End ℂ Mat) (p : ℝ) :
    T.comp (withReset S ρ p) = withReset (T.comp S) ρ p := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, withReset_apply, withReset_apply, LinearMap.comp_apply,
    map_add, map_smul, map_smul, map_smul, hs]

/-- A positive probability of resetting to a faithful state puts the
Choi matrix in the interior of the positive cone. -/
theorem posDef_choiMatrix_withReset [NeZero d] (hT : IsCPMap T)
    (hρ : ρ.PosDef) {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (choiMatrix (withReset T ρ p)).PosDef := by
  rw [withReset, choiMatrix_add, choiMatrix_smul _ (tracePrepareMap _),
    choiMatrix_tracePrepareMap]
  refine PosDef.posSemidef_add ((isCPMap_iff_choiMatrix_posSemidef _).mp
    (hT.smul_nonneg hp.1)) ?_
  have ht : 0 < 1 - p := sub_pos.mpr hp.2
  have hd : 0 < d := NeZero.pos d
  exact ((hρ.kronecker PosDef.one).smul (show 0 < 1 / (d : ℂ) by positivity)).smul
    (show 0 < ((1 - p : ℝ) : ℂ) by positivity)

/-- Once the power of a CP map breaks entanglement, every later power does. -/
theorem isEntanglementBreaking_pow_mono (hT : IsCPMap T) {n : ℕ} (hkn : k ≤ n)
    (he : IsEntanglementBreaking (T ^ k)) : IsEntanglementBreaking (T ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [pow_add, Module.End.mul_eq_comp]
  exact he.comp_isCPMap (hT.pow m)

/-- Two adjacent powers determine the entire pattern, including power zero. -/
theorem isEntanglementBreaking_pow_iff_of_succ (hT : IsCPMap T)
    (hn : ¬ IsEntanglementBreaking (T ^ k)) (he : IsEntanglementBreaking (T ^ (k + 1)))
    (n : ℕ) : IsEntanglementBreaking (T ^ n) ↔ k < n :=
  ⟨fun h => lt_of_not_ge fun hle => hn (isEntanglementBreaking_pow_mono hT hle h),
    fun h => isEntanglementBreaking_pow_mono hT h he⟩

end Matrix
