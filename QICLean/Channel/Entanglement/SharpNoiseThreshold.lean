/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ReplacementSequence

/-!
# Exact worst-case entanglement lifetime for a fixed reset state

The channel between resets may change at every step. Even with this
freedom identity transmissions maximize the lifetime. Equality in
the survival threshold already implies entanglement breaking.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

variable {ρ : Matrix (Fin d) (Fin d) ℂ} {r : ℤ → ℝ} {s : ℤ} {n : ℕ}

/-- With identity transmissions only the event of no reset matters. -/
theorem channelTimeWindow_withReset_id (hρ : ρ.trace = 1) (r : ℤ → ℝ) (s : ℤ) (n : ℕ) :
    channelTimeWindow (fun t => withReset LinearMap.id ρ (r t)) s n =
      resetLine ρ (noResetProbability r s n) (1 - noResetProbability r s n) := by
  induction n with
  | zero =>
    simp only [channelTimeWindow, noResetProbability, Finset.range_zero, Finset.prod_empty,
      resetLine, Complex.ofReal_one, one_smul, sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    rfl
  | succ n ih =>
    rw [channelTimeWindow, noResetProbability_succ, ih]
    apply LinearMap.ext
    intro X
    rw [mul_apply_eq_comp, withReset_apply, LinearMap.id_apply, resetLine_apply, resetLine_apply]
    simp only [trace_add, trace_smul, hρ, smul_eq_mul, mul_one,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    module

/-- For any schedule of transmission probabilities the identity
transmissions attain the boundary of the uniform assertion. -/
theorem forall_channelTimeWindow_withReset_iff (hρ : ρ ∈ densityMatrices d) (hd : 2 ≤ d)
    (hr : ∀ j < n, r (s + (j : ℤ)) ∈ Set.Icc (0 : ℝ) 1) :
    (∀ T : ℤ → Module.End ℂ Mat, (∀ j < n, IsChannel (T (s + (j : ℤ)))) →
      IsEntanglementBreaking (channelTimeWindow (fun t => withReset (T t) ρ (r t)) s n)) ↔
    noResetProbability r s n ≤ (1 - noResetProbability r s n) * resetStrength hρ.1 hd := by
  have hp := noResetProbability_mem hr
  constructor
  · intro h
    have he := h (fun _ => LinearMap.id) (fun _ _ => isChannel_id)
    rw [channelTimeWindow_withReset_id hρ.2] at he
    exact (isEntanglementBreaking_resetLine_iff_strength (p := noResetProbability r s n)
      (q := 1 - noResetProbability r s n) hρ.1 hd hp.1
      (sub_nonneg.mpr hp.2)).mp he
  · intro h T ht
    rw [← lastResetWeight_const] at h
    exact isEntanglementBreaking_channelTimeWindow_withReset (ρ := fun _ => ρ)
      (T := T) (r := r) (v := fun _ => resetStrength hρ.1 hd) (s := s) (n := n)
      ht (fun _ _ => hρ) hr (fun _ _ => isEntanglementBreaking_resetStrength hρ.1 hd) h

/-- A constant chronological window is the ordinary power, in the
repository's composition order. -/
theorem channelTimeWindow_const (S : Module.End ℂ Mat) (s : ℤ) (n : ℕ) :
    channelTimeWindow (fun _ => S) s n = S ^ n := by
  induction n with
  | zero => rw [channelTimeWindow, pow_zero]
  | succ n ih => rw [channelTimeWindow, ih, pow_succ']

/-- The exact threshold also holds if the transmitted channel is fixed
for the whole experiment. -/
theorem forall_pow_withReset_iff (hρ : ρ ∈ densityMatrices d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (∀ T : Module.End ℂ Mat, IsChannel T →
      IsEntanglementBreaking ((withReset T ρ p) ^ n)) ↔
      p ^ n ≤ (1 - p ^ n) * resetStrength hρ.1 hd := by
  have hprod : noResetProbability (fun _ => p) 0 n = p ^ n := by simp [noResetProbability]
  constructor
  · intro h
    have hi := h _ isChannel_id
    rw [← channelTimeWindow_const _ 0 n] at hi
    have he := channelTimeWindow_withReset_id hρ.2 (fun _ => p) 0 n
    rw [he, hprod] at hi
    exact (isEntanglementBreaking_resetLine_iff_strength hρ.1 hd
      (pow_nonneg hp.1 n) (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2))).mp hi
  · intro h T ht
    rw [← hprod] at h
    simpa only [channelTimeWindow_const] using
      (forall_channelTimeWindow_withReset_iff hρ hd
        (r := fun _ => p) (n := n) (s := 0) (fun _ _ => hp)).mpr h (fun _ => T) (fun _ _ => ht)

/-- Exact trace-memory scaling for powers, with the clean power kept intact. -/
theorem traceMemoryCoefficient_withReset_pow (hρ : ρ ∈ densityMatrices d)
    {T : Module.End ℂ Mat} (ht : IsChannel T) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    traceMemoryCoefficient ((withReset T ρ p) ^ n) =
      p ^ n * traceMemoryCoefficient (T ^ n) := by
  simpa only [channelTimeWindow_const, noResetProbability, Finset.prod_const,
    Finset.card_range] using traceMemoryCoefficient_channelTimeWindow_withReset
      (ρ := fun _ => ρ) (T := fun _ => T) (r := fun _ => p) (s := 0) (n := n)
      (fun _ _ => ht) (fun _ _ => hρ) (fun _ _ => hp)

end Matrix
