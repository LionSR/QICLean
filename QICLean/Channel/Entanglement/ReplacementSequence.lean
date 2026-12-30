/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ReplacementMemory
public import QICLean.Channel.Positive.TraceMemoryPullback

/-!
# Time-dependent reset schedules

All assumptions are local to the chosen time window. The contribution
of each reset is weighted by the probability of no later reset.
Trace-memory attenuation holds with equality for every such window.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

open Finset

/-- Probability of no reset in a chronological window. -/
noncomputable def noResetProbability (r : ℤ → ℝ) (s : ℤ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, r (s + (j : ℤ))

/-- Sum of the strengths of the possible last resets with their
unconditional probabilities. -/
noncomputable def lastResetWeight (r v : ℤ → ℝ) (s : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (1 - r (s + (i : ℤ))) * v (s + (i : ℤ)) *
    ∏ j ∈ Ico (i + 1) n, r (s + (j : ℤ))

/-- Survival factors multiply when one more step is appended. -/
theorem noResetProbability_succ (r : ℤ → ℝ) (s : ℤ) (n : ℕ) :
    noResetProbability r s (n + 1) = r (s + (n : ℤ)) * noResetProbability r s n := by
  rw [noResetProbability, prod_range_succ, mul_comm, noResetProbability]

/-- A single affine update suffices for the entire sum over last reset times. -/
theorem lastResetWeight_succ (r v : ℤ → ℝ) (s : ℤ) (n : ℕ) :
    lastResetWeight r v s (n + 1) = r (s + (n : ℤ)) * lastResetWeight r v s n +
      (1 - r (s + (n : ℤ))) * v (s + (n : ℤ)) := by
  rw [lastResetWeight, sum_range_succ, lastResetWeight, Finset.mul_sum,
    Ico_self, prod_empty, mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [prod_Ico_succ_top (mem_range.mp hi)]
  ring

/-- With constant strength the last-reset weights telescope. -/
theorem lastResetWeight_const (r : ℤ → ℝ) (u : ℝ) (s : ℤ) (n : ℕ) :
    lastResetWeight r (fun _ => u) s n = (1 - noResetProbability r s n) * u := by
  induction n with
  | zero => simp [lastResetWeight, noResetProbability]
  | succ n ih => rw [lastResetWeight_succ, noResetProbability_succ, ih]; ring

variable {T : ℤ → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  {ρ : ℤ → Matrix (Fin d) (Fin d) ℂ} {r v : ℤ → ℝ} {s : ℤ} {n : ℕ}

/-- Survival is a probability. -/
theorem noResetProbability_mem (hr : ∀ j < n, r (s + (j : ℤ)) ∈ Set.Icc (0 : ℝ) 1) :
    noResetProbability r s n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simp [noResetProbability]
  | succ n ih =>
    have hx := hr n (by omega)
    have hy := ih (fun j hj => hr j (by omega))
    rw [noResetProbability_succ]
    exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

/-- A reset schedule preserves the two-scalar decomposition through an
arbitrary time window, with no stationarity assumption. -/
theorem isResetDecomposition_channelTimeWindow
    (hT : ∀ j < n, IsChannel (T (s + (j : ℤ))))
    (hρ : ∀ j < n, ρ (s + (j : ℤ)) ∈ densityMatrices d)
    (hr : ∀ j < n, r (s + (j : ℤ)) ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j < n, IsEntanglementBreaking
      (resetLine (ρ (s + (j : ℤ))) (v (s + (j : ℤ))) 1)) :
    IsResetDecomposition (channelTimeWindow (fun t => withReset (T t) (ρ t) (r t)) s n)
      (channelTimeWindow T s n) (noResetProbability r s n) (lastResetWeight r v s n) := by
  induction n with
  | zero =>
    simp only [channelTimeWindow, noResetProbability, lastResetWeight, range_zero,
      prod_empty, sum_empty]
    exact isChannel_id.isResetDecomposition
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have hi := ih (fun j h => hT j (h.trans hn)) (fun j h => hρ j (h.trans hn))
      (fun j h => hr j (h.trans hn)) (fun j h => hv j (h.trans hn))
    rw [channelTimeWindow, channelTimeWindow, noResetProbability_succ, lastResetWeight_succ]
    exact hi.step (hT n hn) (hρ n hn).1 (hρ n hn).2 (hr n hn) (hv n hn)

/-- Entanglement breaking from the sum of the last-reset contributions. -/
theorem isEntanglementBreaking_channelTimeWindow_withReset
    (hT : ∀ j < n, IsChannel (T (s + (j : ℤ))))
    (hρ : ∀ j < n, ρ (s + (j : ℤ)) ∈ densityMatrices d)
    (hr : ∀ j < n, r (s + (j : ℤ)) ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j < n, IsEntanglementBreaking
      (resetLine (ρ (s + (j : ℤ))) (v (s + (j : ℤ))) 1))
    (h : noResetProbability r s n ≤ lastResetWeight r v s n) :
    IsEntanglementBreaking (channelTimeWindow (fun t => withReset (T t) (ρ t) (r t)) s n) :=
  (isResetDecomposition_channelTimeWindow hT hρ hr hv).isEntanglementBreaking h

/-- Memory of the full noisy composite is exactly survival times memory
of the full clean composite. This keeps any contraction of the clean dynamics. -/
theorem traceMemoryCoefficient_channelTimeWindow_withReset
    (hT : ∀ j < n, IsChannel (T (s + (j : ℤ))))
    (hρ : ∀ j < n, ρ (s + (j : ℤ)) ∈ densityMatrices d)
    (hr : ∀ j < n, r (s + (j : ℤ)) ∈ Set.Icc (0 : ℝ) 1) :
    traceMemoryCoefficient (channelTimeWindow (fun t => withReset (T t) (ρ t) (r t)) s n) =
      noResetProbability r s n * traceMemoryCoefficient (channelTimeWindow T s n) := by
  refine (isResetDecomposition_channelTimeWindow (v := fun _ => 0) hT hρ hr ?_).traceMemory
  intro j hj
  simpa [resetLine] using
    (tracePrepareMap_isEntanglementBreaking (a := d) (hρ j hj).1)

end Matrix
