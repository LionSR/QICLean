/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ExactExcess
public import QICLean.Analysis.Real.CappedCycles

/-!
# The exact universal response gap at every order

Three consecutive odd rings determine the supremum over all finite
pair graphs and all fields. One ring of at most max(9,2k+1) sites
attains the answer.
-/

@[expose] public section

open Matrix Finset Incidence Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {m n k : ℕ}

/-- **Three-cycle formula.** This is a maximum, with a finite
qubit realization, at every positive order. -/
theorem isGreatest_responseExcesses (h : CycleBracket n m) :
    IsGreatest (responseExcesses (n + 1)) (threeCycleValue m (n + 1)) := by
  obtain ⟨p, hp, _, he⟩ := exists_threeCycleValue h.pos (Nat.succ_pos n)
  have hp' : 2 ≤ p := by have := h.pos; omega
  refine ⟨he ▸ cycleLoss_mem hp' (Nat.succ_pos _), ?_⟩
  exact fun g ↦ responseExcesses_le_of_lengths (Nat.succ_pos _)
    (he ▸ cycleLoss_nonneg p _) (fun _ ↦ h.cycleLoss_le_three) g

theorem worstExcess_eq (h : CycleBracket n m) :
    worstExcess (n + 1) = threeCycleValue m (n + 1) :=
  (isGreatest_responseExcesses h).csSup_eq

theorem worstExcess_pos (hk : 0 < k) : 0 < worstExcess k :=
  (cycleLoss_pos le_rfl hk).trans_le ((isLUB_worstExcess hk).1 (cycleLoss_mem le_rfl hk))

theorem cycleLoss_le_worst (hk : 0 < k) {p : ℕ} (hp : 2 ≤ p) :
    cycleLoss p k ≤ worstExcess k :=
  (isLUB_worstExcess hk).1 (cycleLoss_mem hp hk)

/-- A single odd ring suffices, with size at most linear in the order. -/
theorem exists_worst_ring (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ 2 * p + 1 ≤ max 9 (2 * k + 1) ∧
      IsGreatest (ringExcesses (2 * p) k) (worstExcess k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, h⟩ := exists_cycleBracket n
  obtain ⟨p, hl, hu, he⟩ := exists_threeCycleValue h.pos hk
  have hp : 2 ≤ p := by have := h.pos; omega
  refine ⟨p, hp, by have := h.size; omega, ?_⟩
  rw [worstExcess_eq h, ← he]
  exact isGreatest_ringExcesses hp hk

/-- The supremum in the definition can always be attained. -/
theorem isGreatest_worstExcess (hk : 0 < k) :
    IsGreatest (responseExcesses k) (worstExcess k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, h⟩ := exists_cycleBracket n
  rw [worstExcess_eq h]
  exact isGreatest_responseExcesses h

/-- Compare both pairs of physical optima at the best possible
coefficient. This formulation includes zero response and arbitrary
nonnegative uniform site budgets. -/
theorem exists_sharp_pair_response {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {T : ι → Finset V} (ht : ∀ i, (T i).card ≤ 2) {B : ℝ} (hb : 0 ≤ B)
    (f : V → ℝ) (hk : 0 < k) :
    ∃ M A : ℝ, 0 ≤ M ∧ M ≤ A ∧ A ≤ (1 + worstExcess k) * M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (M / 2) ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k IsHermitian) A ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k PosSemidef) (A / 2) :=
  exists_pair_response_comparison_of_cycles ht hb f hk (worstExcess_pos hk).le
    (fun _ hp _ ↦ cycleLoss_le_worst hk hp)

end ManyBody.Wire
