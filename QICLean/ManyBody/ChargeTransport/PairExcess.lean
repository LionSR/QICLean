/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseGap

/-!
# The worst relative gap over all finite pair families

The order and the unit site budget are fixed. The field, graph,
number of sites and number of labels may all vary.
-/

@[expose] public section

open Finset Real Incidence.Staircase

namespace ManyBody.Wire

variable {k m : ℕ} {c : ℝ}

/-- All attainable relative excesses with positive denominator. -/
def responseExcesses (k : ℕ) : Set ℝ :=
  {g | ∃ (V ι : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype ι)
    (T : ι → Finset V) (f : V → ℝ), (∀ i, (T i).card ≤ 2) ∧ HasResponseExcess T f k g}

/-- Universally optimal relative excess, with no restriction on
the number of sites or graph geometry. -/
noncomputable def worstExcess (k : ℕ) : ℝ := sSup (responseExcesses k)

theorem cycleExcess_mem (hm : 0 < m) (hk : 0 < k) :
    cycleExcess (2 * m) k ∈ responseExcesses k :=
  ⟨Fin (4 * m + 1), Fin (4 * m + 1), inferInstance, inferInstance, inferInstance, edge m, profile m,
    fun i ↦ (edge_card hm i).le, staircase_excess hm hk⟩

theorem responseExcesses_le (hk : 0 < k) (hc : IsCycleBound k c) :
    ∀ g ∈ responseExcesses k, g ≤ c := by
  rintro g ⟨V, ι, _, _, _, T, f, ht, he⟩
  exact (he.bounds ht hk hc).2

theorem isLUB_worstExcess (hk : 0 < k) : IsLUB (responseExcesses k) (worstExcess k) :=
  isLUB_csSup ⟨_, cycleExcess_mem one_pos hk⟩
    ⟨_, fun _ ↦ responseExcesses_le hk (isCycleBound_reciprocal k) _⟩

/-- Uniform upper certificates and the matching sequence of lower examples. -/
theorem worstExcess_bounds (hk : 0 < k) (hm : 0 < m) (hc : IsCycleBound k c) :
    cycleExcess (2 * m) k ≤ worstExcess k ∧ worstExcess k ≤ c :=
  ⟨(isLUB_worstExcess hk).1 (cycleExcess_mem hm hk),
    (isLUB_worstExcess hk).2 (fun _ ↦ responseExcesses_le hk hc _)⟩

/-- The factor `6/5` is sharp already on five sites. -/
theorem isGreatest_responseExcesses_one : IsGreatest (responseExcesses 1) (1 / 5) := by
  refine ⟨?_, ?_⟩
  · have h := cycleExcess_mem (m := 1) one_pos (k := 1) one_pos
    norm_num [cycleExcess] at h
    exact h
  intro g hg
  have h := responseExcesses_le one_pos (isCycleBound_reciprocal 1) g hg
  norm_num at h
  exact h

theorem worstExcess_one : worstExcess 1 = 1 / 5 :=
  isGreatest_responseExcesses_one.csSup_eq

end ManyBody.Wire
