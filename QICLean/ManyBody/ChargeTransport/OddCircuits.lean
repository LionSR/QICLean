/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.PairCycle
public import QICLean.ManyBody.ChargeTransport.PairExcess

/-!
# Losses localized to odd cycles

If the optimized total and aggregate responses differ by more
than a specified nonnegative amount, a single simple odd cycle
already allows that much excess. In particular, a graph containing
only even cycles and triangles has no loss at any order.
-/

@[expose] public section

open Matrix Equiv Finset Incidence Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {f : V → ℝ} {k : ℕ}
variable {g c : ℝ} {n : ℕ}

namespace HasResponseExcess

/-- A graph-specific comparison. No cycle outside this graph is tested. -/
theorem bounds_of_cycles (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) (hc : 0 ≤ c)
    (hb : ∀ p, 2 ≤ p → HasPairCycle T p → cycleLoss p k ≤ c) :
    0 ≤ g ∧ g ≤ c :=
  h.bounds_of_orbits ht hk (orbitBound_of_pairCycles hk hc hb)

/-- A gap above any proposed threshold forces a long odd cycle
whose exact coefficient is above that threshold. -/
theorem exists_pairCycle (h : HasResponseExcess T f k g) (ht : ∀ i, (T i).card ≤ 2)
    (hk : 0 < k) (hc : 0 ≤ c) (hlt : c < g) :
    ∃ p, 2 ≤ p ∧ HasPairCycle T p ∧ c < cycleLoss p k := by
  by_contra! hn
  exact hlt.not_ge (h.bounds_of_cycles ht hk hc hn).2

theorem eq_zero_of_no_long_odd_cycles (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k)
    (hn : ∀ p, 2 ≤ p → ¬ HasPairCycle T p) : g = 0 := by
  obtain ⟨h₁, h₂⟩ := h.bounds_of_cycles ht hk le_rfl (fun p hp he ↦ (hn p hp he).elim)
  exact le_antisymm h₂ h₁

/-- For a positive gap, even the shortest admissible odd cycle
gives a length-dependent estimate. -/
theorem le_of_odd_girth (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k)
    (hn : ∀ p, 2 ≤ p → HasPairCycle T p → n ≤ 2 * p + 1) :
    g ≤ 1 / ((n - 1 : ℕ) + (k : ℝ)) := by
  refine (h.bounds_of_cycles ht hk (by positivity) (fun p hp he ↦ ?_)).2
  refine (cycleLoss_le p k).trans ((cycleExcess_le (by omega : 0 < p) k).trans ?_)
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (by exact_mod_cast (show n - 1 ≤ 2 * p by have := hn p hp he; omega)) _

end HasResponseExcess

/-- Realize every graph-specific upper bound unconditionally,
including vanishing total response and positive interactions. -/
theorem exists_pair_response_comparison_of_cycles (ht : ∀ i, (T i).card ≤ 2)
    {B : ℝ} (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) (hc : 0 ≤ c)
    (hd : ∀ p, 2 ≤ p → HasPairCycle T p → cycleLoss p k ≤ c) :
    ∃ M A : ℝ, 0 ≤ M ∧ M ≤ A ∧ A ≤ (1 + c) * M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (M / 2) ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k IsHermitian) A ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k PosSemidef) (A / 2) :=
  exists_pair_response_comparison_of_orbits ht hb f hk (orbitBound_of_pairCycles hk hc hd)

end ManyBody.Wire
