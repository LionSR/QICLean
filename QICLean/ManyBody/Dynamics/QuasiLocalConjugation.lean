/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.Analysis.Real.StretchedExponential
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Conjugation of quasi-local operators by quasi-local unitaries

Let `U` be a unitary that moves an operator on `S` into the neighbourhoods `N_l(S)` up to an error
`‖A‖ |S| C e^{-c l^α}`, uniformly in `S`. If `A` is itself only quasi-local, about a ball `B_r(u)`,
then so is `Uᴴ A U`: split `A` into its region expectation onto the neighbourhood of radius `l / 2`
and the remainder. The size of the neighbourhoods of a ball costs a power of `r + 1`, on a graph
with spheres of polynomial size.

## Main results

* `ManyBody.exists_norm_conj_sub_regionExpectation_graphBall_le` — the conjugated operator.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:local`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX

/-- **Conjugation by a quasi-local unitary.** Let `Uᴴ A U` be localized on the neighbourhoods of the
support `S` of `A` up to `‖A‖ |S| C e^{-c l^α}`. If `‖A‖ ≤ a` and `A` is localized on the
neighbourhoods of the ball `B_r(u)` up to `K e^{-c l^α}`, then `Uᴴ A U` is localized on them up to
`(a (r + 1)^{kg+1} + K) C' e^{-c' l^α}`. The constants `C'` and `c'` depend on `C`, `c`, `α` and the
growth of the graph only. -/
theorem exists_norm_conj_sub_regionExpectation_graphBall_le (Kg : ℝ) (kg : ℕ) {C c α : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ U ∈ unitaryGroup (Config X) ℂ,
      (∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖Uᴴ * A * U - regionExpectation (graphNeighborhood G S l) (Uᴴ * A * U)‖ ≤
          ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α)))) →
      ∀ (u : V) (r : ℕ) (A : Matrix (Config X) (Config X) ℂ) (a K : ℝ), ‖A‖ ≤ a → 0 ≤ K →
      (∀ l : ℕ, ‖A - regionExpectation (graphNeighborhood G (graphBall G u r) l) A‖ ≤
        K * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ l : ℕ, ‖Uᴴ * A * U -
          regionExpectation (graphNeighborhood G (graphBall G u r) l) (Uᴴ * A * U)‖ ≤
        (a * ((r : ℝ) + 1) ^ (kg + 1) + K) * (C' * Real.exp (-(c' * (l : ℝ) ^ α))) := by
  obtain ⟨B, hB, hpoly⟩ :=
    Real.exists_pow_mul_exp_neg_rpow_le_exp (half_lt_self hc) hα hα1 (kg + 1)
  refine ⟨(2 * |Kg| * C * B + 2) * Real.exp (c / 4), c / 4, by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ G hG U hU hUloc u r A a K ha hK hA l
  have ha0 : 0 ≤ a := (norm_nonneg A).trans ha
  set S := graphBall G u r
  set m := l / 2
  set A₀ := regionExpectation (graphNeighborhood G S m) A with hA₀
  have hA₀mem : A₀ ∈ supportedOperators X (graphNeighborhood G S m) :=
    regionExpectation_mem_supportedOperators _ _
  have hA₀n : ‖A₀‖ ≤ a := (norm_regionExpectation_le _).trans ha
  -- the comparison operator, supported on the neighbourhood of radius `2 m ≤ l`
  set Z := regionExpectation (graphNeighborhood G (graphNeighborhood G S m) m) (Uᴴ * A₀ * U)
  have hZ : Z ∈ supportedOperators X (graphNeighborhood G S l) :=
    supportedOperators_mono (graphNeighborhood_graphNeighborhood_subset.trans
      (graphNeighborhood_mono G S (by omega))) (regionExpectation_mem_supportedOperators _ _)
  have hcard : ((graphNeighborhood G S m).card : ℝ) ≤
      |Kg| * (((r : ℝ) + 1) ^ (kg + 1) * ((m : ℝ) + 1) ^ (kg + 1)) := by
    have hsub : graphNeighborhood G S m ⊆ graphBall G u (r + m) := by
      simpa only [graphNeighborhood_singleton] using
        graphNeighborhood_graphNeighborhood_subset (G := G) (S := {u}) (l := r) (m := m)
    calc ((graphNeighborhood G S m).card : ℝ) ≤ (graphBall G u (r + m)).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ |Kg| * (((r + m : ℕ) : ℝ) + 1) ^ (kg + 1) := card_graphBall_le_of_card_sphere_le hG _ _
      _ ≤ |Kg| * (((r : ℝ) + 1) * ((m : ℝ) + 1)) ^ (kg + 1) := by
          gcongr
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) m)]
      _ = _ := by rw [mul_pow]
  have hhalf : Real.exp (-(c / 2 * (m : ℝ) ^ α)) ≤
      Real.exp (c / 4) * Real.exp (-(c / 4 * (l : ℝ) ^ α)) := by
    have hlm : (l : ℝ) ≤ 1 + 2 * (m : ℝ) := by
      have : l ≤ 1 + 2 * (l / 2) := by omega
      exact_mod_cast this
    have h2 : (l : ℝ) ^ α ≤ 1 + 2 * (m : ℝ) ^ α := by
      calc (l : ℝ) ^ α ≤ (1 + 2 * (m : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hlm hα.le
        _ ≤ 1 ^ α + (2 * (m : ℝ)) ^ α :=
            Real.rpow_add_le_add_rpow zero_le_one (by positivity) hα.le hα1
        _ = 1 + 2 ^ α * (m : ℝ) ^ α := by
            rw [Real.one_rpow, Real.mul_rpow zero_le_two (Nat.cast_nonneg m)]
        _ ≤ 1 + 2 * (m : ℝ) ^ α := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  set E := Real.exp (-(c / 2 * (m : ℝ) ^ α))
  have h1 : ‖Uᴴ * A₀ * U - Z‖ ≤ a * ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| * C * B * E) := by
    calc ‖Uᴴ * A₀ * U - Z‖
        ≤ ‖A₀‖ * (graphNeighborhood G S m).card * (C * Real.exp (-(c * (m : ℝ) ^ α))) :=
          hUloc _ A₀ hA₀mem m
      _ ≤ a * (|Kg| * (((r : ℝ) + 1) ^ (kg + 1) * ((m : ℝ) + 1) ^ (kg + 1))) *
          (C * Real.exp (-(c * (m : ℝ) ^ α))) := by gcongr
      _ = a * ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| * C *
          (((m : ℝ) + 1) ^ (kg + 1) * Real.exp (-(c * (m : ℝ) ^ α)))) := by ring
      _ ≤ a * ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| * C * (B * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpoly m) (by positivity))
            (by positivity)
      _ = _ := by ring
  have h2 : ‖Uᴴ * A * U - Uᴴ * A₀ * U‖ ≤ K * E := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq hU hU]
    refine (hA m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hK)
    gcongr
    exact half_le_self hc.le
  calc _ ≤ 2 * ‖Uᴴ * A * U - Z‖ := norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ hZ
    _ ≤ 2 * (K * E + a * ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| * C * B * E)) := by
        gcongr
        exact (norm_sub_le_norm_sub_add_norm_sub _ (Uᴴ * A₀ * U) _).trans (add_le_add h2 h1)
    _ ≤ (a * ((r : ℝ) + 1) ^ (kg + 1) + K) * ((2 * |Kg| * C * B + 2) * E) := by
        have h3 : 0 ≤ a * ((r : ℝ) + 1) ^ (kg + 1) * E := by positivity
        have h4 : 0 ≤ K * (|Kg| * C * B * E) := by positivity
        nlinarith
    _ ≤ (a * ((r : ℝ) + 1) ^ (kg + 1) + K) * ((2 * |Kg| * C * B + 2) *
          (Real.exp (c / 4) * Real.exp (-(c / 4 * (l : ℝ) ^ α)))) := by gcongr
    _ = _ := by ring

end ManyBody
