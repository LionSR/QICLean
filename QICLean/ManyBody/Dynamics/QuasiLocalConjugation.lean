/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Dynamics.DyadicShell
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Conjugation of quasi-local operators by quasi-local unitaries

Let `U` be a unitary that moves an operator on `S` into the neighbourhoods `N_l(S)` up to an error
`‖A‖ |S| F l`, uniformly in `S`. If `A` is itself only quasi-local about a site `u`, then so is
`Uᴴ A U`. The terms of the dyadic decomposition of `A` are conjugated one by one. The number of
sites of a ball is multiplied by the norm of the term on this ball, so that it enters through a
convergent sum and not through the radius of the localization.

## Main results

* `ManyBody.norm_conj_sub_regionExpectation_graphBall_le` — the conjugated operator.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:local`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **Conjugation by a quasi-local unitary.** Let `Uᴴ B U` be localized on the neighbourhoods of the
support `S` of `B` up to `‖B‖ |S| F l`. If `A` is localized on the balls about `u` up to `K h r`,
with a nonincreasing `h` and `‖A‖ ≤ K h 0`, then `Uᴴ A U` is localized on them up to
`2 K (|Kg| Σ F(ρ / 2) + h(ρ / 4))`, where `Σ` bounds the sum of `(r + 1)^{kg + 1}` times the dyadic
weights of `h`. -/
theorem norm_conj_sub_regionExpectation_graphBall_le {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ}
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {U : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ) {F : ℕ → ℝ} (hF : ∀ l, 0 ≤ F l)
    (hUloc : ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
      ‖Uᴴ * A * U - regionExpectation (graphNeighborhood G S l) (Uᴴ * A * U)‖ ≤
        ‖A‖ * S.card * F l)
    {u : V} {A : Matrix (Config X) (Config X) ℂ} {K M : ℝ} {h : ℕ → ℝ} (hK : 0 ≤ K)
    (h0 : ∀ r, 0 ≤ h r) (hh : Antitone h) (hA : ‖A‖ ≤ K * h 0)
    (hloc : ∀ r : ℕ, ‖A - regionExpectation (graphBall G u r) A‖ ≤ K * h r)
    (hM : ∀ N, ∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (kg + 1) * dyadicWeight h r ≤ M) (ρ : ℕ) :
    ‖Uᴴ * A * U - regionExpectation (graphBall G u ρ) (Uᴴ * A * U)‖ ≤
      K * (2 * (|Kg| * M * F (ρ / 2) + h (ρ / 4))) := by
  set m := ρ / 2 with hm
  set B : ℕ → Matrix (Config X) (Config X) ℂ := fun q ↦ Uᴴ * dyadicShell G u A q * U
  -- the comparison operator, supported on the ball of radius `2 m ≤ ρ`
  set Z := ∑ q ∈ Finset.range (m + 1),
    regionExpectation (graphNeighborhood G (graphBall G u q) m) (B q) with hZ
  have hZmem : Z ∈ supportedOperators X (graphBall G u ρ) := sum_mem fun q hq ↦
    supportedOperators_mono ((graphNeighborhood_graphBall_subset G u q m).trans
      (graphBall_mono G u (by have := Finset.mem_range.mp hq; omega)))
      (regionExpectation_mem_supportedOperators _ _)
  have h1 : ‖∑ q ∈ Finset.range (m + 1), B q - Z‖ ≤ K * (|Kg| * M * F m) := by
    rw [hZ, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ q ∈ Finset.range (m + 1),
          K * |Kg| * F m * (((q : ℝ) + 1) ^ (kg + 1) * dyadicWeight h q) := by
          refine norm_sum_le_of_le _ fun q _ ↦
            (hUloc _ _ (dyadicShell_mem_supportedOperators G u A q) m).trans ?_
          have h2 := hF m
          have h3 := dyadicWeight_nonneg h0 q
          calc _ ≤ K * dyadicWeight h q * (|Kg| * ((q : ℝ) + 1) ^ (kg + 1)) * F m := by
                gcongr
                exacts [norm_dyadicShell_le hK h0 hh hA hloc q,
                  card_graphBall_le_of_card_sphere_le hG u q]
            _ = _ := by ring
      _ ≤ K * |Kg| * F m * M := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (by positivity) (hF m))
      _ = _ := by ring
  have h2 : ‖Uᴴ * A * U - ∑ q ∈ Finset.range (m + 1), B q‖ ≤ K * h (ρ / 4) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dyadicShell, ← Matrix.sub_mul, ← Matrix.mul_sub,
      MatrixEvolution.norm_conjTranspose_mul_mul_eq hU hU]
    refine (hloc _).trans (mul_le_mul_of_nonneg_left (hh ?_) hK)
    have := succ_div_two_le_dyadicFloor m
    omega
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ hZmem).trans ?_
  have h3 := norm_sub_le_norm_sub_add_norm_sub (Uᴴ * A * U) (∑ q ∈ Finset.range (m + 1), B q) Z
  linarith

end ManyBody
