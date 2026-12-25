/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Conjugation of quasi-local operators by quasi-local unitaries

Let `U` be a unitary that moves an operator on `S` into the neighbourhoods `N_l(S)` up to an error
`‖A‖ |S| E l`, uniformly in `S`. If `A` is itself only quasi-local, about a ball `B_r(u)`,
then so is `Uᴴ A U`: split `A` into its region expectation onto the neighbourhood of radius `l / 2`
and the remainder. The size of the neighbourhoods of a ball costs a power of `r + 1`, on a graph
with spheres of polynomial size.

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

/-- **Conjugation by a quasi-local unitary.** Let `Uᴴ A U` be localized on the neighbourhoods of the
support `S` of `A` up to `‖A‖ |S| E l`. If `‖A‖ ≤ a` and `A` is localized on the neighbourhoods of
the ball `B_r(u)` up to `E₀ l`, then `Uᴴ A U` is localized on them up to
`2 (E₀ m + a |Kg| ((r + 1) (m + 1))^{kg+1} E m)` with `m = ⌊l / 2⌋`. -/
theorem norm_conj_sub_regionExpectation_graphBall_le {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ}
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg)
    {U : Matrix (Config X) (Config X) ℂ} (hU : U ∈ unitaryGroup (Config X) ℂ) {E E₀ : ℕ → ℝ}
    (hE : ∀ l, 0 ≤ E l) (hUloc : ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
      ‖Uᴴ * A * U - regionExpectation (graphNeighborhood G S l) (Uᴴ * A * U)‖ ≤
        ‖A‖ * S.card * E l)
    {u : V} {r : ℕ} {A : Matrix (Config X) (Config X) ℂ} {a : ℝ} (ha : ‖A‖ ≤ a)
    (hA : ∀ l : ℕ, ‖A - regionExpectation (graphNeighborhood G (graphBall G u r) l) A‖ ≤ E₀ l)
    (l : ℕ) :
    ‖Uᴴ * A * U - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Uᴴ * A * U)‖ ≤
      2 * (E₀ (l / 2) + a * ((r : ℝ) + 1) ^ (kg + 1) *
        (|Kg| * ((((l / 2 : ℕ) : ℝ) + 1) ^ (kg + 1) * E (l / 2)))) := by
  have ha0 : 0 ≤ a := (norm_nonneg A).trans ha
  set S := graphBall G u r
  set m := l / 2
  have hEm := hE m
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
  have h1 : ‖Uᴴ * A₀ * U - Z‖ ≤
      a * ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| * (((m : ℝ) + 1) ^ (kg + 1) * E m)) := by
    calc ‖Uᴴ * A₀ * U - Z‖
        ≤ ‖A₀‖ * (graphNeighborhood G S m).card * E m := hUloc _ A₀ hA₀mem m
      _ ≤ a * (|Kg| * (((r : ℝ) + 1) ^ (kg + 1) * ((m : ℝ) + 1) ^ (kg + 1))) * E m := by gcongr
      _ = _ := by ring
  have h2 : ‖Uᴴ * A * U - Uᴴ * A₀ * U‖ ≤ E₀ m := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, MatrixEvolution.norm_conjTranspose_mul_mul_eq hU hU]
    exact hA m
  calc _ ≤ 2 * ‖Uᴴ * A * U - Z‖ := norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ hZ
    _ ≤ _ := by
        gcongr
        exact (norm_sub_le_norm_sub_add_norm_sub _ (Uᴴ * A₀ * U) _).trans (add_le_add h2 h1)

end ManyBody
