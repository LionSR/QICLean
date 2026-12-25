/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.RegionShell

/-!
# Quasi-local operators about the balls of one centre

Let `Y r` be operators that are quasi-local about the balls `B_r(u)` of one centre `u`. The shell of
radius `l` of `Y r` is supported on `B_{r+l}(u)`. Collecting the shells with `r + l = q` gives
operators on the balls `B_q(u)` with the same sum. If `Y r` has size `D r` and localization error
`D r * E l`, with nonincreasing `D` and `E`, the collected operators have size at most a constant
times `(q + 1) (D(q/2) + E(q/2))`, because `r ≥ q / 2` or `l > q / 2` when `r + l = q`.

In this way a transformed perturbation with one centre is brought back to the form of a perturbation
with terms on balls, as required by the decay bounds and by the stability theorem.

## Main definitions

* `ManyBody.ballShell` — the collected shells.

## Main results

* `ManyBody.sum_ballShell` — the sum does not change.
* `ManyBody.norm_ballShell_le` — the size of the collected shells.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:perturbation`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The neighbourhood of radius `l` of the ball of radius `r` lies in the ball of radius `r + l`. -/
theorem graphNeighborhood_graphBall_subset (G : SimpleGraph V) (u : V) (r l : ℕ) :
    graphNeighborhood G (graphBall G u r) l ⊆ graphBall G u (r + l) := by
  simpa only [graphNeighborhood_singleton] using
    graphNeighborhood_graphNeighborhood_subset (G := G) (S := {u}) (l := r) (m := l)

/-- **The collected shells.** The sum over `r + l = q` of the shells of radius `l` of the operators
`Y r` about the balls `B_r(u)`. -/
noncomputable def ballShell (G : SimpleGraph V) (u : V) (Y : ℕ → Matrix (Config X) (Config X) ℂ)
    (q : ℕ) : Matrix (Config X) (Config X) ℂ :=
  ∑ x ∈ Finset.antidiagonal q, regionShell G (graphBall G u x.1) (Y x.1) x.2

variable {G : SimpleGraph V} {u : V} {Y : ℕ → Matrix (Config X) (Config X) ℂ}

variable (G u Y) in
/-- The collected shell of radius `q` is supported on the ball of radius `q`. -/
theorem ballShell_mem_supportedOperators (q : ℕ) :
    ballShell G u Y q ∈ supportedOperators X (graphBall G u q) := by
  refine sum_mem fun x hx ↦ supportedOperators_mono ?_ (regionShell_mem_supportedOperators _ _ _ _)
  exact (graphNeighborhood_graphBall_subset G u x.1 x.2).trans_eq
    (by rw [Finset.mem_antidiagonal.mp hx])

/-- The collected shells of Hermitian operators are Hermitian. -/
theorem isHermitian_ballShell (hY : ∀ r, (Y r).IsHermitian) (q : ℕ) :
    (ballShell G u Y q).IsHermitian :=
  (isSelfAdjoint_sum _ fun x _ ↦ (isHermitian_regionShell _ _ (hY x.1) _).isSelfAdjoint).isHermitian

/-- The collected shells depend continuously on a parameter if the operators do. -/
theorem continuousOn_ballShell {α : Type*} [TopologicalSpace α] {I : Set α}
    {Y : α → ℕ → Matrix (Config X) (Config X) ℂ} (hY : ∀ r, ContinuousOn (fun s ↦ Y s r) I)
    (q : ℕ) : ContinuousOn (fun s ↦ ballShell G u (Y s) q) I :=
  continuousOn_finsetSum _ fun x _ ↦
    (continuous_regionShell G (graphBall G u x.1) x.2).comp_continuousOn (hY x.1)

/-- **The collected shells have the same sum** as the operators, if the localization errors tend to
zero. The operators vanish for `r ≥ N`, and the shells vanish beyond the radius `|V|`. -/
theorem sum_ballShell {K E : ℕ → ℝ} (hE : Filter.Tendsto E Filter.atTop (nhds 0)) {N : ℕ}
    (hN : ∀ r, N ≤ r → Y r = 0)
    (h : ∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
      K r * E l) :
    ∑ q ∈ Finset.range (N + Fintype.card V), ballShell G u Y q = ∑ r ∈ Finset.range N, Y r := by
  have hflip := Finset.sum_range_diag_flip (N + Fintype.card V)
    fun r l ↦ regionShell G (graphBall G u r) (Y r) l
  simp only [ballShell, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r l ↦ regionShell G (graphBall G u r) (Y r) l)]
  rw [hflip]
  have hinner (r : ℕ) (hr : r ∈ Finset.range (N + Fintype.card V)) :
      ∑ l ∈ Finset.range (N + Fintype.card V - r), regionShell G (graphBall G u r) (Y r) l =
        Y r := by
    obtain ⟨m, hm⟩ : ∃ m, N + Fintype.card V - r = m + 1 :=
      ⟨N + Fintype.card V - r - 1, by have := Finset.mem_range.mp hr; omega⟩
    rw [hm, sum_regionShell]
    by_cases hrN : r < N
    · exact regionExpectation_graphNeighborhood_eq_self (by simpa using hE.const_mul (K r)) (h r)
        (by omega)
    · rw [hN r (not_lt.mp hrN)]
      exact (regionExpectationCLM _).map_zero
  rw [Finset.sum_congr rfl hinner]
  refine (Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _)) fun r _ hr ↦ ?_).symm
  exact hN r (by simpa using hr)

/-- **The size of the collected shells.** Let `D` and `E` be nonincreasing and nonnegative with
`1 ≤ E 0`. If `‖Y r‖ ≤ K D r` and the localization error of `Y r` at the radius `l` is at most
`K D r E l`, then the collected shell of radius `q` has norm at most
`2 K (q + 1) (E 0 D(q/2) + D 0 E(q/2))`. -/
theorem norm_ballShell_le {K : ℝ} {D E : ℕ → ℝ} (hK : 0 ≤ K) (hD : Antitone D) (hD0 : ∀ r, 0 ≤ D r)
    (hE : Antitone E) (hE0 : ∀ l, 0 ≤ E l) (hE1 : 1 ≤ E 0) (ha : ∀ r, ‖Y r‖ ≤ K * D r)
    (h : ∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
      K * D r * E l) (q : ℕ) :
    ‖ballShell G u Y q‖ ≤
      K * (2 * (((q : ℝ) + 1) ^ 1 * (E 0 * D (q / 2) + D 0 * E (q / 2)))) := by
  have hterm (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal q) :
      ‖regionShell G (graphBall G u x.1) (Y x.1) x.2‖ ≤
        2 * K * (E 0 * D (q / 2) + D 0 * E (q / 2)) := by
    have hq := Finset.mem_antidiagonal.mp hx
    have h1 := hD0 (q / 2)
    have h2 := hE0 (q / 2)
    have h3 := hD0 0
    have h4 := hE0 (x.2 - 1)
    calc _ ≤ 2 * (K * D x.1) * E (x.2 - 1) :=
          norm_regionShell_le_of_antitone hE hE1 (ha x.1) (h x.1) x.2
      _ = 2 * K * (D x.1 * E (x.2 - 1)) := by ring
      _ ≤ _ := by
          gcongr
          rcases le_or_gt (q / 2) x.1 with hr | hr
          · refine le_add_of_le_of_nonneg ?_ (by positivity)
            rw [mul_comm]
            exact mul_le_mul (hE (Nat.zero_le _)) (hD hr) (hD0 _) (hE0 0)
          · refine le_add_of_nonneg_of_le (by positivity) ?_
            exact mul_le_mul (hD (Nat.zero_le _)) (hE (by omega)) h4 h3
  refine (norm_sum_le_of_le _ hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

end ManyBody
