/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.PowerDecay
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Dynamics.RegionShell

/-!
# Quasi-local operators about one site

Let `A` be an operator that is localized on the balls `B_r(u)` of one centre `u` up to `K h r`. Its
region expectations on the balls whose radii are powers of two form a telescoping sum. The
differences are operators on these balls, of norm at most `2 K h (r / 2)`. Used in this way, a
quasi-local operator is a sum of terms on balls. A decomposition over all radii would have
`r / 2` terms in place of the one term of radius `r`, and the sums over the terms would lose one
power of the radius.

A sum of operators that are quasi-local about balls of the same centre is again quasi-local about
this centre. The part of large radius is estimated by its norm.

## Main definitions

* `ManyBody.dyadicShell` — the differences of the region expectations.
* `ManyBody.dyadicWeight` — the bound of their norms.

## Main results

* `ManyBody.sum_dyadicShell`, `ManyBody.sum_dyadicShell_eq_self` — the telescoping sum.
* `ManyBody.norm_dyadicShell_le` — the size of the terms.
* `ManyBody.norm_sum_sub_regionExpectation_graphBall_le` — operators about balls with one centre.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:perturbation`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The bound of the norm of the term of radius `r` in the dyadic decomposition of an operator with
the localization error `h`: it is `2 h (r / 2)` if `r` is zero or a power of two, and zero for the
other radii. -/
noncomputable def dyadicWeight (h : ℕ → ℝ) (r : ℕ) : ℝ :=
  if dyadicFloor r = r then 2 * h (r / 2) else 0

theorem dyadicWeight_nonneg {h : ℕ → ℝ} (h0 : ∀ r, 0 ≤ h r) (r : ℕ) : 0 ≤ dyadicWeight h r := by
  unfold dyadicWeight
  split_ifs
  exacts [mul_nonneg zero_le_two (h0 _), le_rfl]

theorem dyadicWeight_le {h : ℕ → ℝ} (h0 : ∀ r, 0 ≤ h r) (r : ℕ) :
    dyadicWeight h r ≤ 2 * h (r / 2) := by
  unfold dyadicWeight
  split_ifs
  exacts [le_rfl, mul_nonneg zero_le_two (h0 _)]

/-- **The tail of the dyadic weights.** If `h` decays with the exponent `p > k`, the tails of
`∑_r (r + 1)^k` times the dyadic weight of `h` decay with the exponent `p - k`. -/
theorem HasPowerDecay.exists_sum_dyadicWeight_le {h : ℕ → ℝ} {p : ℝ} (hh : HasPowerDecay h p)
    (h0 : ∀ r, 0 ≤ h r) {k : ℕ} (hp : (k : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ k * dyadicWeight h r ≤
      C / ((R : ℝ) + 1) ^ (p - k) := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg k).trans hp.le
  obtain ⟨C, hC, hs⟩ := exists_sum_Ico_dyadic_le ((hh.comp_of_le hp0 (φ := fun r ↦ r / 2) (K := 2)
    fun r ↦ by omega).const_mul 2) hp
  refine ⟨C, hC, fun R N ↦ le_of_eq_of_le (Finset.sum_congr rfl fun r _ ↦ ?_) (hs R N)⟩
  rw [dyadicWeight, abs_of_nonneg (mul_nonneg zero_le_two (h0 _))]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The neighbourhood of radius `l` of the ball of radius `r` lies in the ball of radius `r + l`. -/
theorem graphNeighborhood_graphBall_subset (G : SimpleGraph V) (u : V) (r l : ℕ) :
    graphNeighborhood G (graphBall G u r) l ⊆ graphBall G u (r + l) := by
  simpa only [graphNeighborhood_singleton] using
    graphNeighborhood_graphNeighborhood_subset (G := G) (S := {u}) (l := r) (m := l)

/-- **The terms of the dyadic decomposition.** The term of radius `q` is the difference of the
region expectations on the balls about `u` with the radii `dyadicFloor q` and `dyadicFloor (q - 1)`.
It vanishes unless `q` is zero or a power of two. -/
noncomputable def dyadicShell (G : SimpleGraph V) (u : V) (A : Matrix (Config X) (Config X) ℂ) :
    ℕ → Matrix (Config X) (Config X) ℂ
  | 0 => regionExpectation (graphBall G u 0) A
  | q + 1 => regionExpectation (graphBall G u (dyadicFloor (q + 1))) A -
      regionExpectation (graphBall G u (dyadicFloor q)) A

variable (G : SimpleGraph V) (u : V) (A : Matrix (Config X) (Config X) ℂ)

/-- The term of radius `q` is supported on the ball of radius `q`. -/
theorem dyadicShell_mem_supportedOperators (q : ℕ) :
    dyadicShell G u A q ∈ supportedOperators X (graphBall G u q) := by
  have h {a : ℕ} (ha : a ≤ q) : regionExpectation (graphBall G u a) A ∈
      supportedOperators X (graphBall G u q) :=
    supportedOperators_mono (graphBall_mono G u ha) (regionExpectation_mem_supportedOperators _ _)
  cases q with
  | zero => exact h le_rfl
  | succ q => exact sub_mem (h (dyadicFloor_le _)) (h ((dyadicFloor_le _).trans q.le_succ))

/-- **The telescoping sum.** -/
theorem sum_dyadicShell (N : ℕ) : ∑ q ∈ Finset.range (N + 1), dyadicShell G u A q =
    regionExpectation (graphBall G u (dyadicFloor N)) A := by
  induction N with
  | zero => simp [dyadicShell]
  | succ N ih => rw [Finset.sum_range_succ, ih, dyadicShell, add_sub_cancel]

variable {A} in
/-- The terms of the decomposition of a Hermitian operator are Hermitian. -/
theorem isHermitian_dyadicShell (hA : A.IsHermitian) (q : ℕ) :
    (dyadicShell G u A q).IsHermitian := by
  cases q with
  | zero => exact isHermitian_regionExpectation hA
  | succ q => exact (isHermitian_regionExpectation hA).sub (isHermitian_regionExpectation hA)

/-- The terms of the decomposition depend continuously on the operator. -/
theorem continuous_dyadicShell (q : ℕ) :
    Continuous fun A : Matrix (Config X) (Config X) ℂ ↦ dyadicShell G u A q := by
  cases q with
  | zero => exact (regionExpectationCLM _).continuous
  | succ q => exact (regionExpectationCLM _).continuous.sub (regionExpectationCLM _).continuous

variable {G u A}

/-- **The size of the terms.** If `A` is localized on the balls about `u` up to `K h r`, with a
nonincreasing `h` and `‖A‖ ≤ K h 0`, the term of radius `q` has norm at most `K` times the dyadic
weight of `h`. -/
theorem norm_dyadicShell_le {K : ℝ} {h : ℕ → ℝ} (hK : 0 ≤ K) (h0 : ∀ r, 0 ≤ h r) (hh : Antitone h)
    (hA : ‖A‖ ≤ K * h 0)
    (hloc : ∀ r : ℕ, ‖A - regionExpectation (graphBall G u r) A‖ ≤ K * h r) (q : ℕ) :
    ‖dyadicShell G u A q‖ ≤ K * dyadicWeight h q := by
  cases q with
  | zero =>
    refine (norm_regionExpectation_le _).trans (hA.trans (mul_le_mul_of_nonneg_left ?_ hK))
    simp only [dyadicWeight, dyadicFloor_zero, Nat.zero_div, ite_true]
    linarith [h0 0]
  | succ q =>
    by_cases hq : dyadicFloor (q + 1) = q + 1
    · have h1 := hloc (dyadicFloor (q + 1))
      have h2 := hloc (dyadicFloor q)
      have h3 : h (dyadicFloor (q + 1)) ≤ h ((q + 1) / 2) := hh (by omega)
      have h4 : h (dyadicFloor q) ≤ h ((q + 1) / 2) := hh (succ_div_two_le_dyadicFloor q)
      rw [dyadicWeight, ite_eq_left hq, dyadicShell]
      calc _ ≤ ‖A - regionExpectation (graphBall G u (dyadicFloor q)) A‖ +
            ‖A - regionExpectation (graphBall G u (dyadicFloor (q + 1))) A‖ := by
            rw [← sub_sub_sub_cancel_left _ _ A]
            exact norm_sub_le _ _
        _ ≤ K * h ((q + 1) / 2) + K * h ((q + 1) / 2) :=
            add_le_add (h2.trans (mul_le_mul_of_nonneg_left h4 hK))
              (h1.trans (mul_le_mul_of_nonneg_left h3 hK))
        _ = _ := by ring
    · rw [dyadicWeight, ite_eq_right hq, dyadicShell, dyadicFloor_succ_eq hq, sub_self, norm_zero,
        mul_zero]

/-- The terms sum to the operator if the localization error tends to zero. -/
theorem sum_dyadicShell_eq_self {E : ℕ → ℝ} (hE : Filter.Tendsto E Filter.atTop (nhds 0))
    (h : ∀ r : ℕ, ‖A - regionExpectation (graphBall G u r) A‖ ≤ E r) :
    ∑ q ∈ Finset.range (2 * Fintype.card V + 1), dyadicShell G u A q = A := by
  rw [sum_dyadicShell]
  have h1 := succ_div_two_le_dyadicFloor (2 * Fintype.card V)
  simp only [← graphNeighborhood_singleton] at h ⊢
  exact regionExpectation_graphNeighborhood_eq_self hE h (by omega)

/-- The localization error of a sum on a region is at most the sum of the localization errors. -/
theorem norm_sum_sub_regionExpectation_le {ι : Type*} (s : Finset ι)
    (Y : ι → Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    ‖∑ i ∈ s, Y i - regionExpectation D (∑ i ∈ s, Y i)‖ ≤
      ∑ i ∈ s, ‖Y i - regionExpectation D (Y i)‖ := by
  have h1 : regionExpectation D (∑ i ∈ s, Y i) = ∑ i ∈ s, regionExpectation D (Y i) :=
    map_sum (regionExpectationCLM (X := X) D) _ _
  rw [h1, ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-- The localization error on a larger region is at most twice that on a smaller one. -/
theorem norm_sub_regionExpectation_le_of_subset {D D' : Finset V} (h : D ⊆ D')
    (A : Matrix (Config X) (Config X) ℂ) :
    ‖A - regionExpectation D' A‖ ≤ 2 * ‖A - regionExpectation D A‖ :=
  norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _
    (supportedOperators_mono h (regionExpectation_mem_supportedOperators _ _))

/-- **Operators about the balls of one centre.** Let `Y r`, for `r < N`, have norm at most `a r`,
and let it be localized on the neighbourhoods of the ball `B_r(u)` up to `b r E l`, with a
nonincreasing `E`. Then the sum over `r` is localized on `B_ρ(u)` up to twice
`(∑_r b r) E(ρ / 2) + ∑_{r ≥ ρ / 2} a r`. -/
theorem norm_sum_sub_regionExpectation_graphBall_le {N : ℕ}
    {Y : Fin N → Matrix (Config X) (Config X) ℂ} {a b E : ℕ → ℝ} (hb : ∀ r, 0 ≤ b r)
    (hE : Antitone E) (hE0 : ∀ l, 0 ≤ E l) (ha : ∀ r, ‖Y r‖ ≤ a r)
    (h : ∀ (r : Fin N) (l : ℕ),
      ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤ b r * E l)
    (ρ : ℕ) :
    ‖∑ r, Y r - regionExpectation (graphBall G u ρ) (∑ r, Y r)‖ ≤
      2 * ((∑ r ∈ Finset.range N, b r) * E (ρ / 2) + ∑ r ∈ Finset.Ico (ρ / 2) N, a r) := by
  have h1 (r : Fin N) : ‖Y r - regionExpectation (graphBall G u ρ) (Y r)‖ ≤
      2 * (b r * E (ρ / 2) + if ρ / 2 ≤ (r : ℕ) then a r else 0) := by
    split_ifs with hr
    · have h2 := (norm_sub_le (Y r) (regionExpectation (graphBall G u ρ) (Y r))).trans
        (add_le_add (ha r) ((norm_regionExpectation_le _).trans (ha r)))
      linarith [mul_nonneg (hb r) (hE0 (ρ / 2))]
    · refine (norm_sub_regionExpectation_le_of_subset
        ((graphNeighborhood_graphBall_subset G u r (ρ - r)).trans
          (graphBall_mono G u (by omega))) _).trans ?_
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left ((h r _).trans
        (mul_le_mul_of_nonneg_left (hE (by omega)) (hb r))) zero_le_two
  refine (norm_sum_sub_regionExpectation_le _ _ _).trans
    ((Finset.sum_le_sum fun r _ ↦ h1 r).trans_eq ?_)
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun r ↦ b r * E (ρ / 2) + if ρ / 2 ≤ r then a r else 0), Finset.sum_add_distrib,
    Finset.sum_mul, ← Finset.sum_filter]
  congr 2
  exact Finset.sum_congr (by ext; simp; omega) fun _ _ ↦ rfl

end ManyBody
