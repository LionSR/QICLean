/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.StretchedExponentialSummability
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.RegionShell
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quasi-local operators about the balls of one centre

Let `Y r` be operators that are quasi-local about the balls `B_r(u)` of one centre `u`. The shell of
radius `l` of `Y r` is supported on `B_{r+l}(u)`. Collecting the shells with `r + l = q` gives
operators on the balls `B_q(u)` with the same sum. If `Y r` has size `e^{-c r^α}` and localization
error `e^{-c r^α} e^{-c l^α}`, the collected operators have size `(q + 1) e^{-c q^α}`, because
`q^α ≤ r^α + l^α` for `α ≤ 1`.

In this way a transformed perturbation with one centre is brought back to the form of a perturbation
with terms on balls, as required by the decay bounds and by the stability theorem.

## Main definitions

* `ManyBody.ballShell` — the collected shells.

## Main results

* `ManyBody.sum_ballShell` — the sum does not change.
* `ManyBody.norm_ballShell_le` — the size of the collected shells.
* `ManyBody.exists_norm_ballShell_le` — the same for operators of the size of a function of
  stretched-exponential decay, with a polynomial loss in the radius.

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
theorem sum_ballShell {K : ℕ → ℝ} {c α : ℝ} (hc : 0 < c) (hα : 0 < α) {N : ℕ}
    (hN : ∀ r, N ≤ r → Y r = 0)
    (h : ∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
      K r * Real.exp (-(c * (l : ℝ) ^ α))) :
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
    · exact regionExpectation_graphNeighborhood_eq_self hc hα (h r) (by omega)
    · rw [hN r (not_lt.mp hrN)]
      exact (regionExpectationCLM _).map_zero
  rw [Finset.sum_congr rfl hinner]
  refine (Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _)) fun r _ hr ↦ ?_).symm
  exact hN r (by simpa using hr)

/-- **The size of the collected shells.** If `‖Y r‖ ≤ a e^{-c r^α}` and the localization error of
`Y r` at the radius `l` is at most `K e^{-c r^α} e^{-c l^α}`, then the collected shell of radius `q`
has norm at most a constant times `(a + 2 K e^c) e^{-(c/2) q^α}`. -/
theorem norm_ballShell_le {a K c α : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1)
    (ha : ∀ r, ‖Y r‖ ≤ a * Real.exp (-(c * (r : ℝ) ^ α)))
    (h : ∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
      K * Real.exp (-(c * (r : ℝ) ^ α)) * Real.exp (-(c * (l : ℝ) ^ α))) (q : ℕ) :
    ‖ballShell G u Y q‖ ≤ (a + 2 * K * Real.exp c) *
      (Real.stretchedPolynomialBound (c / 2) α 1 * Real.exp (-(c / 2 * (q : ℝ) ^ α))) := by
  have ha0 : 0 ≤ a := by simpa [Real.zero_rpow hα.ne'] using (norm_nonneg _).trans (ha 0)
  have hterm (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal q) :
      ‖regionShell G (graphBall G u x.1) (Y x.1) x.2‖ ≤
        (a + 2 * K * Real.exp c) * Real.exp (-(c * (q : ℝ) ^ α)) := by
    have hq : (q : ℝ) ^ α ≤ (x.1 : ℝ) ^ α + (x.2 : ℝ) ^ α := by
      rw [← Finset.mem_antidiagonal.mp hx, Nat.cast_add]
      exact Real.rpow_add_le_add_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) hα.le hα1
    calc ‖regionShell G (graphBall G u x.1) (Y x.1) x.2‖
        ≤ (a * Real.exp (-(c * (x.1 : ℝ) ^ α)) +
            2 * (K * Real.exp (-(c * (x.1 : ℝ) ^ α))) * Real.exp c) *
              Real.exp (-(c * (x.2 : ℝ) ^ α)) :=
          norm_regionShell_le (by positivity) hc.le hα hα1 (ha x.1) (h x.1) x.2
      _ = (a + 2 * K * Real.exp c) *
            Real.exp (-(c * (x.1 : ℝ) ^ α) + -(c * (x.2 : ℝ) ^ α)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          nlinarith
  have hpoly := Real.one_add_pow_mul_exp_neg_rpow_le (half_pos hc) hα 1 (Nat.cast_nonneg (α := ℝ) q)
  calc ‖ballShell G u Y q‖ ≤ ∑ x ∈ Finset.antidiagonal q,
        (a + 2 * K * Real.exp c) * Real.exp (-(c * (q : ℝ) ^ α)) := norm_sum_le_of_le _ hterm
    _ = (a + 2 * K * Real.exp c) * ((((q : ℝ) + 1) ^ 1 * Real.exp (-(c / 2 * (q : ℝ) ^ α))) *
          Real.exp (-(c / 2 * (q : ℝ) ^ α))) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
          show -(c * (q : ℝ) ^ α) = -(c / 2 * (q : ℝ) ^ α) + -(c / 2 * (q : ℝ) ^ α) by ring,
          Real.exp_add]
        push_cast; ring
    _ ≤ _ := by gcongr

universe uV uX

/-- **The collected shells of operators of stretched-exponential size.** Let `f` have
stretched-exponential decay with exponent `α`. If `Y r` has size `J a f r` and localization error
`J K f r (r + 1)^n e^{-c l^α'}` with `α' ≤ α`, then the collected shell of radius `q` has size
`J C e^{-c' q^α'}`. The constants `C` and `c'` depend on `a`, `K`, `n`, `c`, `α'` and the decay
of `f` only. -/
theorem exists_norm_ballShell_le (n : ℕ) (Cf : ℝ) {cf α α' c a K : ℝ} (hcf : 0 < cf) (hc : 0 < c)
    (hα' : 0 < α') (hαα' : α' ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ {f : ℕ → ℝ}, HasStretchedDecay f Cf cf α → (∀ r, 0 ≤ f r) →
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {u : V}
        {Y : ℕ → Matrix (Config X) (Config X) ℂ} {J : ℝ}, 0 ≤ J →
        (∀ r, ‖Y r‖ ≤ J * f r * a) →
        (∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
          J * f r * (((r : ℝ) + 1) ^ n * K) * Real.exp (-(c * (l : ℝ) ^ α'))) →
        ∀ q : ℕ, ‖ballShell G u Y q‖ ≤ J * (C * Real.exp (-(c' * (q : ℝ) ^ α'))) := by
  set c₃ : ℝ := min c (cf / 2) with hc₃def
  have hc₃ : 0 < c₃ := lt_min hc (half_pos hcf)
  have hc₃c : c₃ ≤ c := min_le_left _ _
  have hc₃f : c₃ ≤ cf / 2 := min_le_right _ _
  obtain ⟨B, hB, hpoly⟩ := Real.exists_one_add_pow_mul_exp_neg_rpow_le (half_pos hcf) hα' n
  set P := Real.stretchedPolynomialBound (c₃ / 2) α' 1
  have hP : 0 ≤ P := Real.stretchedPolynomialBound_nonneg _ _ _
  refine ⟨(|Cf| * a + 2 * (|Cf| * B * K) * Real.exp c₃) * P + 1, c₃ / 2, by positivity,
    half_pos hc₃, ?_⟩
  intro f hf hf0 V _ _ X _ _ G u Y J hJ hY hloc q
  -- the decay of `f` with the smaller exponent
  have hfr (r : ℕ) : f r ≤ |Cf| * (Real.exp (-(cf / 2 * (r : ℝ) ^ α')) *
      Real.exp (-(c₃ * (r : ℝ) ^ α'))) := by
    have hr : (r : ℝ) ^ α' ≤ (r : ℝ) ^ α := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [Real.zero_rpow hα'.ne', Real.zero_rpow (hα'.trans_le hαα').ne']
      · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hαα'
    have hr0 : 0 ≤ (r : ℝ) ^ α' := by positivity
    calc f r ≤ Cf * Real.exp (-(cf * (r : ℝ) ^ α)) := hf r
      _ ≤ |Cf| * Real.exp (-(cf * (r : ℝ) ^ α)) := by gcongr; exact le_abs_self Cf
      _ ≤ |Cf| * Real.exp (-(cf / 2 * (r : ℝ) ^ α') + -(c₃ * (r : ℝ) ^ α')) := by
          gcongr
          nlinarith
      _ = _ := by rw [Real.exp_add]
  have hf1 (r : ℕ) : f r ≤ |Cf| * Real.exp (-(c₃ * (r : ℝ) ^ α')) := by
    refine (hfr r).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ?_)
      (abs_nonneg _))
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hfn (r : ℕ) : f r * ((r : ℝ) + 1) ^ n ≤ |Cf| * B * Real.exp (-(c₃ * (r : ℝ) ^ α')) := by
    calc f r * ((r : ℝ) + 1) ^ n
        ≤ |Cf| * (Real.exp (-(cf / 2 * (r : ℝ) ^ α')) * Real.exp (-(c₃ * (r : ℝ) ^ α'))) *
          ((r : ℝ) + 1) ^ n := by gcongr; exact hfr r
      _ = |Cf| * (((r : ℝ) + 1) ^ n * Real.exp (-(cf / 2 * (r : ℝ) ^ α'))) *
          Real.exp (-(c₃ * (r : ℝ) ^ α')) := by ring
      _ ≤ _ := by gcongr; exact hpoly r (Nat.cast_nonneg r)
  have h := norm_ballShell_le (G := G) (u := u) (Y := Y) (a := J * (|Cf| * a))
    (K := J * (|Cf| * B * K)) (by positivity) hc₃ hα' (hαα'.trans hα1) (fun r ↦ ?_)
    (fun r l ↦ ?_) q
  · refine h.trans (le_of_eq_of_le (b := J * ((|Cf| * a + 2 * (|Cf| * B * K) * Real.exp c₃) * P *
      Real.exp (-(c₃ / 2 * (q : ℝ) ^ α')))) (by ring) ?_)
    gcongr
    linarith
  · calc ‖Y r‖ ≤ J * f r * a := hY r
      _ ≤ J * (|Cf| * Real.exp (-(c₃ * (r : ℝ) ^ α'))) * a := by gcongr; exact hf1 r
      _ = _ := by ring
  · calc _ ≤ J * f r * (((r : ℝ) + 1) ^ n * K) * Real.exp (-(c * (l : ℝ) ^ α')) := hloc r l
      _ = J * (f r * ((r : ℝ) + 1) ^ n) * K * Real.exp (-(c * (l : ℝ) ^ α')) := by ring
      _ ≤ J * (|Cf| * B * Real.exp (-(c₃ * (r : ℝ) ^ α'))) * K *
          Real.exp (-(c₃ * (l : ℝ) ^ α')) := by
          gcongr J * ?_ * K * Real.exp (-(?_ * _))
          exact hfn r
      _ = _ := by ring

end ManyBody
