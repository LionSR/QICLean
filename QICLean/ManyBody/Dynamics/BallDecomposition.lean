/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.RegionShell
import QICLean.ManyBody.Dynamics.RapidDecay
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quasi-local operators about the balls of one centre

Let `Y r` be operators that are quasi-local about the balls `B_r(u)` of one centre `u`. The shell of
radius `l` of `Y r` is supported on `B_{r+l}(u)`. Collecting the shells with `r + l = q` gives
operators on the balls `B_q(u)` with the same sum. Their size is the convolution of the size of
`Y r` and of the localization error, and has the same decay rate as these.

In this way a transformed perturbation with one centre is brought back to the form of a perturbation
with terms on balls, as required by the decay bounds and by the stability theorem.

## Main definitions

* `ManyBody.ballShell` — the collected shells.

## Main results

* `ManyBody.sum_ballShell` — the sum does not change.
* `ManyBody.exists_norm_ballShell_le` — the size of the collected shells.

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
theorem sum_ballShell {F : ℕ → ℕ → ℝ} (hF : ∀ r, Filter.Tendsto (F r) Filter.atTop (nhds 0))
    {N : ℕ} (hN : ∀ r, N ≤ r → Y r = 0)
    (h : ∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
      F r l) :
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
    · exact regionExpectation_graphNeighborhood_eq_self (hF r) (h r) (by omega)
    · rw [hN r (not_lt.mp hrN)]
      exact (regionExpectationCLM _).map_zero
  rw [Finset.sum_congr rfl hinner]
  refine (Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _)) fun r _ hr ↦ ?_).symm
  exact hN r (by simpa using hr)

universe uV uX

/-- **The size of the collected shells.** Let `f` and `E` decay with the rate `α ≤ 1`. If `Y r` has
size `J a f r` and localization error `J f r (r + 1)^n E l` at the radius `l`, then the collected
shell of radius `q` has norm at most `J F q`, where `F` decays with the rate `α` and depends on `f`,
`E`, `a` and `n` only. -/
theorem exists_norm_ballShell_le (n : ℕ) {f E : ℕ → ℝ} {α a : ℝ} (hα1 : α ≤ 1)
    (hf : HasDecayRate f α) (hf0 : ∀ r, 0 ≤ f r) (hE : HasDecayRate E α) (ha : 0 ≤ a) :
    ∃ F : ℕ → ℝ, HasDecayRate F α ∧ (∀ q, 0 ≤ F q) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {u : V}
        {Y : ℕ → Matrix (Config X) (Config X) ℂ} {J : ℝ}, 0 ≤ J →
        (∀ r, ‖Y r‖ ≤ J * f r * a) →
        (∀ r l : ℕ, ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
          J * f r * (((r : ℝ) + 1) ^ n * E l)) →
        ∀ q : ℕ, ‖ballShell G u Y q‖ ≤ J * F q := by
  obtain ⟨E', hE', hE'a, hE'0, hE'1, hEE'⟩ := hE.exists_antitone_majorant
  refine ⟨fun q ↦ ∑ x ∈ Finset.antidiagonal q,
      ((x.1 : ℝ) + 1) ^ n * f x.1 * ((a + 2) * E' (x.2 - 1)),
    (hf.pow_mul hα1 n).sum_antidiagonal hα1
      ((hE'.comp_of_le hα1 (φ := fun r ↦ r - 1) fun r ↦ by omega).const_mul (a + 2)),
    fun q ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg (by positivity) (hf0 _))
      (mul_nonneg (by positivity) (hE'0 _)), ?_⟩
  intro V _ _ X _ _ G u Y J hJ hY hloc q
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun x _ ↦ ?_
  obtain ⟨r, l⟩ := x
  have hJf : 0 ≤ J * f r := mul_nonneg hJ (hf0 r)
  have hr : 1 ≤ ((r : ℝ) + 1) ^ n := one_le_pow₀ (by simp)
  have hEl (l' : ℕ) (hl : l - 1 ≤ l') : E l' ≤ E' (l - 1) :=
    (le_abs_self _).trans ((hEE' l').trans (hE'a hl))
  have hE'l := hE'0 (l - 1)
  calc ‖regionShell G (graphBall G u r) (Y r) l‖
      ≤ J * f r * (((r : ℝ) + 1) ^ n * ((a + 2) * E' (l - 1))) := by
        cases l with
        | zero =>
          calc _ ≤ J * f r * a := (norm_regionExpectation_le _).trans (hY r)
            _ ≤ J * f r * (1 * ((a + 2) * 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ hJf
                linarith
            _ ≤ _ := by gcongr
        | succ l =>
          refine (norm_regionShell_succ_le l).trans ?_
          calc _ ≤ J * f r * (((r : ℝ) + 1) ^ n * E l) +
                  J * f r * (((r : ℝ) + 1) ^ n * E (l + 1)) :=
                add_le_add (hloc r l) (hloc r (l + 1))
            _ = J * f r * (((r : ℝ) + 1) ^ n * (E l + E (l + 1))) := by ring
            _ ≤ J * f r * (((r : ℝ) + 1) ^ n * ((a + 2) * E' (l + 1 - 1))) := by
                gcongr
                have h1 := hEl l le_rfl
                have h2 := hEl (l + 1) (by omega)
                nlinarith
    _ = _ := by ring

end ManyBody
