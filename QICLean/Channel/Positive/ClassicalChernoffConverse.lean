/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import QICLean.Analysis.Real.IndependentSums

/-!
# Classical finite-alphabet Chernoff converse

This file proves the finite-alphabet classical Chernoff lower bound used in the
Nussbaum–Szkoła reduction for the quantum Chernoff converse
(`QICLean/Channel/Positive/QuantumChernoffConverse.lean`).

Given two nonnegative functions `P, Q : α → ℝ` on a finite alphabet `α` with
nonempty common support `commonSupp P Q`, the restricted overlap function
`overlap P Q s = ∑ x ∈ commonSupp P Q, P x ^ s * Q x ^ (1 - s)` is smooth on
`ℝ` and attains its minimum `q* = overlapInf P Q > 0` on `[0, 1]` at some `s₀`.
First-order optimality at `s₀` (including the endpoints `s₀ = 0, 1`) implies
that the tilted probability distribution `R(x) = P(x)^{s₀} Q(x)^{1 - s₀} / q*`
supported on `commonSupp P Q` satisfies `E_R[log(P / R)] ≥ log q*` and
`E_R[log(Q / R)] ≥ log q*`. A finite-sum Chebyshev bound on `R^{⊗N}` then puts
mass at least `1 / 2` on the typical set where both `P^{⊗N}(ω)` and `Q^{⊗N}(ω)`
dominate `R^{⊗N}(ω) exp(N (log q* - ε))`, yielding
`∑_ω min (P^{⊗N}(ω)) (Q^{⊗N}(ω)) ≥ (1 / 2) exp(N (log q* - ε))` for all
sufficiently large `N`.

## Main definitions

* `QuantumInfo.ClassicalChernoff.commonSupp` — finite set of symbols where both
  `P` and `Q` are strictly positive.
* `QuantumInfo.ClassicalChernoff.overlap` — common-support classical Chernoff
  overlap `∑ x ∈ commonSupp P Q, P x ^ s * Q x ^ (1 - s)`.
* `QuantumInfo.ClassicalChernoff.overlapInf` — minimum of `overlap P Q` over
  `s ∈ [0, 1]`.

## Main results

* `QuantumInfo.ClassicalChernoff.overlap_nonneg`,
  `QuantumInfo.ClassicalChernoff.overlap_pos` — nonnegativity and strict
  positivity of `overlap` on nonempty common support.
* `QuantumInfo.ClassicalChernoff.hasDerivAt_overlap`,
  `QuantumInfo.ClassicalChernoff.continuous_overlap` — differentiability and
  continuity of `overlap P Q` on `ℝ`.
* `QuantumInfo.ClassicalChernoff.exists_min_iid_ge_exp` — finite-alphabet
  classical Chernoff converse lower bound.

## References

* Nussbaum & Szkoła (2009), *The Chernoff lower bound for symmetric quantum
  hypothesis testing*, Ann. Statist. 37(2), 1040–1057 (arXiv:quant-ph/0607216).
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.ClassicalChernoff

variable {α : Type*} [Fintype α]

/-- The common strictly positive support of two real-valued functions on a
finite alphabet. -/
def commonSupp (P Q : α → ℝ) : Finset α :=
  Finset.univ.filter fun x ↦ 0 < P x ∧ 0 < Q x

/-- The common-support classical Chernoff overlap
`∑ x ∈ commonSupp P Q, P x ^ s * Q x ^ (1 - s)`. -/
def overlap (P Q : α → ℝ) (s : ℝ) : ℝ :=
  ∑ x ∈ commonSupp P Q, P x ^ s * Q x ^ (1 - s)

/-- The infimum of `overlap P Q s` over `s ∈ [0, 1]`. -/
def overlapInf (P Q : α → ℝ) : ℝ :=
  sInf (overlap P Q '' Set.Icc (0 : ℝ) 1)

theorem overlap_nonneg (P Q : α → ℝ) (s : ℝ) : 0 ≤ overlap P Q s :=
  Finset.sum_nonneg fun _ hx ↦
    mul_nonneg (Real.rpow_nonneg (Finset.mem_filter.mp hx).2.1.le _)
      (Real.rpow_nonneg (Finset.mem_filter.mp hx).2.2.le _)

theorem overlap_pos {P Q : α → ℝ} (hne : (commonSupp P Q).Nonempty) (s : ℝ) :
    0 < overlap P Q s := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine Finset.sum_pos' (fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (Finset.mem_filter.mp hx).2.1.le _)
      (Real.rpow_nonneg (Finset.mem_filter.mp hx).2.2.le _)) ⟨x₀, hx₀, ?_⟩
  have h := (Finset.mem_filter.mp hx₀).2
  exact mul_pos (Real.rpow_pos_of_pos h.1 _) (Real.rpow_pos_of_pos h.2 _)

/-- Derivative of the common-support classical Chernoff overlap on `ℝ`. -/
theorem hasDerivAt_overlap (P Q : α → ℝ) (s : ℝ) :
    HasDerivAt (overlap P Q)
      (∑ x ∈ commonSupp P Q, P x ^ s * Q x ^ (1 - s) * Real.log (P x / Q x)) s := by
  have hterm : ∀ x ∈ commonSupp P Q,
      HasDerivAt (fun t : ℝ ↦ P x ^ t * Q x ^ (1 - t))
        (P x ^ s * Q x ^ (1 - s) * Real.log (P x / Q x)) s := by
    intro x hx
    have hP : 0 < P x := (Finset.mem_filter.mp hx).2.1
    have hQ : 0 < Q x := (Finset.mem_filter.mp hx).2.2
    have heq : (fun t : ℝ ↦ P x ^ t * Q x ^ (1 - t)) =
        fun t : ℝ ↦ Q x * (P x / Q x) ^ t := by
      funext t
      rw [Real.div_rpow hP.le hQ.le, mul_div_left_comm, Real.rpow_sub hQ, Real.rpow_one]
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ ↦ Q x * (P x / Q x) ^ t)
        (Q x * ((P x / Q x) ^ s * Real.log (P x / Q x))) s :=
      ((Real.hasStrictDerivAt_const_rpow (div_pos hP hQ) s).hasDerivAt).const_mul (Q x)
    convert hd using 1
    rw [Real.div_rpow hP.le hQ.le, Real.rpow_sub hQ, Real.rpow_one]
    ring
  unfold overlap
  exact HasDerivAt.fun_sum hterm

/-- Continuity of the common-support classical Chernoff overlap on `ℝ`. -/
theorem continuous_overlap (P Q : α → ℝ) : Continuous (overlap P Q) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_overlap P Q s).continuousAt

/-- Product weights of a normalized distribution sum to `1` over `Fin N → α`. -/
theorem sum_prod_eq_one {R : α → ℝ} (hR1 : ∑ x : α, R x = 1) (N : ℕ) :
    ∑ ω : Fin N → α, ∏ t : Fin N, R (ω t) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin N ↦ R)]
  simp [hR1]

/-- **Chebyshev lower-tail bound for i.i.d. sums on a finite alphabet.** -/
theorem chebyshev_tail_le {R : α → ℝ}
    (hR0 : ∀ x, 0 ≤ R x) (hR1 : ∑ x : α, R x = 1) (f : α → ℝ)
    {μ ε : ℝ} (hμ : μ ≤ ∑ x : α, R x * f x) (hε : 0 < ε) {N : ℕ} (hN : 0 < N) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α ↦ ∑ t : Fin N, f (ω t) < (N : ℝ) * (μ - ε)),
        ∏ t : Fin N, R (ω t) ≤
      (∑ x : α, R x * (f x - ∑ y, R y * f y) ^ 2) / ((N : ℝ) * ε ^ 2) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set m := ∑ y, R y * f y
  have hcenter : ∑ x, R x * (f x - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hR1, one_mul, m, sub_self]
  refine (Fintype.sum_prod_le_div_sq_of_le_abs hR0 hR1 hcenter (mul_pos hN' hε) _
    fun ω hω ↦ ?_).trans_eq (by field_simp)
  have hlt := (Finset.mem_filter.mp hω).2
  have hle := mul_le_mul_of_nonneg_left hμ hN'.le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_abs.mpr (Or.inr (by linarith))

/-- **Classical finite-alphabet Chernoff converse.** On nonempty common support
`commonSupp P Q`, the `N`-copy classical minimum error
`∑_ω min (P^{⊗N}(ω)) (Q^{⊗N}(ω))` is eventually bounded below by
`(1 / 2) exp(N (log (overlapInf P Q) - ε))`. -/
theorem exists_min_iid_ge_exp {P Q : α → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x) (hne : (commonSupp P Q).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 / 2 : ℝ) * Real.exp ((N : ℝ) * (Real.log (overlapInf P Q) - ε)) ≤
        ∑ ω : Fin N → α, min (∏ t : Fin N, P (ω t)) (∏ t : Fin N, Q (ω t)) := by
  classical
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_overlap P Q).continuousOn
  have hq_eq : overlapInf P Q = overlap P Q s₀ :=
    IsLeast.csInf_eq ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmin hs⟩
  rw [hq_eq]
  set q := overlap P Q s₀
  have hq : 0 < q := overlap_pos hne s₀
  -- The tilted distribution, and the logarithmic ratios of `P` (`y = 1`) and `Q` (`y = 0`) to it.
  let R : α → ℝ := fun x ↦ if x ∈ commonSupp P Q then P x ^ s₀ * Q x ^ (1 - s₀) / q else 0
  let f : ℝ → α → ℝ := fun y x ↦ Real.log q + (y - s₀) * Real.log (P x / Q x)
  have hR0 (x : α) : 0 ≤ R x := by
    dsimp only [R]
    split_ifs
    exacts [div_nonneg (mul_nonneg (Real.rpow_nonneg (hP0 x) _) (Real.rpow_nonneg (hQ0 x) _))
      hq.le, le_rfl]
  have hRsum (g : α → ℝ) : ∑ x, R x * g x =
      (∑ x ∈ commonSupp P Q, P x ^ s₀ * Q x ^ (1 - s₀) * g x) / q := by
    simp only [R, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hR1 : ∑ x, R x = 1 := by
    have h := hRsum fun _ ↦ 1
    simp only [mul_one] at h
    exact h.trans (div_self hq.ne')
  -- First-order optimality of `s₀` in `[0, 1]`.
  have hmean {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : Real.log q ≤ ∑ x, R x * f y x := by
    have hopt := (IsMinOn.isLocalMinOn hmin).hasFDerivWithinAt_nonneg
      (hasDerivAt_overlap P Q s₀).hasDerivWithinAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc (0 : ℝ) 1).segment_subset hs₀ hy))
    have hsum : ∑ x, R x * f y x =
        Real.log q + (y - s₀) * ∑ x, R x * Real.log (P x / Q x) := by
      simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hR1, one_mul,
        Finset.mul_sum, mul_left_comm]
    rw [hsum, hRsum, ← mul_div_assoc]
    exact le_add_of_nonneg_right (div_nonneg (by simpa using hopt) hq.le)
  -- By Chebyshev's inequality the words with a small sum of ratios have small weight.
  have htail {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : ∀ᶠ N : ℕ in Filter.atTop,
      ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin N → α ↦ ∑ t, f y (ω t) < (N : ℝ) * (Real.log q - ε)),
        ∏ t, R (ω t) ≤ 1 / 4 := by
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (∑ x, R x * (f y x - ∑ z, R z * f y z) ^ 2) /
        ((N : ℝ) * ε ^ 2)) Filter.atTop (nhds 0) :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε)).const_div_atTop _
    filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      Filter.eventually_gt_atTop 0] with N hN hN0
    exact (chebyshev_tail_le hR0 hR1 (f y) (hmean hy) hε hN0).trans hN
  -- Off these words the product weight of `P`, or of `Q`, dominates that of `R`.
  have hprod {N : ℕ} {W : α → ℝ} {y : ℝ} (hW : ∀ x, R x * Real.exp (f y x) ≤ W x)
      {ω : Fin N → α} (hω : (N : ℝ) * (Real.log q - ε) ≤ ∑ t, f y (ω t)) :
      (∏ t, R (ω t)) * Real.exp ((N : ℝ) * (Real.log q - ε)) ≤ ∏ t, W (ω t) := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hω)
      (Finset.prod_nonneg fun t _ ↦ hR0 _)).trans ?_
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun t _ ↦ mul_nonneg (hR0 _) (Real.exp_nonneg _)) fun t _ ↦ hW _
  have hWP (x : α) : R x * Real.exp (f 1 x) ≤ P x ∧ R x * Real.exp (f 0 x) ≤ Q x := by
    by_cases hx : x ∈ commonSupp P Q
    · obtain ⟨hP, hQ⟩ := (Finset.mem_filter.mp hx).2
      have h (y : ℝ) : R x * Real.exp (f y x) =
          Real.exp (Real.log (P x) * y + Real.log (Q x) * (1 - y)) := by
        simp only [R, f, hx, ↓reduceIte, Real.rpow_def_of_pos hP, Real.rpow_def_of_pos hQ,
          Real.log_div hP.ne' hQ.ne', Real.exp_add (Real.log q), Real.exp_log hq]
        rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hq.ne', ← Real.exp_add,
          ← Real.exp_add]
        ring_nf
      simp [h, Real.exp_log hP, Real.exp_log hQ]
    · simp [R, hx, hP0, hQ0]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((htail (Set.right_mem_Icc.mpr zero_le_one)).and (htail (Set.left_mem_Icc.mpr zero_le_one)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h1, h0⟩ := hN₀ N hN
  rw [Finset.sum_filter] at h1 h0
  have hpoint (ω : Fin N → α) : ((∏ t, R (ω t)) -
      (if ∑ t, f 1 (ω t) < (N : ℝ) * (Real.log q - ε) then ∏ t, R (ω t) else 0) -
      (if ∑ t, f 0 (ω t) < (N : ℝ) * (Real.log q - ε) then ∏ t, R (ω t) else 0)) *
        Real.exp ((N : ℝ) * (Real.log q - ε)) ≤ min (∏ t, P (ω t)) (∏ t, Q (ω t)) := by
    have hR : 0 ≤ ∏ t, R (ω t) := Finset.prod_nonneg fun t _ ↦ hR0 _
    have hmin0 : 0 ≤ min (∏ t, P (ω t)) (∏ t, Q (ω t)) :=
      le_min (Finset.prod_nonneg fun t _ ↦ hP0 _) (Finset.prod_nonneg fun t _ ↦ hQ0 _)
    split_ifs with h h' h'
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)).trans hmin0
    · simpa using hmin0
    · simpa using hmin0
    · simpa using ⟨hprod (fun x ↦ (hWP x).1) (not_lt.mp h),
        hprod (fun x ↦ (hWP x).2) (not_lt.mp h')⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    ((Finset.sum_mul _ _ _).trans_le (Finset.sum_le_sum fun ω _ ↦ hpoint ω))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_prod_eq_one hR1]
  linarith

end QuantumInfo.ClassicalChernoff
