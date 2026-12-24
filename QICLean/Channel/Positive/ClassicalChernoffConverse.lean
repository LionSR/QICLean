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
import Mathlib.Analysis.InnerProductSpace.Basic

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

private theorem sum_prod_mul_single {R : α → ℝ} (hR1 : ∑ x : α, R x = 1)
    {N : ℕ} (t₀ : Fin N) (g : α → ℝ) :
    ∑ ω : Fin N → α, (∏ t : Fin N, R (ω t)) * g (ω t₀) = ∑ x : α, R x * g x := by
  let F : Fin N → α → ℝ := fun t x ↦ if t = t₀ then R x * g x else R x
  have hfun : ∀ ω : Fin N → α,
      (∏ t : Fin N, R (ω t)) * g (ω t₀) = ∏ t : Fin N, F t (ω t) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ R (ω t)) (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase Finset.univ (fun t ↦ F t (ω t)) (Finset.mem_univ t₀)]
    have hF0 : F t₀ (ω t₀) = R (ω t₀) * g (ω t₀) := by simp [F]
    have hrest : ∏ t ∈ Finset.univ.erase t₀, F t (ω t) =
        ∏ t ∈ Finset.univ.erase t₀, R (ω t) := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
      simp [F, hne]
    rw [hF0, hrest]
    ring
  simp_rw [hfun]
  rw [← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ ∑ x : α, F t x) (Finset.mem_univ t₀)]
  have h1 : ∑ x : α, F t₀ x = ∑ x : α, R x * g x := by simp [F]
  have h2 : ∏ t ∈ Finset.univ.erase t₀, (∑ x : α, F t x) = 1 := by
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
    simp [F, hne, hR1]
  rw [h1, h2, mul_one]

private theorem sum_prod_mul_pair {R : α → ℝ} (hR1 : ∑ x : α, R x = 1)
    {N : ℕ} {t₁ t₂ : Fin N} (hne : t₁ ≠ t₂) (g : α → ℝ) :
    ∑ ω : Fin N → α, (∏ t : Fin N, R (ω t)) * (g (ω t₁) * g (ω t₂)) =
      (∑ x : α, R x * g x) * (∑ x : α, R x * g x) := by
  let F : Fin N → α → ℝ := fun t x ↦ if t = t₁ ∨ t = t₂ then R x * g x else R x
  have hfun : ∀ ω : Fin N → α,
      (∏ t : Fin N, R (ω t)) * (g (ω t₁) * g (ω t₂)) = ∏ t : Fin N, F t (ω t) := by
    intro ω
    have hmem2 : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ R (ω t)) (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun t ↦ R (ω t)) hmem2,
      ← Finset.mul_prod_erase Finset.univ (fun t ↦ F t (ω t)) (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun t ↦ F t (ω t)) hmem2]
    have hF1 : F t₁ (ω t₁) = R (ω t₁) * g (ω t₁) := by simp [F]
    have hF2 : F t₂ (ω t₂) = R (ω t₂) * g (ω t₂) := by simp [F]
    have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, F t (ω t) =
        ∏ t ∈ (Finset.univ.erase t₁).erase t₂, R (ω t) := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have ht2 : t ≠ t₂ := Finset.ne_of_mem_erase ht
      have ht1 : t ≠ t₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [F, ht1, ht2]
    rw [hF1, hF2, hrest]
    ring
  simp_rw [hfun]
  rw [← Fintype.prod_sum]
  have hmem2 : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ ∑ x : α, F t x) (Finset.mem_univ t₁),
    ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun t ↦ ∑ x : α, F t x) hmem2]
  have h1 : ∑ x : α, F t₁ x = ∑ x : α, R x * g x := by simp [F]
  have h2 : ∑ x : α, F t₂ x = ∑ x : α, R x * g x := by simp [F]
  have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, (∑ x : α, F t x) = 1 := by
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have ht2 : t ≠ t₂ := Finset.ne_of_mem_erase ht
    have ht1 : t ≠ t₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
    simp [F, ht1, ht2, hR1]
  rw [h1, h2, hrest, mul_one]

private theorem sum_prod_mul_sq_sum {R : α → ℝ} (hR1 : ∑ x : α, R x = 1)
    (N : ℕ) (g : α → ℝ) (hmean : ∑ x : α, R x * g x = 0) :
    ∑ ω : Fin N → α, (∏ t : Fin N, R (ω t)) * (∑ t : Fin N, g (ω t)) ^ 2 =
      (N : ℝ) * ∑ x : α, R x * (g x) ^ 2 := by
  have hexp : ∀ ω : Fin N → α,
      (∏ t : Fin N, R (ω t)) * (∑ t : Fin N, g (ω t)) ^ 2 =
        ∑ t₁ : Fin N, ∑ t₂ : Fin N, (∏ t : Fin N, R (ω t)) * (g (ω t₁) * g (ω t₂)) := by
    intro ω
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ t₁ : Fin N,
      ∑ ω : Fin N → α, ∑ t₂ : Fin N, (∏ t : Fin N, R (ω t)) * (g (ω t₁) * g (ω t₂)) =
        ∑ x : α, R x * (g x) ^ 2 := by
    intro t₁
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t₁]
    · simp_rw [← sq]
      exact sum_prod_mul_single hR1 t₁ (fun x ↦ g x ^ 2)
    · intro t₂ _ hne
      rw [sum_prod_mul_pair hR1 hne.symm g, hmean, mul_zero]
    · intro h; exact absurd (Finset.mem_univ t₁) h
  simp_rw [hinner]
  simp

/-- **Chebyshev lower-tail bound for i.i.d. sums on a finite alphabet.** -/
theorem chebyshev_tail_le {R : α → ℝ}
    (hR0 : ∀ x, 0 ≤ R x) (hR1 : ∑ x : α, R x = 1) (f : α → ℝ)
    {μ ε : ℝ} (hμ : μ ≤ ∑ x : α, R x * f x) (hε : 0 < ε) {N : ℕ} (hN : 0 < N) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α ↦ ∑ t : Fin N, f (ω t) < (N : ℝ) * (μ - ε)),
        ∏ t : Fin N, R (ω t) ≤
      (∑ x : α, R x * (f x - ∑ y, R y * f y) ^ 2) / ((N : ℝ) * ε ^ 2) := by
  set m := ∑ x : α, R x * f x
  set g : α → ℝ := fun x ↦ f x - m
  have hmean : ∑ x : α, R x * g x = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hR1, one_mul, m, sub_self]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set bad := Finset.univ.filter (fun ω : Fin N → α ↦ ∑ t : Fin N, f (ω t) < (N : ℝ) * (μ - ε))
  have hpoint : ∀ ω ∈ bad,
      ((N : ℝ) * ε) ^ 2 * (∏ t : Fin N, R (ω t)) ≤
        (∏ t : Fin N, R (ω t)) * (∑ t : Fin N, g (ω t)) ^ 2 := by
    intro ω hω
    have hlt : ∑ t : Fin N, f (ω t) < (N : ℝ) * (μ - ε) := (Finset.mem_filter.mp hω).2
    have hsum_g : ∑ t : Fin N, g (ω t) = (∑ t : Fin N, f (ω t)) - (N : ℝ) * m := by
      simp [g, Finset.sum_sub_distrib]
    have hneg : (N : ℝ) * ε < -(∑ t : Fin N, g (ω t)) := by
      have : (N : ℝ) * μ ≤ (N : ℝ) * m := mul_le_mul_of_nonneg_left hμ hNpos.le
      linarith
    have hsq : ((N : ℝ) * ε) ^ 2 ≤ (∑ t : Fin N, g (ω t)) ^ 2 := by
      nlinarith only [hneg, mul_pos hNpos hε]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun t _ ↦ hR0 (ω t))
  have hsum : ((N : ℝ) * ε) ^ 2 * ∑ ω ∈ bad, ∏ t : Fin N, R (ω t) ≤
      (N : ℝ) * ∑ x : α, R x * (g x) ^ 2 := by
    calc ((N : ℝ) * ε) ^ 2 * ∑ ω ∈ bad, ∏ t : Fin N, R (ω t)
        = ∑ ω ∈ bad, ((N : ℝ) * ε) ^ 2 * ∏ t : Fin N, R (ω t) := Finset.mul_sum ..
      _ ≤ ∑ ω ∈ bad, (∏ t : Fin N, R (ω t)) * (∑ t : Fin N, g (ω t)) ^ 2 :=
        Finset.sum_le_sum hpoint
      _ ≤ ∑ ω : Fin N → α, (∏ t : Fin N, R (ω t)) * (∑ t : Fin N, g (ω t)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun ω ↦
          mul_nonneg (Finset.prod_nonneg fun t _ ↦ hR0 (ω t)) (sq_nonneg _)
      _ = (N : ℝ) * ∑ x : α, R x * (g x) ^ 2 := sum_prod_mul_sq_sum hR1 N g hmean
  rw [le_div_iff₀ (mul_pos hNpos (sq_pos_of_pos hε))]
  have hmul : (∑ ω ∈ bad, ∏ t : Fin N, R (ω t)) * ((N : ℝ) * ε ^ 2) * (N : ℝ) =
      ((N : ℝ) * ε) ^ 2 * ∑ ω ∈ bad, ∏ t : Fin N, R (ω t) := by ring
  nlinarith only [hNpos, hsum]

/-- The logarithmic ratio of `p` to the tilted weight `p ^ s r ^ (1 - s) / q`. -/
private theorem log_div_tilt_left {p r q s : ℝ} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q) :
    Real.log (p / (p ^ s * r ^ (1 - s) / q)) = Real.log q + (1 - s) * Real.log (p / r) := by
  rw [div_div_eq_mul_div,
    Real.log_div (mul_pos hp hq).ne' (mul_pos (Real.rpow_pos_of_pos hp _)
      (Real.rpow_pos_of_pos hr _)).ne',
    Real.log_mul hp.ne' hq.ne',
    Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hr _).ne',
    Real.log_rpow hp, Real.log_rpow hr, Real.log_div hp.ne' hr.ne']
  ring

/-- The logarithmic ratio of `r` to the tilted weight `p ^ s r ^ (1 - s) / q`. -/
private theorem log_div_tilt_right {p r q s : ℝ} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q) :
    Real.log (r / (p ^ s * r ^ (1 - s) / q)) = Real.log q - s * Real.log (p / r) := by
  rw [div_div_eq_mul_div,
    Real.log_div (mul_pos hr hq).ne' (mul_pos (Real.rpow_pos_of_pos hp _)
      (Real.rpow_pos_of_pos hr _)).ne',
    Real.log_mul hr.ne' hq.ne',
    Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hr _).ne',
    Real.log_rpow hp, Real.log_rpow hr, Real.log_div hp.ne' hr.ne']
  ring

/-- A lower bound `c` on the summed log-likelihood ratio of positive weights `P` against `R`
gives `(∏ R) exp c ≤ ∏ P`. -/
private theorem prod_mul_exp_le_prod_of_le_sum_log {N : ℕ} {P R : Fin N → ℝ}
    (hP : ∀ t, 0 < P t) (hR : ∀ t, 0 < R t) {c : ℝ}
    (h : c ≤ ∑ t, Real.log (P t / R t)) :
    (∏ t, R t) * Real.exp c ≤ ∏ t, P t := by
  have hexp : Real.exp (∑ t, Real.log (P t / R t)) = (∏ t, P t) / ∏ t, R t := by
    rw [Real.exp_sum, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ Real.exp_log (div_pos (hP t) (hR t))
  have hle := Real.exp_le_exp.mpr h
  rw [hexp, le_div_iff₀ (Finset.prod_pos fun t _ ↦ hR t), mul_comm] at hle
  exact hle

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
  have hcont := continuous_overlap P Q
  obtain ⟨s₀, hs₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      hcont.continuousOn
  have hq_eq : overlapInf P Q = overlap P Q s₀ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact overlap_nonneg P Q s⟩
        ⟨s₀, hs₀, rfl⟩
    · refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hmin hs
  set q := overlap P Q s₀
  have hqpos : 0 < q := overlap_pos hne s₀
  let R : α → ℝ := fun x ↦ if x ∈ commonSupp P Q then P x ^ s₀ * Q x ^ (1 - s₀) / q else 0
  have hR0 : ∀ x, 0 ≤ R x := fun x ↦ by
    simp only [R]
    split_ifs with hx
    · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hP0 x) _) (Real.rpow_nonneg (hQ0 x) _))
        hqpos.le
    · exact le_rfl
  have hR1 : ∑ x : α, R x = 1 := by
    rw [show (∑ x : α, R x) = ∑ x ∈ commonSupp P Q, P x ^ s₀ * Q x ^ (1 - s₀) / q by
      simp [R]]
    rw [← Finset.sum_div]
    exact div_self hqpos.ne'
  have hRsupp : ∑ x ∈ commonSupp P Q, R x = 1 := by
    rw [← hR1]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by simp [R, hx]
  -- First-order optimality of `s₀ ∈ [0, 1]` for `overlap P Q`.
  set g' := ∑ x ∈ commonSupp P Q, P x ^ s₀ * Q x ^ (1 - s₀) * Real.log (P x / Q x)
  have hderiv := hasDerivAt_overlap P Q s₀
  have hright : s₀ < 1 → 0 ≤ g' := by
    intro hs1
    refine ge_of_tendsto hderiv.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs1)] with t ht
    have hmem : s₀ + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs₀.1, ht.1], by linarith [ht.2]⟩
    have hle : q ≤ overlap P Q (s₀ + t) := hmin hmem
    simp only [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
  have hleft : 0 < s₀ → g' ≤ 0 := by
    intro hs0
    refine le_of_tendsto hderiv.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs0)] with t ht
    have hmem : s₀ + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [hs₀.2, ht.2]⟩
    have hle : q ≤ overlap P Q (s₀ + t) := hmin hmem
    simp only [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le) (sub_nonneg.mpr hle)
  -- Log-likelihood ratios `fP, fQ` against `R`.
  let fP : α → ℝ := fun x ↦ if x ∈ commonSupp P Q then Real.log (P x / R x) else 0
  let fQ : α → ℝ := fun x ↦ if x ∈ commonSupp P Q then Real.log (Q x / R x) else 0
  have hlogP : ∀ x ∈ commonSupp P Q,
      Real.log (P x / R x) = Real.log q + (1 - s₀) * Real.log (P x / Q x) := by
    intro x hx
    have hRx : R x = P x ^ s₀ * Q x ^ (1 - s₀) / q := by simp [R, hx]
    rw [hRx]
    exact log_div_tilt_left (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2 hqpos
  have hlogQ : ∀ x ∈ commonSupp P Q,
      Real.log (Q x / R x) = Real.log q - s₀ * Real.log (P x / Q x) := by
    intro x hx
    have hRx : R x = P x ^ s₀ * Q x ^ (1 - s₀) / q := by simp [R, hx]
    rw [hRx]
    exact log_div_tilt_right (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2 hqpos
  have hμL : ∑ x ∈ commonSupp P Q, R x * Real.log (P x / Q x) = g' / q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [R, hx, ↓reduceIte]
    ring
  have hmeanP : Real.log q ≤ ∑ x : α, R x * fP x := by
    have hsum : ∑ x : α, R x * fP x = Real.log q + (1 - s₀) * (g' / q) := by
      rw [show (∑ x : α, R x * fP x) = ∑ x ∈ commonSupp P Q, R x * Real.log (P x / R x) by
        simp only [R, fP, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem,
          Finset.univ_inter]]
      have h2 : ∑ x ∈ commonSupp P Q, R x * Real.log (P x / R x) =
          ∑ x ∈ commonSupp P Q, (R x * Real.log q + (1 - s₀) * (R x * Real.log (P x / Q x))) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [hlogP x hx]; ring
      rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hμL, hRsupp, one_mul]
    rw [hsum]
    by_cases hs1 : s₀ = 1
    · simp [hs1]
    · have : 0 ≤ (1 - s₀) * (g' / q) :=
        mul_nonneg (sub_nonneg.mpr hs₀.2)
          (div_nonneg (hright (lt_of_le_of_ne hs₀.2 hs1)) hqpos.le)
      linarith
  have hmeanQ : Real.log q ≤ ∑ x : α, R x * fQ x := by
    have hsum : ∑ x : α, R x * fQ x = Real.log q - s₀ * (g' / q) := by
      rw [show (∑ x : α, R x * fQ x) = ∑ x ∈ commonSupp P Q, R x * Real.log (Q x / R x) by
        simp only [R, fQ, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem,
          Finset.univ_inter]]
      have h2 : ∑ x ∈ commonSupp P Q, R x * Real.log (Q x / R x) =
          ∑ x ∈ commonSupp P Q, (R x * Real.log q - s₀ * (R x * Real.log (P x / Q x))) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [hlogQ x hx]; ring
      rw [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hμL, hRsupp, one_mul]
    rw [hsum]
    by_cases hs0 : s₀ = 0
    · simp [hs0]
    · have : s₀ * (g' / q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs₀.1
          (div_nonpos_of_nonpos_of_nonneg (hleft (lt_of_le_of_ne hs₀.1 (Ne.symm hs0))) hqpos.le)
      linarith
  -- Choose `N₀` large enough that Chebyshev puts mass `≥ 1/2` on the typical set.
  set VP := ∑ x : α, R x * (fP x - ∑ y, R y * fP y) ^ 2
  set VQ := ∑ x : α, R x * (fQ x - ∑ y, R y * fQ y) ^ 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (4 * (VP + VQ) / ε ^ 2))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := by
    have : (1 : ℝ) < N₀ := lt_of_le_of_lt (le_max_left _ _) hN₀
    have : 1 < N₀ := by exact_mod_cast this
    omega
  have hN_real : 4 * (VP + VQ) / ε ^ 2 < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (hN₀.trans_le (Nat.cast_le.mpr hN))
  set badP := Finset.univ.filter
    (fun ω : Fin N → α ↦ ∑ t : Fin N, fP (ω t) < (N : ℝ) * (Real.log q - ε))
  set badQ := Finset.univ.filter
    (fun ω : Fin N → α ↦ ∑ t : Fin N, fQ (ω t) < (N : ℝ) * (Real.log q - ε))
  set good := Finset.univ.filter
    (fun ω : Fin N → α ↦ (∀ t, ω t ∈ commonSupp P Q) ∧
      (N : ℝ) * (Real.log q - ε) ≤ ∑ t : Fin N, fP (ω t) ∧
      (N : ℝ) * (Real.log q - ε) ≤ ∑ t : Fin N, fQ (ω t))
  have htailP : ∑ ω ∈ badP, ∏ t : Fin N, R (ω t) ≤ VP / ((N : ℝ) * ε ^ 2) :=
    chebyshev_tail_le hR0 hR1 fP hmeanP hε hNpos
  have htailQ : ∑ ω ∈ badQ, ∏ t : Fin N, R (ω t) ≤ VQ / ((N : ℝ) * ε ^ 2) :=
    chebyshev_tail_le hR0 hR1 fQ hmeanQ hε hNpos
  have hVPQ : (VP + VQ) / ((N : ℝ) * ε ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hNpos) (sq_pos_of_pos hε)) (by norm_num)]
    have hmul : 4 * (VP + VQ) < (N : ℝ) * ε ^ 2 := by
      rwa [div_lt_iff₀ (sq_pos_of_pos hε)] at hN_real
    linarith
  have hgood_mass : (1 / 2 : ℝ) ≤ ∑ ω ∈ good, ∏ t : Fin N, R (ω t) := by
    have htot : ∑ ω : Fin N → α, ∏ t : Fin N, R (ω t) = 1 := sum_prod_eq_one hR1 N
    have hcover : ∑ ω : Fin N → α, ∏ t : Fin N, R (ω t) ≤
        (∑ ω ∈ good, ∏ t : Fin N, R (ω t)) +
        (∑ ω ∈ badP, ∏ t : Fin N, R (ω t)) +
        (∑ ω ∈ badQ, ∏ t : Fin N, R (ω t)) := by
      have hterm : ∀ ω : Fin N → α,
          ∏ t : Fin N, R (ω t) ≤
            (if ω ∈ good then ∏ t : Fin N, R (ω t) else 0) +
            (if ω ∈ badP then ∏ t : Fin N, R (ω t) else 0) +
            (if ω ∈ badQ then ∏ t : Fin N, R (ω t) else 0) := by
        intro ω
        have hnn : 0 ≤ ∏ t : Fin N, R (ω t) := Finset.prod_nonneg fun t _ ↦ hR0 (ω t)
        by_cases hsupp : ∀ t, ω t ∈ commonSupp P Q
        · by_cases h1 : (N : ℝ) * (Real.log q - ε) ≤ ∑ t : Fin N, fP (ω t)
          · by_cases h2 : (N : ℝ) * (Real.log q - ε) ≤ ∑ t : Fin N, fQ (ω t)
            · have hg : ω ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp, h1, h2⟩
              simp only [hg, ↓reduceIte]
              split_ifs <;> linarith
            · have hb : ω ∈ badQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h2⟩
              simp only [hb, ↓reduceIte]
              split_ifs <;> linarith
          · have hb : ω ∈ badP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h1⟩
            simp only [hb, ↓reduceIte]
            split_ifs <;> linarith
        · push Not at hsupp
          obtain ⟨t₀, ht₀⟩ := hsupp
          have hzero : ∏ t : Fin N, R (ω t) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [R, ht₀])
          rw [hzero]
          split_ifs <;> linarith
      calc ∑ ω : Fin N → α, ∏ t : Fin N, R (ω t)
          ≤ ∑ ω : Fin N → α, ((if ω ∈ good then ∏ t : Fin N, R (ω t) else 0) +
              (if ω ∈ badP then ∏ t : Fin N, R (ω t) else 0) +
              (if ω ∈ badQ then ∏ t : Fin N, R (ω t) else 0)) :=
            Finset.sum_le_sum fun ω _ ↦ hterm ω
        _ = (∑ ω ∈ good, ∏ t : Fin N, R (ω t)) +
            (∑ ω ∈ badP, ∏ t : Fin N, R (ω t)) +
            (∑ ω ∈ badQ, ∏ t : Fin N, R (ω t)) := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_mem]
    linarith [add_div VP VQ ((N : ℝ) * ε ^ 2)]
  -- On `good`, both `P^N(ω)` and `Q^N(ω)` dominate `R^N(ω) * exp(N * (log q - ε))`.
  have hpoint_good : ∀ ω ∈ good,
      (∏ t : Fin N, R (ω t)) * Real.exp ((N : ℝ) * (Real.log q - ε)) ≤
        min (∏ t : Fin N, P (ω t)) (∏ t : Fin N, Q (ω t)) := by
    intro ω hω
    obtain ⟨hsupp, h1, h2⟩ := (Finset.mem_filter.mp hω).2
    have hRpos : ∀ t : Fin N, 0 < R (ω t) := fun t ↦ by
      have h := (Finset.mem_filter.mp (hsupp t)).2
      simp only [R, hsupp t, ↓reduceIte]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos h.1 _) (Real.rpow_pos_of_pos h.2 _)) hqpos
    have hPpos : ∀ t : Fin N, 0 < P (ω t) := fun t ↦ (Finset.mem_filter.mp (hsupp t)).2.1
    have hQpos : ∀ t : Fin N, 0 < Q (ω t) := fun t ↦ (Finset.mem_filter.mp (hsupp t)).2.2
    apply le_min
    · refine prod_mul_exp_le_prod_of_le_sum_log (P := fun t ↦ P (ω t)) hPpos hRpos
        (h1.trans_eq (Finset.sum_congr rfl fun t _ ↦ by simp only [fP, hsupp t, ↓reduceIte]))
    · refine prod_mul_exp_le_prod_of_le_sum_log (P := fun t ↦ Q (ω t)) hQpos hRpos
        (h2.trans_eq (Finset.sum_congr rfl fun t _ ↦ by simp only [fQ, hsupp t, ↓reduceIte]))
  rw [hq_eq]
  calc (1 / 2 : ℝ) * Real.exp ((N : ℝ) * (Real.log q - ε))
      ≤ (∑ ω ∈ good, ∏ t : Fin N, R (ω t)) * Real.exp ((N : ℝ) * (Real.log q - ε)) :=
        mul_le_mul_of_nonneg_right hgood_mass (Real.exp_nonneg _)
    _ = ∑ ω ∈ good, (∏ t : Fin N, R (ω t)) * Real.exp ((N : ℝ) * (Real.log q - ε)) :=
        Finset.sum_mul ..
    _ ≤ ∑ ω ∈ good, min (∏ t : Fin N, P (ω t)) (∏ t : Fin N, Q (ω t)) :=
        Finset.sum_le_sum hpoint_good
    _ ≤ ∑ ω : Fin N → α, min (∏ t : Fin N, P (ω t)) (∏ t : Fin N, Q (ω t)) :=
        Finset.sum_le_univ_sum_of_nonneg fun ω ↦
          le_min (Finset.prod_nonneg fun t _ ↦ hP0 (ω t)) (Finset.prod_nonneg fun t _ ↦ hQ0 (ω t))

end QuantumInfo.ClassicalChernoff
