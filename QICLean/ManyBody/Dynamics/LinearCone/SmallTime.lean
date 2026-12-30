/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.SiteBound
public import QICLean.ManyBody.Dynamics.DrivenPropagation
import QICLean.Analysis.Real.StretchedExponential
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import Mathlib.Tactic.Ring

/-!
# Propagation over a bounded integrated interval

Any loss of rate supplies a polynomial denominator of arbitrary power,
including at the ordinary exponential endpoint. The small-cost estimate
is linear at zero. No strength bound is placed on the on-site fields.
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe u v w

variable {a c α m N : ℝ}

/-- Convert a pure stretched exponential to a stronger polynomial denominator
at a strictly smaller rate. The power may be real. -/
theorem exists_stretchedDecayFunction_le_mul_of_lt (hc : a < c)
    (hα : 0 < α) (hα' : α ≤ 1) (m : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ d : ℕ∞, stretchedDecayFunction c α 0 d ≤
      M * stretchedDecayFunction a α m d := by
  obtain ⟨M, hM, h⟩ := exists_pow_mul_exp_neg_rpow_le_exp hc hα hα' ⌈m⌉₊
  refine ⟨M, hM, fun d ↦ ?_⟩
  cases d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    rw [stretchedDecayFunction_natCast, rpow_zero, div_one,
      stretchedDecayFunction_natCast, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil m)) (exp_pos _).le)
      (by simpa only [rpow_natCast] using h d)

/-- Bound for distinct sites over a drive of integrated strength at most one. -/
theorem exists_short_site_estimate (ha : 0 < a) (hc : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)), P.length ≤ 1 →
      ∀ x y : V, x ≠ y → ∀ A ∈ supportedOperators X {x}, ∀ B ∈ supportedOperators X {y},
        ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
        ‖P.evolve A * B - B * P.evolve A‖ ≤
          2 * (K * P.length * stretchedDecayFunction a α 0 (G.edist x y)) := by
  obtain ⟨M, hM, h⟩ := exists_stretchedDecayFunction_le_mul_of_lt hc hα hα' m
  let C := (2 : ℝ) ^ m * (2 * N)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2 * M * exp (2 * M * C), by positivity, ?_⟩
  intro V _ _ G hs X _ _ ι _ T P hl x y hxy A hA B hB hA' hB'
  have hJ : IsDecayFunction G (stretchedDecayFunction a α m) N C := by
    refine isDecayFunction_stretchedDecayFunction_of_sum_le ha.le hα hα' hm fun x ↦ ?_
    simpa only [stretchedDecayFunction, zero_mul] using hs x
  have h₁ := P.norm_commutator_le_of_decay hJ hC hM.le h
    (disjoint_singleton.mpr hxy) hA hB
  rw [sum_singleton, sum_singleton] at h₁
  have h₀ := P.length_nonneg
  have h₂ : (exp (2 * C * (M * P.length)) - 1) / C ≤
      2 * M * exp (2 * M * C) * P.length := by
    have h₃ := exp_sub_one_div_le (mul_nonneg hM.le h₀)
      (mul_le_of_le_one_right hM.le hl) hC (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [show 2 * C * (M * P.length) = 2 * (M * P.length) * C * 1 by ring,
      show 2 * M * exp (2 * M * C) * P.length = 2 * (M * P.length) * exp (2 * M * C) by ring]
    exact h₃
  have h₃ : stretchedDecayFunction a α m (G.edist x y) ≤
      stretchedDecayFunction a α 0 (G.edist x y) := by
    generalize G.edist x y = r
    cases r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, rpow_zero, div_one]
      exact div_le_self (exp_pos _).le (one_le_rpow (by simp) hm)
  have h₄ : 0 ≤ (exp (2 * C * (M * P.length)) - 1) / C :=
    div_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) hC.le
  refine h₁.trans ?_
  rw [← mul_assoc 2 (_ * P.length), ← mul_assoc 2 (_ * exp _)]
  have h₅ : 2 * ‖A‖ * ‖B‖ ≤ 2 :=
    (mul_le_of_le_one_right (by positivity) hB').trans (mul_le_of_le_one_right zero_le_two hA')
  refine mul_le_mul ?_ h₃ (stretchedDecayFunction_nonneg _ _ _ _) (by positivity)
  simpa only [mul_assoc] using mul_le_mul h₅ h₂ h₄ zero_le_two

end ManyBody
