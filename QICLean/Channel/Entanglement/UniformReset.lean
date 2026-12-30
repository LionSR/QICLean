/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ResetPair
public import QICLean.Algebra.Hermitian.FrameOperator
import QICLean.Analysis.TraceInequality.TracePurity
import QICLean.Algebra.Hermitian.EigenvalueTracePower

/-!
# The maximally mixed reset is uniquely optimal

Averaging all distinct pairs of eigenvalues bounds the squared
strength by the linear entropy divided by `d(d-1)`. The bound is
an identity in dimension two.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

open Finset

/-- Sum the lower bounds on all ordered off-diagonal products. -/
theorem pair_bound_sum_sq {a : Fin d → ℝ} {x : ℝ}
    (hp : ∀ i j, i ≠ j → x ≤ a i * a j) :
    d * ((d : ℝ) - 1) * x + ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := by
  have h (i : Fin d) :
      (d : ℝ) * x + (a i ^ 2 - x) ≤ a i * ∑ j, a j := by
    calc
      _ = ∑ j, (x + if i = j then a i ^ 2 - x else 0) := by
        simp [sum_add_distrib]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst j
          simp [sq]
        · simpa [hij] using hp i j hij
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at hh
  nlinarith only [hh]

variable {ρ : Matrix (Fin d) (Fin d) ℂ}

/-- The purity limits the best possible reset strength. -/
theorem resetStrength_sq_le_linearEntropy (hρ : ρ.PosSemidef) (hd : 2 ≤ d) :
    d * ((d : ℝ) - 1) * resetStrength hρ hd ^ 2 + (ρ ^ 2).trace.re ≤ ρ.trace.re ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hp := (isEntanglementBreaking_resetLine_iff hρ (resetStrength_nonneg hρ hd)
    zero_le_one).mp (isEntanglementBreaking_resetStrength hρ hd)
  have hs : (ρ ^ 2).trace.re = ∑ i, hρ.isHermitian.eigenvalues i ^ 2 := by
    rw [hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    exact sum_congr rfl fun i _ =>
      (congrArg Complex.re (Complex.ofReal_pow (hρ.isHermitian.eigenvalues i) 2)).symm
  have ht : ρ.trace.re = ∑ i, hρ.isHermitian.eigenvalues i := by
    rw [hρ.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [ht, hs]
  exact pair_bound_sum_sq fun i j hij => by simpa only [one_mul] using hp i j hij

/-- At trace one the strength is at most the reciprocal dimension. -/
theorem resetStrength_le_inv (hρ : ρ ∈ densityMatrices d) (hd : 2 ≤ d) :
    resetStrength hρ.1 hd ≤ (d : ℝ)⁻¹ := by
  have hl := resetStrength_sq_le_linearEntropy hρ.1 hd
  have hp := hρ.1.isHermitian.trace_re_sq_le_card_mul_trace_sq_re
  simp only [hρ.2, Complex.one_re, one_pow] at hl hp
  have hd' : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd₀ : 0 < (d : ℝ) := by linarith
  rw [← one_div, le_div_iff₀ hd₀]
  by_contra! hn
  have ht := mul_lt_mul_of_pos_left (one_lt_pow₀ hn (by decide : (2 : ℕ) ≠ 0))
    (sub_pos.mpr hd')
  nlinarith only [hp, mul_le_mul_of_nonneg_left hl hd₀.le, ht]

/-- The only state achieving the uniform upper bound is the maximally
mixed state. -/
theorem eq_maximallyMixedOn_of_resetStrength (hρ : ρ ∈ densityMatrices d)
    (hd : 2 ≤ d) (he : resetStrength hρ.1 hd = (d : ℝ)⁻¹) :
    ρ = maximallyMixedOn := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl := resetStrength_sq_le_linearEntropy hρ.1 hd
  rw [he, hρ.2, Complex.one_re, one_pow] at hl
  have hq : d * ((d : ℝ) - 1) * (d : ℝ)⁻¹ ^ 2 = 1 - (d : ℝ)⁻¹ := by
    field_simp
  rw [hq] at hl
  have htrace : ρ.trace.re ^ 2 = d * (ρ ^ 2).trace.re := by
    refine le_antisymm hρ.1.isHermitian.trace_re_sq_le_card_mul_trace_sq_re ?_
    rw [hρ.2, Complex.one_re, one_pow]
    calc
      _ ≤ d * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hd₀.le
      _ = 1 := mul_inv_cancel₀ hd₀.ne'
  obtain ⟨c, hc⟩ := hρ.1.isHermitian.trace_re_sq_eq_card_mul_trace_sq_re_iff.mp htrace
  have hct := hρ.2
  rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at hct
  rw [hc, maximallyMixedOn, eq_inv_of_mul_eq_one_left hct]

end Matrix
