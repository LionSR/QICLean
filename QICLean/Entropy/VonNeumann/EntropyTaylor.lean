/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.EntropySubadditivity
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.Real.EntropyTaylor
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Global trace-polynomial bounds on entropy

Approximate the entropy of `1 + A` by traces of powers of `A`. The
remainder is bounded by a spectral moment or by the Hilbert–Schmidt
square times a power of the operator norm. No spectral gap or
smallness condition is needed.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

/-- Entropy polynomial at the identity, through degree `k+1`. -/
noncomputable def entropyTaylor (k : ℕ) (A : Mat) : ℝ :=
  -A.trace.re - ∑ i ∈ Finset.range k, (-1 : ℝ) ^ (i + 2) * (A ^ (i + 2)).trace.re /
    ((i + 1 : ℝ) * (i + 2))

/-- Real trace of a power in terms of the Hermitian spectrum. -/
theorem IsHermitian.re_trace_pow (h : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace.re = ∑ i, h.eigenvalues i ^ k := by
  rw [← cfc_pow_id (R := ℝ) A k h.isSelfAdjoint, h.re_trace_cfc]

private theorem entropyTaylor_eq_sum (h : A.IsHermitian) (k : ℕ) :
    entropyTaylor k A = ∑ i, Real.entropyTaylor k (h.eigenvalues i) := by
  simp only [entropyTaylor, Real.entropyTaylor, h.re_trace_pow, h.re_trace_eq_sum_eigenvalues,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow (h.eigenvalues i)]

private theorem entropy_one_add (h : A.IsHermitian) (hp : (1 + A).PosSemidef) :
    vonNeumannEntropy (1 + A) hp.isHermitian =
      ∑ i, Real.negMulLog (1 + h.eigenvalues i) := by
  have he : cfc (fun x : ℝ ↦ 1 + x) A = 1 + A := by
    rw [cfc_const_add 1 (fun x : ℝ ↦ x) A, map_one, cfc_id' ℝ A]
  rw [vonNeumannEntropy_eq_re_trace_cfc, ← he, ← cfc_comp Real.negMulLog (fun x : ℝ ↦ 1 + x) A,
    h.re_trace_cfc]
  · rfl

/-- Global error controlled by the first omitted absolute moment.
The coefficient is attained at `A = -1`. -/
theorem abs_vonNeumannEntropy_sub_entropyTaylor_le_sum (h : A.IsHermitian)
    (hp : (1 + A).PosSemidef) (k : ℕ) :
    |vonNeumannEntropy (1 + A) hp.isHermitian - entropyTaylor k A| ≤
      (∑ i, |h.eigenvalues i| ^ (k + 2)) / (k + 1 : ℝ) := by
  rw [entropy_one_add h hp, entropyTaylor_eq_sum h, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦
    Real.abs_negMulLog_sub_entropyTaylor_le ?_ k)
  have he := (spectrum.add_mem_add_iff (s := (1 : ℝ))).mpr (h.eigenvalues_mem_spectrum_real i)
  rw [map_one] at he
  rw [add_comm]
  exact spectrum_nonneg_of_nonneg hp.nonneg he

/-- A bound retaining the Hilbert–Schmidt square. -/
theorem abs_vonNeumannEntropy_sub_entropyTaylor_le_trace (h : A.IsHermitian)
    (hp : (1 + A).PosSemidef) (k : ℕ) :
    |vonNeumannEntropy (1 + A) hp.isHermitian - entropyTaylor k A| ≤
      ‖A‖ ^ k * (A ^ 2).trace.re / (k + 1 : ℝ) := by
  refine (abs_vonNeumannEntropy_sub_entropyTaylor_le_sum h hp k).trans ?_
  rw [h.re_trace_pow, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [pow_add, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (spectrum.norm_le_norm_of_mem
      (h.eigenvalues_mem_spectrum_real i)) _) (by positivity)

/-- Uniform Taylor bound for positive matrices of arbitrary trace. -/
theorem abs_vonNeumannEntropy_sub_entropyTaylor_le (h : A.IsHermitian)
    (hp : (1 + A).PosSemidef) (k : ℕ) :
    |vonNeumannEntropy (1 + A) hp.isHermitian - entropyTaylor k A| ≤
      Fintype.card n * ‖A‖ ^ (k + 2) / (k + 1 : ℝ) := by
  refine (abs_vonNeumannEntropy_sub_entropyTaylor_le_sum h hp k).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    pow_le_pow_left₀ (abs_nonneg _) (spectrum.norm_le_norm_of_mem
      (h.eigenvalues_mem_spectrum_real i)) (k + 2))

/-- The error through degree `k+1` is little-oh of `t^(k+1)` for
every continuous direction. No regularity of the eigenvectors is used. -/
theorem tendsto_vonNeumannEntropy_sub_entropyTaylor {F Y : ℝ → Matrix n n ℂ}
    (hp : ∀ t, (F t).PosSemidef) (he : ∀ t, F t = 1 + t • Y t)
    (hy : ContinuousAt Y 0) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ (vonNeumannEntropy (F t) (hp t).isHermitian -
      entropyTaylor k (t • Y t)) / t ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
  have hb : ContinuousAt (fun t : ℝ ↦
      Fintype.card n * (|t| * ‖Y t‖ ^ (k + 2)) / (k + 1 : ℝ)) 0 := by fun_prop
  have hz := hb.continuousWithinAt (s := ({0}ᶜ : Set ℝ))
  simp only [ContinuousWithinAt, abs_zero, zero_mul, mul_zero, zero_div] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  have h := hp t
  rw [he] at h
  have ha : (t • Y t).IsHermitian := by
    simpa using h.isHermitian.sub (isHermitian_one (n := n))
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  have hev : vonNeumannEntropy (F t) (hp t).isHermitian =
      vonNeumannEntropy (1 + t • Y t) h.isHermitian := by congr 1; exact he t
  rw [hev]
  refine (div_le_div_of_nonneg_right (abs_vonNeumannEntropy_sub_entropyTaylor_le ha h k)
    (by positivity : 0 ≤ |t| ^ (k + 1))).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, show k + 2 = k + 1 + 1 by omega,
    pow_succ |t| (k + 1)]
  field_simp

end Matrix
