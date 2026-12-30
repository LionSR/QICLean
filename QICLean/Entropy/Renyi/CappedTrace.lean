/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.SpectralTail
public import QICLean.Entropy.Renyi.VonNeumannBound
import QICLean.Analysis.TraceInequality.PatchRegulator
import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Optimal tradeoff between rank and discarded spectral mass

The sum of eigenvalues capped at a threshold `t` is both a minimum
over projections and a maximum over matrices bounded above by the
original matrix and `t I`. Both optimizers are explicit, even at an
eigenvalue with multiplicity. For a state, a Rényi entropy of order
strictly between zero and one bounds the optimum by a power of `t`.
-/

@[expose] public section

open Finset
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Exact cost of the spectral cut at the rank penalty `t`. -/
theorem IsHermitian.rank_add_tail_eq_sum_min (hA : A.IsHermitian) (t : ℝ) :
    t * (spectralProjectionGE A t).rank + ((1 - spectralProjectionGE A t) * A).trace.re =
      ∑ i, min t (hA.eigenvalues i) := by
  have hP := hA.isStarProjection_spectralProjectionGE t
  rw [hA.trace_complement_spectralProjectionGE,
    hP.isSelfAdjoint.isHermitian.rank_eq_trace_re_of_idem hP.isIdempotentElem.eq,
    hA.spectralProjectionGE_eq_cfc, hA.trace_cfc_eq_sum, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · simp [min_eq_left h]
  · simp [min_eq_right (le_of_not_ge h)]

/-- **Variational characterization of the capped trace.** The maximizing
matrix is obtained by capping the spectrum and the minimizing projection
keeps precisely the eigenvalues at least `t`. The feasible matrices and
projections need not commute with `A`. -/
theorem IsHermitian.sum_min_variational (hA : A.IsHermitian) (t : ℝ) :
    IsGreatest {x : ℝ | ∃ T : Matrix n n ℂ, T ≤ t • (1 : Matrix n n ℂ) ∧
      T ≤ A ∧ x = T.trace.re} (∑ i, min t (hA.eigenvalues i)) ∧
    IsLeast {x : ℝ | ∃ P : Matrix n n ℂ, IsStarProjection P ∧
      x = t * P.rank + ((1 - P) * A).trace.re} (∑ i, min t (hA.eigenvalues i)) := by
  let T := cfc (min t) A
  have ht : T ≤ t • (1 : Matrix n n ℂ) := by
    have h : T ≤ cfc (fun _ : ℝ ↦ t) A :=
      (cfc_le_iff _ _ A (ha := hA.isSelfAdjoint)).mpr fun x _ ↦ min_le_left t x
    rwa [cfc_const _ _ hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one] at h
  have ha : T ≤ A := by
    have h : T ≤ cfc (id : ℝ → ℝ) A :=
      (cfc_le_iff _ _ A (ha := hA.isSelfAdjoint)).mpr fun x _ ↦ min_le_right t x
    rwa [_root_.cfc_id ℝ A hA.isSelfAdjoint] at h
  have he : T.trace.re = ∑ i, min t (hA.eigenvalues i) := hA.re_trace_cfc (min t)
  have hP := hA.isStarProjection_spectralProjectionGE t
  refine ⟨⟨⟨T, ht, ha, he.symm⟩, ?_⟩, ⟨⟨_, hP, (hA.rank_add_tail_eq_sum_min t).symm⟩, ?_⟩⟩
  · rintro _ ⟨B, hb, hb', rfl⟩
    rw [← hA.rank_add_tail_eq_sum_min]
    exact trace_le_smul_rank_add_complement_of_le hP hb hb'
  · rintro _ ⟨Q, hq, rfl⟩
    rw [← he]
    exact trace_le_smul_rank_add_complement_of_le hq ht ha

/-- A Rényi bound on the capped trace. This estimate includes `t = 0`
and requires no lower bound on the nonzero eigenvalues. -/
theorem PosSemidef.sum_min_le_renyi (hA : A.PosSemidef) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 0 < α) (hα1 : α < 1) :
    (∑ i, min t (hA.isHermitian.eigenvalues i)) ≤
      (t * Real.exp (renyiEntropy A hA.isHermitian α)) ^ (1 - α) := by
  have hα' := sub_pos.mpr hα1
  have hm (x : ℝ) (hx : 0 ≤ x) : min t x ≤ t ^ (1 - α) * x ^ α := by
    have hmin := le_min ht hx
    calc
      min t x = min t x ^ (1 - α) * min t x ^ α :=
        (Real.rpow_one _).symm.trans (Real.rpow_of_add_eq hmin one_ne_zero (by ring))
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hmin (min_le_left _ _) hα'.le)
        (Real.rpow_le_rpow hmin (min_le_right _ _) hα.le)
        (Real.rpow_nonneg hmin _) (Real.rpow_nonneg ht _)
  rw [Real.mul_rpow ht (Real.exp_pos _).le, ← Real.exp_mul, renyiEntropy,
    ite_eq_right hα.ne', ite_eq_right hα1.ne, mul_right_comm, inv_mul_cancel₀ hα'.ne', one_mul]
  refine (sum_le_sum fun i _ ↦ hm _ (hA.eigenvalues_nonneg i)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht _)
  exact (hA.isHermitian.trace_cfc_eq_sum_re (fun x ↦ x ^ α)).symm.le.trans (Real.le_exp_log _)

end Matrix
