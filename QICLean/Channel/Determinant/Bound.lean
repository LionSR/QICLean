/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Determinant.Basic
public import QICLean.Channel.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Determinant bounds for positive trace-preserving maps

This file isolates Wolf Theorem 6.1(1): a positive trace-preserving map on
$M_d(\mathbb{C})$ has determinant of modulus at most $1$ when viewed as a
linear endomorphism of the ambient matrix algebra.

The proof proceeds by decomposing a trace-zero Hermitian matrix as a scalar
multiple of a difference of density matrices, showing that the positive
trace-preserving orbit of such a matrix stays norm-bounded, and then applying
this bounded-orbit argument to eigenvectors of the channel.

## Main statements

* `IsPositiveMap.eigenvalue_norm_le_one_of_tracePreserving` — every eigenvalue of a
  positive trace-preserving map lies in the closed unit disk.
* `channelDet_norm_le_one_of_positive_tracePreserving` — Wolf's determinant
  bound for positive trace-preserving maps.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 6.1.1][Wolf2012QChannels]

## Tags

quantum channel, determinant bound, positive map, trace-preserving map
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker Matrix.Norms.Frobenius
open Matrix

variable {d : ℕ}

section WolfStatements

variable {T : MatrixEnd d}

/-- The orbit of every matrix under a positive trace-preserving map is bounded: this holds for
positive semidefinite matrices, whose trace is preserved, and these span the matrix algebra. -/
private theorem positiveTracePreserving_bounded_orbit
    {T : MatrixEnd d} (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T) (X : MatrixAlg d) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) X‖ ≤ C := by
  have hX : X ∈ Submodule.span ℂ {A : MatrixAlg d | A.PosSemidef} := by
    rw [Matrix.span_posSemidef]
    trivial
  induction hX using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (posSemidef_trace_bounded_isBounded (D := d) ‖A.trace‖)
    refine ⟨M, fun n => hM _ ?_⟩
    suffices ((T ^ n) A).PosSemidef ∧ ((T ^ n) A).trace = A.trace from ⟨this.1, by rw [this.2]⟩
    induction n with
    | zero => exact ⟨hA, rfl⟩
    | succ n ih =>
      rw [pow_succ']
      exact ⟨hPos _ ih.1, (hTP _).trans ih.2⟩
  | zero => exact ⟨0, fun n => by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨CA, hCA⟩ := hA
    obtain ⟨CB, hCB⟩ := hB
    exact ⟨CA + CB, fun n => by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hCA n) (hCB n))⟩
  | smul c A _ hA =>
    obtain ⟨C, hC⟩ := hA
    exact ⟨‖c‖ * C, fun n => by
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg c)⟩

/-- Every eigenvalue of a positive trace-preserving map lies in the closed unit disk.

This is the unit-disk conclusion of Wolf, *Quantum Channels & Operations*,
Proposition 6.1; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 73--91. -/
theorem IsPositiveMap.eigenvalue_norm_le_one_of_tracePreserving [NeZero d]
    {T : MatrixEnd d} (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue T μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  obtain ⟨C, hC⟩ := positiveTracePreserving_bounded_orbit hPos hTP z
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  by_contra! hμ_gt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖z‖) hμ_gt
  have h := hC n
  rw [hz.pow_apply, norm_smul, norm_pow] at h
  exact h.not_gt ((div_lt_iff₀ hz_norm_pos).mp hn)

namespace ChannelDeterminant
namespace Internal

/-- If every factor in a finite product has norm at most `1`, then the product also has norm at
most `1`. -/
lemma norm_prod_le_one_of_forall_mem'
    (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ‖ ≤ 1) :
    ‖s.prod‖ ≤ 1 := by
  rw [← coe_nnNorm, Multiset.nnNorm_prod, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine (Multiset.prod_le_pow_card _ 1 fun _ h ↦ ?_).trans_eq (one_pow _)
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp h
  exact_mod_cast hs μ hμ

end Internal
end ChannelDeterminant

/-- Eigenvalues of a positive trace-preserving map on `M_d(ℂ)` determine roots of the
characteristic polynomial with norm ≤ 1, so the determinant (= product of roots) has norm ≤ 1. -/
private lemma channelDet_norm_le_one_of_eigenvalues_bounded
    (hroot_le : ∀ μ ∈ (channelMatrix T).charpoly.roots, ‖μ‖ ≤ 1) :
    ‖channelDet T‖ ≤ 1 := by
  calc ‖channelDet T‖ = ‖(channelMatrix T).det‖ := rfl
    _ = ‖(channelMatrix T).charpoly.roots.prod‖ := by rw [Matrix.det_eq_prod_roots_charpoly]
    _ ≤ 1 := ChannelDeterminant.Internal.norm_prod_le_one_of_forall_mem' _ hroot_le

/-- Wolf Theorem 6.1(1): for a positive trace-preserving map on `M_d(ℂ)`, the channel
determinant satisfies `|det T| ≤ 1`. -/
theorem channelDet_norm_le_one_of_positive_tracePreserving
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T) :
    ‖channelDet T‖ ≤ 1 := by
  classical
  by_cases hd : d = 0
  · subst hd
    rw [channelDet_eq_linearMap_det, LinearMap.det_eq_one_of_subsingleton]
    norm_num
  · have : NeZero d := ⟨hd⟩
    apply channelDet_norm_le_one_of_eigenvalues_bounded
    intro μ hμ
    exact hPos.eigenvalue_norm_le_one_of_tracePreserving (d := d) hTP μ
      (Module.End.hasEigenvalue_iff_mem_spectrum.2
        ((AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv
            (ChannelDeterminant.Internal.matrixSpaceBasis d)) T) ▸
          Matrix.mem_spectrum_of_isRoot_charpoly
            ((Polynomial.mem_roots (channelMatrix T).charpoly_monic.ne_zero).1 hμ)))

end WolfStatements
