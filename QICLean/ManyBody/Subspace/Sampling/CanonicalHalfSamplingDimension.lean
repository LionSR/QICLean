/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Nat.Log
public import QICLean.Probability.Haar.VariableRankSampleProjection
public import QICLean.ManyBody.Subspace.Sampling.StoppedHalfSamplingIteration
import QICLean.Probability.Measurable.FiniteFamilyImageProjection
import QICLean.Analysis.Subspace.FamilyImage
import QICLean.ManyBody.Subspace.ReferenceFilterTrimming

/-!
# Unconditional dimensions of stopped half-sampling rounds

The actual quotient sample, fixed-family image and collective trim decrease
rank independently of whether a sample is viable. This supports the
resampling description in ALVV, arXiv:1602.08828v2, lines 749–755.
No target, gap, viability or sampling-success premise is used.

Also includes the stopped dimension-halving round bounds
(`Nat.lt_threshold_of_stopped_halving`, `Nat.lt_threshold_of_stopped_halving_chain`),
numerical supporting algebra for ALVV `sec:merge-process`, lines 711–736, and `t:alg1`,
lines 1783–1817.
-/

@[expose] public section

section StoppedHalving

namespace Nat

/-- An initial ceiling given by a power of two bounds the number of rounds of a stopped
halving sequence. Below the threshold the sequence may decrease further.
Numerical auxiliary for ALVV, arXiv:1602.08828v2,
`sec:merge-process`, lines 711–736. -/
theorem lt_threshold_of_stopped_halving (a : ℕ → ℕ) (threshold rounds : ℕ)
    (hthreshold : 2 ≤ threshold) (hzero : a 0 ≤ 2 ^ rounds)
    (hstep : ∀ i < rounds,
      a (i + 1) ≤ if threshold ≤ a i then a i / 2 else a i) :
    a rounds < threshold := by
  have hbound : ∀ i ≤ rounds, a i < threshold ∨ a i * 2 ^ i ≤ a 0 := by
    intro i
    induction i with
    | zero =>
        intro _
        exact Or.inr (by simp)
    | succ i ih =>
        intro hi
        have hiR : i < rounds := by omega
        by_cases hactive : threshold ≤ a i
        · have hprev : a i * 2 ^ i ≤ a 0 :=
            (ih (by omega)).resolve_left (Nat.not_lt_of_ge hactive)
          have hhalf : a (i + 1) ≤ a i / 2 := by
            simpa only [ite_eq_left hactive] using hstep i hiR
          have hmul : a (i + 1) * 2 ≤ a i :=
            (Nat.le_div_iff_mul_le Nat.zero_lt_two).mp hhalf
          exact Or.inr (by
            simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
              (Nat.mul_le_mul_right (2 ^ i) hmul).trans hprev)
        · exact Or.inl ((show a (i + 1) ≤ a i from by
            simpa only [ite_eq_right hactive] using hstep i hiR).trans_lt
              (Nat.lt_of_not_ge hactive))
  rcases hbound rounds (Nat.le_refl rounds) with hsmall | hlarge
  · exact hsmall
  · have hpower : 0 < 2 ^ rounds := Nat.pow_pos Nat.zero_lt_two
    by_contra hsmall
    have htwice : 2 * 2 ^ rounds ≤ a rounds * 2 ^ rounds :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A chain's ambient dimension gives a fixed number of halving rounds
proportional to its length, before any sample is selected. This is a dimension-counting
auxiliary for ALVV, arXiv:1602.08828v2, `t:alg1`, lines 1783–1817;
no probability or algorithmic running-time estimate is asserted. -/
theorem lt_threshold_of_stopped_halving_chain (a : ℕ → ℕ) (threshold q L : ℕ)
    (hthreshold : 2 ≤ threshold) (hzero : a 0 ≤ q ^ L)
    (hstep : ∀ i < q * L,
      a (i + 1) ≤ if threshold ≤ a i then a i / 2 else a i) :
    a (q * L) < threshold := by
  have hdim : q ^ L ≤ 2 ^ (q * L) := by
    simpa only [Nat.pow_mul] using
      Nat.pow_le_pow_left (Nat.le_of_lt (show q < 2 ^ q from Nat.lt_two_pow_self)) L
  exact lt_threshold_of_stopped_halving a threshold (q * L) hthreshold
    (hzero.trans hdim) hstep

end Nat

end StoppedHalving

open Module
open scoped Matrix.Norms.L2Operator

namespace Entropy

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {n : V → ℕ} {d : ℕ}

private theorem matrix_rank_eq_finrank_range {σ τ : Type*}
    [Finite σ] [Fintype τ] [DecidableEq τ]
    (P : Matrix σ τ ℂ) :
    P.rank = finrank ℂ (Matrix.toEuclideanLin P).range := by
  classical
  let := Fintype.ofFinite σ
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact P.rank_eq_finrank_range_toLin
    (EuclideanSpace.basisFun σ ℂ).toBasis (EuclideanSpace.basisFun τ ℂ).toBasis

/-- The literal canonical collective trim cannot increase the rank of its
input range. This also holds at zero rank and for any real threshold.
Supporting ALVV, arXiv:1602.08828v2, Definition `def:trimming`, lines 648–655. -/
theorem finrank_trimMatrixRange_le_rank (e : Fin d ≃ (∀ v, Fin (n v)))
    (cuts : ℕ → Finset V) (xi : ℝ) (k : ℕ)
    (P : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) :
    finrank ℂ (trimMatrixRange e cuts xi k P) ≤ P.rank := by
  rw [trimMatrixRange_eq_of_orthonormalBasis e cuts xi k P
    (stdOrthonormalBasis ℂ (Matrix.toEuclideanLin P).range),
    trimSubspace_eq_map_of_orthonormalBasis, matrix_rank_eq_finrank_range]
  exact Submodule.finrank_map_le _ _

private theorem rank_projectionMatrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Submodule ℂ (EuclideanSpace ℂ σ)) :
    ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm S.starProjection).rank =
      finrank ℂ S := by
  rw [matrix_rank_eq_finrank_range]
  change finrank ℂ ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ))
    ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm S.starProjection)).toLinearMap.range = _
  rw [StarAlgEquiv.apply_symm_apply, Submodule.range_starProjection]

private theorem rank_familySupportProj_mul_le_card_mul_rank
    (F : ι → Matrix (∀ v, Fin (n v)) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.familySupportProj (fun i ↦ F i * Q)).rank ≤ Fintype.card ι * Q.rank := by
  classical
  rw [matrix_rank_eq_finrank_range, Matrix.range_toEuclideanLin_familySupportProj]
  calc
    _ ≤ ∑ i, finrank ℂ (Matrix.toEuclideanLin (F i * Q)).range :=
      Submodule.finrank_iSup_le_sum _
    _ ≤ ∑ _i : ι, Q.rank := Finset.sum_le_sum fun i _ ↦ by
      rw [← matrix_rank_eq_finrank_range]
      exact Matrix.rank_mul_le_right (F i) Q
    _ = Fintype.card ι * Q.rank := by simp

/-- The literal stopped round halves rank when active and retains the
input otherwise, for every seed. No viability premise is required.
Supporting ALVV, arXiv:1602.08828v2, the resampling description, lines 749–755. -/
theorem rank_canonicalHalfSampleTrimMatrix_le
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V)
    (xi : ℝ) (k D threshold : ℕ)
    (F : ι → Matrix (∀ v, Fin (n v)) (Fin d) ℂ)
    (hcard : Fintype.card ι ≤ D ^ 2)
    (P : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.rankUnitaryProduct d) :
    (canonicalHalfSampleTrimMatrix e cuts xi k D threshold F P U).rank ≤
      if threshold ≤ P.rank then P.rank / 2 else P.rank := by
  classical
  by_cases hactive : threshold ≤ P.rank
  · let s := P.rank / (2 * D ^ 2)
    let sample := Matrix.randomRangeSubspace P s U
    let Q := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm sample.starProjection
    let Y := Matrix.familySupportProj (fun i ↦ F i * Q)
    have hsample : finrank ℂ sample = s := by
      change finrank ℂ (Matrix.randomRangeSubspace P s U) = s
      rw [Matrix.finrank_randomRangeSubspace, Nat.min_eq_left (Nat.div_le_self _ _)]
    have hY : Y.rank ≤ P.rank / 2 := by
      calc
        _ ≤ Fintype.card ι * Q.rank := rank_familySupportProj_mul_le_card_mul_rank F Q
        _ = Fintype.card ι * s := by rw [rank_projectionMatrix, hsample]
        _ ≤ D ^ 2 * s := Nat.mul_le_mul_right s hcard
        _ ≤ P.rank / 2 := by
          apply (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr
          have hh := Nat.div_mul_le_self P.rank (2 * D ^ 2)
          change s * (2 * D ^ 2) ≤ P.rank at hh
          linarith only [hh]
    simp only [canonicalHalfSampleTrimMatrix, ite_eq_left hactive]
    rw [Matrix.rank_reindex, rank_projectionMatrix]
    exact (finrank_trimMatrixRange_le_rank e cuts xi k Y).trans hY
  · simp only [canonicalHalfSampleTrimMatrix, ite_eq_right hactive, le_refl]

/-- In an active round the next matrix range, transported back to native
coordinates, is exactly the collective trim used by the step. No projection
premise on the input matrix is needed. Supporting ALVV,
arXiv:1602.08828v2, the resampling description, lines 749–755. -/
theorem map_range_canonicalHalfSampleTrimMatrix_of_active
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V)
    (xi : ℝ) (k D threshold : ℕ)
    (F : ι → Matrix (∀ v, Fin (n v)) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.rankUnitaryProduct d)
    (hactive : threshold ≤ P.rank) :
    let S := trimMatrixRange e cuts xi k (Matrix.familySupportProj (fun i ↦ F i *
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
        (Matrix.randomRangeSubspace P (P.rank / (2 * D ^ 2)) U).starProjection))
    (Matrix.toEuclideanLin (canonicalHalfSampleTrimMatrix e cuts xi k D threshold F P U)).range.map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap = S := by
  intro S
  rw [canonicalHalfSampleTrimMatrix, ite_eq_left hactive]
  change (Matrix.toEuclideanLin
    (((Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm S.starProjection).submatrix
      e e)).range.map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap = S
  rw [Matrix.map_range_toEuclideanLin_submatrix]
  change ((Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ))
    ((Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
      S.starProjection)).toLinearMap.range = S
  rw [StarAlgEquiv.apply_symm_apply, Submodule.range_starProjection]

/-- A predetermined number of actual stopped rounds reduces rank below the
threshold, for every entire seed sequence. Auxiliary for ALVV,
arXiv:1602.08828v2, lines 749–755; no success event is assumed. -/
theorem rank_canonicalHalfSampleTrimIterate_lt
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V)
    (xi : ℝ) (k D threshold : ℕ)
    (F : ι → Matrix (∀ v, Fin (n v)) (Fin d) ℂ)
    (hcard : Fintype.card ι ≤ D ^ 2)
    (P : Matrix (Fin d) (Fin d) ℂ) (U : ℕ → Matrix.rankUnitaryProduct d)
    (rounds : ℕ) (hthreshold : 2 ≤ threshold) (hzero : P.rank ≤ 2 ^ rounds) :
    (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U rounds).rank < threshold := by
  apply Nat.lt_threshold_of_stopped_halving
    (fun i ↦ (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U i).rank)
    threshold rounds hthreshold hzero
  intro i _
  exact rank_canonicalHalfSampleTrimMatrix_le e cuts xi k D threshold F hcard _ _

/-- The chain ambient dimension yields a prescribed rank-stopping count.
This counts rounds only, not their computational cost. Supporting ALVV,
arXiv:1602.08828v2, the proof of `t:alg1`, lines 1783–1817. -/
theorem rank_canonicalHalfSampleTrimIterate_chain_lt
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V)
    (xi : ℝ) (k D threshold : ℕ)
    (F : ι → Matrix (∀ v, Fin (n v)) (Fin d) ℂ)
    (hcard : Fintype.card ι ≤ D ^ 2)
    (P : Matrix (Fin d) (Fin d) ℂ) (U : ℕ → Matrix.rankUnitaryProduct d)
    (q L : ℕ) (hthreshold : 2 ≤ threshold) (hzero : P.rank ≤ q ^ L) :
    (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U (q * L)).rank < threshold := by
  apply Nat.lt_threshold_of_stopped_halving_chain
    (fun i ↦ (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U i).rank)
    threshold q L hthreshold hzero
  intro i _
  exact rank_canonicalHalfSampleTrimMatrix_le e cuts xi k D threshold F hcard _ _

end Entropy

section StoppedHalfSamplingRank

/-!
# The initial-rank ceiling along the actual stopped resampling iteration

Every actual stopped round is nonincreasing in rank, independently of
sampling success. Thus a bound on the initial input rank controls every
intermediate image basis without using the potentially larger ambient
dimension. Supporting ALVV, arXiv:1602.08828v2, the resampling description,
lines 749–755. No viability or probability hypothesis is used.
-/

namespace Entropy

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {n : V → ℕ} {d : ℕ}

/-- Every actual stopped iterate has rank at most the initial rank, on
every sampling history. Supporting ALVV, arXiv:1602.08828v2,
the resampling description, lines 749–755. -/
theorem rank_canonicalHalfSampleTrimIterate_le
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V) (xi : ℝ)
    (k D threshold : ℕ) (F : ι → Matrix (∀ v, Fin (n v)) (Fin d) ℂ)
    (hcard : Fintype.card ι ≤ D ^ 2)
    (P : Matrix (Fin d) (Fin d) ℂ) (U : ℕ → Matrix.rankUnitaryProduct d) (i : ℕ) :
    (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U i).rank ≤ P.rank := by
  induction i with
  | zero => exact le_refl _
  | succ i ih =>
      change (canonicalHalfSampleTrimMatrix e cuts xi k D threshold F
        (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U i) (U i)).rank ≤ _
      have hs := rank_canonicalHalfSampleTrimMatrix_le e cuts xi k D threshold F hcard
        (canonicalHalfSampleTrimIterate e cuts xi k D threshold F P U i) (U i)
      apply hs.trans
      split_ifs
      · exact (Nat.div_le_self _ _).trans ih
      · exact ih

end Entropy

end StoppedHalfSamplingRank
