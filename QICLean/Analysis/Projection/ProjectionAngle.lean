/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.MatrixStarProjection
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Tactic.Abel

/-!
# The two directed distances of orthogonal projections

The norm of the difference is the maximum of the two directed distances.
The larger rank gives the larger directed distance. A trace identity for all
powers proves this without constructing principal angles. It also forces the
distance to be exactly one if the ranks differ.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {X Y P Q : Matrix n n ℂ}

/-- Comparing positive power traces suffices for comparing operator norms.
The proof needs only the exponents `2^k` and works also in dimension zero. -/
theorem PosSemidef.norm_le_of_trace_pow (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : ∀ k : ℕ, 0 < k → (X ^ k).trace.re ≤ (Y ^ k).trace.re) : ‖X‖ ≤ ‖Y‖ := by
  by_contra! hn
  have hp := (norm_nonneg Y).trans_lt hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (norm_nonneg _) hp.le) ((div_lt_one hp).mpr hn)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have h0 : (1 : ℝ) ≤ Fintype.card n * (0 : ℝ) := by
    refine ge_of_tendsto (ht.const_mul (Fintype.card n : ℝ))
      (Eventually.of_forall fun k ↦ ?_)
    change 1 ≤ (Fintype.card n : ℝ) * (‖Y‖ / ‖X‖) ^ (2 ^ k)
    rw [div_pow, ← mul_div_assoc, one_le_div (by positivity),
      ← hX.isHermitian.isSelfAdjoint.norm_pow_two_pow,
      ← hY.isHermitian.isSelfAdjoint.norm_pow_two_pow]
    exact (hX.pow _).l2_opNorm_le_trace_re.trans ((h _ (by positivity)).trans
      ((Complex.re_le_norm _).trans (norm_trace_le_card_mul_norm _)))
  linarith

/-- The two pieces of a projection difference are orthogonal on both sides. -/
theorem norm_projection_sub_eq_max (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖P - Q‖ = max ‖(1 - Q) * P‖ ‖(1 - P) * Q‖ := by
  have ho : IsStarOrtho (P * (1 - Q)) ((1 - P) * Q) := by
    constructor
    · rw [star_mul, hQ.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc P _ Q,
        hQ.one_sub_mul_self, mul_zero, zero_mul]
    rw [star_mul, hP.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc _ (1 - P) P,
      hP.one_sub_mul_self, mul_zero, zero_mul]
  have he : P - Q = P * (1 - Q) - (1 - P) * Q := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [he, ho.norm_sub, ← norm_star (P * (1 - Q)), star_mul, hP.isSelfAdjoint.star_eq,
    hQ.one_sub.isSelfAdjoint.star_eq]

theorem norm_projection_sub_le_one (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖P - Q‖ ≤ 1 := by
  have h (X Y : Matrix n n ℂ) (hx : IsStarProjection X) (hy : IsStarProjection Y) :
      ‖X * Y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx.norm_le).trans hy.norm_le)
  rw [norm_projection_sub_eq_max hP hQ]
  exact max_le (h _ _ hQ.one_sub hP) (h _ _ hP.one_sub hQ)

private theorem trace_balance (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hX : X = P - P * Q * P) (hY : Y = Q - Q * P * Q) (k : ℕ) :
    (X ^ k * P).trace - (Y ^ k * Q).trace = P.trace - Q.trace := by
  have hpp := hP.isIdempotentElem.eq
  have hqq := hQ.isIdempotentElem.eq
  have hxp : X * P = X := by rw [hX, sub_mul, hpp, mul_assoc (P * Q), hpp]
  have hyq : Y * Q = Y := by rw [hY, sub_mul, hqq, mul_assoc (Q * P), hqq]
  have hi : SemiconjBy (P * Q) Y X := by
    rw [SemiconjBy, hX, hY, mul_sub, sub_mul, mul_assoc P Q Q, hqq, ← mul_assoc P P, hpp,
      ← mul_assoc (P * Q), ← mul_assoc (P * Q), mul_assoc P Q Q, hqq]
    simp only [mul_assoc]
    rw [← mul_assoc P P, hpp]
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (X ^ k * (P * Q * P)).trace = (Y ^ k * (Q * P * Q)).trace := by
      have h₁ : P * Q * P = P * Q * (Q * P) := by rw [← mul_assoc, mul_assoc P Q Q, hqq]
      have h₂ : Q * P * Q = Q * P * (P * Q) := by rw [← mul_assoc, mul_assoc Q P P, hpp]
      rw [h₁, h₂, ← mul_assoc, ← (hi.pow_right k).eq,
        trace_mul_cycle, ← mul_assoc (Q * P), trace_mul_comm _ (Y ^ k)]
    rw [pow_succ, pow_succ, mul_assoc _ X P, hxp, mul_assoc _ Y Q, hyq]
    conv_lhs =>
      lhs; arg 1; rhs; rw [hX]
    conv_lhs =>
      rhs; arg 1; rhs; rw [hY]
    rw [mul_sub, mul_sub, trace_sub, trace_sub, he]
    exact (sub_sub_sub_cancel_right ..).trans ih

private theorem defect_eq (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ((1 - Q) * P)ᴴ * ((1 - Q) * P) = P - P * Q * P := by
  rw [conjTranspose_mul, show Pᴴ = P from hP.isSelfAdjoint,
    show (1 - Q)ᴴ = 1 - Q from hQ.one_sub.isSelfAdjoint,
    ← mul_assoc, mul_assoc P, hQ.one_sub.isIdempotentElem.eq, mul_sub, mul_one,
    sub_mul, hP.isIdempotentElem.eq]

/-- The power sums of the squared sines of the directed angles differ by
exactly the rank difference for every positive exponent. -/
theorem trace_projection_defect_pow_sub (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {k : ℕ} (hk : 0 < k) :
    ((((1 - Q) * P)ᴴ * ((1 - Q) * P)) ^ k).trace -
      ((((1 - P) * Q)ᴴ * ((1 - P) * Q)) ^ k).trace = (P.rank : ℂ) - Q.rank := by
  have h (A R : Matrix n n ℂ) (hr : IsStarProjection R) :
      ((A * R)ᴴ * (A * R)) ^ k * R = ((A * R)ᴴ * (A * R)) ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, mul_assoc, mul_assoc _ (A * R), mul_assoc A R, hr.isIdempotentElem.eq]
  have he := trace_balance hP hQ (defect_eq hP hQ) (defect_eq hQ hP) k
  rwa [h _ _ hP, h _ _ hQ, trace_eq_rank_of_idempotent _ hP.isIdempotentElem,
    trace_eq_rank_of_idempotent _ hQ.isIdempotentElem] at he

/-- The larger subspace controls the projection distance. In equal dimensions
one may use either direction. -/
theorem norm_projection_sub_eq_of_rank_le (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hr : P.rank ≤ Q.rank) : ‖P - Q‖ = ‖(1 - P) * Q‖ := by
  rw [norm_projection_sub_eq_max hP hQ, max_eq_right_iff, ← sq_le_sq₀
    (norm_nonneg _) (norm_nonneg _), sq, sq, ← l2_opNorm_conjTranspose_mul_self,
    ← l2_opNorm_conjTranspose_mul_self]
  refine (posSemidef_conjTranspose_mul_self _).norm_le_of_trace_pow
    (posSemidef_conjTranspose_mul_self _) fun k hk ↦ ?_
  have he := congrArg Complex.re (trace_projection_defect_pow_sub hP hQ hk)
  rw [Complex.sub_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_re] at he
  linarith [show (P.rank : ℝ) ≤ Q.rank by exact_mod_cast hr]

private theorem one_le_dist_of_rank_lt (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hr : P.rank < Q.rank) : 1 ≤ ‖P - Q‖ := by
  by_contra! hn
  rw [norm_projection_sub_eq_of_rank_le hP hQ hr.le] at hn
  let A := (1 - P) * Q
  have hlt : ‖Aᴴ * A‖ < 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hn.le) hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have h0 : (Q.rank : ℝ) - P.rank ≤ Fintype.card n * (0 : ℝ) := by
    refine ge_of_tendsto (ht.const_mul (Fintype.card n : ℝ))
      (Eventually.of_forall fun k ↦ ?_)
    change _ ≤ (Fintype.card n : ℝ) * ‖Aᴴ * A‖ ^ (2 ^ k)
    rw [← (posSemidef_conjTranspose_mul_self A).isHermitian.isSelfAdjoint.norm_pow_two_pow]
    refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_trace_le_card_mul_norm _))
    have he := congrArg Complex.re (trace_projection_defect_pow_sub hQ hP
      (by positivity : 0 < (2 : ℕ) ^ k))
    rw [Complex.sub_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_re] at he
    rw [← he]
    have hp := ((posSemidef_conjTranspose_mul_self ((1 - Q) * P)).pow
      (2 ^ k)).l2_opNorm_le_trace_re
    exact sub_le_self _ ((norm_nonneg _).trans hp)
  linarith [show (P.rank : ℝ) < Q.rank by exact_mod_cast hr]

/-- A rank change forces a full unit of projection distance. -/
theorem norm_projection_sub_eq_one_of_rank_ne (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hr : P.rank ≠ Q.rank) : ‖P - Q‖ = 1 := by
  refine le_antisymm (norm_projection_sub_le_one hP hQ) ?_
  rcases lt_or_gt_of_ne hr with h | h
  · exact one_le_dist_of_rank_lt hP hQ h
  rw [norm_sub_rev]
  exact one_le_dist_of_rank_lt hQ hP h

/-- The off-diagonal blocks of a commutator with a projection are
orthogonal on both sides. Their maximum is the exact norm. -/
theorem norm_commutator_projection_eq_max (hP : IsStarProjection P) (A : Matrix n n ℂ) :
    ‖A * P - P * A‖ = max ‖(1 - P) * A * P‖ ‖(1 - P) * Aᴴ * P‖ := by
  have h : IsStarOrtho ((1 - P) * A * P) (P * A * (1 - P)) := by
    constructor
    · rw [star_mul, hP.one_sub.isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc _ P (1 - P), hP.mul_one_sub_self, mul_zero, zero_mul]
    simp only [star_mul, hP.isSelfAdjoint.star_eq, ← mul_assoc]
    rw [mul_assoc _ P (1 - P), hP.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
  have he : A * P - P * A = (1 - P) * A * P - P * A * (1 - P) := by
    rw [sub_mul, one_mul, sub_mul, mul_sub, mul_one, mul_assoc P A P]
    abel
  rw [he, h.norm_sub, ← l2_opNorm_conjTranspose (P * A * (1 - P)),
    conjTranspose_mul, conjTranspose_mul, show Pᴴ = P from hP.isSelfAdjoint,
    show (1 - P)ᴴ = 1 - P from hP.one_sub.isSelfAdjoint, mul_assoc (1 - P) Aᴴ]

/-- For a Hermitian observable either block suffices. -/
theorem norm_commutator_projection_eq_of_isHermitian (hP : IsStarProjection P)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ‖A * P - P * A‖ = ‖(1 - P) * A * P‖ := by
  rw [norm_commutator_projection_eq_max hP, hA.eq, max_self]

/-- A unitary moves the range of a projection through the same angle
as its inverse. Only one off-diagonal block needs to be estimated. -/
theorem norm_commutator_projection_eq_of_unitary (hP : IsStarProjection P)
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖U * P - P * U‖ = ‖(1 - P) * U * P‖ := by
  have hU₁ : Uᴴ * U = 1 := hU.1
  have hU₂ : U * Uᴴ = 1 := hU.2
  have hQ : IsStarProjection (U * P * Uᴴ) := by
    constructor
    · change U * P * Uᴴ * (U * P * Uᴴ) = U * P * Uᴴ
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ Uᴴ U, hU₁, mul_one,
        mul_assoc U, hP.isIdempotentElem.eq]
    change (U * P * Uᴴ)ᴴ = U * P * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      show Pᴴ = P from hP.isSelfAdjoint, mul_assoc]
  have hr : P.rank = (U * P * Uᴴ).rank := by
    have ht : P.trace = (U * P * Uᴴ).trace := by
      rw [trace_mul_comm, ← mul_assoc, hU₁, one_mul]
    rw [trace_eq_rank_of_idempotent _ hP.isIdempotentElem,
      trace_eq_rank_of_idempotent _ hQ.isIdempotentElem] at ht
    exact_mod_cast ht
  have hUs : Uᴴ ∈ unitary (Matrix n n ℂ) := Unitary.star_mem hU
  rw [← CStarRing.norm_mul_mem_unitary (U * P - P * U) hUs, sub_mul, mul_assoc P U,
    hU₂, mul_one, norm_sub_rev, norm_projection_sub_eq_of_rank_le hP hQ hr.le,
    ← mul_assoc, ← mul_assoc, CStarRing.norm_mul_mem_unitary _ hUs]

end Matrix
