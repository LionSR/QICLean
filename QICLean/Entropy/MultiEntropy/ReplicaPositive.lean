/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiThree
public import QICLean.Entropy.MultiEntropy.AlternatingRank

/-!
# The replica contraction of a graph state at Rényi index 3 is positive

The cut matrices are symmetric with zero diagonal, so their ranks are even, and the labels `k` and
`-k` give the same cut matrix. Hence the total rank `r = Σ_k r_k` is divisible by four, the Gauss
sum of the replica phase is `2^{a - r/2}` with its sign fixed by its residue modulo three, and
`Z_3^{(q)} = 2^{-r/2} > 0`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

omit [Fintype V] [LinearOrder V] in
theorem cutMatrix_neg (k : Fin m → ZMod 3) : cutMatrix G p (-k) = cutMatrix G p k := by
  ext u v
  simp only [cutMatrix, dot_neg_left, ne_eq, neg_inj]

omit [Fintype V] [LinearOrder V] in
theorem cutMatrix_zero : cutMatrix G p 0 = 0 := by
  ext u v
  simp [cutMatrix, CubeRootFourier.dot]

omit [Fintype V] in
theorem even_rank_cutMatrix [Finite V] (k : Fin m → ZMod 3) : Even (cutMatrix G p k).rank := by
  refine AlternatingRank.even_rank _ ?_ fun i ↦ by simp [cutMatrix]
  ext u v
  simp only [transpose_apply, cutMatrix, G.adj_comm, ne_comm]

omit [Fintype V] in
/-- The total rank is divisible by four. -/
theorem four_dvd_sum_rank_cutMatrix [Finite V] : 4 ∣ ∑ k, (cutMatrix G p k).rank := by
  have h : ((∑ k, (cutMatrix G p k).rank : ℕ) : ZMod 4) = 0 := by
    push_cast
    refine Finset.sum_involution (fun k _ ↦ -k) (fun k _ ↦ ?_) (fun k _ h ↦ ?_)
      (fun k _ ↦ Finset.mem_univ _) (fun k _ ↦ neg_neg k)
    · rw [cutMatrix_neg]
      obtain ⟨t, ht⟩ := even_rank_cutMatrix G p k
      rw [ht]; push_cast
      ring_nf
      rw [show (4 : ZMod 4) = 0 from rfl, mul_zero]
    · intro hk
      apply h
      have hk0 : k = 0 := by
        funext i
        have := congrFun hk i
        simp only [Pi.neg_apply] at this
        have h3 (x : ZMod 3) : -x = x → x = 0 := by revert x; decide
        exact h3 _ this
      rw [hk0, cutMatrix_zero, Matrix.rank_zero, Nat.cast_zero]
  exact (ZMod.natCast_eq_zero_iff _ 4).mp h

/-- **The replica contraction of a graph state at Rényi index 3.** It is the positive real number
`2^{-r/2}` with `r = Σ_k r_k`; in particular the logarithm in the definition of the multi-entropy is
the logarithm of `Z_3^{(q)}` itself. -/
theorem replicaContraction_three_graphState :
    replicaContraction 3 (graphState G) p =
      (((1 / 2 : ℝ) ^ ((∑ k, (cutMatrix G p k).rank) / 2) : ℝ) : ℂ) := by
  classical
  set a := Fintype.card V * 3 ^ m with ha
  set r := (CubeRootFourier.circ (replicaBlock G p)).rank with hr
  set Gs := ∑ x, BinaryGaussSum.sgn (replicaPhase G p x) with hGs
  have hrank : r = ∑ k, (cutMatrix G p k).rank := rank_circ_replicaBlock G p
  obtain ⟨t, ht⟩ := four_dvd_sum_rank_cutMatrix G p
  rw [← hrank] at ht ⊢
  have hra : r ≤ a := by
    refine (Matrix.rank_le_card_width _).trans ?_
    simp [a, Fintype.card_prod]
  have hsq : Gs ^ 2 = (2 ^ (a - 2 * t)) ^ 2 := by
    rw [hGs, sq_sum_sgn_replicaPhase, ← hr, ← pow_add, ← pow_mul]
    congr 1; omega
  have hpos : Gs = 2 ^ (a - 2 * t) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hmod := sum_sgn_replicaPhase_modEq G p
      rw [← hGs, h] at hmod
      have h2 (j : ℕ) : (2 : ℤ) ^ j ≡ (-1) ^ j [ZMOD 3] := Int.ModEq.pow _ (by decide)
      have h3 := ((h2 (a - 2 * t)).neg.symm.trans hmod).trans (h2 _)
      have hpar : (-1 : ℤ) ^ (a - 2 * t) = (-1) ^ Fintype.card V := by
        have hodd : Odd (3 ^ m) := Odd.pow (by decide)
        rw [show a - 2 * t = Fintype.card V * 3 ^ m - 2 * t from rfl]
        rcases Nat.even_or_odd (Fintype.card V) with he | ho
        · rw [he.neg_one_pow, (Nat.even_sub (by omega)).mpr ?_ |>.neg_one_pow]
          exact ⟨fun _ ↦ even_two_mul t, fun _ ↦ he.mul_right _⟩
        · rw [ho.neg_one_pow]
          have : Odd (Fintype.card V * 3 ^ m - 2 * t) := by
            rcases ho.mul hodd with ⟨u, hu⟩
            exact ⟨u - t, by omega⟩
          exact this.neg_one_pow
      rw [hpar] at h3
      rcases neg_one_pow_eq_or ℤ (Fintype.card V) with h4 | h4 <;> rw [h4] at h3 <;>
        exact absurd h3 (by decide)
  have hZ : replicaContraction 3 (graphState G) p = (((1 / 2 : ℝ) ^ a * Gs : ℝ) : ℂ) := by
    rw [replicaContraction_graphState, hGs]
    simp only [bitSign_eq_sgn]
    push_cast
    rfl
  rw [hZ, hpos]
  congr 1
  push_cast
  rw [show r / 2 = 2 * t by omega, show (2 : ℝ) ^ (a - 2 * t) = 2 ^ a / 2 ^ (2 * t) by
    rw [pow_sub₀ _ two_ne_zero (by omega), div_eq_mul_inv]]
  rw [one_div, inv_pow, inv_pow, mul_div_assoc', inv_mul_cancel₀ (by positivity), one_div]

/-- **Positivity of the replica contraction** of a graph state at Rényi index 3. -/
theorem replicaContraction_three_graphState_pos :
    0 < (replicaContraction 3 (graphState G) p).re ∧
      (replicaContraction 3 (graphState G) p).im = 0 := by
  rw [replicaContraction_three_graphState, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by positivity, rfl⟩

end MultiEntropy
