/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra

/-!
# Cyclic expansions of matrix powers

Generic finite-matrix identities expressing entries of powers as path sums and
traces of positive powers as cyclic products.

## Main definitions

This module introduces no new definitions.

## Main results

* `Matrix.trace_pow_mul_comm` (from QICLean): positive powers of the two products of a
  rectangular pair have equal traces.
* `Matrix.trace_pow_eq_of_intertwining`: intertwining matrices have equal trace powers when
  the intertwiner has a specified two-sided inverse.
* `pow_apply_eq_sum_path_indicator`: expands a matrix-power entry as a path sum.
* `trace_pow_eq_sum_cyclic_product`: expands a positive trace power as a cyclic sum.
-/

@[expose] public section

open scoped BigOperators Matrix

section cyclicTrace

/-! These lemmas are generic `CommSemiring`-valued matrix combinatorics. -/

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommSemiring R]

/-- If `P * B = A * P` and `Q` is a two-sided inverse of `P`, then `A` and `B` have
identical traces at every natural-number power. -/
theorem Matrix.trace_pow_eq_of_intertwining {P Q A B : Matrix n n R}
    (h : P * B = A * P) (hPQ : P * Q = 1) (hQP : Q * P = 1) (k : ℕ) :
    Matrix.trace (A ^ k) = Matrix.trace (B ^ k) := by
  calc
    Matrix.trace (A ^ k) = Matrix.trace (A ^ k * P * Q) := by
      rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
    _ = Matrix.trace (P * B ^ k * Q) := by
      rw [(show SemiconjBy P B A from h).pow_right k]
    _ = Matrix.trace (Q * P * B ^ k) := Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace (B ^ k) := by rw [hQP, Matrix.one_mul]

/-- **Indicator-path expansion of a matrix power.** The `(a, b)` entry of `S ^ N` is the sum,
over length-`N` walks `v : Fin (N + 1) → n` from `a` to `b`, of the product of the matrix
entries along the walk.

This is the elementary combinatorial expansion of matrix powers used to derive the
cyclic-product form of `tr(S^N)` in the Lemma C.5 Case-I route.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem pow_apply_eq_sum_path_indicator (S : Matrix n n R) :
    ∀ (N : ℕ) (a b : n), (S ^ N) a b =
      ∑ v : Fin (N + 1) → n, if v 0 = a ∧ v (Fin.last N) = b
        then ∏ i : Fin N, S (v i.castSucc) (v i.succ) else 0 := by
  intro N
  induction N with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) n)
      (fun v : Fin 1 → n => if v 0 = a ∧ v (Fin.last 0) = b then
        (∏ i : Fin 0, S (v i.castSucc) (v i.succ) : R) else 0)
      (fun c : n => if c = a ∧ c = b then (1 : R) else 0)
      (fun v => by simp [Equiv.funUnique_apply])]
    by_cases hab : a = b
    · subst hab
      simp
    · have hne : ∀ c : n, ¬(c = a ∧ c = b) := fun c ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      simp [hab, hne]
  | succ N ih =>
    intro a b
    have hprod : ∀ (v : Fin (N + 1) → n) (x : n),
        ∏ i : Fin (N + 1), S ((Fin.snoc v x : Fin (N + 2) → n) i.castSucc)
            ((Fin.snoc v x : Fin (N + 2) → n) i.succ) =
          (∏ i : Fin N, S (v i.castSucc) (v i.succ)) * S (v (Fin.last N)) x := by
      intro v x
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        have h1 : (Fin.snoc v x : Fin (N + 2) → n) (i.castSucc).castSucc = v i.castSucc := by
          rw [Fin.snoc_castSucc]
        have h2 : (Fin.snoc v x : Fin (N + 2) → n) (i.castSucc).succ = v i.succ := by
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [h1, h2]
      · have h1 : (Fin.snoc v x : Fin (N + 2) → n) (Fin.last N).castSucc = v (Fin.last N) := by
          rw [Fin.snoc_castSucc]
        have h2 : (Fin.snoc v x : Fin (N + 2) → n) (Fin.last N).succ = x := by
          rw [Fin.succ_last, Fin.snoc_last]
        rw [h1, h2]
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp_rw [show ∀ (v : Fin (N + 1) → n) (c : n),
        (if v 0 = a ∧ v (Fin.last N) = c then
          (∏ i : Fin N, S (v i.castSucc) (v i.succ)) * S c b else 0) =
        (if v 0 = a then (if v (Fin.last N) = c then
          (∏ i : Fin N, S (v i.castSucc) (v i.succ)) * S c b else 0) else 0) from
      fun v c => by by_cases h : v 0 = a <;> simp [h]]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (N + 2) => n))]
    rw [Fintype.sum_prod_type]
    conv_rhs =>
      simp only [Fin.snocEquiv_apply]
      simp only [hprod]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_comm]
    congr 1
    ext v
    by_cases hv0 : v 0 = a
    · simp [hv0]
    · simp [hv0]

/-- **Trace of a matrix power as a sum over cyclic products.** `tr(S^N)` is the sum, over all
labelings `k : Fin N → n` of the `N` cyclic positions, of the product of matrix entries
`S (k i) (k (i + 1))` along the cycle (indices mod `N`).

This is the cyclic-product identity used in the Lemma C.5 Case-I route to express the
doubled-index self-overlap `mpvOverlap(K.toMPSTensor, K.toMPSTensor, N)` in terms of
`tr(S^N)`.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem trace_pow_eq_sum_cyclic_product (S : Matrix n n R) {N : ℕ} [NeZero N] :
    Matrix.trace (S ^ N) = ∑ k : Fin N → n, ∏ i : Fin N, S (k i) (k (i + 1)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp_rw [Matrix.trace, Matrix.diag, pow_apply_eq_sum_path_indicator S (M + 1)]
  rw [Finset.sum_comm, ← (Fin.snocEquiv fun _ : Fin (M + 2) ↦ n).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- The closed path `k₀, …, k_M, k₀` is the only one contributing to `k`.
  let v (x : n) : Fin (M + 2) → n := Fin.snocEquiv (fun _ ↦ n) (x, k)
  have hc (x : n) (i : Fin (M + 1)) : v x i.castSucc = k i :=
    Fin.snoc_castSucc (α := fun _ ↦ n) x k i
  have hl (x : n) : v x (Fin.last (M + 1)) = x := Fin.snoc_last (α := fun _ ↦ n) x k
  have h (x a : n) (F : R) : (if v x 0 = a ∧ v x (Fin.last (M + 1)) = a then F else 0) =
      if x = k 0 then if a = k 0 then F else 0 else 0 := by
    rw [hl, ← Fin.castSucc_zero, hc]
    grind
  change (∑ x, ∑ a, if v x 0 = a ∧ v x (Fin.last (M + 1)) = a then
    ∏ i : Fin (M + 1), S (v x i.castSucc) (v x i.succ) else 0) = _
  simp only [h, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hc]
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, hl, Fin.last_add_one]
  | cast j => rw [Fin.succ_castSucc, hc, Fin.coeSucc_eq_succ]

end cyclicTrace
