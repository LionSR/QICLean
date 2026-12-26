/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Radius.SubperipheralSpectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Positivity

/-!
# Upper-triangular power bound — Wolf Eqs. (8.103) and (8.105)

We formalise the noncommutative upper-triangular word estimate
(Wolf Eq. 8.105) for an arbitrary submultiplicative ring seminorm,
together with the coarse and refined power bounds (Wolf Eq. 8.103).

## Main results

* `Matrix.wolf_eq_105_seminorm` — the word-expansion bound for all `n`
* `Matrix.wolf_eq_103` — the coarse constant `(D-1)n^{D-1}` under `D-1 ≤ n`
* `Matrix.wolf_eq_103_refined` — the binomial-coefficient constant under `2(D-1) ≤ n`

Both (8.103) constants descend from a single summation bound, parametrized by a uniform
bound on the binomial coefficients, which stays private to this file.

## References

* Wolf (2012), *Quantum Channels & Operations*, Chapter 8
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Matrix

section WordExpansion
variable {D : ℕ} {R : Type*} [Ring R]

lemma map_pow_le_pow_of_ne_zero_matrix (f : Matrix (Fin D) (Fin D) R → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mul : ∀ x y, f (x * y) ≤ f x * f y)
    (a : Matrix (Fin D) (Fin D) R) {n : ℕ} (hn : n ≠ 0) : f (a ^ n) ≤ f a ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ _ (n + 1)]
    exact (hf_mul _ _).trans (mul_le_mul_of_nonneg_right (ih n.succ_ne_zero) (hf_nonneg _))

variable (Λ N : Matrix (Fin D) (Fin D) R)

/-- The sum of all words of length `n` in `Λ` and `N` with exactly `k` letters `N`. -/
private def wordSum : ℕ → ℕ → Matrix (Fin D) (Fin D) R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => wordSum n 0 * Λ
  | n + 1, k + 1 => wordSum n (k + 1) * Λ + wordSum n k * N

private lemma wordSum_zero_right (n : ℕ) : wordSum Λ N n 0 = Λ ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordSum, ih, pow_succ]

private lemma sum_wordSum (n : ℕ) : ∀ m, n < m →
    ∑ k ∈ Finset.range m, wordSum Λ N n k = (Λ + N) ^ n := by
  induction n with
  | zero =>
    rintro (_ | m) hm
    · omega
    · simp [Finset.sum_range_succ', wordSum]
  | succ n ih =>
    rintro (_ | m) hm
    · omega
    · have h := ih (m + 1) (by omega)
      rw [Finset.sum_range_succ'] at h
      simp only [Finset.sum_range_succ', wordSum, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [ih m (by omega), pow_succ, mul_add, ← h]
      noncomm_ring

variable {Λ N}

/-- Every letter `N` raises the column index, so a word with `k` of them vanishes below the `k`-th
superdiagonal. -/
private lemma wordSum_apply_eq_zero (hΛ : IsDiag Λ) (hN : IsStrictlyUpperTriangular N) (n : ℕ) :
    ∀ k (i j : Fin D), (j : ℕ) < i + k → wordSum Λ N n k i j = 0 := by
  have hstep {P : Matrix (Fin D) (Fin D) R} {i j : Fin D} (hP : P i j = 0) : (P * Λ) i j = 0 := by
    rw [← hΛ.diagonal_diag, mul_diagonal, hP, zero_mul]
  induction n with
  | zero =>
    rintro (_ | k) i j hij
    · exact one_apply_ne (by rintro rfl; omega)
    · rfl
  | succ n ih =>
    rintro (_ | k) i j hij
    · exact hstep (ih 0 i j hij)
    · rw [wordSum, Matrix.add_apply, hstep (ih (k + 1) i j hij), zero_add,
        Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h : j ≤ l
      · rw [hN h, mul_zero]
      · rw [ih k i l (by omega), zero_mul]

private lemma wordSum_le (f : Matrix (Fin D) (Fin D) R → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mul : ∀ x y, f (x * y) ≤ f x * f y)
    (hf_add : ∀ x y, f (x + y) ≤ f x + f y) (hf_zero : f 0 = 0) (n k : ℕ) :
    f (wordSum Λ N n (k + 1)) ≤ n.choose (k + 1) * f N ^ (k + 1) * f Λ ^ (n - (k + 1)) := by
  induction n generalizing k with
  | zero => simp [wordSum, hf_zero]
  | succ n ih =>
    have h1 : f (wordSum Λ N n (k + 1) * Λ) ≤
        n.choose (k + 1) * f N ^ (k + 1) * f Λ ^ (n - k) := by
      refine (hf_mul _ _).trans ((mul_le_mul_of_nonneg_right (ih k) (hf_nonneg Λ)).trans_eq ?_)
      rcases lt_or_ge n (k + 1) with h | h
      · simp [Nat.choose_eq_zero_of_lt h]
      · rw [mul_assoc, ← pow_succ, show n - (k + 1) + 1 = n - k by omega]
    have h2 : f (wordSum Λ N n k * N) ≤ n.choose k * f N ^ (k + 1) * f Λ ^ (n - k) := by
      cases k with
      | zero =>
        rw [wordSum_zero_right, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
          Nat.sub_zero, mul_comm (f N)]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · exact (hf_mul _ _).trans (mul_le_mul_of_nonneg_right
            (map_pow_le_pow_of_ne_zero_matrix f hf_nonneg hf_mul Λ hn) (hf_nonneg N))
      | succ k =>
        exact (hf_mul _ _).trans ((mul_le_mul_of_nonneg_right (ih k) (hf_nonneg N)).trans_eq
          (by ring))
    rw [wordSum, Nat.succ_sub_succ]
    refine (hf_add _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [Nat.choose_succ_succ]
    push_cast
    ring

/-- **Wolf Eq. (8.105)** for a nonnegative, submultiplicative and subadditive function. -/
theorem wolf_eq_105 (f : Matrix (Fin D) (Fin D) R → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mul : ∀ x y, f (x * y) ≤ f x * f y)
    (hf_add : ∀ x y, f (x + y) ≤ f x + f y) (hf_zero : f 0 = 0)
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (n : ℕ) :
    f ((Λ + N) ^ n) ≤ f (Λ ^ n) +
      (∑ k ∈ Finset.Icc 1 (min n (D - 1)),
        ((Nat.choose n k : ℝ) * (f N) ^ k * (f Λ) ^ (n - k))) := by
  have hsum : (Λ + N) ^ n = Λ ^ n + ∑ k ∈ Finset.Icc 1 (min n (D - 1)), wordSum Λ N n k := by
    rw [← sum_wordSum Λ N n (n + 1) n.lt_succ_self, ← wordSum_zero_right Λ N,
      ← Finset.sum_insert (by simp)]
    refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hk' ↦ ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hk hk'
      ext i j
      exact wordSum_apply_eq_zero hΛ_diag hN_sut n k i j (by omega)
  rw [hsum]
  refine (hf_add _ _).trans (add_le_add_right
    ((Finset.le_sum_of_subadditive f hf_zero.le hf_add _ _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_)) _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  exact wordSum_le f hf_nonneg hf_mul hf_add hf_zero n k

/-- **Wolf Eq. (8.105) for `RingSeminorm`**. -/
theorem wolf_eq_105_seminorm (ν : RingSeminorm (Matrix (Fin D) (Fin D) R))
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N) (n : ℕ) :
    ν ((Λ + N) ^ n) ≤ ν (Λ ^ n) +
      (∑ k ∈ Finset.Icc 1 (min n (D - 1)),
        ((Nat.choose n k : ℝ) * (ν N) ^ k * (ν Λ) ^ (n - k))) :=
  wolf_eq_105 ν (apply_nonneg ν) (fun x y => ν.mul_le' x y) (fun x y => ν.add_le' x y)
    (map_zero ν) hΛ_diag hN_sut n

variable {n : ℕ}

/-- **Wolf Eq. (8.103)** from a uniform bound on the binomial coefficients.

If \(\binom{n}{k}\le C\) for every \(1\le k\le D-1\), then the word expansion of Eq. (8.105)
collapses to the constant \((D-1)C\). The coarse constant \(n^{D-1}\) and the refined constant
\(\binom{n}{D-1}\) are the two instances used below.

**Scope restriction (natural exponent):** the exponent \(n-D+1\) is negative when \(n<D-1\),
so \(D-1\le n\) is assumed. See docs/paper-gaps/wolf_ch8_eq_8_103_negative_exponent.tex. -/
private lemma wolf_eq_103_of_choose_le (ν : RingSeminorm (Matrix (Fin D) (Fin D) R))
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hn_ge : D - 1 ≤ n) (hνΛ : ν Λ ≤ 1) (C : ℕ)
    (hC : ∀ k ∈ Finset.Icc 1 (D - 1), Nat.choose n k ≤ C) :
    ν ((Λ + N) ^ n) ≤ ν (Λ ^ n) +
      (((D-1 : ℕ) * C : ℕ) : ℝ) * (ν Λ) ^ (n - (D-1)) *
      max (ν N) ((ν N) ^ (D-1)) := by
  have hΛ0 : 0 ≤ ν Λ := apply_nonneg ν _
  have hN0 : 0 ≤ ν N := apply_nonneg ν _
  have h := wolf_eq_105_seminorm ν hΛ_diag hN_sut n
  rw [min_eq_right hn_ge] at h
  refine h.trans (add_le_add_right ((Finset.sum_le_card_nsmul _ _
    (C * max (ν N) (ν N ^ (D - 1)) * ν Λ ^ (n - (D - 1))) fun k hk ↦ ?_).trans_eq ?_) _)
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hpow : ν N ^ k ≤ max (ν N) (ν N ^ (D - 1)) := by
      rcases le_total (ν N) 1 with h1 | h1
      · exact ((pow_le_pow_of_le_one hN0 h1 hk1).trans_eq (pow_one _)).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ h1 hk2).trans (le_max_right _ _)
    have hC' : (n.choose k : ℝ) ≤ C := mod_cast hC k hk
    have := pow_le_pow_of_le_one hΛ0 hνΛ (Nat.sub_le_sub_left hk2 n)
    gcongr
  · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    ring

/-- **Wolf Eq. (8.103)** with coarse constant \((D-1)n^{D-1}\).

**Scope restriction (natural exponent):** Wolf prints the estimate for every natural \(n\),
but the source exponent \(n-D+1\) is negative when \(n<D-1\). This theorem assumes
\(D-1\le n\). See docs/paper-gaps/wolf_ch8_eq_8_103_negative_exponent.tex. -/
theorem wolf_eq_103 (ν : RingSeminorm (Matrix (Fin D) (Fin D) R))
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hn_ge : D - 1 ≤ n) (hνΛ : ν Λ ≤ 1) :
    ν ((Λ + N) ^ n) ≤ ν (Λ ^ n) +
      (((D-1 : ℕ) * n ^ (D-1 : ℕ) : ℕ) : ℝ) * (ν Λ) ^ (n - (D-1)) *
      max (ν N) ((ν N) ^ (D-1)) := by
  refine wolf_eq_103_of_choose_le ν hΛ_diag hN_sut hn_ge hνΛ (n ^ (D-1 : ℕ)) ?_
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right (by omega) hk2)

/-- **Wolf Eq. (8.103) with refined binomial-coefficient constant**.

Assumes \(2(D-1)\le n\), which implies \(D-1\le n/2\), monotonicity
of the binomial coefficient, and the tighter bound
\((D-1)\binom{n}{D-1}\) instead of \((D-1)n^{D-1}\). -/
theorem wolf_eq_103_refined (ν : RingSeminorm (Matrix (Fin D) (Fin D) R))
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hn_ge : 2 * (D - 1) ≤ n) (hνΛ : ν Λ ≤ 1) :
    ν ((Λ + N) ^ n) ≤ ν (Λ ^ n) +
      (((D-1 : ℕ) * Nat.choose n (D-1) : ℕ) : ℝ) * (ν Λ) ^ (n - (D-1)) *
      max (ν N) ((ν N) ^ (D-1)) := by
  -- the binomial coefficients increase up to the middle index
  refine wolf_eq_103_of_choose_le ν hΛ_diag hN_sut (by omega) hνΛ (Nat.choose n (D-1)) fun k hk ↦ ?_
  have hmono (m : ℕ) (hkm : k ≤ m) : m ≤ n / 2 → n.choose k ≤ n.choose m := by
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ m _ ih => exact fun hm ↦ (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hm)
  exact hmono _ (Finset.mem_Icc.mp hk).2 (by omega)

end WordExpansion

section WolfEq111SchurForm

open scoped Matrix.Norms.L2Operator

variable {D : ℕ} {Λ N : Matrix (Fin D) (Fin D) ℂ} {n : ℕ} {μ : ℝ}

/-- Powers are submultiplicative for the L2 operator norm on nonempty square
matrices, including the zeroth power. -/
lemma l2_opNorm_pow_le_pow [Nonempty (Fin D)]
    (A : Matrix (Fin D) (Fin D) ℂ) (m : ℕ) : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
  cases m with
  | zero =>
      rw [pow_zero, pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
  | succ m => exact norm_pow_le' A (Nat.succ_pos m)

/-- **Wolf Eq. (8.111), coarse Schur-form estimate.**

This is the matrix estimate obtained after a Schur decomposition.  The spectral
input is kept explicit: the diagonal part has operator norm `μ`.  The
channel-level theorem additionally has to
construct this decomposition for `T - T_ϕ`, where `T_ϕ = T T_φ` is Wolf's
phase-weighted peripheral map, and identify `μ` with the largest subperipheral
eigenvalue modulus.

As in `wolf_eq_103`, the natural exponent requires `D - 1 ≤ n`; see
`docs/paper-gaps/wolf_ch8_eq_8_103_negative_exponent.tex`. -/
theorem wolf_eq_111_schur_form
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hDpos : D ≠ 0) (hn_ge : D - 1 ≤ n) (hΛ_norm : ‖Λ‖ = μ)
    (hμ_le_one : μ ≤ 1) :
    ‖(Λ + N) ^ n‖ ≤ μ ^ n +
      (((D - 1 : ℕ) * n ^ (D - 1 : ℕ) : ℕ) : ℝ) * μ ^ (n - (D - 1)) *
        max ‖N‖ (‖N‖ ^ (D - 1)) := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hDpos)
  have h := wolf_eq_103
    (SeminormedRing.toRingSeminorm (Matrix (Fin D) (Fin D) ℂ))
    hΛ_diag hN_sut hn_ge (hΛ_norm.trans_le hμ_le_one)
  simp only [SeminormedRing.toRingSeminorm_apply, hΛ_norm] at h
  exact h.trans (by gcongr; simpa [hΛ_norm] using l2_opNorm_pow_le_pow Λ n)

/-- **Wolf Eq. (8.111), refined Schur-form estimate.**

Under `2 * (D - 1) ≤ n`, the coarse power factor in
`wolf_eq_111_schur_form` is replaced by the binomial coefficient printed in
Wolf's refined estimate. -/
theorem wolf_eq_111_schur_form_refined
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hDpos : D ≠ 0) (hn_ge : 2 * (D - 1) ≤ n) (hΛ_norm : ‖Λ‖ = μ)
    (hμ_le_one : μ ≤ 1) :
    ‖(Λ + N) ^ n‖ ≤ μ ^ n +
      (((D - 1 : ℕ) * Nat.choose n (D - 1) : ℕ) : ℝ) * μ ^ (n - (D - 1)) *
        max ‖N‖ (‖N‖ ^ (D - 1)) := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hDpos)
  have h := wolf_eq_103_refined
    (SeminormedRing.toRingSeminorm (Matrix (Fin D) (Fin D) ℂ))
    hΛ_diag hN_sut hn_ge (hΛ_norm.trans_le hμ_le_one)
  simp only [SeminormedRing.toRingSeminorm_apply, hΛ_norm] at h
  exact h.trans (by gcongr; simpa [hΛ_norm] using l2_opNorm_pow_le_pow Λ n)

end WolfEq111SchurForm

section WolfEq111SubperipheralModulus

open scoped Matrix.Norms.L2Operator

variable {D : ℕ} {Λ N : Matrix (Fin D) (Fin D) ℂ} {n : ℕ}

/-- **Wolf Eq. (8.111) with the shared subperipheral modulus.**

This specializes `wolf_eq_111_schur_form` to Wolf's source-shaped `μ` from
`Module.End.subperipheralModulus`.  The actual Schur data remain explicit:
the channel-level theorem must still construct `Λ` and `N` for
`T - T.peripheralWeightedProjection` and prove `‖Λ‖ = μ`.

The natural exponent is stated only in its valid range `D - 1 ≤ n`.
Source: Wolf (2012), Chapter 8, Equation (8.111), local source lines
1299--1316. -/
theorem wolf_eq_111_schur_form_subperipheralModulus
    (T : Module.End ℂ (Fin D → ℂ))
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hDpos : D ≠ 0) (hn_ge : D - 1 ≤ n)
    (hΛ_norm : ‖Λ‖ = T.subperipheralModulus) :
    ‖(Λ + N) ^ n‖ ≤ T.subperipheralModulus ^ n +
      (((D - 1 : ℕ) * n ^ (D - 1 : ℕ) : ℕ) : ℝ) *
        T.subperipheralModulus ^ (n - (D - 1)) *
          max ‖N‖ (‖N‖ ^ (D - 1)) := by
  exact wolf_eq_111_schur_form hΛ_diag hN_sut hDpos hn_ge hΛ_norm
    T.subperipheralModulus_le_one

/-- The refined Equation (8.111) constant with the same shared
subperipheral modulus and source hypothesis `2 * (D - 1) ≤ n`. -/
theorem wolf_eq_111_schur_form_subperipheralModulus_refined
    (T : Module.End ℂ (Fin D → ℂ))
    (hΛ_diag : IsDiag Λ) (hN_sut : IsStrictlyUpperTriangular N)
    (hDpos : D ≠ 0) (hn_ge : 2 * (D - 1) ≤ n)
    (hΛ_norm : ‖Λ‖ = T.subperipheralModulus) :
    ‖(Λ + N) ^ n‖ ≤ T.subperipheralModulus ^ n +
      (((D - 1 : ℕ) * Nat.choose n (D - 1) : ℕ) : ℝ) *
        T.subperipheralModulus ^ (n - (D - 1)) *
          max ‖N‖ (‖N‖ ^ (D - 1)) := by
  exact wolf_eq_111_schur_form_refined hΛ_diag hN_sut hDpos hn_ge hΛ_norm
    T.subperipheralModulus_le_one

end WolfEq111SubperipheralModulus

end Matrix
