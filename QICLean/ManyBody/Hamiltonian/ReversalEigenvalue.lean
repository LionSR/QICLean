/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.DisjointEigenvalue

/-!
# Aligned eigenvalues under a reversal

If a local involution reverses a Hermitian operator, every positive
power followed by the involution has an extreme eigenvalue with a
fixed phase. The phase depends only on the exponent, so disjoint
terms add without any loss from cancellation.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D S : Finset V} {A B P U : Matrix (Config X) (Config X) ℂ} {z : ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable [∀ v, Nonempty (X v)]

private theorem exists_extremal_value (ha : A.IsHermitian) :
    ∃ i, |ha.eigenvalues i| = ‖A‖ := by
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j ↦ |ha.eigenvalues j|) univ_nonempty
  refine ⟨i, ?_⟩
  conv_rhs => rw [ha.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_)
  · simpa only [Function.comp_apply, RCLike.norm_ofReal] using
      norm_le_pi_norm ((RCLike.ofReal (K := ℂ)) ∘ ha.eigenvalues) i
  simpa only [Function.comp_apply, RCLike.norm_ofReal] using hi j (mem_univ j)

/-- A locally supported witness to the upper spectral endpoint in the
presence of a reversing involution. No unitarity of `U` is needed. -/
theorem exists_supported_reversal_cutoff
    (hs : A ∈ supportedOperators X S) (hu : U ∈ supportedOperators X S)
    (ha : A.IsHermitian) (hU : U * U = 1) (h : A * U = -(U * A)) (hn : A ≠ 0) :
    ∃ P ∈ supportedOperators X S, trace P ≠ 0 ∧ trace (U * P) = 0 ∧
      A * P = (‖A‖ : ℂ) • P := by
  obtain ⟨i, hi⟩ := exists_extremal_value ha
  obtain ⟨P, hp, hh, ht, he⟩ := exists_supported_eigen_cutoff ha hs _ ⟨i, rfl⟩
  rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at he
  have he' : P * A = (ha.eigenvalues i : ℂ) • P := by
    simpa only [conjTranspose_mul, conjTranspose_smul, hh.eq, ha.eq, Complex.star_def,
      Complex.conj_ofReal] using congrArg conjTranspose he
  have hb : A * (U * P) = -((ha.eigenvalues i : ℂ) • (U * P)) := by
    rw [← mul_assoc, h, neg_mul, mul_assoc, he, mul_smul_comm]
  have ht' : trace (U * P) = 0 := by
    have hn' : (ha.eigenvalues i : ℂ) ≠ 0 := by
      exact_mod_cast (abs_pos.mp ((norm_pos_iff.mpr hn).trans_eq hi.symm))
    have hr : trace (A * (U * P)) = trace (U * P * A) := trace_mul_comm _ _
    rw [hb, trace_neg, trace_smul, mul_assoc, he', mul_smul_comm, trace_smul,
      smul_eq_mul] at hr
    exact (mul_eq_zero.mp (neg_eq_self.mp hr)).resolve_left hn'
  rw [← hi]
  rcases le_total 0 (ha.eigenvalues i) with hi' | hi'
  · exact ⟨P, hp, ht, ht', by rw [abs_of_nonneg hi', he]⟩
  refine ⟨U * P * U, mul_mem (mul_mem hu hp) hu, ?_, ?_, ?_⟩
  · rwa [trace_mul_cycle, hU, one_mul]
  · rw [← mul_assoc, ← mul_assoc, hU, one_mul, trace_mul_comm, ht']
  rw [← mul_assoc, hb, neg_mul, smul_mul_assoc, abs_of_nonpos hi', Complex.ofReal_neg, neg_smul]

omit [∀ v, Nonempty (X v)] in
private theorem power_on_columns (h : A * P = z • P) (k : ℕ) :
    A ^ k * P = z ^ k • P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ, mul_assoc, ih, mul_smul_comm, h, smul_smul]

/-- The phase `i^k` works on every support with a reversing involution. -/
theorem hasLocalEigenvalue_reversal
    (hs : A ∈ supportedOperators X S) (hu : U ∈ supportedOperators X S)
    (ha : A.IsHermitian) (hU : U * U = 1) (h : A * U = -(U * A)) {k : ℕ} (hk : 0 < k) :
    HasLocalEigenvalue S (U * A ^ k) (Complex.I ^ k * (‖A‖ : ℂ) ^ k) := by
  by_cases hn : A = 0
  · rw [hn, norm_zero, Complex.ofReal_zero, zero_pow hk.ne', zero_pow hk.ne', mul_zero, mul_zero]
    exact .zero _
  obtain ⟨P, hp, ht, ht', he⟩ := exists_supported_reversal_cutoff hs hu ha hU h hn
  have he' : A * (U * P) = -(‖A‖ : ℂ) • (U * P) := by
    rw [← mul_assoc, h, neg_mul, mul_assoc, he, mul_smul_comm, neg_smul]
  refine ⟨P + (-Complex.I) ^ k • (U * P),
    add_mem hp (SMulMemClass.smul_mem _ (mul_mem hu hp)), ?_, ?_⟩
  · rwa [trace_add, trace_smul, ht', smul_zero, add_zero]
  have hi : Complex.I ^ k * (‖A‖ : ℂ) ^ k * (-Complex.I) ^ k = (‖A‖ : ℂ) ^ k := by
    rw [← mul_pow, ← mul_pow, mul_right_comm, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [mul_add, mul_smul_comm, mul_assoc, power_on_columns he, mul_assoc,
    power_on_columns he', mul_smul_comm, mul_smul_comm, ← mul_assoc U U, hU, one_mul,
    smul_add, smul_smul, smul_smul, hi, ← mul_pow, neg_mul_neg, mul_pow, add_comm]

end ManyBody
