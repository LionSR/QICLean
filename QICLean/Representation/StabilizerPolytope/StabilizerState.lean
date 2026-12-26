/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PauliString
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card

/-!
# Pure stabilizer states of qubits

A unit vector on the qubits `V` is a stabilizer state if it is an eigenvector of `2 ^ |V|` Pauli
strings `X^a Z^b`. Equivalently, for every Pauli string it is an eigenvector or the expectation
value vanishes. The coefficients at the two constant basis vectors `0` and `1` of a stabilizer state
satisfy `|Re z| + |Im z| ≤ 1 / 2` with `z = ψ(1) conj ψ(0)`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StabilizerPolytope

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The expectation value of the Pauli string `X^a Z^b`. -/
noncomputable def pauliMean (ψ : (V → ZMod 2) → ℂ) (a b : V → ZMod 2) : ℂ :=
  star ψ ⬝ᵥ (pauliString a b *ᵥ ψ)

/-- A pure stabilizer state: a unit vector that is a joint eigenvector of `2 ^ |V|` Pauli
strings. -/
def IsStabilizerState (ψ : (V → ZMod 2) → ℂ) : Prop :=
  ∑ τ, ‖ψ τ‖ ^ 2 = 1 ∧
    {p : (V → ZMod 2) × (V → ZMod 2) | ∃ z : ℂ, pauliString p.1 p.2 *ᵥ ψ = z • ψ}.ncard =
      2 ^ Fintype.card V

theorem star_dotProduct_self (ψ : (V → ZMod 2) → ℂ) :
    star ψ ⬝ᵥ ψ = ((∑ τ, ‖ψ τ‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- The squares of the moduli of the expectation values of the Pauli strings add up to `2 ^ |V|`. -/
theorem sum_norm_pauliMean_sq {ψ : (V → ZMod 2) → ℂ} (h1 : ∑ τ, ‖ψ τ‖ ^ 2 = 1) :
    ∑ p : (V → ZMod 2) × (V → ZMod 2), ‖pauliMean ψ p.1 p.2‖ ^ 2 = 2 ^ Fintype.card V := by
  have h := sum_trace_mul_pauliString (vecMulVec ψ (star ψ))
  have h2 := congrArg (fun M ↦ star ψ ⬝ᵥ (M *ᵥ ψ)) h
  have ht (a b : V → ZMod 2) : ((pauliString a b)ᴴ * vecMulVec ψ (star ψ)).trace =
      star (pauliMean ψ a b) := by
    rw [mul_vecMulVec, trace_vecMulVec, pauliMean, star_dotProduct, star_star, star_mulVec,
      dotProduct_comm, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have hr : star ψ ⬝ᵥ (((2 : ℂ) ^ Fintype.card V • vecMulVec ψ (star ψ)) *ᵥ ψ) =
      2 ^ Fintype.card V := by
    rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, star_dotProduct_self, h1]
    simp
  have hl : star ψ ⬝ᵥ ((∑ a, ∑ b, ((pauliString a b)ᴴ * vecMulVec ψ (star ψ)).trace •
      pauliString a b) *ᵥ ψ) =
      ((∑ p : (V → ZMod 2) × (V → ZMod 2), ‖pauliMean ψ p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ht, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change star (pauliMean ψ a b) * pauliMean ψ a b = _
    rw [Complex.star_def, Complex.conj_mul']
  have h3 := hl.symm.trans (h2.trans hr)
  exact_mod_cast h3

theorem pauliString_mulVec (ψ : (V → ZMod 2) → ℂ) (a b σ : V → ZMod 2) :
    (pauliString a b *ᵥ ψ) σ = bitSign (b ⬝ᵥ (σ + a)) * ψ (σ + a) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (σ + a)]
  · rw [pauliString_apply, ite_eq_left]
    funext v
    simp [add_assoc, CharTwo.add_self_eq_zero]
  · intro τ _ hτ
    rw [pauliString_apply, ite_eq_right, zero_mul]
    rintro rfl
    refine hτ ?_
    funext v
    simp [add_assoc, CharTwo.add_self_eq_zero]
  · simp

theorem norm_bitSign (x : ZMod 2) : ‖bitSign x‖ = 1 := by
  unfold bitSign; split_ifs <;> simp

theorem pauliMean_of_eigen {ψ : (V → ZMod 2) → ℂ} (h1 : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {a b : V → ZMod 2}
    {z : ℂ} (hz : pauliString a b *ᵥ ψ = z • ψ) : pauliMean ψ a b = z ∧ ‖z‖ = 1 := by
  constructor
  · rw [pauliMean, hz, dotProduct_smul, star_dotProduct_self, h1]
    simp
  · have h2 : ∑ σ, ‖(pauliString a b *ᵥ ψ) σ‖ ^ 2 = 1 := by
      simp only [pauliString_mulVec, norm_mul, norm_bitSign, one_mul]
      exact (Equiv.sum_comp (Equiv.addRight a) fun σ ↦ ‖ψ σ‖ ^ 2).trans h1
    simp only [hz, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, h1,
      mul_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp h2

/-- A unit vector is a stabilizer state if and only if every Pauli string has it as an eigenvector
or has vanishing expectation value. -/
theorem isStabilizerState_iff {ψ : (V → ZMod 2) → ℂ} (h1 : ∑ τ, ‖ψ τ‖ ^ 2 = 1) :
    IsStabilizerState ψ ↔
      ∀ a b, (∃ z : ℂ, pauliString a b *ᵥ ψ = z • ψ) ∨ pauliMean ψ a b = 0 := by
  classical
  set S : Finset ((V → ZMod 2) × (V → ZMod 2)) :=
    univ.filter fun p ↦ ∃ z : ℂ, pauliString p.1 p.2 *ᵥ ψ = z • ψ
  have hS : {p : (V → ZMod 2) × (V → ZMod 2) |
      ∃ z : ℂ, pauliString p.1 p.2 *ᵥ ψ = z • ψ}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [S]
  have hsum := sum_norm_pauliMean_sq h1
  rw [← Finset.sum_filter_add_sum_filter_not univ
    fun p : (V → ZMod 2) × (V → ZMod 2) ↦ ∃ z : ℂ, pauliString p.1 p.2 *ᵥ ψ = z • ψ] at hsum
  have h2 : ∑ p ∈ S, ‖pauliMean ψ p.1 p.2‖ ^ 2 = (S.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨h3, h4⟩ := pauliMean_of_eigen h1 hz
    rw [h3, h4]
    simp
  rw [h2] at hsum
  rw [IsStabilizerState, hS]
  constructor
  · rintro ⟨-, h3⟩ a b
    rw [or_iff_not_imp_left]
    intro hab
    rw [h3] at hsum
    push_cast at hsum
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp
      (add_eq_left.mp hsum) (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
  · intro h
    refine ⟨h1, ?_⟩
    rw [Finset.sum_eq_zero fun p hp ↦ by
      rw [(h p.1 p.2).resolve_left (Finset.mem_filter.mp hp).2]; simp, add_zero] at hsum
    exact_mod_cast hsum

/-- The product of the coefficients at the two constant basis vectors is a mean over Pauli strings.
-/
theorem sum_pauliMean_one (ψ : (V → ZMod 2) → ℂ) :
    ∑ b, pauliMean ψ 1 b = 2 ^ Fintype.card V * (star (ψ 1) * ψ 0) := by
  simp only [pauliMean, dotProduct, Pi.star_apply, pauliString_mulVec]
  rw [Finset.sum_comm, Finset.sum_eq_single 1]
  · have h : (1 + 1 : V → ZMod 2) = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero 1
    have h' (b : V → ZMod 2) : ∑ v, b v * (1 + 1 : V → ZMod 2) v = 0 := by rw [h]; simp
    have h2 (b : V → ZMod 2) : star (ψ 1) * (bitSign (∑ v, b v * (1 + 1 : V → ZMod 2) v) *
        ψ (1 + 1)) = star (ψ 1) * ψ 0 := by rw [h', h, bitSign_zero, one_mul]
    rw [Finset.sum_congr rfl fun b _ ↦ h2 b]
    simp [ZMod.card]
  · intro σ _ hσ
    have h : σ + 1 ≠ 0 := fun h ↦ hσ (by
      have := congrArg (· + 1) h
      simpa [add_assoc, show (1 + 1 : V → ZMod 2) = 0 from
        funext fun _ ↦ CharTwo.add_self_eq_zero 1] using this)
    have h2 := sum_bitSign_dotProduct (σ + 1)
    rw [ite_eq_right h] at h2
    calc _ = star (ψ σ) * ψ (σ + 1) * ∑ b : V → ZMod 2, bitSign ((σ + 1) ⬝ᵥ b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [dotProduct_comm (σ + 1)]
          simp only [dotProduct]
          ring
      _ = 0 := by rw [h2, mul_zero]
  · simp

theorem star_pauliMean (ψ : (V → ZMod 2) → ℂ) (a b : V → ZMod 2) :
    star (pauliMean ψ a b) = bitSign (a ⬝ᵥ b) * pauliMean ψ a b := by
  have h : star (pauliMean ψ a b) = star ψ ⬝ᵥ ((pauliString a b)ᴴ *ᵥ ψ) := by
    rw [pauliMean, star_dotProduct, star_star, star_mulVec, dotProduct_mulVec]
  rw [h, conjTranspose_pauliString, smul_mulVec, dotProduct_smul, smul_eq_mul, pauliMean]

/-- **The coefficients of a stabilizer state at the two constant basis vectors.** -/
theorem IsStabilizerState.abs_re_add_abs_im_le [Nonempty V] {ψ : (V → ZMod 2) → ℂ}
    (h : IsStabilizerState ψ) :
    |(ψ 1 * star (ψ 0)).re| + |(ψ 1 * star (ψ 0)).im| ≤ 1 / 2 := by
  have h1 := h.1
  have hor := (isStabilizerState_iff h1).mp h
  have hle (b : V → ZMod 2) : ‖pauliMean ψ 1 b‖ ≤ 1 := by
    rcases hor 1 b with ⟨z, hz⟩ | hz
    · obtain ⟨h3, h4⟩ := pauliMean_of_eigen h1 hz
      rw [h3, h4]
    · rw [hz]; simp
  -- the strings with nonzero expectation value commute, so they have the same parity
  have hpar : ∃ x : ZMod 2, ∀ b, (1 : V → ZMod 2) ⬝ᵥ b ≠ x → pauliMean ψ 1 b = 0 := by
    by_cases hne : ∃ b, pauliMean ψ 1 b ≠ 0
    · obtain ⟨b₀, hb₀⟩ := hne
      refine ⟨1 ⬝ᵥ b₀, fun b hb ↦ ?_⟩
      by_contra hb1
      obtain ⟨z₀, hz₀⟩ := (hor 1 b₀).resolve_right hb₀
      obtain ⟨z, hz⟩ := (hor 1 b).resolve_right hb1
      have hn₀ := (pauliMean_of_eigen h1 hz₀).2
      have hn := (pauliMean_of_eigen h1 hz).2
      have hc := congrArg (· *ᵥ ψ) (pauliString_mul_comm 1 b 1 b₀)
      have hs : (1 : V → ZMod 2) ⬝ᵥ b₀ + b ⬝ᵥ 1 = 1 := by
        rw [dotProduct_comm b]
        generalize (1 : V → ZMod 2) ⬝ᵥ b₀ = x at hb ⊢
        generalize (1 : V → ZMod 2) ⬝ᵥ b = y at hb ⊢
        revert x y; decide
      simp only [hs, bitSign_one, smul_mulVec, ← mulVec_mulVec, hz, hz₀, mulVec_smul,
        smul_smul] at hc
      have h5 : (2 * (z₀ * z)) • ψ = 0 := by
        rw [two_mul, add_smul]
        nth_rewrite 1 [hc]
        rw [← add_smul]
        ring_nf
        simp
      rcases smul_eq_zero.mp h5 with h6 | h6
      · have := congrArg norm h6
        rw [norm_mul, norm_mul, hn, hn₀] at this
        norm_num at this
      · rw [h6] at h1; simp at h1
    · push Not at hne
      exact ⟨0, fun b _ ↦ hne b⟩
  obtain ⟨x, hx⟩ := hpar
  -- half of the strings have this parity
  have hcard : ∑ b : V → ZMod 2, (if (1 : V → ZMod 2) ⬝ᵥ b = x then (1 : ℝ) else 0) =
      2 ^ Fintype.card V / 2 := by
    have h2 := sum_bitSign_dotProduct (1 : V → ZMod 2)
    rw [ite_eq_right one_ne_zero] at h2
    have h3 (y : ZMod 2) : (if y = x then (1 : ℝ) else 0) =
        (1 + (bitSign x).re * (bitSign y).re) / 2 := by
      have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
      rcases hd x with rfl | rfl <;> rcases hd y with rfl | rfl <;> norm_num
    have h4 := congrArg Complex.re h2
    rw [Complex.re_sum, Complex.zero_re] at h4
    simp only [h3, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h4]
    simp [ZMod.card]
  have hsum := sum_pauliMean_one ψ
  set w := star (ψ 1) * ψ 0 with hw
  have hnorm : ‖w‖ ≤ 1 / 2 := by
    have h3 : ‖∑ b, pauliMean ψ 1 b‖ ≤ 2 ^ Fintype.card V / 2 := by
      rw [← hcard]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      split_ifs with hb
      · exact hle b
      · rw [hx b hb, norm_zero]
    rw [hsum, norm_mul, norm_pow, Complex.norm_ofNat] at h3
    have hpos : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
    have h4 : (2 : ℝ) ^ Fintype.card V * ‖w‖ ≤ 2 ^ Fintype.card V * (1 / 2) := by linarith
    exact le_of_mul_le_mul_left h4 hpos
  have hstar : star w = bitSign x * w := by
    have h3 := congrArg star hsum
    rw [star_sum] at h3
    have h4 (b : V → ZMod 2) : star (pauliMean ψ 1 b) = bitSign x * pauliMean ψ 1 b := by
      by_cases hb : (1 : V → ZMod 2) ⬝ᵥ b = x
      · rw [star_pauliMean, hb]
      · rw [hx b hb, star_zero, mul_zero]
    simp only [h4, ← Finset.mul_sum, hsum, star_mul', star_pow, star_ofNat] at h3
    have hpos : (2 : ℂ) ^ Fintype.card V ≠ 0 := by positivity
    refine mul_left_cancel₀ hpos ?_
    linear_combination -h3
  have hz : ψ 1 * star (ψ 0) = star w := by rw [hw, star_mul', star_star]
  rw [hz]
  have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
  rcases hd x with rfl | rfl
  · have him : w.im = 0 := by
      have := congrArg Complex.im hstar
      simp at this
      linarith
    have := Complex.abs_re_le_norm w
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, him, neg_zero, abs_zero,
      add_zero]
    linarith
  · have hre : w.re = 0 := by
      have := congrArg Complex.re hstar
      simp at this
      linarith
    have := Complex.abs_im_le_norm w
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hre, abs_zero, zero_add, abs_neg]
    linarith

end StabilizerPolytope
