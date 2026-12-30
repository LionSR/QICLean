/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ExchangePowers
import QICLean.Analysis.Exponential.ExpConjugation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Optimal positive and Hermitian exchange terms

For positive terms each nonconstant derivative costs exactly half
the best uniform bound for Hermitian terms of the same norm. The
saving is independent of the order of the derivative.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}

/-- For a positive term use its spectral midpoint, at any positive order. -/
theorem norm_field_commutator_pow_le_of_pos
    (hA : A ∈ supportedOperators Spins S)
    (hc : Commute A (regionCharge occupation Finset.univ))
    (ha : A.PosSemidef) (f : V → ℝ) {k : ℕ} (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) A‖ ≤ ‖A‖ / 2 * S.medianCost f ^ k := by
  have h := norm_sub_half_norm_le A ha.nonneg
  rw [← Complex.coe_smul] at h
  rw [← commutatorCLM_pow_sub A ((Commute.one_right _).smul_right
    ((‖A‖ / 2 : ℝ) : ℂ)) hk, mul_comm]
  exact (norm_field_commutator_pow_le
    (sub_mem hA (SMulMemClass.smul_mem _ (one_mem _))) (hc.sub_left
      ((Commute.one_left _).smul_left _)) f k).trans
    (mul_le_mul_of_nonneg_left h (pow_nonneg (medianCost_nonneg _ _) _))

/-- A weighted exchange realizes every derivative of a given profile. -/
theorem exists_hermitian_exchange
    {w : ℝ} (hw : 0 ≤ w) (S : Finset V) (f : V → ℝ) :
    ∃ A : Op, A ∈ supportedOperators Spins S ∧ ‖A‖ ≤ w ∧ A.IsHermitian ∧
      Commute A (regionCharge occupation Finset.univ) ∧
      ∀ u : ℝ → ℝ, Monotone u → ∀ k : ℕ, 0 < k →
        ‖(commutatorCLM (field (u ∘ f)) ^ k) A‖ =
          w * S.medianCost (u ∘ f) ^ k := by
  obtain ⟨U, hU, hu, hh, hc, he⟩ := exists_optimal_exchange S f
  refine ⟨w • U, ?_, ?_, hh.smul (star_trivial w), hc.smul_left w, ?_⟩
  · rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ hU
  · rw [norm_smul, Real.norm_of_nonneg hw, CStarRing.norm_of_mem_unitary hu, mul_one]
  intro u hu' k _
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw,
    he u hu' k]

/-- A positive exchange, the scaled antisymmetric projection of
the reversal, attains exactly half the Hermitian optimum. -/
theorem exists_positive_exchange
    {w : ℝ} (hw : 0 ≤ w) (S : Finset V) (f : V → ℝ) :
    ∃ A : Op, A ∈ supportedOperators Spins S ∧ ‖A‖ ≤ w ∧ A.PosSemidef ∧
      Commute A (regionCharge occupation Finset.univ) ∧
      ∀ u : ℝ → ℝ, Monotone u → ∀ k : ℕ, 0 < k →
        ‖(commutatorCLM (field (u ∘ f)) ^ k) A‖ =
          w / 2 * S.medianCost (u ∘ f) ^ k := by
  obtain ⟨U, hU, hu, hh, hc, he⟩ := exists_optimal_exchange S f
  have hn := CStarRing.norm_of_mem_unitary hu
  have h₀ := IsSelfAdjoint.le_algebraMap_norm_self U hh.isSelfAdjoint
  rw [hn, map_one, Matrix.le_iff] at h₀
  have ht : 0 ≤ w / 2 := by positivity
  refine ⟨(w / 2) • (1 - U), ?_, ?_, h₀.smul ht,
    ((Commute.one_left _).sub_left hc).smul_left _, ?_⟩
  · rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (sub_mem (one_mem _) hU)
  · rw [norm_smul, Real.norm_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht).trans ?_
    rw [hn, norm_one]
    linarith
  intro u hu' k hk
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
    ← neg_sub, map_neg, norm_neg, commutatorCLM_pow_sub _ (Commute.one_right _) hk,
    he u hu' k]

end ManyBody.Wire
