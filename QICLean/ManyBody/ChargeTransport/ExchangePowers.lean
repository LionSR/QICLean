/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ModePowers
public import QICLean.ManyBody.ChargeTransport.Wire.Increment

/-!
# Reversal exchanges saturate all orders

For qubit occupation numbers on a fixed support the exact norm of
the field derivation on the conserving algebra is the median cost.
A single Hermitian unitary attains every power for the given profile
and every monotone transformation of it.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}

omit [DecidableEq V] in
theorem field_eq_chargeMode (f : V → ℝ) :
    field f = chargeMode occupation (fun x ↦ f x) := by
  simp only [chargeMode, field, Complex.coe_smul]

omit [DecidableEq V] in
theorem isHermitian_field (f : V → ℝ) : (field f).IsHermitian := by
  classical
  rw [field_eq_chargeMode, IsHermitian, onSite.observable.conjTranspose_chargeMode]
  congr 1
  ext x
  simp

theorem commute_field (f g : V → ℝ) : Commute (field f) (field g) := by
  rw [field_eq_chargeMode, field_eq_chargeMode]
  exact onSite.observable.commute_chargeMode _ _

theorem norm_centered_occupation (x : V) :
    ‖occupation x - (2 : ℂ)⁻¹ • 1‖ ≤ (2 : ℝ)⁻¹ := by
  have he : occupation x - (2 : ℂ)⁻¹ • 1 =
      diagonal (fun σ ↦ if σ x then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) := by
    ext σ τ
    by_cases h : σ = τ
    · subst τ
      simp [occupation, smul_eq_mul]
      split <;> norm_num
    · simp [occupation, diagonal_apply_ne _ h, one_apply_ne h]
  rw [he, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)).mpr fun σ ↦ ?_
  split <;> simp

/-- The coefficient for occupation numbers is exactly one after centering. -/
theorem norm_field_commutator_pow_le
    (hA : A ∈ supportedOperators Spins S)
    (hc : Commute A (regionCharge occupation Finset.univ))
    (f : V → ℝ) (k : ℕ) :
    ‖(commutatorCLM (field f) ^ k) A‖ ≤ S.medianCost f ^ k * ‖A‖ := by
  by_cases hk : k = 0
  · simp [hk]
  rw [field_eq_chargeMode]
  simpa using onSite.observable.norm_commutator_pow_le_median
    (m := (2 : ℝ)⁻¹) (c := fun _ ↦ (2 : ℂ)⁻¹) hA hc norm_centered_occupation
    f 0 (Nat.pos_of_ne_zero hk)

/-- The field change under any permutation multiplies at each step. -/
theorem norm_field_commutator_pow_perm (f : V → ℝ) (π : Perm V) (k : ℕ) :
    ‖(commutatorCLM (field f) ^ k) (sitePermOp π)‖ =
      ((∑ x, |f (π x) - f x|) / 2) ^ k := by
  let U : Op := sitePermOp π
  have hU : U ∈ unitary Op := sitePermOp_mem_unitary _
  rw [← norm_permutation_transport, conjugate_field]
  refine norm_commutatorCLM_pow_of_unitary hU ?_
    ((commute_field _ _).sub_left (Commute.refl _))
    ((isHermitian_field _).sub (isHermitian_field _)) k
  rw [add_sub_cancel, ← conjugate_field]
  change field f * U = U * (Uᴴ * field f * U)
  rw [← mul_assoc, ← mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU,
    one_mul]

theorem norm_field_commutator_pow_reversal (h : IsMedianReversal S f m π) (k : ℕ) :
    ‖(commutatorCLM (field f) ^ k) (sitePermOp π)‖ = S.medianCost f ^ k := by
  rw [norm_field_commutator_pow_perm, h.total_displacement, mul_div_cancel_left₀ _ two_ne_zero]

/-- **Simultaneous attainment** on all thresholds, and all orders,
by one local reflection. -/
theorem exists_optimal_exchange (S : Finset V) (f : V → ℝ) :
    ∃ A : Op, A ∈ supportedOperators Spins S ∧ A ∈ unitary Op ∧ A.IsHermitian ∧
      Commute A (regionCharge occupation Finset.univ) ∧
      ∀ u : ℝ → ℝ, Monotone u → ∀ k : ℕ,
        ‖(commutatorCLM (field (u ∘ f)) ^ k) A‖ = S.medianCost (u ∘ f) ^ k := by
  obtain ⟨m, π, h⟩ := S.exists_medianReversal f
  exact ⟨sitePermOp π, sitePermOp_mem_supportedOperators h.fix, sitePermOp_mem_unitary _,
    by rw [IsHermitian, conjTranspose_sitePermOp, h.inv_eq], commute_total π,
    fun _ hu ↦ norm_field_commutator_pow_reversal (h.map hu)⟩

/-- The extremum over all local conserving contractions. -/
theorem isGreatest_field_commutator_pow (S : Finset V) (f : V → ℝ) (k : ℕ) :
    IsGreatest {r | ∃ A : Op, A ∈ supportedOperators Spins S ∧
      Commute A (regionCharge occupation Finset.univ) ∧ ‖A‖ ≤ 1 ∧
      ‖(commutatorCLM (field f) ^ k) A‖ = r} (S.medianCost f ^ k) := by
  obtain ⟨A, hA, hU, _, hc, he⟩ := exists_optimal_exchange S f
  refine ⟨⟨A, hA, hc, CStarRing.norm_le_one_of_mem_unitary hU, he id monotone_id k⟩, ?_⟩
  rintro _ ⟨B, hb, hc', hn, rfl⟩
  exact (norm_field_commutator_pow_le hb hc' _ _).trans
    (mul_le_of_le_one_right (pow_nonneg (medianCost_nonneg _ _) _) hn)

end ManyBody.Wire
