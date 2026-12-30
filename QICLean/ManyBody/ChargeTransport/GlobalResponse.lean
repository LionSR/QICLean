/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.OptimalProfile
import QICLean.Analysis.Exponential.ExpConjugation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Response of the full Hamiltonian

A global conservation law suffices for the upper bound. Shifting each
term by a scalar and rescaling preserves the conservation law and
gives an exact relation between positive and Hermitian response sets.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}

/-- Norms of the derivative of the full interaction Hamiltonian.
Only its sum is required to commute with total occupation. -/
def hamiltonianResponses
    (T : ι → Finset V) (b : V → ℝ) (f : V → ℝ) (k : ℕ) (P : Op → Prop) : Set ℝ :=
  {r | ∃ Φ : Interaction Spins T, (∀ i, P (Φ.term i)) ∧
    Commute Φ.hamiltonian (regionCharge occupation Finset.univ) ∧
    Packing T b (fun i ↦ ‖Φ.term i‖) ∧
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ = r}

variable {Φ : Interaction (fun _ : V ↦ Bool) T} {r : ℝ}

/-- Global response at any positive order under sole conservation
by the full Hamiltonian. -/
theorem norm_hamiltonianResponse_le
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (f : V → ℝ) (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      ∑ i, ‖Φ.term i‖ * (T i).medianCost f ^ k := by
  have h := onSite.observable.norm_hamiltonian_commutator_pow_le_median hc
    (m := (2 : ℝ)⁻¹) (c := fun _ ↦ (2 : ℂ)⁻¹)
    norm_centered_occupation f (fun _ ↦ 0) hk
  rw [field_eq_chargeMode]
  refine h.trans_eq (sum_congr rfl fun i _ ↦ ?_)
  simp only [zero_smul, sub_zero, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
  exact mul_comm _ _

/-- Site prices apply to the total derivative at the same cost. -/
theorem hamiltonianResponses_le_of_cover
    (hc : Cover T (fun i ↦ (T i).medianCost f ^ k) c) (hk : 0 < k)
    (h : r ∈ hamiltonianResponses T b f k IsHermitian) :
    r ≤ ∑ x, b x * c x := by
  obtain ⟨Φ, _, hq, hp, rfl⟩ := h
  exact (norm_hamiltonianResponse_le hq f hk).trans (hp.le hc)

private theorem affine_image {P R : Op → Prop} (t : ℝ) (s : Op → ℝ) (hk : 0 < k)
    (hp : ∀ A, P A → R ((t : ℂ) • (A - (s A : ℂ) • 1)))
    (hn : ∀ A, P A → ‖(t : ℂ) • (A - (s A : ℂ) • 1)‖ ≤ ‖A‖)
    (h : r ∈ hamiltonianResponses T b f k P) :
    |t| * r ∈ hamiltonianResponses T b f k R := by
  obtain ⟨Φ, hP, hq, hw, rfl⟩ := h
  let Ψ : Interaction Spins T :=
    ⟨fun i ↦ (t : ℂ) • (Φ.term i - (s (Φ.term i) : ℂ) • 1),
      fun i ↦ SMulMemClass.smul_mem _ (sub_mem (Φ.mem i) (SMulMemClass.smul_mem _ (one_mem _)))⟩
  let z := ∑ i, (s (Φ.term i) : ℂ)
  have he : Ψ.hamiltonian = (t : ℂ) • (Φ.hamiltonian - z • 1) := by
    simp only [Ψ, LocalInteraction.hamiltonian, z, Finset.sum_smul, Finset.smul_sum,
      smul_sub, sum_sub_distrib]
  refine ⟨Ψ, fun i ↦ hp _ (hP i), ?_, ⟨fun _ ↦ norm_nonneg _,
    fun x ↦ (sum_le_sum fun i _ ↦ hn _ (hP i)).trans (hw.2 x)⟩, ?_⟩
  · rw [he]
    exact (hq.sub_left ((Commute.one_left _).smul_left _)).smul_left _
  rw [he, map_smul, commutatorCLM_pow_sub _ ((Commute.one_right _).smul_right _) hk,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- The two response sets differ by a factor of two, including in the
presence of cancellations. No assumption on overlap or arity is required. -/
theorem positive_response_iff (hk : 0 < k) :
    r ∈ hamiltonianResponses T b f k PosSemidef ↔
      2 * r ∈ hamiltonianResponses T b f k IsHermitian := by
  constructor
  · intro h
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2)]
    refine affine_image 2 (fun A ↦ ‖A‖ / 2) hk ?_ ?_ h
    · intro A hA
      exact (hA.isHermitian.sub (isHermitian_one.smul (Complex.conj_ofReal _))).smul
        (Complex.conj_ofReal _)
    intro A hA
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg zero_le_two, Complex.coe_smul]
    exact (mul_le_mul_of_nonneg_left (norm_sub_half_norm_le A hA.nonneg) zero_le_two).trans_eq
      (by ring)
  intro h
  have ht : |-(2 : ℝ)⁻¹| * (2 * r) = r := by rw [abs_neg, abs_of_pos (by positivity)]; ring
  rw [← ht]
  refine affine_image (-2⁻¹) norm hk ?_ ?_ h
  · intro A hA
    have h₀ := IsSelfAdjoint.le_algebraMap_norm_self A hA.isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h₀
    rw [Complex.coe_smul, Complex.coe_smul, neg_smul, ← smul_neg, neg_sub]
    exact h₀.smul (by positivity)
  intro A _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_one]
  linarith

theorem isGreatest_positive_response (hk : 0 < k)
    (h : IsGreatest (hamiltonianResponses T b f k IsHermitian) r) :
    IsGreatest (hamiltonianResponses T b f k PosSemidef) (r / 2) := by
  refine ⟨(positive_response_iff hk).mpr (by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact h.1),
    fun _ hr ↦ (le_div_iff₀' zero_lt_two).mpr (h.2 ((positive_response_iff hk).mp hr))⟩

end ManyBody.Wire
