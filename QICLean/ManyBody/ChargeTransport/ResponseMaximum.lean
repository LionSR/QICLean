/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseDomain

/-!
# A continuous, attained optimum for every finite support family

The feasible domain is fixed as the field varies. Joint continuity
of the iterated derivation therefore gives continuity of the optimum
without requiring uniqueness of an optimizer.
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
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

/-- Full Hermitian value at fixed field and capacities. -/
noncomputable def totalProfile (T : ι → Finset V) (b : V → ℝ) (k : ℕ) (f : V → ℝ) : ℝ :=
  sSup (hamiltonianResponses T b f k IsHermitian)

omit [DecidableEq V] in
theorem continuous_field : Continuous (field (V := V)) :=
  continuous_finsetSum univ fun x _ ↦ (continuous_apply x).smul continuous_const

/-- Joint continuity in the field and the list of terms. -/
theorem continuous_total_derivative (k : ℕ) :
    Continuous (fun p : (V → ℝ) × (ι → Op) ↦
      (commutatorCLM (field p.1) ^ k) (∑ i, p.2 i)) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    change Continuous fun p : (V → ℝ) × (ι → Op) ↦ ∑ i, p.2 i
    exact continuous_finsetSum univ fun i _ ↦ (continuous_apply i).comp continuous_snd
  | succ k ih =>
    simp only [commutatorCLM_pow_succ_apply]
    exact ((continuous_field.comp continuous_fst).mul ih).sub
      (ih.mul (continuous_field.comp continuous_fst))

theorem continuous_totalProfile (T : ι → Finset V) (b : V → ℝ) (hk : 0 < k) :
    Continuous (totalProfile T b k) := by
  unfold totalProfile
  simp only [hamiltonianResponses_eq_image T b _ hk]
  exact (isCompact_responseDomain T b).continuous_sSup
    (continuous_total_derivative (V := V) (ι := ι) k).norm

/-- Arbitrary support overlaps, including empty and repeated supports. -/
theorem isGreatest_totalProfile (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) :
    IsGreatest (hamiltonianResponses T b f k IsHermitian) (totalProfile T b k f) ∧
    IsGreatest (hamiltonianResponses T b f k PosSemidef) (totalProfile T b k f / 2) := by
  suffices h : IsGreatest (hamiltonianResponses T b f k IsHermitian) (totalProfile T b k f)
    from ⟨h, isGreatest_positive_response hk h⟩
  rw [totalProfile, hamiltonianResponses_eq_image T b f hk]
  have hc := (continuous_total_derivative (ι := ι) k).norm.comp
    ((continuous_const (y := f)).prodMk (continuous_id (X := ι → Op)))
  exact ((isCompact_responseDomain T b).image hc).isGreatest_sSup
    ((responseDomain_nonempty T hb).image _)

theorem totalProfile_nonneg (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) : 0 ≤ totalProfile T b k f := by
  obtain ⟨_, _, _, _, he⟩ := (isGreatest_totalProfile T hb f hk).1.1
  exact he ▸ norm_nonneg _

theorem totalProfile_le_fractional (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) : totalProfile T b k f ≤ fractionalProfile T b k f :=
  hamiltonianResponse_le_fractional hk (isGreatest_totalProfile T hb f hk).1.1

theorem integralProfile_le_total (T : ι → Finset V) (f : V → ℝ) (hk : 0 < k) :
    integralProfile T k f ≤ totalProfile T 1 k f :=
  (isGreatest_totalProfile (b := 1) T (fun _ ↦ zero_le_one) f hk).1.2
    (integralProfile_mem T f hk)

theorem totalProfile_pair (ht : ∀ i, (T i).card ≤ 2) (f : V → ℝ) (hk : 0 < k) :
    totalProfile T 1 k f = integralProfile T k f :=
  (isGreatest_totalProfile (b := 1) T (fun _ ↦ zero_le_one) f hk).1.unique
    (isGreatest_integralProfile ht f hk).1

end ManyBody.Wire
