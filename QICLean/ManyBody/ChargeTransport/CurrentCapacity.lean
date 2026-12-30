/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.OptimalProfile
public import QICLean.ManyBody.Sites.Lattice.CutProfile
public import QICLean.ManyBody.Sites.Lattice.CutCapacity
public import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.ChargeTransport.AreaLaw

/-!
# The extremal current carried by a given support family

The first cut capacity, allowing nonuniform budgets and empty supports,
is the exact optimal sum of outgoing current norms. It also bounds the
norm of the total current when just the Hamiltonian conserves charge.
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

theorem field_cutProfile (Γ : Finset V) :
    field (cutProfile Γ) = regionCharge occupation Γ := field_indicator Γ

omit [Fintype ι] in
/-- Termwise current and field derivation agree in norm. -/
theorem norm_chargeCurrent_eq (Φ : Interaction Spins T) (Γ : Finset V) (i : ι) :
    ‖chargeCurrent Φ (regionCharge occupation) Γ i‖ =
      ‖(commutatorCLM (field (cutProfile Γ)) ^ 1) (Φ.term i)‖ := by
  rw [pow_one, commutatorCLM_apply, chargeCurrent, field_cutProfile,
    norm_smul, norm_neg, Complex.norm_I, one_mul, norm_sub_rev]

/-- **Exact extremal current**, with arbitrary nonnegative budgets.
The response is the sum of the norms of the individual currents. -/
theorem isGreatest_cut_responses (T : ι → Finset V) (Γ : Finset V) (hb : ∀ x, 0 ≤ b x) :
    IsGreatest (fieldResponses T b (cutProfile Γ) 1 IsHermitian) (cutCapacity T Γ b) ∧
    IsGreatest (fieldResponses T b (cutProfile Γ) 1 PosSemidef) (cutCapacity T Γ b / 2) := by
  obtain ⟨w, c, hw, hc, he, he'⟩ := exists_cutCapacity T Γ hb
  rw [← sum_medianCost_cutProfile T Γ w one_pos] at he
  rw [← he]
  exact isGreatest_fieldResponses_of_eq hw (by
    simpa only [medianCost_cutProfile, pow_one] using hc) one_pos (he.trans he'.symm)

/-- Current of a globally symmetric Hamiltonian. The actual terms
need not commute with the total charge. -/
theorem norm_cut_commutator_le
    {Φ : Interaction Spins T} (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (z : ι → ℂ) (hw : Packing T b (fun i ↦ ‖Φ.term i - z i • 1‖)) (Γ : Finset V) :
    let Q := regionCharge occupation Γ
    ‖Q * Φ.hamiltonian - Φ.hamiltonian * Q‖ ≤ cutCapacity T Γ b := by
  intro Q
  rw [norm_sub_rev]
  have h := (onSite.observable.regionCharge_commutator_bounds hc
    (m := (2 : ℝ)⁻¹) (c := fun _ ↦ (2 : ℂ)⁻¹) norm_centered_occupation Γ z).1
  rw [mul_inv_cancel₀ two_ne_zero, one_mul] at h
  exact h.trans (cutMoment_le_cutCapacity Γ hw)

end ManyBody.Wire
