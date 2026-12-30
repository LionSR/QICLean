/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseMaximum
public import QICLean.ManyBody.ChargeTransport.MixedResponse

/-!
# Two-field stability of the exact full response

The maximizing interaction can change with the field. Use a maximizer
at one endpoint as a competitor at the other. The bound survives
this change with coefficient one.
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

/-- A single globally conserving interaction obeys the two-endpoint
bound before taking either norm separately. -/
theorem norm_response_sub_le
    (h : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hb : ∀ x, 0 ≤ b x) (hw : Packing T b (fun i ↦ ‖Φ.term i‖))
    (hk : 0 < k) (f g : V → ℝ) :
    let a := (fractionalProfile_optimal T hb hk).root
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian -
      (commutatorCLM (field g) ^ k) Φ.hamiltonian‖ ≤
        a (f - g) * ∑ j ∈ range k, a f ^ j * a g ^ (k - 1 - j) := by
  have hu := onSite.observable.norm_derivative_sub_le_fractional h
    (m := (2 : ℝ)⁻¹) (c := fun _ ↦ (2 : ℂ)⁻¹) norm_centered_occupation (by positivity)
    hk hb (z := 0) (by simpa only [Pi.zero_apply, zero_smul, sub_zero]) f g
  rw [field_eq_chargeMode, field_eq_chargeMode]
  simpa only [mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow, one_mul] using hu

/-- Allow independent maximizing interactions at the two endpoints. -/
theorem totalProfile_stability (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (hk : 0 < k) (f g : V → ℝ) :
    let a := (fractionalProfile_optimal T hb hk).root
    |totalProfile T b k f - totalProfile T b k g| ≤
      a (f - g) * ∑ j ∈ range k, a f ^ j * a g ^ (k - 1 - j) := by
  intro a
  have hf := (isGreatest_totalProfile T hb f hk).1
  have hg := (isGreatest_totalProfile T hb g hk).1
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨Φ, hh, hc, hw, he⟩ := hf.1
    rw [← he]
    exact (sub_le_sub_left (hg.2 ⟨Φ, hh, hc, hw, rfl⟩) _).trans
      ((norm_sub_norm_le _ _).trans (norm_response_sub_le hc hb hw hk f g))
  obtain ⟨Φ, hh, hc, hw, he⟩ := hg.1
  rw [← he]
  refine (sub_le_sub_left (hf.2 ⟨Φ, hh, hc, hw, rfl⟩) _).trans
    ((norm_sub_norm_le _ _).trans ?_)
  rw [norm_sub_rev]
  exact norm_response_sub_le hc hb hw hk f g

/-- No change of field by separate constants on the supports
can affect the optimum, including for many-site terms. -/
theorem totalProfile_congr (hb : ∀ x, 0 ≤ b x) (hk : 0 < k) {g : V → ℝ}
    (hu : ∀ i, (T i).medianCost (f - g) = 0) :
    totalProfile T b k f = totalProfile T b k g := by
  have hp := fractionalProfile_optimal T hb hk
  have hz := (hp.root_zero_iff (f - g)).mpr (hp.zero_of_constant hu)
  have hh := totalProfile_stability T hb hk f g
  dsimp only at hh
  rw [hz, zero_mul] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

end ManyBody.Wire
