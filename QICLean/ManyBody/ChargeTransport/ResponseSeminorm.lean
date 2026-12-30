/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.ProfileNorm
public import QICLean.ManyBody.ChargeTransport.ResponseGap

/-!
# From optimized profiles to charge responses

The fractional profile is the exact maximum for the sum of local
norms. The integral profile is realized by a Hamiltonian on every
support family. On a pair family it is the full optimum.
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

/-- The value function for local norms includes arbitrary site budgets. -/
theorem isGreatest_fractionalProfile (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) :
    IsGreatest (fieldResponses T b f k IsHermitian) (fractionalProfile T b k f) ∧
    IsGreatest (fieldResponses T b f k PosSemidef) (fractionalProfile T b k f / 2) := by
  obtain ⟨w, c, hw, hc, hu, hv⟩ := fractionalProfile_optima T hb hk f
  rw [hu]
  exact isGreatest_fieldResponses_of_eq hw hc hk (hu.symm.trans hv)

/-- Every globally conserving Hamiltonian is bounded by the optimum
for the sum of local norms, without imposing conservation term by term. -/
theorem hamiltonianResponse_le_fractional {r : ℝ} (hk : 0 < k)
    (h : r ∈ hamiltonianResponses T b f k IsHermitian) : r ≤ fractionalProfile T b k f := by
  obtain ⟨Φ, _, hc, hp, rfl⟩ := h
  exact (norm_hamiltonianResponse_le hc f hk).trans (hp.powerSum_le hk f)

theorem integralProfile_mem (T : ι → Finset V) (f : V → ℝ) (hk : 0 < k) :
    integralProfile T k f ∈ hamiltonianResponses T 1 f k IsHermitian := by
  simpa only [one_mul, integralProfile] using! matchingValue_mem_responses T zero_le_one f hk

theorem isGreatest_integralProfile (ht : ∀ i, (T i).card ≤ 2)
    (f : V → ℝ) (hk : 0 < k) :
    IsGreatest (hamiltonianResponses T 1 f k IsHermitian) (integralProfile T k f) ∧
    IsGreatest (hamiltonianResponses T 1 f k PosSemidef) (integralProfile T k f / 2) := by
  simpa only [one_mul, integralProfile] using! isGreatest_pair_response ht zero_le_one f hk

/-- Exact criterion on pair graphs, without existential quantification
over operators. -/
theorem hasResponseExcess_pair_iff (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) {g : ℝ} :
    HasResponseExcess T f k g ↔ 0 < integralProfile T k f ∧
      fractionalProfile T 1 k f = (1 + g) * integralProfile T k f := by
  have hi := (isGreatest_integralProfile ht f hk).1
  have hf := (isGreatest_fractionalProfile (b := 1) T (fun _ ↦ zero_le_one) f hk).1
  constructor
  · rintro ⟨M, hm, hx, hy⟩
    rw [hi.unique hx]
    exact ⟨hm, hf.unique hy⟩
  exact fun h ↦ ⟨_, h.1, hi, h.2 ▸ hf⟩

end ManyBody.Wire
