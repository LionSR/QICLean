/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseMaximum

/-!
# All response magnitudes at a fixed field

The domain may have many extremizers. Scaling the interaction
from a single maximizer realizes the entire interval, for both
positivity conventions.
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

private theorem exists_scale {u v : ℝ} (h : u ∈ Set.Icc 0 v) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * v = u := by
  rcases (h.1.trans h.2).eq_or_lt with he | hv
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (zero_mul v).trans (le_antisymm h.1 (h.2.trans_eq he.symm))⟩
  exact ⟨u / v, ⟨div_nonneg h.1 hv.le, (div_le_one hv).mpr h.2⟩, div_mul_cancel₀ _ hv.ne'⟩

/-- The interval of full responses. Positivity halves the endpoint
without altering the interval property. -/
theorem hamiltonianResponses_interval (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) :
    hamiltonianResponses T b f k IsHermitian = Set.Icc 0 (totalProfile T b k f) ∧
    hamiltonianResponses T b f k PosSemidef = Set.Icc 0 (totalProfile T b k f / 2) := by
  suffices he : hamiltonianResponses T b f k IsHermitian = Set.Icc 0 (totalProfile T b k f) by
    refine ⟨he, ?_⟩
    ext r
    rw [positive_response_iff hk, he, Set.mem_Icc, Set.mem_Icc,
      mul_nonneg_iff_of_pos_left zero_lt_two, le_div_iff₀' zero_lt_two]
  have h := (isGreatest_totalProfile T hb f hk).1
  ext r
  constructor
  · intro hr
    refine ⟨?_, h.2 hr⟩
    obtain ⟨_, _, _, _, rfl⟩ := hr
    exact norm_nonneg _
  intro hr
  obtain ⟨t, ht, rfl⟩ := exists_scale hr
  obtain ⟨Φ, hh, hc, hw, he⟩ := h.1
  let Ψ : Interaction Spins T := ⟨fun i ↦ (t : ℂ) • Φ.term i,
    fun i ↦ SMulMemClass.smul_mem _ (Φ.mem i)⟩
  have hh' : Ψ.hamiltonian = (t : ℂ) • Φ.hamiltonian := Finset.smul_sum.symm
  refine ⟨Ψ, fun i ↦ (hh i).smul (Complex.conj_ofReal t),
    by rw [hh']; exact hc.smul_left _, ⟨fun _ ↦ norm_nonneg _, ?_⟩, ?_⟩
  · intro x
    refine (sum_le_sum fun i _ ↦ ?_).trans (hw.2 x)
    change ‖(t : ℂ) • Φ.term i‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [hh', map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1, he]

private theorem scaled_fractional (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) {r : ℝ} (hr : r ∈ Set.Icc 0 (fractionalProfile T b k f)) :
    r ∈ fieldResponses T b f k IsHermitian ∧ r / 2 ∈ fieldResponses T b f k PosSemidef := by
  obtain ⟨t, ht, rfl⟩ := exists_scale hr
  obtain ⟨w, _, hw, _, he, _⟩ := fractionalProfile_optima T hb hk f
  have hv : Packing T b (fun i ↦ t * w i) := by
    refine ⟨fun i ↦ mul_nonneg ht.1 (hw.1 i), fun x ↦ ?_⟩
    exact (sum_le_sum fun _ _ ↦ mul_le_of_le_one_left (hw.1 _) ht.2).trans (hw.2 x)
  rw [he, powerSum, Finset.mul_sum]
  simpa only [mul_assoc] using fieldResponses_of_packing hv f hk

/-- The corresponding intervals for sums of term norms. -/
theorem fieldResponses_interval (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) :
    fieldResponses T b f k IsHermitian = Set.Icc 0 (fractionalProfile T b k f) ∧
    fieldResponses T b f k PosSemidef = Set.Icc 0 (fractionalProfile T b k f / 2) := by
  obtain ⟨h₁, h₂⟩ := isGreatest_fractionalProfile T hb f hk
  constructor
  · ext r
    refine ⟨fun hr ↦ ⟨?_, h₁.2 hr⟩, fun hr ↦ (scaled_fractional T hb f hk hr).1⟩
    obtain ⟨_, _, _, _, rfl⟩ := hr
    exact sum_nonneg fun _ _ ↦ norm_nonneg _
  ext r
  refine ⟨fun hr ↦ ⟨?_, h₂.2 hr⟩, fun hr ↦ ?_⟩
  · obtain ⟨_, _, _, _, rfl⟩ := hr
    exact sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu := (scaled_fractional T hb f hk
    ⟨mul_nonneg zero_le_two hr.1, (le_div_iff₀' zero_lt_two).mp hr.2⟩).2
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at hu

end ManyBody.Wire
