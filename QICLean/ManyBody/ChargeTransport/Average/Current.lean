/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.CurrentIncidence
import Mathlib.Tactic.Ring

/-!
# Transport of a regional current after a diameter cutoff

First discard the omitted terms of the measured current. Then
use the incidence of the remaining current to perturb the
evolution, paying only for one row of the propagation kernel.
-/

public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] {ι : Type*} {T : ι → Finset V} {i : ι}
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {m b : ℝ}

variable [Fintype ι] {Φ : ℝ → Interaction X T}
  {U Y Z : ℝ → Matrix (Config X) (Config X) ℂ} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ
variable {Ψ : ℝ → Interaction X T} {K : ℕ} {M C η : ℝ}

open Finset

/-- The measured interaction `A` and the generator `Φ` may differ.
This permits one comparison for each of the two evolutions. -/
theorem IsChargeDrive.norm_conj_regionalCurrent_sub_below_le
    (hΦ : IsChargeDrive Φ q U)
    (hY : IsChargeDrive (fun s ↦ (Φ s).below G K) q Y)
    (hG : G.Connected) (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, influenceTail G T (Φ s).multiWeight K M t ≤ η)
    {ε : ℝ} {A : Interaction X T} (hA : ∀ i, Commute (A.term i) (regionCharge q Finset.univ))
    (hMA : ∀ x, truncatedStrength G T A.multiWeight K x ≤ M)
    (hηA : siteTail G T A.multiWeight K ≤ ε)
    (Γ D : Finset V) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * regionalCurrent A q Γ D * U t -
      (Y t)ᴴ * regionalCurrent (A.below G K) q Γ D * Y t‖ ≤
      m * (ε + 2 * M * (t * η)) := by
  have hu := hΦ.unitary ht
  have h₁ := (norm_regionalCurrent_sub_below_le hΦ.charge hm hm₀ hA Γ D G K).trans
    (mul_le_mul_of_nonneg_left hηA hm₀)
  have h₂ := norm_sum_propagator_sub_le_integral_of_regionMass (Ψ := Φ)
    (Φ := fun s ↦ (Φ s).below G K) (Z := T)
    (A := chargeCurrent (A.below G K) (regionCharge q) Γ)
    (J := Finset.univ.filter fun i ↦ T i ⊆ D)
    hG (IsRadialWeight.exponential (by positivity : 0 ≤ (K : ℝ)⁻¹))
    (by positivity : 0 ≤ exp 1 * M) hY.hermitian hY.continuous
    (fun s hs ↦ Interaction.hasSiteMoment_below_exp hK (hM s hs) hM₀)
    hY.zero hY.deriv (fun s hs ↦ Interaction.isHermitian_hamiltonian (hΦ.hermitian s hs))
    hΦ.zero hΦ.deriv (fun i _ ↦ chargeCurrent_mem hΦ.charge Γ i)
    (mul_nonneg hm₀ hM₀) (fun x ↦ sum_norm_chargeCurrent_below_le hΦ.charge hm hm₀ hA
      (hMA x) Γ D)
    ((hΦ.continuousOn_influenceTail G K M t).mono (Icc_subset_Icc_right ht.2))
    (fun s _ ↦ ((Φ s).sum_norm_sub_below_mul_regionMass hK).le) ht
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (hΦ.integral_influenceTail_le hη ht) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((U t)ᴴ * regionalCurrent (A.below G K) q Γ D * U t) _).trans ?_
  rw [← sub_mul, ← mul_sub, MatrixEvolution.norm_conjTranspose_mul_mul_eq hu hu]
  exact (add_le_add h₁ h₃).trans_eq (by ring)

/-- One volume factor suffices for the current comparison as well
as for the charge increment. -/
theorem IsCutCover.norm_regionalCurrent_sub_le_influenceTail
    (h : IsCutCover G Γ D E R) (hΦ : IsChargeDrive Φ q U)
    (hY : IsRegionalFlow Φ D Y)
    (hG : G.Connected) (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, influenceTail G T (Φ s).multiWeight K M t ≤ η)
    {ε : ℝ} (hε : siteTail G T (Φ t).multiWeight K ≤ ε) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * regionalCurrent (Φ t) q Γ D * Y t -
      (U t)ᴴ * regionalCurrent (Φ t) q Γ D * U t‖ ≤
      2 * m * (exp 1 * M * Fintype.card V * cutoffPropagation K M t R +
        (ε + 2 * M * (t * η))) := by
  obtain ⟨P, hP⟩ := hΦ.exists_below G K
  obtain ⟨B, hB⟩ := hP.exists_regionalFlow D
  have h₁ := (hY.isChargeDrive hΦ).norm_conj_regionalCurrent_sub_below_le
    (hB.isChargeDrive_below hΦ) hG hm hm₀ hK hM₀
    (fun s hs x ↦ (truncatedStrength_mono ((Φ s).multiWeight_restrict_le _) x).trans (hM s hs x))
    (fun s hs ↦ (influenceTail_mono ((Φ s).multiWeight_restrict_le _)).trans (hη s hs))
    (hΦ.conserves t ht) (hM t ht) hε Γ D ht
  have h₂ := h.norm_regionalCurrent_sub_le
    (IsRadialWeight.exponential (by positivity : 0 ≤ (K : ℝ)⁻¹)) hP hB hm hm₀
    (by positivity : 0 ≤ exp 1 * M)
    (fun s hs ↦ Interaction.hasSiteMoment_below_exp hK (hM s hs) hM₀) ht
  have h₃ := hΦ.norm_conj_regionalCurrent_sub_below_le hP hG hm hm₀ hK hM₀ hM hη
    (hΦ.conserves t ht) (hM t ht) hε Γ D ht
  let J := regionalCurrent ((Φ t).below G K) q Γ D
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((B t)ᴴ * J * B t) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ ((P t)ᴴ * J * P t) _).trans
    (add_le_add h₂ ((norm_sub_rev _ _).trans_le h₃)))).trans_eq ?_
  unfold cutoffPropagation
  ring

end ManyBody
