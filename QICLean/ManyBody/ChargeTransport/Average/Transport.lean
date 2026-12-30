/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Perturbation
public import QICLean.ManyBody.ChargeTransport.TransportBound
public import QICLean.ManyBody.Dynamics.Propagation.DiameterLocality
import Mathlib.Tactic.Ring

/-!
# Two-boundary transport from an averaged tail

The regional perturbations share one tail. The same total
budget suffices for the full perturbation. No bound on the
cardinality of the region carrying the charge is needed.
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

open MeasureTheory

theorem IsChargeDrive.integrable_influenceTail (hΦ : IsChargeDrive Φ q U)
    (G : SimpleGraph V) (K : ℕ) (M : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ influenceTail G T (Φ s).multiWeight K M t) volume 0 t :=
  ((hΦ.continuousOn_influenceTail G K M t).mono (Icc_subset_Icc_right ht.2))
    |>.intervalIntegrable_of_Icc ht.1

theorem IsChargeDrive.integral_influenceTail_le (hΦ : IsChargeDrive Φ q U)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, influenceTail G T (Φ s).multiWeight K M t ≤ η)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, influenceTail G T (Φ s).multiWeight K M t) ≤ t * η := by
  refine (intervalIntegral.integral_mono_on ht.1 (hΦ.integrable_influenceTail G K M ht)
    intervalIntegrable_const hη).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem IsRegionalFlow.norm_increment_sub_below_le
    (hY : IsRegionalFlow Φ D Y) (hΦ : IsChargeDrive Φ q U)
    (hZ : IsRegionalFlow (fun s ↦ (Φ s).below G K) D Z)
    (hG : G.Connected) (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (Γ : Finset V) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (Y t) - chargeIncrement q Γ (Z t)‖ ≤
      m * ∫ s in (0 : ℝ)..t, influenceTail G T
        (Interaction.multiWeight ((Φ s).restrict fun i ↦ T i ⊆ D)) K M t :=
  (hY.isChargeDrive hΦ).norm_increment_sub_below_le (hZ.isChargeDrive_below hΦ)
    hG hm hm₀ hK hM₀
    (fun s hs x ↦ (truncatedStrength_mono ((Φ s).multiWeight_restrict_le _) x).trans (hM s hs x))
    Γ ht

private theorem sub_sub_triangle {F : Type*} [NormedAddCommGroup F] (u y z p v w : F) :
    ‖u - y - z‖ ≤ ‖p - v - w‖ + (‖u - p‖ + (‖y - v‖ + ‖z - w‖)) := by
  rw [show u - y - z = p - v - w + (u - p - (y - v + (z - w))) by abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))

/-- The estimate holds with the time integral of the influence
tail. In particular, concentrated pulses pay for their duration. -/
theorem IsCutCover.norm_transport_sub_le_integral_influenceTail
    (h : IsCutCover G Γ D E R) (hΦ : IsChargeDrive Φ q U)
    (hY : IsRegionalFlow Φ D Y) (hZ : IsRegionalFlow Φ E Z)
    (hG : G.Connected) (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (U t) - chargeIncrement q Γ (Y t) - chargeIncrement q Γ (Z t)‖ ≤
      m * (Fintype.card V * cutoffPropagation K M t R +
        2 * ∫ s in (0 : ℝ)..t, influenceTail G T (Φ s).multiWeight K M t) := by
  obtain ⟨P, hP⟩ := hΦ.exists_below G K
  obtain ⟨B, hB⟩ := hP.exists_regionalFlow D
  obtain ⟨F, hF⟩ := hP.exists_regionalFlow E
  have hi := (hY.isChargeDrive hΦ).integrable_influenceTail G K M ht
  have hj := (hZ.isChargeDrive hΦ).integrable_influenceTail G K M ht
  have ht₁ := h.norm_transport_sub_le
    (IsRadialWeight.exponential (by positivity : 0 ≤ (K : ℝ)⁻¹)) hP hB hF hm hm₀
    (by positivity : 0 ≤ exp 1 * M)
    (fun s hs ↦ Interaction.hasSiteMoment_below_exp hK (hM s hs) hM₀) ht
  have ht₂ := hΦ.norm_increment_sub_below_le hP hG hm hm₀ hK hM₀ hM Γ ht
  have ht₃ := add_le_add
    (hY.norm_increment_sub_below_le hΦ hB hG hm hm₀ hK hM₀ hM Γ ht)
    (hZ.norm_increment_sub_below_le hΦ hF hG hm hm₀ hK hM₀ hM Γ ht)
  rw [← mul_add, ← intervalIntegral.integral_add hi hj] at ht₃
  have hs := intervalIntegral.integral_mono_on ht.1 (hi.add hj)
    (hΦ.integrable_influenceTail G K M ht)
    (fun s _ ↦ (Φ s).influenceTail_restrict_add_le h.disjoint)
  refine (sub_sub_triangle _ _ _ (chargeIncrement q Γ (P t)) (chargeIncrement q Γ (B t))
    (chargeIncrement q Γ (F t))).trans ?_
  refine (add_le_add ht₁ (add_le_add ht₂ (ht₃.trans
    (mul_le_mul_of_nonneg_left hs (by positivity))))).trans_eq ?_
  unfold cutoffPropagation
  ring

theorem IsCutCover.norm_transport_sub_le_influenceTail
    (h : IsCutCover G Γ D E R) (hΦ : IsChargeDrive Φ q U)
    (hY : IsRegionalFlow Φ D Y) (hZ : IsRegionalFlow Φ E Z)
    (hG : G.Connected) (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, influenceTail G T (Φ s).multiWeight K M t ≤ η)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (U t) - chargeIncrement q Γ (Y t) - chargeIncrement q Γ (Z t)‖ ≤
      m * (Fintype.card V * cutoffPropagation K M t R + 2 * (t * η)) := by
  refine (h.norm_transport_sub_le_integral_influenceTail hΦ hY hZ hG hm hm₀ hK hM₀ hM ht).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hΦ.integral_influenceTail_le hη ht) (by positivity))) hm₀

end ManyBody
