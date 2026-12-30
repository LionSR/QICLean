/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incidence of currents

A charge-conserving interaction has equal and opposite currents
through the two sides of a cut. Average their norm bounds to avoid
a factor two in the cost per site.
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

variable [Fintype ι] {Φ : Interaction X T}
  {U Y Z : ℝ → Matrix (Config X) (Config X) ℂ} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ
variable {Ψ : ℝ → Interaction X T} {K : ℕ} {M C η : ℝ}

open Finset

omit [Fintype ι] in
theorem norm_chargeCurrent_le_weight (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hc : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤ m * (Φ.multiWeight i * (T i).card) := by
  have h := add_le_add (norm_chargeCurrent_le_inter hq hm hm₀ hc Γ)
    (norm_chargeCurrent_le_sdiff hq hm hm₀ hc Γ)
  rw [Finset.inter_comm, ← add_mul, ← mul_add, ← Nat.cast_add,
    card_inter_add_card_sdiff] at h
  linarith

theorem norm_regionalCurrent_sub_below_le
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (Γ D : Finset V) (G : SimpleGraph V) (K : ℕ) :
    ‖regionalCurrent Φ q Γ D - regionalCurrent (Φ.below G K) q Γ D‖ ≤
      m * siteTail G T Φ.multiWeight K := by
  rw [regionalCurrent, regionalCurrent, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ norm_nonneg _).trans ?_
  rw [siteTail, diameterTail, sum_filter, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : supportDiameter G (T i) < (K : ℕ∞)
  · simp [chargeCurrent, Interaction.below, hi, not_le.mpr hi]
  have hd := le_of_not_gt hi
  simpa [chargeCurrent, Interaction.below, hi, hd] using
    norm_chargeCurrent_le_weight hq hm hm₀ (hc i) Γ

theorem sum_norm_chargeCurrent_below_le (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hM : truncatedStrength G T Φ.multiWeight K x ≤ M) (Γ D : Finset V) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ T i ⊆ D) with x ∈ T i,
      ‖chargeCurrent (Φ.below G K) (regionCharge q) Γ i‖ ≤ m * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hm₀)
  rw [← Interaction.sum_below_card, mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    fun _ _ _ ↦ norm_nonneg _).trans ?_
  refine sum_le_sum fun i _ ↦ norm_chargeCurrent_le_weight hq hm hm₀ ?_ Γ
  by_cases hi : supportDiameter G (T i) < (K : ℕ∞)
  · simpa [Interaction.below, hi] using hc i
  simp [Interaction.below, hi]

end ManyBody
