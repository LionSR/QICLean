/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Fluctuations
public import QICLean.ManyBody.Dynamics.DrivenInteraction
import QICLean.Analysis.Norm.Commutator
import Mathlib.Tactic.Ring

/-!
# Complementary estimates for the current of one term

For a charge-conserving interaction both sides of a cut give norm
bounds. One can choose the side separately at every site of a term.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] {ι : Type*} {T : ι → Finset V} {i : ι}
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {m b : ℝ}

variable {Φ : Interaction X T}

theorem chargeCurrent_compl_eq_neg
    (h : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) :
    chargeCurrent Φ (regionCharge q) Γᶜ i = -chargeCurrent Φ (regionCharge q) Γ i := by
  have he : regionCharge q Γᶜ = regionCharge q Finset.univ - regionCharge q Γ := by
    rw [eq_sub_iff_add_eq, ← regionCharge_union q disjoint_compl_left, show Γᶜ ∪ Γ = Finset.univ by
      ext x; simp]
  rw [chargeCurrent, chargeCurrent, he, mul_sub, sub_mul, h.eq, ← smul_neg]
  congr 1
  abel

/-- The portion of the support inside the region suffices. -/
theorem norm_chargeCurrent_le_inter
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (h : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * (Γ ∩ T i).card * Φ.multiWeight i := by
  by_cases h1 : 1 < (T i).card
  · rw [chargeCurrent_eq_inter hq, chargeCurrent, norm_smul, norm_neg, Complex.norm_I,
      one_mul, Interaction.multiWeight, ite_eq_left h1]
    refine (_root_.norm_commutator_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_regionCharge_le hm _) zero_le_two)
      (norm_nonneg _)).trans_eq (by ring)
  have h' : T i ⊆ Γ ∨ Disjoint (T i) Γ := by
    by_cases hi : T i ⊆ Γ
    · exact Or.inl hi
    exact Or.inr (Disjoint.symm (by_contra fun hn ↦ h1 (one_lt_card_of_crossing hn hi)))
  rw [chargeCurrent_eq_zero hq h h', norm_zero]
  exact mul_nonneg (by positivity) (Φ.multiWeight_nonneg _)

/-- Bound by the number of sites on the exterior side. -/
theorem norm_chargeCurrent_le_sdiff
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (h : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * (T i \ Γ).card * Φ.multiWeight i := by
  have ht : Γᶜ ∩ T i = T i \ Γ := by ext; simp [and_comm]
  have h' := norm_chargeCurrent_le_inter hq hm hm₀ h Γᶜ
  rwa [chargeCurrent_compl_eq_neg h, norm_neg, ht] at h'

/-- For any chosen site, charge the sites on the opposite side. -/
theorem norm_chargeCurrent_le_opposite
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (h : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) (x : V) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * ((T i).filter fun y ↦ x ∈ Γ ↔ y ∉ Γ).card * Φ.multiWeight i := by
  by_cases hx : x ∈ Γ
  · rw [show ((T i).filter fun y ↦ x ∈ Γ ↔ y ∉ Γ) = T i \ Γ by ext; simp [hx]]
    exact norm_chargeCurrent_le_sdiff hq hm hm₀ h Γ
  rw [show ((T i).filter fun y ↦ x ∈ Γ ↔ y ∉ Γ) = Γ ∩ T i by ext; simp [hx, and_comm]]
  exact norm_chargeCurrent_le_inter hq hm hm₀ h Γ

end ManyBody
