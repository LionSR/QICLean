/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.ShortRange
public import QICLean.ManyBody.Dynamics.Propagation.KernelDifference
import Mathlib.Tactic.Linarith

/-!
# Stability of charge increments

Subtract half of the conserved charge before applying Duhamel.
The new source is a signed sum with half the strength per site.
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

omit [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] in
private theorem signed_charge (q : V → Op) (Γ : Finset V) :
    (∑ x, if x ∈ Γ then q x else -q x) =
      regionCharge q Γ + regionCharge q Γ - regionCharge q Finset.univ := by
  have h (x : V) : (if x ∈ Γ then q x else -q x) =
      (if x ∈ Γ then q x else 0) + (if x ∈ Γ then q x else 0) - q x := by
    split_ifs <;> abel
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_ite_mem, Finset.univ_inter, regionCharge]

/-- Stability against an arbitrary, possibly concentrated, charge-conserving
perturbation. Only the reference flow has a moment assumption. -/
theorem IsChargeDrive.norm_increment_sub_le_of_regionMass
    (hΦ : IsChargeDrive Φ q U) (hΨ : IsChargeDrive Ψ q Y)
    (hG : G.Connected) (hW : IsRadialWeight W)
    (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m) (hb : 0 ≤ b)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ s).multiWeight W b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Icc (0 : ℝ) t, ∑ i, ‖(Ψ s).term i - (Φ s).term i‖ *
      regionMass G W b t (T i) ≤ f s)
    (Γ : Finset V) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (Y t) - chargeIncrement q Γ (U t)‖ ≤
      m * ∫ s in (0 : ℝ)..t, f s := by
  let F (v : V) := if v ∈ Γ then q v else -q v
  have hF (v : V) (_ : v ∈ Finset.univ) : F v ∈ supportedOperators X {v} := by
    unfold F
    split_ifs
    · exact hΦ.charge.mem _
    exact neg_mem (hΦ.charge.mem _)
  have ha (x : V) : ∑ v with x ∈ ({v} : Finset V), ‖F v‖ ≤ m := by
    simpa [F, sum_filter, apply_ite norm, norm_neg] using hm x
  have hp := norm_sum_propagator_sub_le_integral_of_regionMass (Φ := Φ) (Ψ := Ψ)
    (A := F) (J := Finset.univ) (Z := fun v ↦ {v}) hG hW hb hΦ.hermitian hΦ.continuous h
    hΦ.zero hΦ.deriv (fun s hs ↦ Interaction.isHermitian_hamiltonian (hΨ.hermitian s hs))
    hΨ.zero hΨ.deriv hF hm₀ ha hf hd ht
  have he : (Y t)ᴴ * (∑ v, F v) * Y t - (U t)ᴴ * (∑ v, F v) * U t =
      (2 : ℝ) • (chargeIncrement q Γ (Y t) - chargeIncrement q Γ (U t)) := by
    unfold F chargeIncrement
    rw [signed_charge, two_smul]
    simp only [mul_sub, mul_add, sub_mul, add_mul, hΦ.conj_total ht, hΨ.conj_total ht]
    abel
  rw [he, norm_smul, Real.norm_of_nonneg zero_le_two] at hp
  linarith

/-- The exact influence tail suffices for the difference
between the full and the diameter-truncated increments. -/
theorem IsChargeDrive.norm_increment_sub_below_le
    (hΦ : IsChargeDrive Φ q U)
    (hY : IsChargeDrive (fun s ↦ (Φ s).below G K) q Y)
    (hG : G.Connected) (hm : ∀ x, ‖q x‖ ≤ m) (hm₀ : 0 ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (Γ : Finset V) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (U t) - chargeIncrement q Γ (Y t)‖ ≤
      m * ∫ s in (0 : ℝ)..t, influenceTail G T (Φ s).multiWeight K M t :=
  hY.norm_increment_sub_le_of_regionMass hΦ hG
    (IsRadialWeight.exponential (by positivity)) hm hm₀ (by positivity)
    (fun s hs ↦ Interaction.hasSiteMoment_below_exp hK (hM s hs) hM₀)
    ((hΦ.continuousOn_influenceTail G K M t).mono (Icc_subset_Icc_right ht.2))
    (fun s _ ↦ ((Φ s).sum_norm_sub_below_mul_regionMass hK).le) Γ ht

end ManyBody
