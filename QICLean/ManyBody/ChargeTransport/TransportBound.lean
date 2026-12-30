/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CurrentEvolution
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import Mathlib.Tactic.Ring

/-!
# Extensive charge transport with rapid errors

A single site moment gives an error proportional to the volume at
the full separation scale. A common rapid envelope controls transport
linearly in the interaction strength and the current comparison
quadratically. On-site fields can be arbitrarily strong.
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

variable [Fintype ι] {Φ : ℝ → Interaction X T}
  {U Y Z : ℝ → Matrix (Config X) (Config X) ℂ} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace IsCutCover

/-- The two-boundary decomposition retains the full distance in
the weight. No exceptional terms or support size bounds enter. -/
theorem norm_transport_sub_le
    (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hΦ : IsChargeDrive Φ q U) (hY : IsRegionalFlow Φ D Y) (hZ : IsRegionalFlow Φ E Z)
    (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hb : 0 ≤ b) (hM : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (U t) - chargeIncrement q Γ (Y t) - chargeIncrement q Γ (Z t)‖ ≤
      (exp (2 * b * t) - 1) * (m * Fintype.card V / W R) := by
  let w := m * Fintype.card V / W R
  let f (s : ℝ) := exp (2 * b * s) * (2 * b * w)
  refine (hΦ.norm_increment_sub_le hY hZ (f := f) (by unfold f; fun_prop)
    (fun _ hs ↦ h.norm_total_current_sub_le hW hΦ hY hZ hm hm₀ hb hM hs) ht).trans_eq ?_
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) f t
  rw [sub_self, sub_zero] at he
  rw [← he]
  exact integral_propagation b t w

variable {Kg b₁ : ℝ} {kg l : ℕ} {F : ℕ∞ → ℝ}

private theorem cost_le {f : ℕ → ℝ} (u : RadialMoment f kg) (Kg b : ℝ) :
    u.mass Kg * exp (2 * b * u.mass Kg) ≤ exp (2 * (b + 1 / 2) * u.mass Kg) := by
  have h : u.mass Kg ≤ exp (u.mass Kg) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- Comparing currents costs order `b²` uniformly for bounded strengths. -/
theorem norm_regionalCurrent_sub_le_rapid
    (h : IsCutCover G Γ D E (l + 1)) (hΦ : IsChargeDrive Φ q U) (hY : IsRegionalFlow Φ D Y)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg)
    (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (htop : F ⊤ = 0)
    (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m) (hb : 0 ≤ b) (hb₁ : b ≤ b₁)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDecayBound G T (Φ t).multiWeight F b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * regionalCurrent (Φ t) q Γ D * Y t -
      (U t)ᴴ * regionalCurrent (Φ t) q Γ D * U t‖ ≤
      b ^ 2 * m * Fintype.card V * rapidEnvelope (fun r : ℕ ↦ F r) kg Kg (b₁ + 1 / 2) l := by
  have : Nonempty (RadialMoment (fun r : ℕ ↦ F r) kg) :=
    (RadialMoment.exists_pow hF kg 0).nonempty
  rw [rapidEnvelope, Real.mul_iInf_of_nonneg (by positivity)]
  refine le_ciInf fun u ↦ ?_
  have hp := u.mass_pos Kg
  refine (h.norm_regionalCurrent_sub_le u.radial hΦ hY hm hm₀ (mul_nonneg hb hp.le)
    (fun s hs ↦ (hd s hs).hasSiteMoment (Φ s).multiWeight_nonneg hb
      (fun r ↦ (u.radial.pos r).le) (u.sum_le htop hG)) ht).trans ?_
  have h₁ := (div_le_iff₀ hp).mp (exp_sub_one_div_le hb hb₁ hp ht)
  rw [mul_assoc 2 b (u.mass Kg)] at h₁
  have h₂ : 2 * b * exp (2 * b₁ * u.mass Kg) * u.mass Kg ≤
      2 * b * exp (2 * (b₁ + 1 / 2) * u.mass Kg) := by
    rw [mul_assoc, mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (cost_le u Kg b₁) (by positivity)
  have := u.radial.pos (l + 1)
  refine (mul_le_mul_of_nonneg_right (h₁.trans h₂) (by positivity :
    0 ≤ 2 * (b * u.mass Kg) * (m * Fintype.card V / u.W (l + 1)))).trans_eq ?_
  unfold RadialMoment.cost
  ring

/-- A single volume factor and a linear strength factor in
the rapid two-boundary estimate. -/
theorem norm_transport_sub_le_rapid
    (h : IsCutCover G Γ D E (l + 1)) (hΦ : IsChargeDrive Φ q U)
    (hY : IsRegionalFlow Φ D Y) (hZ : IsRegionalFlow Φ E Z)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg)
    (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (htop : F ⊤ = 0)
    (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m) (hb : 0 ≤ b) (hb₁ : b ≤ b₁)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDecayBound G T (Φ t).multiWeight F b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (U t) - chargeIncrement q Γ (Y t) - chargeIncrement q Γ (Z t)‖ ≤
      b * m * Fintype.card V / 2 * rapidEnvelope (fun r : ℕ ↦ F r) kg Kg (b₁ + 1 / 2) l := by
  have : Nonempty (RadialMoment (fun r : ℕ ↦ F r) kg) :=
    (RadialMoment.exists_pow hF kg 0).nonempty
  rw [rapidEnvelope, Real.mul_iInf_of_nonneg (by positivity)]
  refine le_ciInf fun u ↦ ?_
  have hp := u.mass_pos Kg
  refine (h.norm_transport_sub_le u.radial hΦ hY hZ hm hm₀ (mul_nonneg hb hp.le)
    (fun s hs ↦ (hd s hs).hasSiteMoment (Φ s).multiWeight_nonneg hb
      (fun r ↦ (u.radial.pos r).le) (u.sum_le htop hG)) ht).trans ?_
  have h₁ := (div_le_iff₀ hp).mp (exp_sub_one_div_le hb
    (hb₁.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1 / 2))) hp ht)
  rw [mul_assoc 2 b (u.mass Kg)] at h₁
  have := u.radial.pos (l + 1)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity :
    0 ≤ m * Fintype.card V / u.W (l + 1))).trans_eq ?_
  unfold RadialMoment.cost
  ring

end IsCutCover

end ManyBody
