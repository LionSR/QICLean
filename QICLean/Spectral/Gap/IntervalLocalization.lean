/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalTrial

/-!
# Localizing an eigenvector with inverse-square error

Use a linear profile on concentric intervals. Its constant slope bounds the energy
loss by the mass of the penultimate interval. At each length choose a bias proportional
to the profile to put a lower bound on the trial mass. The two bounds telescope with
the same boundary mass. A quadratic equation for the value of the profile at the edge
then absorbs both endpoint terms.

This estimate complements the sine test. It recovers the local gap up to an additive
error of order `1/m²`, uniformly even if the local gap itself is of order one.
-/

@[expose] public section

open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

noncomputable section

variable {m n : ℕ} {lam γ β : ℝ}

/-- Choose the ratio of the edge weight to the window length. -/
private theorem exists_edge {x : ℝ} (hx : 3 ≤ x) :
    ∃ s : ℝ, 0 < s ∧ x * s ^ 2 = 2 + 6 * s - 2 * s ^ 2 ∧
      2 * x + 64 < x * ((x + 8) * s ^ 2) := by
  have hx' : 0 < x := by linarith
  let s := (3 + Real.sqrt (13 + 2 * x)) / (x + 2)
  have hs : 0 < s := by unfold s; positivity
  have he : x * s ^ 2 = 2 + 6 * s - 2 * s ^ 2 := by
    have h : (x + 2) * s = 3 + Real.sqrt (13 + 2 * x) := by unfold s; field_simp
    have ht : ((x + 2) * s - 3) ^ 2 = 13 + 2 * x := by
      rw [h, add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    apply mul_left_cancel₀ (show x + 2 ≠ 0 by positivity)
    linarith only [ht]
  have hs' : s ≤ 3 / 2 := by
    nlinarith only [he, mul_le_mul_of_nonneg_right hx (sq_nonneg s)]
  refine ⟨s, hs, he, ?_⟩
  have ht : 0 ≤ (3 / 2 - s) * (12 * s ^ 2 - 6 * s + 7) :=
    mul_nonneg (sub_nonneg.mpr hs') (by nlinarith [sq_nonneg (s - 1 / 4)])
  have he' : (x + 8) * s ^ 2 - 2 = 6 * s + 6 * s ^ 2 := by linarith only [he]
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [ht, congrArg (fun y : ℝ ↦ x * s * y) he',
    congrArg (fun y : ℝ ↦ (6 + 6 * s) * y) he]

private def profile (β : ℝ) (n : ℕ) : ℝ := β - n

/-- An antiderivative with step two. The constant covers both initial parities. -/
private def primitive (β : ℝ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) ^ 3 + 6 * n ^ 2 * profile β n - 2 * n * profile β n ^ 2 + 6 * (n - 3 : ℝ)

private theorem primitive_step (β : ℝ) (n : ℕ) :
    let w := profile β n - 1
    primitive β (n + 2) - primitive β n = 32 * w * (n + 1) - 4 * w ^ 2 := by
  simp only [primitive, profile, Nat.cast_add, Nat.cast_ofNat]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {N : ℕ} [NeZero N] {h : ZMod N → E →ₗ[ℂ] E} {v : E}

/-- Scaled interior energy minus the target gap times the interior part of the norm. -/
private def cost (h : ZMod N → E →ₗ[ℂ] E) (v : E) (lam β : ℝ) (m n : ℕ) : ℝ :=
  let f := profile β
  (m : ℝ) ^ 2 * lam * (interiorEnergy h v f n + 2 * lam * f n * overlap h v f n) -
    ((m : ℝ) ^ 2 * lam + 8) * lam * (trialMass h v f n - f n ^ 2 * mass h v n)

namespace IsChain

variable (hc : IsChain h)
include hc

private theorem cost_step (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 < lam)
    (hm : m ≤ N) (hn : n + 2 ≤ m) (hβ : (m : ℝ) ≤ β) :
    cost h v lam β m (n + 2) - cost h v lam β m n ≤
      (2 * (m : ℝ) ^ 2 * lam + 64) * (mass h v (n + 1) - mass h v (n - 1)) -
      (primitive β (n + 2) - primitive β n) * form (∑ i, h i) v v := by
  have hn' : (n : ℝ) + 2 ≤ m := by exact_mod_cast hn
  have hb : 0 ≤ (profile β n - 1) / 4 := by unfold profile; linarith
  have he : profile β (n + 2) = profile β n - 2 := by
    simp only [profile, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hd := hc.diagonal_sub_le hv (hn.trans hm)
  have hg := hc.growth hv (hn.trans hm) hb
  dsimp only [cost]
  rw [hc.interiorEnergy_step hv _ (by omega : n ≤ N), overlap_step, hc.trialMass_step,
    primitive_step, he]
  linarith only [hg, mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (m : ℝ) ^ 2 * lam by positivity)]

private theorem cost_bound (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 < lam)
    (he : 0 < form (∑ i, h i) v v) (hm : m ≤ N) (hn : n ≤ m) (hβ : (m : ℝ) ≤ β) :
    cost h v lam β m n ≤ (2 * (m : ℝ) ^ 2 * lam + 64) * mass h v (n - 1) -
      primitive β n * form (∑ i, h i) v v := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [cost, interiorEnergy, interior, form, overlap, trialMass_zero, mass_zero, primitive]
    simpa only [form, LinearMap.sum_apply] using he.le
  | one =>
    have hp : primitive β 1 ≤ 0 := by
      simp only [primitive, profile, Nat.cast_one]
      nlinarith [sq_nonneg (β - 5 / 2)]
    have hz : cost h v lam β m 1 = 0 := by
      simp [cost, interiorEnergy, interior, form, overlap, trialMass_one]
    rw [hz, Nat.sub_self, mass_zero, mul_zero]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hp he.le]
  | more n ih _ =>
    rw [show n + 2 - 1 = n + 1 by omega]
    linarith only [ih (by omega), hc.cost_step hv hl hm hn hβ]

/-- The linear test. When `m² λ ≥ 3`, the window gap exceeds the global eigenvalue
by at most `8/m²`. The sine test covers the complementary range. -/
theorem localization_bound (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 < lam)
    (he : 0 < form (∑ i, h i) v v) (hm : m ≤ N) (hm' : 3 ≤ m)
    (hx : 3 ≤ (m : ℝ) ^ 2 * lam)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    γ - 8 / (m : ℝ) ^ 2 ≤ lam := by
  by_contra! hfail
  have hm₀ : (3 : ℝ) ≤ m := by exact_mod_cast hm'
  have hm₁ : (0 : ℝ) < m := by linarith
  obtain ⟨s, hs, hroot, hs'⟩ := exists_edge hx
  let β := m + m * s
  have hβ : (m : ℝ) ≤ β := le_add_of_nonneg_right (by positivity)
  have hf (r : ℕ) (hr : r + 2 ≤ m) : 0 ≤ profile β r - profile β (r + 2) := by
    simp only [profile, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hfm : profile β m = m * s := by dsimp only [β, profile]; ring
  have hp : (m : ℝ) ^ 3 * lam * profile β m ^ 2 ≤ primitive β m := by
    unfold primitive
    rw [hfm]
    linarith only [hm₀, congrArg (fun y : ℝ ↦ (m : ℝ) ^ 3 * y) hroot]
  have hb : 2 * (m : ℝ) ^ 2 * lam + 64 <
      ((m : ℝ) ^ 2 * lam + 8) * lam * profile β m ^ 2 := by
    rw [hfm]
    linarith only [hs']
  have h₁ := hc.cost_bound hv hl he hm le_rfl hβ
  have h₂ := hc.gap_mul_trialMass_le hv hm hf (hfm.ge.trans' (by positivity)) hg
  have h₃ : (m : ℝ) ^ 2 * lam + 8 ≤ (m : ℝ) ^ 2 * γ := by
    rw [lt_sub_comm, div_lt_iff₀ (by positivity)] at hfail
    linarith only [hfail]
  have ha := hc.mass_mono v (Nat.sub_le m 1)
  have ha' : 0 < mass h v m := (he.trans_le (hc.energy_le_mass_one v)).trans_le
    (hc.mass_mono v (by omega))
  have h₄ := (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 2 * (m : ℝ) ^ 2 * lam + 64 by positivity)).trans_lt (mul_lt_mul_of_pos_right hb ha')
  have h₅ := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ trialMass h v (profile β) m from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  dsimp only [cost] at h₁
  linarith only [h₁, h₄, mul_le_mul_of_nonneg_right hp he.le,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (m : ℝ) ^ 2 * lam by positivity),
    mul_le_mul_of_nonneg_left h₅ hl.le]

end IsChain
end
end ProjectionGeometry.IntervalGap
