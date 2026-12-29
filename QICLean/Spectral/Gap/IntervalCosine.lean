/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalTrial
public import QICLean.Analysis.Real.IntervalCosineWeights

/-!
# Localizing with a cosine profile

Write `b = √γ` for the square root of the local gap. A trial that vanishes at the
boundary has energy excess bounded by a complementary mass of the opposite parity.
The same norm comparison at lengths `m` and `m - 1` gives
`(γ - λ) (m b - 4) ≤ (1 - cos (π / m)) (m b + 4)`.

Consequently the additive loss has leading coefficient at most `π²/2` whenever
`m² γ` tends to infinity. This is the best possible uniform leading coefficient
even in that range, as shown by the qubit witnesses in `OptimalGapThreshold`.
-/

@[expose] public section

open Real LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

open IntervalCosine

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {N m n : ℕ} [NeZero N] {h : ZMod N → E →ₗ[ℂ] E} {v : E} {lam γ : ℝ}

private def innerMass (h : ZMod N → E →ₗ[ℂ] E) (v : E) (m n : ℕ) : ℝ :=
  trialMass h v (weight m) n - weight m n ^ 2 * mass h v n

namespace IsChain

variable (hc : IsChain h)
include hc

private theorem innerMass_step (v : E) (m n : ℕ) :
    innerMass h v m (n + 2) = innerMass h v m n +
      (weight m n ^ 2 - weight m (n + 2) ^ 2) * mass h v n := by
  simp only [innerMass, hc.trialMass_step]
  ring

/-- In the growth estimate choose the shift `2 / √γ`. -/
private theorem mass_comparison (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (hγ : 0 < γ) (hn : n + 2 ≤ N) :
    4 * ((√γ * (n + 1) - 1) * form (∑ i, h i) v v - √γ * lam * mass h v n) ≤
      γ * (mass h v (n + 1) - mass h v (n - 1)) := by
  have hp := sqrt_pos.mpr hγ
  have he := hc.growth hv hn (by positivity : 0 ≤ 2 / √γ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hγ.le)
  apply le_of_eq
  conv_rhs => lhs; rw [← sq_sqrt hγ.le]
  field_simp
  ring

/-- The primitive gives the same lower bound for either parity. -/
private theorem cosine_mass_aux (hv : (∑ i, h i) v = (lam : ℂ) • v) (hγ : 0 < γ)
    (hm : 2 ≤ m) (hN : m ≤ N) (hn : n ≤ m) :
    m * ((√γ * primitive m n - (1 - weight m n ^ 2)) * form (∑ i, h i) v v -
      √γ * lam * innerMass h v m n) ≤ γ * mass h v (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [primitive_zero hm, innerMass, mass_zero, trialMass_zero, weight]
  | one =>
    have he : 0 ≤ form (∑ i, h i) v v := hc.sum_pos.re_inner_nonneg_left v
    rw [primitive_one, innerMass, trialMass_one, Nat.sub_self, mass_zero]
    simp only [sub_self, mul_zero, zero_sub, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (_root_.sub_nonneg.mpr (weight_sq_le_one _ _))) he)
  | more n ih _ =>
    have hg := hc.mass_comparison hv hγ (hn.trans hN)
    obtain ⟨hl, hu⟩ := sq_sub_bounds hn
    have hs := _root_.sub_nonneg.mpr (hc.mass_mono v (show n - 1 ≤ n + 1 by omega))
    have hlo := mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg m) hl)
    have hup := mul_le_mul_of_nonneg_right hu (mul_nonneg hγ.le hs)
    rw [hc.innerMass_step, show n + 2 - 1 = n + 1 by omega,
      eq_add_of_sub_eq (primitive_step hm n)]
    linarith only [ih (by omega), hlo, hup]

private theorem cosine_mass (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (he : 0 < form (∑ i, h i) v v) (hγ : 0 < γ)
    (hm : 2 ≤ m) (hN : m ≤ N) (hn : n ≤ m)
    (ha : γ * mass h v m ≤ m * form (∑ i, h i) v v) :
    (√γ * primitive m n - 2) * form (∑ i, h i) v v ≤ √γ * lam * innerMass h v m n := by
  have h := hc.cosine_mass_aux hv hγ hm hN hn
  have h₁ := (mul_le_mul_of_nonneg_left (hc.mass_mono v (Nat.sub_le n 1 |>.trans hn))
    hγ.le).trans ha
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
  linarith only [h, h₁, mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
    (mul_nonneg (sq_nonneg (weight m n)) he.le)]

private theorem previous_trial (v : E) (f : ℕ → ℝ) (n : ℕ) :
    trialMass h v f (n + 1) = trialMass h v f (n - 1) +
      f (n + 1) ^ 2 * (mass h v (n + 1) - mass h v (n - 1)) := by
  cases n with
  | zero => simp [trialMass_zero, trialMass_one, mass_zero]
  | succ n => exact hc.trialMass_step v f n

/-- The entire energy excess is bounded by a complementary mass on the other parity. -/
private theorem cosine_energy (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (m : ℕ) (hn : n ≤ N) :
    let f := weight m
    interiorEnergy h v f n + 2 * f n * lam * overlap h v f n - lam * innerMass h v m n ≤
      (1 - cos (π / m)) * (mass h v (n - 1) - trialMass h v f (n - 1)) := by
  dsimp only
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [innerMass, interiorEnergy, interior, form, overlap, mass_zero, trialMass_zero]
  | one =>
    simp [innerMass, interiorEnergy, interior, form, overlap, mass_zero, trialMass_zero,
      trialMass_one]
  | more n ih _ =>
    have hd := mul_le_mul_of_nonneg_left (hc.diagonal_sub_le hv hn)
      (sq_nonneg (weight m n - weight m (n + 2)))
    have hq := congrArg (fun x ↦ x * (mass h v (n + 1) - mass h v (n - 1))) (sub_sq m n)
    rw [hc.interiorEnergy_step hv _ (by omega : n ≤ N), overlap_step, hc.innerMass_step,
      show n + 2 - 1 = n + 1 by omega, hc.previous_trial]
    linarith only [ih (by omega), hd, hq]

/-- The cosine trial on a window of length `m`, before estimating the scalar factor.
Only the case `λ ≤ γ` needs a bound on the loss. -/
theorem cosine_bound (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 < lam)
    (he : 0 < form (∑ i, h i) v v) (hm : 2 ≤ m) (hN : m ≤ N) (hγ : lam ≤ γ)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    (γ - lam) * (m * √γ - 4) ≤ (1 - cos (π / m)) * (m * √γ + 4) := by
  have hγ₀ := hl.trans_le hγ
  have ht := _root_.sub_nonneg.mpr (cos_le_one (π / m))
  have ha := hc.gap_mul_mass_le hg v
  have h₁ := hc.cosine_mass hv he hγ₀ hm hN le_rfl ha
  rw [primitive_last hm, innerMass, weight_last hm, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero] at h₁
  have h₂ : √γ * lam * (mass h v (m - 1) - trialMass h v (weight m) (m - 1)) ≤
      (m * √γ / 2 + 2) * form (∑ i, h i) v v := by
    have hb := hc.cosine_mass hv he hγ₀ hm hN (Nat.sub_le m 1) ha
    rw [primitive_penultimate hm, innerMass] at hb
    have hx := mul_le_mul_of_nonneg_left (hc.mass_mono v (Nat.sub_le m 1)) hγ₀.le
    have hy := (mul_le_mul_of_nonneg_right hγ (mass_nonneg h v (m - 1))).trans (hx.trans ha)
    have hp := mul_nonneg (sqrt_nonneg γ) (_root_.sub_nonneg.mpr (weight_sq_le_one m (m - 1)))
    linarith only [hb, mul_le_mul_of_nonneg_left hy hp]
  have h₃ : (γ - lam) * trialMass h v (weight m) m ≤
      (1 - cos (π / m)) * (mass h v (m - 1) - trialMass h v (weight m) (m - 1)) := by
    have hh := hc.gap_mul_trialMass_le (f := weight m) hv hN
      (fun _ hn ↦ IntervalCosine.sub_nonneg hn)
      (weight_last hm).ge hg
    have hc' := hc.cosine_energy hv m hN
    simp only [innerMass, weight_last hm, zero_pow (by decide : 2 ≠ 0), zero_mul,
      sub_zero] at hh hc'
    linarith only [hh, hc']
  apply le_of_mul_le_mul_right _ he
  linarith only [mul_le_mul_of_nonneg_left h₁ (_root_.sub_nonneg.mpr hγ),
    mul_le_mul_of_nonneg_left h₂ ht, mul_le_mul_of_nonneg_left h₃ (show 0 ≤ √γ * lam by positivity)]

end IsChain
end
end ProjectionGeometry.IntervalGap
