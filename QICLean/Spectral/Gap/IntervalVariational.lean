/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalTrial
public import QICLean.Analysis.Real.IntervalSineThreshold
import QICLean.Spectral.Gap.IntervalRamp

/-!
# Comparing the interval Rayleigh quotient to a sine profile

The energy of the trial vector contains the diagonal terms on intervals of the same
parity as its length. Their control by two-step growth uses the other parity. We reserve
a constant part of the squared weights to telescope the two-step estimates, then use the
ramp test to match the parities at the final length. Both projected masses cancel, so
the threshold is the ratio of the full profile energy to the full profile mass.
-/

@[expose] public section

open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

noncomputable section

variable {m n : ℕ}

/-- The remaining contribution of the discrete Dirichlet energy at length `n`. -/
private def energyTerm (m n : ℕ) : ℝ :=
  let f := intervalSineWeight m
  intervalGapThreshold m * n * (n + 1) / 4 -
    (n : ℝ) * (n + 2) * f n * (f n - f (n + 2)) / 2

/-- Part of the eigenvalue error that is paid at the preceding length `n - 2`. -/
private def reserve (m n : ℕ) : ℝ :=
  let f := intervalSineWeight m
  let t := intervalGapThreshold m
  (n + 2) * f n * (f n - f (n + 2)) - 2 * n * t * f n ^ 2 + n * t / 2

private theorem reserve_step (m n : ℕ) :
    let f := intervalSineWeight m
    reserve m (n + 2) = n * f (n + 2) * (f n - f (n + 2)) +
      (n + 2) * intervalGapThreshold m / 2 := by
  have he := intervalSineWeight_step m n
  dsimp only [reserve] at he ⊢
  push_cast
  rw [show (n : ℝ) + 2 + 2 = n + 4 by ring]
  linear_combination intervalSineWeight m (n + 2) * he

private theorem reserve_nonneg (hm : 2 ≤ m) (hn : n ≤ m) : 0 ≤ reserve m n := by
  have ht := intervalGapThreshold_nonneg m
  match n with
  | 0 =>
    have hd := (intervalSineWeight_sub_bounds (n := 0) hm).1
    simp only [reserve, Nat.cast_zero, zero_add, mul_zero, zero_mul, sub_zero,
      zero_div, add_zero]
    exact mul_nonneg (by have := (intervalSineWeight_bounds (Nat.zero_le m)).1; positivity) hd
  | 1 =>
    have he := intervalSineWeight_one m
    simp only [reserve, Nat.cast_one]
    linarith only [ht, congrArg (fun x : ℝ ↦ x * intervalSineWeight m 1) he]
  | n + 2 =>
    rw [reserve_step]
    have hd := (intervalSineWeight_sub_bounds hn).1
    have hf := (intervalSineWeight_bounds hn).1
    positivity

private theorem energyTerm_step (m n : ℕ) :
    let f := intervalSineWeight m
    let t := intervalGapThreshold m
    energyTerm m (n + 2) - energyTerm m n =
      n * (n + 2 : ℝ) / 2 * (f n - f (n + 2)) ^ 2 - t / 2 * (n + 1 : ℝ) ^ 2 -
      t * (f (n + 2) ^ 2 - 1 / 2) * (n + 2 : ℝ) ^ 2 := by
  have he := intervalSineWeight_step m n
  dsimp only [energyTerm] at he ⊢
  push_cast
  rw [show (n : ℝ) + 2 + 2 = n + 4 by ring]
  linear_combination -(n + 2 : ℝ) * intervalSineWeight m (n + 2) / 2 * he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {N : ℕ} [NeZero N] {h : ZMod N → E →ₗ[ℂ] E} {v : E} {lam γ : ℝ}

/-- The interior energy, including its cross term with the outer shell, less the target
gap times the squared norm. The last two terms isolate the boundary contributions. -/
private def excess (h : ZMod N → E →ₗ[ℂ] E) (v : E) (lam : ℝ) (m n : ℕ) : ℝ :=
  let f := intervalSineWeight m
  let t := intervalGapThreshold m
  interiorEnergy h v f n + 2 * lam * f n * overlap h v f n -
    (t + 2 * lam) * trialMass h v f n + 2 * lam * f n ^ 2 * mass h v n +
    t / 2 * (mass h v n - mass h v (n - 1))

namespace IsChain

variable (hc : IsChain h)
include hc

private theorem excess_step (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (hm : m < N) (hn : n + 2 ≤ m) :
    let f := intervalSineWeight m
    let d := f n - f (n + 2)
    let t := intervalGapThreshold m
    let e := form (∑ i, h i) v v
    excess h v lam m (n + 2) - excess h v lam m n ≤
      (energyTerm m (n + 2) - energyTerm m n) * e +
      lam * ((t * (n + 1) - n * d ^ 2 + 2 * d * f (n + 2) -
        2 * (f n ^ 2 - f (n + 2) ^ 2)) * mass h v n +
        2 * (n + 2) * t * (f (n + 2) ^ 2 - 1 / 2) * mass h v (n + 1)) := by
  intro f d t e
  obtain ⟨hu, hd⟩ := hc.shell_bounds hv (n := n) (by omega)
  have hg := (hc.shell_bounds hv (n := n + 1) (by omega)).1
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hg
  have ha := mul_le_mul_of_nonneg_right (intervalSineWeight_sub_sq_le hn) hu
  have hw : 0 ≤ f (n + 2) ^ 2 - 1 / 2 := by nlinarith only [(intervalSineWeight_bounds hn).1]
  have hb := mul_nonneg (mul_nonneg (intervalGapThreshold_nonneg m) hw) hg
  dsimp only [excess]
  rw [hc.interiorEnergy_step hv _ (by omega : n ≤ N), overlap_step, hc.trialMass_step,
    show n + 2 - 1 = n + 1 by omega, energyTerm_step]
  linarith only [ha, hb, mul_le_mul_of_nonneg_left hd (sq_nonneg d)]

/-- Keep the reserve at the preceding length. Its coefficient is large enough at the
outermost step to pay for the error in the ramp estimate. -/
private theorem excess_le (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 ≤ lam)
    (hm : m < N) (hm' : 2 ≤ m) (hn : n ≤ m) :
    let f := intervalSineWeight m
    let t := intervalGapThreshold m
    let e := form (∑ i, h i) v v
    excess h v lam m n ≤ energyTerm m n * e +
      lam * (reserve m n * mass h v (n - 2) +
        2 * n * t * (f n ^ 2 - 1 / 2) * mass h v n) := by
  intro f t e
  have ht := intervalGapThreshold_nonneg m
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [excess, energyTerm, interiorEnergy, interior, form, overlap, trialMass_zero, mass_zero]
  | one =>
    have hw : 0 ≤ f 1 ^ 2 - 1 / 2 := by nlinarith only [(intervalSineWeight_bounds hn).1]
    have h₁ := mul_le_mul_of_nonneg_left (hc.energy_le_mass_one v) (mul_nonneg ht hw)
    have h₂ := mul_nonneg (mul_nonneg hl (mass_nonneg h v 1)) (mul_nonneg ht hw)
    have he := congrArg (fun x : ℝ ↦ x * f 1 * e) (intervalSineWeight_one m)
    simp only [excess, energyTerm, interiorEnergy, interior, form, overlap, trialMass_one,
      Nat.cast_one, Nat.sub_self, Nat.reduceSub, mass_zero, map_zero, inner_zero_left,
      Complex.zero_re, Finset.sum_const_zero]
    linarith only [h₁, h₂, he]
  | more n ih _ =>
    have hn' : n ≤ m := by omega
    have hi := ih hn'
    have h₁ := mul_le_mul_of_nonneg_left (hc.mass_mono v (Nat.sub_le n 2))
      (mul_nonneg hl (reserve_nonneg hm' hn'))
    have hw : 0 ≤ f (n + 2) ^ 2 - 1 / 2 := by nlinarith only [(intervalSineWeight_bounds hn).1]
    have h₂ := mul_le_mul_of_nonneg_left (hc.mass_mono v (Nat.le_succ (n + 1)))
      (show 0 ≤ lam * (n + 2 : ℝ) * intervalGapThreshold m * (f (n + 2) ^ 2 - 1 / 2)
        by positivity)
    have he := hc.excess_step hv hm hn
    rw [reserve_step, Nat.add_sub_cancel]
    dsimp only [reserve] at hi h₁ he
    push_cast
    linarith only [hi, h₁, h₂, he]

private theorem outer_estimate (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 ≤ lam)
    (hm : m < N) (hm' : 2 ≤ m)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    let t := intervalGapThreshold m
    let e := form (∑ i, h i) v v
    (γ - t - 2 * lam) * trialMass h v (intervalSineWeight m) m ≤
      lam * (t * m * (m ^ 2 - 1 : ℝ) / 6 * e - reserve m m * (mass h v m - mass h v (m - 2))) := by
  intro t e
  have hf : ∀ r, r + 2 ≤ m → 0 ≤ intervalSineWeight m r - intervalSineWeight m (r + 2) :=
    fun _ h ↦ (intervalSineWeight_sub_bounds h).1
  have hfm := zero_le_one.trans (intervalSineWeight_bounds (le_refl m)).1
  have hg' := hc.gap_mul_trialMass_le hv hm.le hf hfm hg
  have hr := mul_le_mul_of_nonneg_left (hc.endpoint hv hl hm (by omega))
    (intervalGapThreshold_nonneg m)
  have hx := hc.excess_le hv hl hm hm' le_rfl
  have hk : energyTerm m m = t * m * (m + 1) / 4 - m * intervalSineWeight m m ^ 2 := by
    dsimp only [energyTerm]
    linear_combination -(m : ℝ) * intervalSineWeight m m / 2 * intervalSineWeight_last m
  have hc' : reserve m m = 2 * intervalSineWeight m m ^ 2 -
      2 * m * t * intervalSineWeight m m ^ 2 + m * t / 2 := by
    dsimp only [reserve]
    linear_combination intervalSineWeight m m * intervalSineWeight_last m
  dsimp only [excess] at hx
  rw [hk, hc'] at hx
  rw [hc']
  linarith only [hg', hx, hr]

/-- The unweighted bound and the gap test on a single projection force a positive
last two-step increment whenever the proposed conclusion would fail. -/
private theorem outer_increment (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 ≤ lam)
    (he : 0 < form (∑ i, h i) v v) (hm : m < N) (hm' : 2 ≤ m)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x)
    (hγ : intervalGapThreshold m + 2 * lam ≤ γ) :
    1 / 2 ≤ reserve m m ∧
    intervalGapThreshold m * (m : ℝ) ^ 3 / 2 * form (∑ i, h i) v v ≤
      mass h v m - mass h v (m - 2) := by
  let e := form (∑ i, h i) v v
  let t := intervalGapThreshold m
  have ht := intervalGapThreshold_nonneg m
  have hγ₀ := (add_nonneg ht (by positivity : 0 ≤ 2 * lam)).trans hγ
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast show 0 < m by omega
  have hu := hc.unweighted_bound hv he (by omega) hm hγ₀ hg
  constructor
  · have hmt : 0 ≤ 1 - m * t := by
      linarith only [hu, hl, mul_le_mul_of_nonneg_left hγ hm₀.le, mul_nonneg hm₀.le hl]
    have hw : 1 / 4 ≤ intervalSineWeight m m ^ 2 := by
      nlinarith only [(intervalSineWeight_bounds (le_refl m)).1]
    dsimp only [reserve]
    linarith only [mul_le_mul_of_nonneg_left hw hmt,
      congrArg (fun x : ℝ ↦ x * intervalSineWeight m m) (intervalSineWeight_last m)]
  have hmγ : m * γ ≤ 2 := by
    linarith only [hu, hl, mul_le_mul_of_nonneg_left hγ hm₀.le, mul_nonneg hm₀.le ht]
  have hmass := mul_le_mul_of_nonneg_left (hc.mass_mono v (Nat.sub_le m 1)) hγ₀
  have hs := (hc.shell_bounds hv (n := m - 1) (by omega)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_sub,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel] at hs
  have ha : t * m * e ≤ γ * (m * e - 2 * lam * mass h v (m - 1)) := by
    linarith only [mul_le_mul_of_nonneg_right hγ (mul_nonneg hm₀.le he.le),
      mul_le_mul_of_nonneg_left (hmass.trans (hc.gap_mul_mass_le hg v)) hl]
  have hb : t * (m : ℝ) ^ 2 * e ≤ 2 * (m * e - 2 * lam * mass h v (m - 1)) := by
    have h₀ := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
      (by linarith only [ht, hγ] : 2 * lam ≤ γ) (mass_nonneg h v (m - 1))).trans
      (hmass.trans (hc.gap_mul_mass_le hg v)))
    linarith only [mul_le_mul_of_nonneg_left ha hm₀.le, mul_le_mul_of_nonneg_right hmγ h₀]
  linarith only [hs, mul_le_mul_of_nonneg_left hb hm₀.le]

/-- The variational estimate for a positive eigenvalue. The local gap is in quadratic
form on the orthogonal complement of each kernel. -/
theorem eigenvector_bound (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 < lam)
    (he : 0 < form (∑ i, h i) v v) (hm : m < N) (hm' : 2 ≤ m)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    (γ - intervalGapThreshold m) / 2 ≤ lam := by
  by_contra! hfail
  have hγ : intervalGapThreshold m + 2 * lam ≤ γ := by linarith only [hfail]
  obtain ⟨hr, hi⟩ := hc.outer_increment hv hl.le he hm hm' hg hγ
  have hu := hc.outer_estimate hv hl.le hm hm' hg
  have hx := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hc.mass_mono v (Nat.sub_le m 2)))
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 2)
    (intervalGapThreshold_mul_sq_ge hm')
  have ht := pos_of_mul_pos_left hpos (sq_nonneg _)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast show 0 < m by omega
  have hp : 0 ≤ trialMass h v (intervalSineWeight m) m :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₁ := mul_pos (mul_pos (mul_pos hl ht) hm₀) he
  have h₂ := mul_nonneg (sq_nonneg (m : ℝ)) h₁.le
  linarith only [hu, h₁, h₂, mul_le_mul_of_nonneg_left hi hl.le, mul_le_mul_of_nonneg_left hx hl.le,
    mul_nonneg (by linarith only [hfail] : 0 ≤ γ - intervalGapThreshold m - 2 * lam) hp]

end IsChain

end
end ProjectionGeometry.IntervalGap
