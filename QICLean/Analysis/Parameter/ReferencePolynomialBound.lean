/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity

/-!
# Polynomial consequences of logarithmic reference bounds

The reference spaces used in ALVV, arXiv:1602.08828v2, proof of `t:alg1`,
lines 1801–1817, have explicit logarithmic bond bounds. The sublinear term
in the accuracy logarithm is bounded linearly here, so that the dependence
on the chain length, ground multiplicity and inverse accuracy can be made
polynomial when the physical local dimension and gap are fixed.
-/

@[expose] public section

namespace Real

/-- A linear upper bound for the sublinear accuracy term in the reference
bond estimate. This is an auxiliary numerical estimate for ALVV,
arXiv:1602.08828v2, proof of `t:alg1`, lines 1801–1817. -/
theorem rpow_three_quarters_mul_one_add_log_le {b : ℝ} (hb : 1 ≤ b) :
    b ^ (3 / 4 : ℝ) * (1 + log b) ≤ 5 * b := by
  have hb0 : 0 < b := by linarith
  have hlog : log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have hh := log_le_rpow_div hb0.le (by norm_num : (0 : ℝ) < 1 / 4)
    norm_num at hh
    linarith only [hh]
  have hpow : b ^ (3 / 4 : ℝ) ≤ b := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hb (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hprod : b ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = b := by
    rw [← rpow_add hb0]
    norm_num
  have hscaled := mul_le_mul_of_nonneg_left hlog (rpow_nonneg hb0.le (3 / 4 : ℝ))
  linarith only [hpow, hprod, hscaled]

/-- The logarithmic reference-bond expression is at most linear in its
accuracy logarithm. Auxiliary to ALVV, arXiv:1602.08828v2, proof of
`t:alg1`, lines 1801–1817. -/
theorem reference_log_bound_le_linear {a0 a1 b : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb : 1 ≤ b) :
    (a0 + a1 * b ^ (3 / 4 : ℝ)) * (1 + log b) ≤ (a0 + 5 * a1) * b := by
  have hbasic : 1 + log b ≤ b := by
    linarith [log_le_sub_one_of_pos (by linarith : 0 < b)]
  calc
    _ = a0 * (1 + log b) + a1 * (b ^ (3 / 4 : ℝ) * (1 + log b)) := by ring
    _ ≤ a0 * b + a1 * (5 * b) := add_le_add
      (mul_le_mul_of_nonneg_left hbasic ha0)
      (mul_le_mul_of_nonneg_left (rpow_three_quarters_mul_one_add_log_le hb) ha1)
    _ = _ := by ring

/-- Exponentiating a linear logarithmic bound gives a power bound with an
explicit constant. This supports the reference-bond estimates in ALVV,
arXiv:1602.08828v2, proof of `t:alg1`, lines 1801–1817. -/
theorem le_exp_mul_rpow_of_log_le {B X p b : ℝ} (hB : 0 < B) (hX : 0 < X)
    (h : log B ≤ p * (b + log X)) : B ≤ exp (p * b) * X ^ p := by
  rw [← exp_log hB, rpow_def_of_pos hX, ← exp_add, exp_le_exp]
  linarith only [h]

/-- The inverse refinement and reference accuracies are explicit polynomial
expressions in the norm-to-gap ratio and inverse requested error. Auxiliary
to the parameter choices in ALVV, arXiv:1602.08828v2, final refinement,
lines 1801–1817. -/
theorem viable_refinement_inverse_parameters {A gamma eta : ℝ}
    (hA : 0 < A) (hgamma : 0 < gamma) (heta : 0 < eta) :
    let c := gamma / A
    let rho := eta * gamma / (2 * A + eta * gamma)
    let epsilon := c ^ 2 * rho / 32768
    1 / (c * rho) = 2 * (A / gamma) ^ 2 / eta + A / gamma ∧
      1 / epsilon = 65536 * (A / gamma) ^ 3 / eta + 32768 * (A / gamma) ^ 2 := by
  intro c rho epsilon
  have hden : 0 < 2 * A + eta * gamma := by positivity
  constructor <;> dsimp only [c, rho, epsilon]
  all_goals field_simp [hA.ne', hgamma.ne', heta.ne', hden.ne']
  ring

/-- Polynomial upper bounds for the inverse scalar refinement parameters.
Here `x` is the norm-to-gap ratio and `y` the inverse requested error.
Auxiliary to ALVV, arXiv:1602.08828v2, final refinement, lines 1801–1817. -/
theorem refinement_cost_polynomial_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * x ^ 2 * y + x ≤ 3 * (1 + x) ^ 2 * (1 + y) ∧
      65536 * x ^ 3 * y + 32768 * x ^ 2 ≤ 98304 * (1 + x) ^ 3 * (1 + y) := by
  have hxy := mul_nonneg hx hy
  have hx2y := mul_nonneg (sq_nonneg x) hy
  have hx3 := pow_nonneg hx 3
  have hx3y := mul_nonneg hx3 hy
  constructor
  all_goals linarith only [hx, hy, hxy, hx2y, hx3, hx3y, sq_nonneg x]

/-- An integer power controls the complete logarithmic reference-bond
profile. The constant and exponent are independent of the accuracy factor.
Auxiliary to ALVV, arXiv:1602.08828v2, proof of `t:alg1`, lines 1801–1817. -/
theorem reference_bound_le_nat_power {K a0 a1 b0 B X : ℝ}
    (hK : 0 ≤ K) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 1 ≤ b0)
    (hB : 0 < B) (hX : 1 ≤ X)
    (h : log B ≤ K * (a0 + a1 * (b0 + log X) ^ (3 / 4 : ℝ)) *
      (1 + log (b0 + log X))) :
    B ≤ exp (K * (a0 + 5 * a1) * b0) * X ^ Nat.ceil (K * (a0 + 5 * a1)) := by
  have hb : 1 ≤ b0 + log X := hb0.trans (le_add_of_nonneg_right (log_nonneg hX))
  have hlinear := mul_le_mul_of_nonneg_left (reference_log_bound_le_linear ha0 ha1 hb) hK
  have hlog : log B ≤ (K * (a0 + 5 * a1)) * (b0 + log X) := by
    linarith only [h, hlinear]
  refine (le_exp_mul_rpow_of_log_le hB (by linarith : 0 < X) hlog).trans ?_
  simpa only [rpow_natCast] using mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hX (Nat.le_ceil (K * (a0 + 5 * a1))))
    (exp_pos (K * (a0 + 5 * a1) * b0)).le

/-- The inverse refinement errors grow at most cubically and quartically
in a common upper bound for the spectral width and inverse requested error.
The constants depend only on the lower spectral gap. Auxiliary to ALVV,
arXiv:1602.08828v2, final refinement, lines 1801–1817. -/
theorem viable_refinement_costs_le_polynomial {A gamma eta Z : ℝ}
    (hA : 0 < A) (hgamma : 0 < gamma) (heta : 0 < eta)
    (hZ : 1 ≤ Z) (hAZ : A ≤ Z) (hetaZ : 1 / eta ≤ Z) :
    let c := gamma / A
    let rho := eta * gamma / (2 * A + eta * gamma)
    let epsilon := c ^ 2 * rho / 32768
    1 / (c * rho) ≤ 6 * (1 + 1 / gamma) ^ 2 * Z ^ 3 ∧
      1 / epsilon ≤ 196608 * (1 + 1 / gamma) ^ 3 * Z ^ 4 := by
  intro c rho epsilon
  have hxb : 1 + A / gamma ≤ (1 + 1 / gamma) * Z := by
    simpa only [div_eq_mul_inv, add_mul, mul_add, one_mul, mul_one, mul_comm] using
      add_le_add hZ (div_le_div_of_nonneg_right hAZ hgamma.le)
  have hyb : 1 + 1 / eta ≤ 2 * Z := by linarith only [hetaZ, hZ]
  rw [(viable_refinement_inverse_parameters hA hgamma heta).1,
    (viable_refinement_inverse_parameters hA hgamma heta).2]
  obtain ⟨h2, h3⟩ := refinement_cost_polynomial_bounds
    (div_pos hA hgamma).le (one_div_pos.mpr heta).le
  constructor
  · calc
      _ ≤ 3 * (1 + A / gamma) ^ 2 * (1 + 1 / eta) := by
        simpa only [div_eq_mul_inv, one_mul] using h2
      _ ≤ 3 * ((1 + 1 / gamma) * Z) ^ 2 * (2 * Z) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 98304 * (1 + A / gamma) ^ 3 * (1 + 1 / eta) := by
        simpa only [div_eq_mul_inv, one_mul] using h3
      _ ≤ 98304 * ((1 + 1 / gamma) * Z) ^ 3 * (2 * Z) := by gcongr
      _ = _ := by ring

/-- A polynomial inverse-accuracy budget bounds the actual logarithmic reference
profile above and below. This numerical estimate supports ALVV,
arXiv:1602.08828v2, proof of `t:alg1`, lines 1801–1817. -/
theorem reference_accuracy_log_profile_bounds
    {g K Z r l epsilon : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (hrl : r * l ≤ Z) (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1)
    (hcost : 1 / epsilon ≤ K * Z ^ 4) :
    let b := 16 + log (1 / g) + log (32 * r * l / epsilon)
    let b0 := 16 + log (1 / g) + log (32 * K)
    1 ≤ b ∧ b ≤ b0 + log (Z ^ 5) := by
  intro b b0
  have hgInv : 1 ≤ 1 / g := (le_div_iff₀ hg).mpr (by simpa using hg1)
  have hrl1 : 1 ≤ r * l := one_le_mul_of_one_le_of_one_le hr hl
  have harg : 1 ≤ 32 * r * l / epsilon := by
    apply (le_div_iff₀ hepsilon).mpr
    linarith only [hrl1, hepsilon1]
  have hupper : 32 * r * l / epsilon ≤ 32 * K * Z ^ 5 := by
    calc
      _ = 32 * (r * l) * (1 / epsilon) := by ring
      _ ≤ 32 * Z * (K * Z ^ 4) := by gcongr
      _ = _ := by ring
  have hlog : log (32 * r * l / epsilon) ≤ log (32 * K * Z ^ 5) :=
    log_le_log (by positivity) hupper
  have hsplit : log (32 * K * Z ^ 5) = log (32 * K) + log (Z ^ 5) :=
    log_mul (by positivity) (by positivity)
  refine ⟨?_, ?_⟩
  · dsimp only [b]
    linarith [log_nonneg hgInv, log_nonneg harg]
  · dsimp only [b, b0]
    rw [hsplit] at hlog
    linarith only [hlog]

/-- A monotone logarithmic reference profile gives one explicit natural-power
bound on the reference bond. The coefficient and exponent precede the
accuracy factor. Supporting ALVV, arXiv:1602.08828v2, proof of `t:alg1`,
lines 1801–1817. -/
theorem reference_profile_polynomial_bound
    {K0 K a0 a1 b b0 B X : ℝ} (hK0 : 0 ≤ K0) (hK : K0 ≤ K)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb : 1 ≤ b) (hb0 : 1 ≤ b0)
    (hB : 0 < B) (hX : 1 ≤ X) (hbx : b ≤ b0 + log X)
    (hlog : log B ≤ K0 * (a0 + a1 * b ^ (3 / 4 : ℝ)) * (1 + log b)) :
    B ≤ exp (K * (a0 + 5 * a1) * b0) * X ^ Nat.ceil (K * (a0 + 5 * a1)) := by
  have hK' : 0 ≤ K := hK0.trans hK
  apply reference_bound_le_nat_power hK' ha0 ha1 hb0 hB hX
  have hbpos : 0 < b := by linarith only [hb]
  have hpow : b ^ (3 / 4 : ℝ) ≤ (b0 + log X) ^ (3 / 4 : ℝ) :=
    rpow_le_rpow hbpos.le hbx (by norm_num)
  have hlg : log b ≤ log (b0 + log X) := log_le_log hbpos hbx
  have hP : a0 + a1 * b ^ (3 / 4 : ℝ) ≤
      a0 + a1 * (b0 + log X) ^ (3 / 4 : ℝ) :=
    _root_.add_le_add (le_refl a0) (mul_le_mul_of_nonneg_left hpow ha1)
  have hL : 1 + log b ≤ 1 + log (b0 + log X) := _root_.add_le_add (le_refl 1) hlg
  have hP0 : 0 ≤ a0 + a1 * b ^ (3 / 4 : ℝ) := by positivity
  have hL0 : 0 ≤ 1 + log b := by linarith only [log_nonneg hb]
  have hPmax0 : 0 ≤ a0 + a1 * (b0 + log X) ^ (3 / 4 : ℝ) := hP0.trans hP
  calc
    _ ≤ K0 * (a0 + a1 * b ^ (3 / 4 : ℝ)) * (1 + log b) := hlog
    _ ≤ K * (a0 + a1 * b ^ (3 / 4 : ℝ)) * (1 + log b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hP0) hL0
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hP hK') hL hL0 (mul_nonneg hK' hPmax0)

end Real
