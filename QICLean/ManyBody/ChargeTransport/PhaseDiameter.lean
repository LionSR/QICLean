/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ModeDiameter
public import QICLean.Analysis.Norm.WrappedArc

/-!
# The exact lattice sine for wrapped phases

The disk radius may jump to one for three evenly spaced phases. The
operator estimate only needs half the diameter, retaining the lattice
sine all the way up to a half turn. No choice of branch is needed.
-/

@[expose] public section

open Finset Real

/-- Half the chord length costs the sine of half the angular distance. -/
theorem Real.PhaseWithin.chord_le {x y b : ℝ} (h : PhaseWithin x y b) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ 2 * arcRadius b := by
  obtain ⟨n, hn⟩ := h
  have hb := (abs_nonneg _).trans hn
  by_cases hπ : π ≤ b
  · rw [arcRadius, min_eq_right (by linarith), sin_pi_div_two]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (le_of_not_ge hπ) hn
  rw [cos_abs, cos_sub_int_mul_two_pi] at hc
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (arcRadius_nonneg hb))
  rw [Complex.norm_phase_sub_phase_sq, arcRadius, min_eq_left (by linarith), mul_pow,
    sin_sq_eq_half_sub, sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero' ℝ),
    mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  linarith

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : V → Matrix (Config X) (Config X) ℂ} {D S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace IsOnSiteObservable

variable [Fintype ι] {m E δ : ℝ} {c : V → ℂ} {Ω : EuclideanSpace ℂ (Config X)} [Nonempty V]
  {J : ℝ} {z : ι → ℂ}

/-- Site budget using half-diameters, or any stated upper bound on
their squares. -/
theorem structureFactor_le_wrapped_weights
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (b i))
    {w : ι → ℝ} (hw : ∀ i, arcRadius (b i) ^ 2 ≤ w i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (w i * ‖Φ.term i - z i • 1‖) ≤ J) :
    δ * staticStructureFactor Ω q θ ≤ 2 * m ^ 2 * J := by
  rw [staticStructureFactor, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc _ J,
    mul_comm J]
  refine hq.variance_chargeMode_le_of_site hc hm hH h hδ hΩ hline
    (fun i ↦ arcRadius_nonneg (hb i))
    (fun i x hx y hy ↦ (hd i x hx y hy).chord_le) (z := z) (fun x ↦ ?_)
  refine le_trans (sum_le_sum fun i _ ↦ ?_) (hs x)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _))
    (Nat.cast_nonneg _)

/-- **Sharp wrapped sine bound.** Phase differences may use a different
integer for each pair, including triples winding around the circle. -/
theorem structureFactor_le_wrapped
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) b)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J) :
    δ * staticStructureFactor Ω q θ ≤ 2 * m ^ 2 * J * arcRadius b ^ 2 := by
  rw [mul_assoc _ J, mul_comm J]
  refine hq.structureFactor_le_wrapped_weights hc hm hH h hδ hΩ hline θ
    (fun _ ↦ hb) hd (fun _ ↦ le_rfl) (z := z) (fun x ↦ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x) (sq_nonneg _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun _ _ ↦ le_of_eq (by ring)

end IsOnSiteObservable

end ManyBody
