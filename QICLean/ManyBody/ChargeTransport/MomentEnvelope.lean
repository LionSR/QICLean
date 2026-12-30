/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.PhaseDiameter
public import QICLean.Analysis.Norm.ChordEnvelope

/-!
# Optimal moment bounds for a conserved density

One range moment gives the sharp power coefficient. With the total
strength available as well, the optimal answer crosses over from the
fractional power to a lattice sine, then saturates. The estimates only
use pairwise angular differences modulo whole turns.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : V → Matrix (Config X) (Config X) ℂ} {D S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
local notation "Op" => Matrix (Config X) (Config X) ℂ

open Finset Real

namespace IsOnSiteObservable

variable [Fintype ι] {m E δ : ℝ} {c : V → ℂ} {Ω : EuclideanSpace ℂ (Config X)} [Nonempty V]
  {J : ℝ} {z : ι → ℂ} {ν k L : ℝ} {R : ι → ℝ}

/-- **Optimal coefficient for one moment.** For `0 < ν < 2` the
coefficient `chordConstant ν` is strictly smaller than one. -/
theorem structureFactor_le_sharp_moment
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hν : ν ∈ Set.Icc 0 2)
    (θ : V → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (|k| * R i))
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (R i ^ ν * ‖Φ.term i - z i • 1‖) ≤ J) :
    δ * staticStructureFactor Ω q θ ≤
      2 * m ^ 2 * J * (chordConstant ν * (|k| / 2) ^ ν) := by
  rw [mul_assoc _ J, mul_comm J]
  have h₁ (i) := mul_nonneg (abs_nonneg k) (hR i)
  refine hq.structureFactor_le_wrapped_weights hc hm hH h hδ hΩ hline θ h₁ hd
    (fun i ↦ arcRadius_sq_le_chordConstant (h₁ i) hν) (z := z) (fun x ↦ ?_)
  have hC := chordConstant_pos hν
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ le_of_eq ?_
  rw [mul_div_right_comm, Real.mul_rpow (by positivity) (hR i)]
  ring

/-- **Exact two-budget bound.** Assume the site strength is at most
`J` and the order-`ν` moment is at most `J L^ν`. Both are upper bounds.
No condition on a maximum range is required. -/
theorem structureFactor_le_envelope
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hν : ν ∈ Set.Ioc 0 2) (hL : 0 ≤ L)
    (θ : V → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (|k| * R i))
    (h₀ : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (R i ^ ν * ‖Φ.term i - z i • 1‖) ≤ J * L ^ ν) :
    δ * staticStructureFactor Ω q θ ≤
      2 * m ^ 2 * J * chordEnvelope ν (|k| / 2 * L) := by
  rw [mul_assoc _ J]
  let u (i : ι) := |k| / 2 * R i
  let w (i : ι) := (T i).card * ‖Φ.term i - z i • 1‖
  have hu (i) : 0 ≤ u i := mul_nonneg (by positivity) (hR i)
  have he (i) : |k| * R i = 2 * u i := by unfold u; ring
  refine hq.structureFactor_le_wrapped_weights hc hm hH h hδ hΩ hline θ
    (fun i ↦ mul_nonneg (abs_nonneg k) (hR i)) hd (fun _ ↦ le_rfl) (z := z) (fun x ↦ ?_)
  have h₁ : ∑ i ∈ univ.filter (fun i ↦ x ∈ T i), w i * u i ^ ν ≤
      J * (|k| / 2 * L) ^ ν := by
    rw [Real.mul_rpow (by positivity) hL, mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x) (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ ↦ le_of_eq ?_
    unfold w u
    rw [Real.mul_rpow (by positivity) (hR i)]; ring
  refine le_trans ?_ (sum_chord_le_envelope hν (by positivity)
    (fun i _ ↦ by positivity) (fun i _ ↦ hu i) (h₀ x) h₁)
  refine sum_le_sum fun i _ ↦ le_of_eq ?_
  rw [he]
  ring

/-- For a second moment, the full finite-range bound holds with the
root-mean-square range in place of a hard cutoff. -/
theorem structureFactor_le_rms
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hL : 0 ≤ L)
    (θ : V → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (|k| * R i))
    (h₀ : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (R i ^ 2 * ‖Φ.term i - z i • 1‖) ≤ J * L ^ 2) :
    δ * staticStructureFactor Ω q θ ≤
      2 * m ^ 2 * J * arcRadius (|k| * L) ^ 2 := by
  have he := hq.structureFactor_le_envelope hc hm hH h hδ hΩ hline
    (ν := 2) ⟨by norm_num, le_rfl⟩ hL θ hR hd h₀ (by simpa only [Real.rpow_two])
  rwa [chordEnvelope_two (by positivity), show 2 * (|k| / 2 * L) = |k| * L by ring] at he

/-- The sharp single-moment coefficient in the first harmonic test. -/
theorem gap_le_sharp_moment
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hν : ν ∈ Set.Icc 0 2) {A p : ℝ} (ha : 0 < A) (hL : 0 < L)
    (θ : V → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (|2 * π / L| * R i))
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (R i ^ ν * ‖Φ.term i - z i • 1‖) ≤ J)
    (hS : A / L ^ p ≤ staticStructureFactor Ω q θ) :
    δ ≤ 2 * m ^ 2 * J * chordConstant ν * π ^ ν / A * L ^ (p - ν) := by
  have he := (mul_le_mul_of_nonneg_left hS hδ).trans
    (hq.structureFactor_le_sharp_moment hc hm hH h hδ hΩ hline hν θ hR hd hs)
  rw [abs_of_pos (by positivity), show 2 * π / L / 2 = π / L by ring,
    Real.div_rpow pi_pos.le hL.le] at he
  refine ((le_div_iff₀ (by positivity : 0 < A / L ^ p)).mpr he).trans_eq ?_
  rw [Real.rpow_sub hL, div_div_eq_mul_div]
  ring

end IsOnSiteObservable

end ManyBody
