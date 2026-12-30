/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ModeBound
public import QICLean.Analysis.Norm.PhaseArc
import Mathlib.Tactic.Ring

/-!
# Oscillator strength and the static structure factor

Center the phases on each support at the midpoint of the enclosing
chord. This keeps the full lattice sine in the structure factor and
removes all volume dependence after division by the number of sites.
The angular oscillation can vary from one support to another.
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

/-- A density wave with a prescribed phase at each site. -/
noncomputable def chargeWave (q : V → Op) (θ : V → ℝ) : Op :=
  chargeMode q fun x ↦ Complex.exp (θ x * Complex.I)

/-- Connected static structure factor per site, including the
subtraction of the coherent part. -/
noncomputable def staticStructureFactor (Ω : EuclideanSpace ℂ (Config X))
    (q : V → Op) (θ : V → ℝ) : ℝ :=
  vectorVariance Ω (chargeWave q θ) / Fintype.card V

variable [Fintype ι] {m E δ : ℝ} {c : V → ℂ} {Ω : EuclideanSpace ℂ (Config X)} {J : ℝ} {z : ι → ℂ}

theorem staticStructureFactor_nonneg (Ω : EuclideanSpace ℂ (Config X))
    (q : V → Op) (θ : V → ℝ) : 0 ≤ staticStructureFactor Ω q θ :=
  div_nonneg (vectorVariance_nonneg _ _) (Nat.cast_nonneg _)

/-- Sum a size-weighted local strength over the lattice. -/
theorem sum_sq_card_mul_le_of_site (T : ι → Finset V) (w : ι → ℝ)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i), (T i).card * w i ≤ J) :
    ∑ i, (T i).card ^ 2 * w i ≤ Fintype.card V * J := by
  have hb := sum_le_sum (s := univ) (fun x _ ↦ hs x)
  rw [sum_const, card_univ, nsmul_eq_mul] at hb
  simp only [Finset.sum_filter] at hb
  rw [Finset.sum_comm] at hb
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, show univ.filter (· ∈ T i) = T i by ext; simp,
    Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

namespace IsOnSiteObservable

/-- Enclose the phases separately on each support, with no need
for a common branch of the argument. -/
theorem variance_chargeWave_le_of_disk
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) (z : ι → ℂ) {R : ι → ℝ}
    (hd : ∀ i, ∃ a : ℂ, ∀ x ∈ T i, ‖Complex.exp (θ x * Complex.I) - a‖ ≤ R i) :
    δ * vectorVariance Ω (chargeWave q θ) ≤ 2 * m ^ 2 *
      ∑ i, (T i).card ^ 2 * (R i ^ 2 * ‖Φ.term i - z i • 1‖) := by
  choose a ha using hd
  let f := fun x ↦ Complex.exp (θ x * Complex.I)
  refine (hq.variance_chargeMode_le hc (r := fun _ ↦ m) hm hH h hδ hΩ hline f a z).trans ?_
  rw [mul_assoc, Finset.mul_sum (a := m ^ 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) zero_le_two
  have hn : 0 ≤ modeCost (T i) (fun _ ↦ m) f (a i) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hm₀
  have ht : modeCost (T i) (fun _ ↦ m) f (a i) ≤ (T i).card * (R i * m) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (ha i x hx) hm₀
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ht 2) (norm_nonneg _)).trans_eq (by ring)

/-- Local strength weighted by the squared radii of any covering disks
on the interaction supports. -/
theorem structureFactor_le_of_disk [Nonempty V]
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {R : ι → ℝ}
    (hd : ∀ i, ∃ a : ℂ, ∀ x ∈ T i, ‖Complex.exp (θ x * Complex.I) - a‖ ≤ R i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (R i ^ 2 * ‖Φ.term i - z i • 1‖) ≤ J) :
    δ * staticStructureFactor Ω q θ ≤ 2 * m ^ 2 * J := by
  rw [staticStructureFactor, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (hq.variance_chargeWave_le_of_disk hc hm hm₀ hH h hδ hΩ hline θ z hd).trans ?_
  rw [mul_assoc _ J, mul_comm J]
  exact mul_le_mul_of_nonneg_left (sum_sq_card_mul_le_of_site T _ hs) (by positivity)

/-- **Mode-resolved oscillator strength.** The term-dependent bounds
`b i` may vary with the support. -/
theorem variance_chargeWave_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) (z : ι → ℂ) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |θ x - θ y| ≤ b i) :
    δ * vectorVariance Ω (chargeWave q θ) ≤ 2 * m ^ 2 *
      ∑ i, (T i).card ^ 2 * (arcRadius (b i) ^ 2 * ‖Φ.term i - z i • 1‖) :=
  hq.variance_chargeWave_le_of_disk hc hm hm₀ hH h hδ hΩ hline θ z
    (fun i ↦ Complex.exists_phase_center (T i) θ (hb i) (hd i))

/-- The structure factor is controlled by the local strength weighted
by the squared chord radius. Long interactions need no common range. -/
theorem structureFactor_le_of_chord [Nonempty V]
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |θ x - θ y| ≤ b i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (arcRadius (b i) ^ 2 * ‖Φ.term i - z i • 1‖) ≤ J) :
    δ * staticStructureFactor Ω q θ ≤ 2 * m ^ 2 * J :=
  hq.structureFactor_le_of_disk hc hm hm₀ hH h hδ hΩ hline θ
    (fun i ↦ Complex.exists_phase_center (T i) θ (hb i) (hd i)) hs

/-- Sharp volume-independent bound at common angular diameter `b`. -/
theorem structureFactor_le [Nonempty V]
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |θ x - θ y| ≤ b)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J) :
    δ * staticStructureFactor Ω q θ ≤ 2 * m ^ 2 * J * arcRadius b ^ 2 := by
  rw [mul_assoc _ J, mul_comm J]
  refine hq.structureFactor_le_of_chord hc hm hm₀ hH h hδ hΩ hline θ
    (z := z) (fun _ ↦ hb) hd fun x ↦ ?_
  have ht := mul_le_mul_of_nonneg_left (hs x) (sq_nonneg (arcRadius b))
  rw [Finset.mul_sum] at ht
  refine le_trans (le_of_eq ?_) ht
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end IsOnSiteObservable

end ManyBody
