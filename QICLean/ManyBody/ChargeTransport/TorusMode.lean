/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.AcousticBound
public import QICLean.ManyBody.ChargeTransport.MomentEnvelope
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
import Mathlib.Tactic.FieldSimp

/-!
# Fourier modes of rectangular tori

Bound the structure factor using the largest component of the wave
vector and the actual graph diameters, including terms across a seam.
Every direction gives a finite-size gap test at its first harmonic.
-/

@[expose] public section

open Finset Real Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d : ℕ} {L : Fin d → ℕ} [∀ i, NeZero (L i)]

/-- Real phase of a torus character. Either choice of representative
at the antipodal point gives the same mode. -/
noncomputable def torusWaveAngle (L : Fin d → ℕ) (p : Fin d → ℤ)
    (x : ∀ i, ZMod (L i)) : ℝ :=
  ∑ j, 2 * π * p j / L j * (x j).valMinAbs

private theorem circle_diff {N : ℕ} [NeZero N] (x y : ZMod N) (p : ℤ) :
    ∃ n : ℤ, 2 * π * p / N * x.valMinAbs - 2 * π * p / N * y.valMinAbs - n * (2 * π) =
      2 * π * p / N * (x - y).valMinAbs := by
  have he : ((x.valMinAbs - y.valMinAbs - (x - y).valMinAbs : ℤ) : ZMod N) = 0 := by
    simp [ZMod.coe_valMinAbs]
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have ht : (x.valMinAbs : ℝ) - y.valMinAbs - (x - y).valMinAbs = N * (a : ℝ) := by
    exact_mod_cast ha
  refine ⟨p * a, ?_⟩
  rw [Int.cast_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  linear_combination (p : ℝ) * ht

/-- Graph distance controls the phase without unwrapping any coordinate
of the entire torus. -/
theorem phaseWithin_torusWaveAngle (p : Fin d → ℤ) {k : ℝ} (hk : 0 ≤ k)
    (hp : ∀ j, |2 * π * p j / L j| ≤ k)
    {x y : ∀ i, ZMod (L i)} {r : ℕ} (hd : (rectangularTorusGraph L).edist x y ≤ r) :
    PhaseWithin (torusWaveAngle L p x) (torusWaveAngle L p y) (k * r) := by
  rw [SimpleGraph.edist_comm, rectangularTorusGraph.edist, Nat.cast_le] at hd
  choose n hn using fun i ↦ circle_diff (x i) (y i) (p i)
  refine ⟨∑ i, n i, ?_⟩
  rw [torusWaveAngle, torusWaveAngle, Int.cast_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hk)
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)

namespace IsOnSiteObservable

variable {ι : Type*} [Fintype ι] {T : ι → Finset (∀ i, ZMod (L i))}
  {X : (∀ i, ZMod (L i)) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : (∀ i, ZMod (L i)) → Matrix (Config X) (Config X) ℂ}
  {c : (∀ i, ZMod (L i)) → ℂ} {m E δ J ν k : ℝ}
  {Ω : EuclideanSpace ℂ (Config X)} {Φ : Interaction X T}
  {z : ι → ℂ} {R : ι → ℕ}

/-- All Fourier modes at once, in any dimension and aspect ratio. -/
theorem structureFactor_torus
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hν : 0 ≤ ν) (hν' : ν ≤ 2)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (rectangularTorusGraph L).edist x y ≤ R i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i : ℝ) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J)
    (p : Fin d → ℤ) (hk : 0 ≤ k) (hp : ∀ j, |2 * π * p j / L j| ≤ k) :
    δ * staticStructureFactor Ω q (torusWaveAngle L p) ≤ 2 * m ^ 2 * J * (k / 2) ^ ν := by
  have he := hq.structureFactor_le_periodic hc hm hm₀ hH h hδ hΩ hline (torusWaveAngle L p)
    (k := k) hν hν' (R := fun i ↦ R i) (fun _ ↦ Nat.cast_nonneg _) (fun i x hx y hy ↦
      by rw [abs_of_nonneg hk]; exact phaseWithin_torusWaveAngle p hk hp (hd i x hx y hy)) hs
  rwa [abs_of_nonneg hk] at he

/-- A lower bound on one connected first harmonic forces a gap upper
bound depending only on the period along that axis. -/
theorem gap_le_of_torus_peak
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hν : 0 ≤ ν) (hν' : ν ≤ 2)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (rectangularTorusGraph L).edist x y ≤ R i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i : ℝ) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J)
    (j : Fin d) {a b : ℝ} (ha : 0 < a)
    (hS : a / (L j : ℝ) ^ b ≤ staticStructureFactor Ω q (torusWaveAngle L (Pi.single j 1))) :
    δ ≤ 2 * m ^ 2 * J * π ^ ν / a * (L j : ℝ) ^ (b - ν) := by
  have hp (i) : |2 * π * (Pi.single j 1 : Fin d → ℤ) i / L i| ≤ |2 * π / L j| := by
    rcases eq_or_ne i j with rfl | hne
    · simp
    simp [Pi.single_eq_of_ne hne]
  exact hq.gap_le_of_periodic_mode hc hm hm₀ hH h hδ hΩ hline _ hν hν'
    (R := fun i ↦ R i) (fun _ ↦ Nat.cast_nonneg _)
    (fun i x hx y hy ↦ phaseWithin_torusWaveAngle _ (abs_nonneg _) hp (hd i x hx y hy))
    hs ha (Nat.cast_pos.mpr (NeZero.pos (L j))) hS

/-- Exact two-budget profile with the graph distance on a torus.
The scale `r` is a moment radius and can be smaller than the maximum
diameter. -/
theorem structureFactor_torus_envelope
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hν : ν ∈ Set.Ioc 0 2) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (rectangularTorusGraph L).edist x y ≤ R i)
    (h₀ : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i : ℝ) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J * r ^ ν)
    (p : Fin d → ℤ) (hk : 0 ≤ k) (hp : ∀ j, |2 * π * p j / L j| ≤ k) :
    δ * staticStructureFactor Ω q (torusWaveAngle L p) ≤
      2 * m ^ 2 * J * chordEnvelope ν (k / 2 * r) := by
  have he := hq.structureFactor_le_envelope hc hm hH h hδ hΩ hline hν hr
    (torusWaveAngle L p) (k := k) (R := fun i ↦ R i) (fun _ ↦ Nat.cast_nonneg _)
    (fun i x hx y hy ↦ by
      rw [abs_of_nonneg hk]
      exact phaseWithin_torusWaveAngle p hk hp (hd i x hx y hy)) h₀ hs
  rwa [abs_of_nonneg hk] at he

end IsOnSiteObservable

end ManyBody
