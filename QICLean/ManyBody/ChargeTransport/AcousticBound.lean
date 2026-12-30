/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.StructureFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QICLean.Analysis.Norm.WrappedArc
import Mathlib.Tactic.Ring

/-!
# A finite-size gap bound from charge fluctuations

An interaction moment of order `ν ∈ [0,2]` gives `δ S(k) = O(|k|^ν)`.
Hence structure factor at least `A L^(-p)` at the first harmonic
forces the gap to be at most of order `L^(p-ν)`. No translation
invariance of the Hamiltonian or charge is required.
-/

@[expose] public section

open Finset Real

/-- Interpolate the lattice chord between its cap and its quadratic
small-angle limit, including both endpoints. -/
theorem Real.wrappedRadius_sq_le_rpow {x ν : ℝ} (hx : 0 ≤ x) (hν : 0 ≤ ν) (hν' : ν ≤ 2) :
    wrappedRadius x ^ 2 ≤ (x / 2) ^ ν := by
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_ge' (wrappedRadius_nonneg hx)
    (wrappedRadius_le_one x) hν hν').trans
      (Real.rpow_le_rpow (wrappedRadius_nonneg hx) (wrappedRadius_le_half hx) hν)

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
  {J ν : ℝ} {R : ι → ℝ} {z : ι → ℂ}

/-- Control of an arbitrary wave from angular differences modulo whole
turns. The same numerical constant works on both sides of a seam. -/
theorem structureFactor_le_periodic
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {k : ℝ} (hν : 0 ≤ ν) (hν' : ν ≤ 2) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (|k| * R i))
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J) :
    δ * staticStructureFactor Ω q θ ≤
      2 * m ^ 2 * J * (|k| / 2) ^ ν := by
  rw [mul_assoc _ J, mul_comm J]
  have hh (i) : 0 ≤ |k| * R i := mul_nonneg (abs_nonneg _) (hR i)
  refine hq.structureFactor_le_of_disk hc hm hm₀ hH h hδ hΩ hline θ
    (z := z) (fun i ↦ Complex.exists_wrapped_center (T i) θ (hh i) (hd i)) ?_
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x)
    (Real.rpow_nonneg (by positivity : 0 ≤ |k| / 2) ν))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have he := wrappedRadius_sq_le_rpow (hh i) hν hν'
  rw [mul_div_right_comm, Real.mul_rpow (by positivity) (hR i)] at he
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (norm_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **Fractional oscillator-strength bound.** The local moment is along
the measuring coordinate `u`. It may be substantially smaller than a
moment in the ambient metric. -/
theorem structureFactor_le_rpow
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (u : V → ℝ) (hν : 0 ≤ ν) (hν' : ν ≤ 2) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |u x - u y| ≤ R i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J)
    (k : ℝ) : δ * staticStructureFactor Ω q (fun x ↦ k * u x) ≤
      2 * m ^ 2 * J * (|k| / 2) ^ ν := by
  refine hq.structureFactor_le_periodic hc hm hm₀ hH h hδ hΩ hline _ hν hν' hR ?_ hs
  intro i x hx y hy
  refine PhaseWithin.of_abs_sub_le ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hd i x hx y hy) (abs_nonneg k)

/-- For finite range or a finite second moment this is a quadratic
bound at small wave number. -/
theorem structureFactor_le_sq
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (u : V → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |u x - u y| ≤ R i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (R i ^ 2 * ‖Φ.term i - z i • 1‖) ≤ J)
    (k : ℝ) : δ * staticStructureFactor Ω q (fun x ↦ k * u x) ≤
      m ^ 2 * J * k ^ 2 / 2 := by
  refine (hq.structureFactor_le_rpow hc hm hm₀ hH h hδ hΩ hline u
    zero_le_two le_rfl hR hd (z := z) (J := J) (by simpa only [Real.rpow_two]) k).trans_eq ?_
  rw [Real.rpow_two, div_pow, sq_abs]
  ring

/-- First harmonic criterion on a periodic lattice with possibly
long-range interactions. -/
theorem gap_le_of_periodic_mode
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (θ : V → ℝ) {A L p : ℝ} (hν : 0 ≤ ν) (hν' : ν ≤ 2) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, PhaseWithin (θ x) (θ y) (|2 * π / L| * R i))
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J)
    (ha : 0 < A) (hL : 0 < L)
    (hS : A / L ^ p ≤ staticStructureFactor Ω q θ) :
    δ ≤ 2 * m ^ 2 * J * π ^ ν / A * L ^ (p - ν) := by
  have he := (mul_le_mul_of_nonneg_left hS hδ).trans
    (hq.structureFactor_le_periodic hc hm hm₀ hH h hδ hΩ hline θ hν hν' hR hd hs)
  rw [abs_of_pos (by positivity), show 2 * π / L / 2 = π / L by ring,
    Real.div_rpow pi_pos.le hL.le] at he
  refine ((le_div_iff₀ (by positivity : 0 < A / L ^ p)).mpr he).trans_eq ?_
  rw [Real.rpow_sub hL, div_div_eq_mul_div]
  ring

/-- **Gap closing at a soft mode.** If `p < ν` this is a vanishing
upper bound as the wavelength grows. The bound allows negative `p`,
including a peak growing in proportion to volume. -/
theorem gap_le_of_structureFactor
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hm₀ : 0 ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (u : V → ℝ) (hν : 0 ≤ ν) (hν' : ν ≤ 2) (hR : ∀ i, 0 ≤ R i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |u x - u y| ≤ R i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ((R i) ^ ν * ‖Φ.term i - z i • 1‖) ≤ J)
    {A L p : ℝ} (ha : 0 < A) (hL : 0 < L)
    (hS : A / L ^ p ≤ staticStructureFactor Ω q (fun x ↦ (2 * π / L) * u x)) :
    δ ≤ 2 * m ^ 2 * J * π ^ ν / A * L ^ (p - ν) := by
  refine hq.gap_le_of_periodic_mode hc hm hm₀ hH h hδ hΩ hline _ hν hν' hR ?_ hs ha hL hS
  intro i x hx y hy
  refine PhaseWithin.of_abs_sub_le ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hd i x hx y hy) (abs_nonneg _)

end IsOnSiteObservable

end ManyBody
