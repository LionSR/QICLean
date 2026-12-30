/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.StructureFactor
import QICLean.Analysis.Norm.ObservableDiameter
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Charge modes with half-diameter in place of a covering radius

Real on-site observables commute. After subtracting the weighted mean
of the profile on each support, the norm costs at most half the
diameter times the sum of the charge radii. This also covers phase
profiles with no consistent short lift.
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

open Finset

namespace IsOnSiteObservable

variable [Fintype ι] {r : V → ℝ} {c : V → ℂ} {E δ : ℝ}
  {Ω : EuclideanSpace ℂ (Config X)}

omit [Fintype V] [DecidableEq V] in
private theorem exists_zero_sum (S : Finset V) (f : V → ℂ) (hr : ∀ v, 0 ≤ r v) :
    ∃ a : ℂ, ∑ i ∈ S, r i • (f i - a) = 0 := by
  by_cases hz : ∑ i ∈ S, r i = 0
  · have he := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hr i)).mp hz
    exact ⟨0, sum_eq_zero fun i hi ↦ by rw [he i hi, zero_smul]⟩
  refine ⟨(∑ i ∈ S, r i)⁻¹ • ∑ i ∈ S, r i • f i, ?_⟩
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, smul_inv_smul₀ hz, sub_self]

/-- A profile on a single term can be centered at a cost given by
its half-diameter, even if no disk of that radius encloses the support. -/
theorem exists_localMode_le_diameter (hq : IsOnSiteObservable q)
    (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v) {f : V → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ 2 * b) :
    ∃ a : ℂ, ‖localMode q S f (fun v ↦ (c v).re) a‖ ≤ (∑ v ∈ S, r v) * b := by
  obtain ⟨a, ha⟩ := exists_zero_sum S f (r := r) (fun v ↦ (norm_nonneg _).trans (hr v))
  refine ⟨a, ?_⟩
  unfold localMode
  refine (Matrix.norm_sum_smul_le_half_diameter (r := r) (D := 2 * b) ?_ ?_ ?_ ha
    (by positivity) ?_).trans_eq (by ring)
  · exact fun i _ ↦ (hq.isHermitian i).sub_smul_one (Complex.conj_ofReal _)
  · intro i _ j _
    exact ((hq.commute i j).sub_right ((Commute.one_right _).smul_right _)).sub_left
      ((Commute.one_left _).smul_left _)
  · exact fun i _ ↦ ((hq.isHermitian i).norm_sub_re_le (c i)).trans (hr i)
  · intro i hi j hj
    rw [sub_sub_sub_cancel_right]
    exact hd i hi j hj

/-- Uniform control by pairwise differences of the profile. -/
theorem mode_commutator_diameter
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v)
    {f : V → ℂ} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ‖f x - f y‖ ≤ 2 * b i)
    (z : ι → ℂ) :
    ‖Φ.hamiltonian * chargeMode q f - chargeMode q f * Φ.hamiltonian‖ ≤
      2 * ∑ i, ((∑ v ∈ T i, r v) * b i) * ‖Φ.term i - z i • 1‖ ∧
    ‖doubleCommutator Φ.hamiltonian (chargeMode q f)‖ ≤
      4 * ∑ i, ((∑ v ∈ T i, r v) * b i) ^ 2 * ‖Φ.term i - z i • 1‖ := by
  choose a ha using fun i ↦ hq.exists_localMode_le_diameter hr (hb i) (hd i)
  exact hq.mode_commutator_bounds_of_norm hc f a z ha

/-- A sharp complex variance bound from half-diameters of the profile. -/
theorem variance_chargeMode_le_diameter
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    {f : V → ℂ} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ‖f x - f y‖ ≤ 2 * b i)
    (z : ι → ℂ) :
    δ * vectorVariance Ω (chargeMode q f) ≤
      2 * ∑ i, ((∑ v ∈ T i, r v) * b i) ^ 2 * ‖Φ.term i - z i • 1‖ := by
  have he := (h.variance_le_of_normal hH hδ (hq.normal_chargeMode f) hΩ hline).trans
    (hq.mode_commutator_diameter hc hr hb hd z).2
  linarith

/-- Site budget in terms of pairwise distances only, for arbitrary profiles. -/
theorem variance_chargeMode_le_of_site {m J : ℝ} {z : ι → ℂ}
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    {f : V → ℂ} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ‖f x - f y‖ ≤ 2 * b i)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * (b i ^ 2 * ‖Φ.term i - z i • 1‖) ≤ J) :
    δ * vectorVariance Ω (chargeMode q f) ≤
      2 * m ^ 2 * (Fintype.card V * J) := by
  refine (hq.variance_chargeMode_le_diameter hc hm hH h hδ hΩ hline hb hd z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sq_card_mul_le_of_site T _ hs)
    (by positivity : 0 ≤ 2 * m ^ 2))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact sum_le_sum fun i _ ↦ by rw [sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)

end IsOnSiteObservable

end ManyBody
