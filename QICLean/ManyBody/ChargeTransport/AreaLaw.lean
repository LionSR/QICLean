/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ModeBound
public import QICLean.ManyBody.Sites.Lattice.CutMoment
import Mathlib.Tactic.Ring

/-!
# Cut estimates for the fluctuations of a conserved charge

Subtract zero or the full conserved charge on each support, choosing
the smaller side of the cut. Each crossing term pays the **square**
of its cut multiplicity. Every term on either side pays zero. Even the
symmetry of the individual terms follows from global conservation.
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

/-- The charge profile of the region `D`. -/
noncomputable def cutMode (D : Finset V) (x : V) : ℂ := if x ∈ D then 1 else 0

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem chargeMode_cutMode (q : V → Op) (D : Finset V) :
    chargeMode q (cutMode D) = regionCharge q D := by
  simp [chargeMode, cutMode, ite_smul, regionCharge]

/-- The best of the two constant charge backgrounds on a support. -/
noncomputable def cutCenter (D S : Finset V) : ℂ :=
  if (S ∩ D).card ≤ (S \ D).card then 0 else 1

omit [Fintype V] in
theorem modeCost_cutMode (D S : Finset V) (m : ℝ) :
    modeCost S (fun _ ↦ m) (cutMode D) (cutCenter D S) = cutMultiplicity D S * m := by
  have he : S.filter (· ∈ D) = S ∩ D := by ext; simp
  have hf : S.filter (· ∉ D) = S \ D := by ext; simp
  unfold cutCenter cutMultiplicity modeCost cutMode
  split_ifs with h
  · rw [min_eq_left h, ← he, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ D <;> simp [hx]
  rw [min_eq_right (le_of_not_ge h), ← hf, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ D <;> simp [hx]

namespace IsOnSiteObservable

variable [Fintype ι] {m E δ : ℝ} {c : V → ℂ} {Ω : EuclideanSpace ℂ (Config X)}

/-- A single boundary budget for the current and a quadratic one for its
commutator with the regional charge. -/
theorem regionCharge_commutator_bounds
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (D : Finset V) (z : ι → ℂ) :
    let w := fun i ↦ ‖Φ.term i - z i • 1‖
    let Q := regionCharge q D
    ‖Φ.hamiltonian * Q - Q * Φ.hamiltonian‖ ≤ 2 * m * cutMoment T D w 1 ∧
      ‖doubleCommutator Φ.hamiltonian Q‖ ≤ 4 * m ^ 2 * cutMoment T D w 2 := by
  have he := hq.mode_commutator_bounds hc (r := fun _ ↦ m) hm (cutMode D)
    (fun i ↦ cutCenter D (T i)) z
  simp only [chargeMode_cutMode, modeCost_cutMode] at he
  dsimp only
  rw [cutMoment_eq_sum _ _ _ (by decide : 0 < 1), cutMoment_eq_sum _ _ _ (by decide : 0 < 2)]
  refine ⟨he.1.trans_eq ?_, he.2.trans_eq ?_⟩ <;>
    rw [Finset.mul_sum, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Charge fluctuation area law**, with the sharp factor two for
the squared distances of the charges to scalars. -/
theorem variance_regionCharge_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (D : Finset V) (z : ι → ℂ) :
    δ * vectorVariance Ω (regionCharge q D) ≤
      2 * m ^ 2 * cutMoment T D (fun i ↦ ‖Φ.term i - z i • 1‖) 2 := by
  have he := (h.variance_le_doubleCommutator hH hδ (hq.isHermitian_regionCharge D)
    hΩ hline).trans (hq.regionCharge_commutator_bounds hc hm D z).2
  linarith

/-- Ground-to-excited fluctuations at arbitrary degeneracy. -/
theorem ground_regionCharge_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (D : Finset V) (z : ι → ℂ) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    δ * ‖(1 - P) * regionCharge q D * P‖ ^ 2 ≤
      2 * m ^ 2 * cutMoment T D (fun i ↦ ‖Φ.term i - z i • 1‖) 2 := by
  have he := (h.norm_ground_transition_sq_le_doubleCommutator hH hδ
    (hq.isHermitian_regionCharge D)).trans (hq.regionCharge_commutator_bounds hc hm D z).2
  dsimp only
  linarith

end IsOnSiteObservable

end ManyBody
