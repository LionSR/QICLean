/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Fluctuations
public import QICLean.ManyBody.ChargeTransport.AreaLaw

/-!
# Termwise currents at a cut

On-site spectra can be arbitrary. Center both the site charges and the
interaction terms before estimating their commutators. A term pays the
smaller number of its sites on either side of the cut. The weighted
version includes the cost of spreading each current.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {Γ D : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T} {i : ι}
  {m : ℝ} {c : V → ℂ} {z : ι → ℂ} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace IsOnSiteObservable

theorem commute_chargeCurrent (hq : IsOnSiteObservable q)
    (hc : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) :
    Commute (chargeCurrent Φ (regionCharge q) Γ i) (regionCharge q Finset.univ) := by
  have hg := hq.commute_regionCharge Γ Finset.univ
  exact ((hc.mul_left hg).sub_left (hg.mul_left hc)).smul_left _

/-- The current out of a cut only costs the minority side on this term,
even after arbitrary scalar shifts. -/
theorem norm_chargeCurrent_le_cut (hq : IsOnSiteObservable q)
    (hc : Commute (Φ.term i) (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (Γ : Finset V) (a : ℂ) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * (‖Φ.term i - a • 1‖ * cutMultiplicity Γ (T i)) := by
  have he := (hq.mode_commutator_single (Φ.mem i) hc (cutMode Γ) (cutCenter Γ (T i)) a
    (norm_localMode_le (r := fun _ ↦ m) hm _ _ _)).1
  rw [chargeMode_cutMode, modeCost_cutMode] at he
  rw [chargeCurrent, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact he.trans_eq (by ring)

variable [Fintype ι] {I : Finset ι}

/-- Only a cover of the crossing terms is needed to recover the current
of a region. The sign converts the outgoing current to the derivative. -/
theorem sum_neg_chargeCurrent
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hI : ∀ i, i ∉ I → T i ⊆ Γ ∨ Disjoint (T i) Γ) :
    ∑ i ∈ I, -chargeCurrent Φ (regionCharge q) Γ i =
      Complex.I • (Φ.hamiltonian * regionCharge q Γ - regionCharge q Γ * Φ.hamiltonian) := by
  rw [Finset.sum_neg_distrib, Finset.sum_subset (Finset.subset_univ I)
    (fun i _ hi ↦ hq.chargeCurrent_eq_zero (hc i) (hI i hi)), sum_chargeCurrent, neg_smul, neg_neg]

/-- A boundary sum with arbitrary nonnegative source costs. -/
theorem sum_weight_norm_chargeCurrent_le
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (Γ : Finset V) (I : Finset ι) :
    ∑ i ∈ I, g i * ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * cutMoment T Γ (fun i ↦ g i * w i) 1 := by
  rw [cutMoment_eq_sum _ _ _ (by decide : 0 < 1), Finset.mul_sum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun i _ _ ↦ mul_nonneg (hg i) (norm_nonneg _))).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [pow_one]
  refine (mul_le_mul_of_nonneg_left (hq.norm_chargeCurrent_le_cut (hc i) hm Γ (z i))
    (hg i)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i) (hg i)) (Nat.cast_nonneg _))
    (by positivity : 0 ≤ 2 * m))
  exact le_of_eq (by ring)

theorem sum_norm_chargeCurrent_le
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m) (Γ : Finset V) (I : Finset ι) :
    ∑ i ∈ I, ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤ 2 * m * cutMoment T Γ w 1 := by
  simpa only [one_mul] using hq.sum_weight_norm_chargeCurrent_le hc hm hw hm₀
    (g := fun _ ↦ 1) (fun _ ↦ zero_le_one) Γ I

end IsOnSiteObservable

end ManyBody
