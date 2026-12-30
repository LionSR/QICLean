/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ContinuousSymmetry
public import QICLean.Analysis.TraceInequality.FalkBruch
import QICLean.Analysis.Norm.Commutator

/-!
# Local oscillations of a charge mode

The commutator of a term conserving the total charge with a weighted
charge sees only differences of the weights on its support. Both the
charges and the term can be recentered by arbitrary scalars. Applying
this twice gives a *quadratic* cost in the local oscillation.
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

/-- A complex mode of the charge density, without volume normalization. -/
noncomputable def chargeMode (q : V → Matrix (Config X) (Config X) ℂ) (f : V → ℂ) : Op :=
  ∑ x, f x • q x

/-- Cost of observing a profile on a support, centered independently
on this support. `r x` bounds the distance of `q x` to a scalar. -/
noncomputable def modeCost (S : Finset V) (r : V → ℝ) (f : V → ℂ) (a : ℂ) : ℝ :=
  ∑ x ∈ S, ‖f x - a‖ * r x

/-- Local part of the mode after subtracting a conserved component and
scalar backgrounds. -/
noncomputable def localMode (q : V → Matrix (Config X) (Config X) ℂ)
    (S : Finset V) (f c : V → ℂ) (a : ℂ) : Op :=
  ∑ x ∈ S, (f x - a) • (q x - c x • 1)

theorem norm_localMode_le {r : V → ℝ} {c : V → ℂ} (hr : ∀ v, ‖q v - c v • 1‖ ≤ r v)
    (S : Finset V) (f : V → ℂ) (a : ℂ) : ‖localMode q S f c a‖ ≤ modeCost S r f a := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hr v) (norm_nonneg _)

namespace IsOnSiteObservable

theorem conjTranspose_chargeMode (hq : IsOnSiteObservable q) (f : V → ℂ) :
    (chargeMode q f)ᴴ = chargeMode q (star f) := by
  simp only [chargeMode, conjTranspose_sum, conjTranspose_smul, (hq.isHermitian _).eq,
    Pi.star_apply]

theorem commute_chargeMode (hq : IsOnSiteObservable q) (f g : V → ℂ) :
    Commute (chargeMode q f) (chargeMode q g) :=
  Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦
    ((hq.commute x y).smul_left _).smul_right _

theorem normal_chargeMode (hq : IsOnSiteObservable q) (f : V → ℂ) :
    Commute (chargeMode q f) (chargeMode q f)ᴴ := by
  rw [hq.conjTranspose_chargeMode]
  exact hq.commute_chargeMode _ _

private theorem exterior_commute (hq : IsOnSiteObservable q) {B : Op}
    (hB : B ∈ supportedOperators X S) (x : V) (hx : x ∉ S) : Commute B (q x) :=
  commute_of_mem_supportedOperators_of_disjoint hB (hq.mem x) (by simpa)

theorem commute_regionCharge_support (hq : IsOnSiteObservable q) {B : Op}
    (hB : B ∈ supportedOperators X S) (hc : Commute B (regionCharge q Finset.univ)) :
    Commute B (regionCharge q S) := by
  have he : regionCharge q Finset.univ = regionCharge q S + regionCharge q Sᶜ := by
    rw [← regionCharge_union _ disjoint_compl_right, Finset.union_compl]
  rw [he] at hc
  have ho : Commute B (regionCharge q Sᶜ) := Commute.sum_right _ _ _ fun x hx ↦
    hq.exterior_commute hB x (Finset.mem_compl.mp hx)
  simpa only [add_sub_cancel_right] using hc.sub_right ho

/-- Recenter the profile separately on a single support. -/
theorem commute_mode_sub_local (hq : IsOnSiteObservable q) {B : Op}
    (hB : B ∈ supportedOperators X S) (hc : Commute B (regionCharge q Finset.univ))
    (f c : V → ℂ) (a : ℂ) : Commute B (chargeMode q f - localMode q S f c a) := by
  have he : chargeMode q f - localMode q S f c a =
      (∑ x ∈ Sᶜ, f x • q x) + a • regionCharge q S +
        ∑ x ∈ S, (f x - a) • (c x • (1 : Op)) := by
    rw [chargeMode, ← Finset.sum_add_sum_compl S, localMode, regionCharge, Finset.smul_sum]
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [he]
  refine Commute.add_right (Commute.add_right ?_
    ((hq.commute_regionCharge_support hB hc).smul_right _)) ?_
  · exact Commute.sum_right _ _ _ fun x hx ↦
      (hq.exterior_commute hB x (Finset.mem_compl.mp hx)).smul_right _
  exact Commute.sum_right _ _ _ fun _ _ ↦ ((Commute.one_right _).smul_right _).smul_right _

/-- Centering preserves commutation with all other profiles. -/
theorem commute_chargeMode_localMode (hq : IsOnSiteObservable q) (S : Finset V)
    (f g c : V → ℂ) (a : ℂ) :
    Commute (chargeMode q f) (localMode q S g c a) := by
  refine Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦ ?_
  exact ((hq.commute x y).sub_right ((Commute.one_right _).smul_right _)).smul_left _
    |>.smul_right _

/-- Only a weighted local charge difference enters a conserving commutator. -/
theorem mode_commutator_eq (hq : IsOnSiteObservable q) {B : Op}
    (hB : B ∈ supportedOperators X S) (hc : Commute B (regionCharge q Finset.univ))
    (f c : V → ℂ) (a z : ℂ) :
    B * chargeMode q f - chargeMode q f * B =
      (B - z • 1) * localMode q S f c a - localMode q S f c a * (B - z • 1) := by
  have ht := (hq.commute_mode_sub_local hB hc f c a).eq
  rw [Matrix.mul_sub, Matrix.sub_mul] at ht
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, sub_sub_sub_cancel_right]
  rw [← sub_eq_zero, sub_sub_sub_comm, ht, sub_self]

/-- The same centering applies to the double commutator, even for a
complex profile and a non-Hermitian interaction term. -/
theorem mode_doubleCommutator_eq (hq : IsOnSiteObservable q) {B : Op}
    (hB : B ∈ supportedOperators X S) (hc : Commute B (regionCharge q Finset.univ))
    (f c : V → ℂ) (a z : ℂ) :
    doubleCommutator B (chargeMode q f) = doubleCommutator (B - z • 1) (localMode q S f c a) := by
  have hb := hq.commute_mode_sub_local hB hc (star f) (star c) (star a)
  have he : (localMode q S f c a)ᴴ = localMode q S (star f) (star c) (star a) := by
    simp only [localMode, conjTranspose_sum, conjTranspose_smul, star_sub, conjTranspose_sub,
      (hq.isHermitian _).eq, conjTranspose_one, Pi.star_apply]
  rw [← hq.conjTranspose_chargeMode, ← he] at hb
  have ht : Commute (chargeMode q f) (localMode q S f c a)ᴴ := by
    rw [he]
    exact hq.commute_chargeMode_localMode _ _ _ _ _
  have ha := (hq.normal_chargeMode f).sub_right ht
  have hx := ((hb.mul_left ha).sub_left (ha.mul_left hb)).eq
  rw [Matrix.mul_sub _ ((chargeMode q f)ᴴ), Matrix.sub_mul ((chargeMode q f)ᴴ)] at hx
  rw [doubleCommutator, doubleCommutator, ← hq.mode_commutator_eq hB hc]
  rw [← sub_eq_zero, sub_sub_sub_comm, hx, sub_self]

end IsOnSiteObservable

end ManyBody
