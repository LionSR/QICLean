/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Support
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.Analysis.Exponential.CommutingTransport
import QICLean.Analysis.Exponential.UnitaryEvolution

/-!
# On-site charges with integer eigenvalues

A family `q` of Hermitian operators `q v`, each supported on its site `v` and with integer
eigenvalues, and the charge `Q_D = ∑_{v ∈ D} q v` of a region `D`.

## Main definitions

* `ManyBody.IsOnSiteCharge` — on-site charges with integer eigenvalues.
* `ManyBody.regionCharge` — the charge of a region.

## Main results

* `ManyBody.IsOnSiteCharge.hermitianUnitaryPath_two_pi` — `e^{2πi Q_D} = 1`.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: index theorem`, eq.
  `A:IntegerCharge`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*}

/-- The charge `Q_D = ∑_{v ∈ D} q v` of a region. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Section `sec: index theorem`. -/
def regionCharge {n : Type*} (q : V → Matrix n n ℂ) (D : Finset V) : Matrix n n ℂ :=
  ∑ v ∈ D, q v

theorem regionCharge_union [DecidableEq V] {n : Type*} (q : V → Matrix n n ℂ) {D D' : Finset V}
    (h : Disjoint D D') : regionCharge q (D ∪ D') = regionCharge q D + regionCharge q D' :=
  Finset.sum_union h

/-- The charge of `Γ` is the sum of the charges of its parts in `S₁`, in `S₂` and outside both. -/
theorem regionCharge_eq_add [DecidableEq V] {n : Type*} (q : V → Matrix n n ℂ) (Γ : Finset V)
    {S₁ S₂ : Finset V} (hS : Disjoint S₁ S₂) : regionCharge q Γ = regionCharge q (Γ ∩ S₁) +
      regionCharge q (Γ \ (S₁ ∪ S₂)) + regionCharge q (Γ ∩ S₂) := by
  rw [← regionCharge_union _ (Finset.disjoint_left.mpr fun v hv hv' ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv hv'
    exact hv'.2 (Or.inl hv.2)), ← regionCharge_union _ (Finset.disjoint_left.mpr fun v hv hv' ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv hv'
    rcases hv with hv | hv
    · exact Finset.disjoint_left.mp hS hv.2 hv'.2
    · exact hv.2 (Or.inr hv'.2))]
  congr 1
  ext v
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
  tauto

variable [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {q : V → Matrix (Config X) (Config X) ℂ} {D D' : Finset V}

/-- **On-site charges with integer eigenvalues.** Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, eq. `A:IntegerCharge`. -/
structure IsOnSiteCharge (q : V → Matrix (Config X) (Config X) ℂ) : Prop where
  /-- The charge of a site is supported on the site. -/
  mem (v : V) : q v ∈ supportedOperators X {v}
  /-- The charge of a site is Hermitian. -/
  isHermitian (v : V) : (q v).IsHermitian
  /-- The eigenvalues of the charge of a site are integers. -/
  spectrum_subset (v : V) : spectrum ℂ (q v) ⊆ Set.range ((↑) : ℤ → ℂ)

namespace IsOnSiteCharge

/-- The charge of a region is supported on the region. -/
theorem regionCharge_mem (hq : IsOnSiteCharge q) (D : Finset V) :
    regionCharge q D ∈ supportedOperators X D :=
  sum_mem fun v hv ↦ supportedOperators_mono (Finset.singleton_subset_iff.mpr hv) (hq.mem v)

theorem isHermitian_regionCharge (hq : IsOnSiteCharge q) (D : Finset V) :
    (regionCharge q D).IsHermitian :=
  isSelfAdjoint_sum _ fun v _ ↦ hq.isHermitian v

/-- The charges of two sites commute. -/
theorem commute (hq : IsOnSiteCharge q) (v w : V) : Commute (q v) (q w) := by
  rcases eq_or_ne v w with rfl | h
  · exact Commute.refl _
  · exact commute_of_mem_supportedOperators_of_disjoint (hq.mem v) (hq.mem w)
      (Finset.disjoint_singleton.mpr h)

/-- The charges of two regions commute. -/
theorem commute_regionCharge (hq : IsOnSiteCharge q) (D D' : Finset V) :
    Commute (regionCharge q D) (regionCharge q D') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun w _ ↦ hq.commute v w

/-- **The charge of a region has integer eigenvalues**, in the form `e^{2πi Q_D} = 1`. -/
theorem hermitianUnitaryPath_two_pi (hq : IsOnSiteCharge q) (D : Finset V) :
    hermitianUnitaryPath (regionCharge q D) (2 * Real.pi) = 1 := by
  induction D using Finset.induction_on with
  | empty => simp [regionCharge, hermitianUnitaryPath]
  | insert v D hv ih =>
    rw [regionCharge, Finset.sum_insert hv, hermitianUnitaryPath_add_of_commute _ _
      (Commute.sum_right _ _ _ fun w _ ↦ hq.commute v w),
      hermitianUnitaryPath_two_pi_eq_one (hq.isHermitian v) (hq.spectrum_subset v), one_mul]
    exact ih

end IsOnSiteCharge

end ManyBody
