/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import QICLean.ManyBody.Sites.Support
public import QICLean.ManyBody.Sites.LocalNet
import QICLean.Analysis.Exponential.CommutingTransport

/-!
# On-site charges with integer eigenvalues

A family `q` of Hermitian operators `q v`, each supported on its site `v` and with integer
eigenvalues, and the charge `Q_D = ∑_{v ∈ D} q v` of a region `D`.

## Main definitions

* `ManyBody.IsLocalCharge` — local charges with integer eigenvalues in a net of local algebras.
* `ManyBody.IsOnSiteCharge` — on-site charges with integer eigenvalues of a spin system.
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

section LocalNet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Local charges with integer eigenvalues** in a net of local algebras `region`: the charge of a
site lies in the algebra of the site, is Hermitian and has integer eigenvalues. For a spin system
the net is `supportedOperators X` (`ManyBody.IsOnSiteCharge`); for lattice fermions it is the net
of even algebras. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `A:IntegerCharge`. -/
structure IsLocalCharge (region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ))
    (q : V → Matrix n n ℂ) : Prop where
  /-- The charge of a site lies in the algebra of the site. -/
  mem (v : V) : q v ∈ region {v}
  /-- The charge of a site is Hermitian. -/
  isHermitian (v : V) : (q v).IsHermitian
  /-- The eigenvalues of the charge of a site are integers. -/
  spectrum_subset (v : V) : spectrum ℂ (q v) ⊆ Set.range ((↑) : ℤ → ℂ)

namespace IsLocalCharge

variable {region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {q : V → Matrix n n ℂ}

/-- The charge of a region lies in the algebra of the region. -/
theorem regionCharge_mem (hR : IsLocalNet region) (hq : IsLocalCharge region q) (D : Finset V) :
    regionCharge q D ∈ region D :=
  sum_mem fun v hv ↦ hR.mono (Finset.singleton_subset_iff.mpr hv) (hq.mem v)

theorem isHermitian_regionCharge (hq : IsLocalCharge region q) (D : Finset V) :
    (regionCharge q D).IsHermitian :=
  isSelfAdjoint_sum _ fun v _ ↦ hq.isHermitian v

/-- The charges of two sites commute. -/
theorem commute (hR : IsLocalNet region) (hq : IsLocalCharge region q)
    (v w : V) : Commute (q v) (q w) := by
  rcases eq_or_ne v w with rfl | h
  · exact Commute.refl _
  · exact hR.commute_of_disjoint (Finset.disjoint_singleton.mpr h) (hq.mem v) (hq.mem w)

/-- The charges of two regions commute. -/
theorem commute_regionCharge (hR : IsLocalNet region)
    (hq : IsLocalCharge region q) (D D' : Finset V) :
    Commute (regionCharge q D) (regionCharge q D') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun w _ ↦ hq.commute hR v w

/-- **The charge of a region has integer eigenvalues**, in the form `e^{2πi Q_D} = 1`. -/
theorem hermitianUnitaryPath_two_pi (hR : IsLocalNet region)
    (hq : IsLocalCharge region q) (D : Finset V) :
    hermitianUnitaryPath (regionCharge q D) (2 * Real.pi) = 1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [regionCharge, hermitianUnitaryPath]
  | insert v D hv ih =>
    rw [regionCharge, Finset.sum_insert hv, hermitianUnitaryPath_add_of_commute _ _
      (Commute.sum_right _ _ _ fun w _ ↦ hq.commute hR v w),
      hermitianUnitaryPath_two_pi_eq_one (hq.isHermitian v) (hq.spectrum_subset v), one_mul]
    exact ih

end IsLocalCharge

end LocalNet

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

/-- On-site charges are local charges in the net of supported operators. -/
theorem isLocalCharge (hq : IsOnSiteCharge q) : IsLocalCharge (supportedOperators X) q :=
  ⟨hq.mem, hq.isHermitian, hq.spectrum_subset⟩

/-- The charge of a region is supported on the region. -/
theorem regionCharge_mem (hq : IsOnSiteCharge q) (D : Finset V) :
    regionCharge q D ∈ supportedOperators X D :=
  hq.isLocalCharge.regionCharge_mem (isLocalNet_supportedOperators X) D

theorem isHermitian_regionCharge (hq : IsOnSiteCharge q) (D : Finset V) :
    (regionCharge q D).IsHermitian :=
  hq.isLocalCharge.isHermitian_regionCharge D

/-- The charges of two sites commute. -/
theorem commute (hq : IsOnSiteCharge q) (v w : V) : Commute (q v) (q w) :=
  hq.isLocalCharge.commute (isLocalNet_supportedOperators X) v w

/-- The charges of two regions commute. -/
theorem commute_regionCharge (hq : IsOnSiteCharge q) (D D' : Finset V) :
    Commute (regionCharge q D) (regionCharge q D') :=
  hq.isLocalCharge.commute_regionCharge (isLocalNet_supportedOperators X) D D'

/-- **The charge of a region has integer eigenvalues**, in the form `e^{2πi Q_D} = 1`. -/
theorem hermitianUnitaryPath_two_pi (hq : IsOnSiteCharge q) (D : Finset V) :
    hermitianUnitaryPath (regionCharge q D) (2 * Real.pi) = 1 :=
  hq.isLocalCharge.hermitianUnitaryPath_two_pi (isLocalNet_supportedOperators X) D

end IsOnSiteCharge

end ManyBody
