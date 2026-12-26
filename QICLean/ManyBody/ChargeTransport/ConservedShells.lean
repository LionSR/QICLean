/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.RegionShell

/-!
# Localizing expectations and the conserved charge

Let `E_D` be the localizing expectations of a net of observables, such as the normalized partial
traces of a spin system or the expectations onto the even algebras of lattice fermions. The map
`E_D` does not see the commutator with an observable of the complement of `D`, and it is a module
map for the observables of `D`. For on-site charges the total charge is a sum of an observable of
`D` and one of the complement, so that the value `E_D(A)` of an observable `A` that commutes with
the total charge commutes with it.

## Main results

* `ManyBody.commute_expectation_regionCharge` — the expectations preserve charge conservation.
* `ManyBody.commute_regionShell_regionCharge` — so do the shells.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped`.
-/

@[expose] public section

open Matrix

namespace ManyBody

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}
  [IsLocalNet 𝓡] [IsLocalExpectation 𝓡 𝓕 E] {q : V → Matrix n n ℂ}

include 𝓡 𝓕

/-- The value `E_D(A)` of an observable that commutes with the total charge commutes with the total
charge. -/
theorem commute_expectation_regionCharge (hq : IsLocalCharge 𝓡 (onSiteCharge q))
    {A : Matrix n n ℂ} (hA : A ∈ 𝓡 Finset.univ) (hAq : Commute A (regionCharge q Finset.univ))
    (D : Finset V) : Commute (E D A) (regionCharge q Finset.univ) := by
  have hmem (D : Finset V) : regionCharge q D ∈ 𝓡 D :=
    totalCharge_onSiteCharge q D ▸ hq.totalCharge_mem inferInstance D
  have hu (D : Finset V) : regionCharge q D ∈ 𝓡 Finset.univ :=
    IsLocalNet.mono (Finset.subset_univ D) (hmem D)
  have hsplit : regionCharge q Finset.univ = regionCharge q D + regionCharge q Dᶜ := by
    rw [← regionCharge_union _ disjoint_compl_right, Finset.union_compl]
  have hadd := (IsLocalExpectation.isLinearMap (region := 𝓡) (E := E) D).map_add
  have h3 := congrArg (E D) hAq.eq
  rw [hsplit, mul_add, add_mul, hadd, hadd,
    IsLocalExpectation.mul_comm_of_disjoint (𝓡 := 𝓡) disjoint_compl_left hA (hmem Dᶜ),
    IsLocalExpectation.mul_right (𝓡 := 𝓡) hA (hmem D),
    IsLocalExpectation.mul_left (𝓡 := 𝓡) hA (hmem D)] at h3
  have h4 := (IsLocalNet.commute_of_disjoint disjoint_compl_left (hmem Dᶜ)
    (IsLocalExpectation.mem (E := E) D A hA)).eq
  rw [Commute, SemiconjBy, hsplit, mul_add, add_mul, h4, add_right_cancel h3]

/-- The shells of an observable that commutes with the total charge commute with the total
charge. -/
theorem commute_regionShell_regionCharge (hq : IsLocalCharge 𝓡 (onSiteCharge q))
    (G : SimpleGraph V) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 Finset.univ)
    (hAq : Commute A (regionCharge q Finset.univ)) (r : ℕ) :
    Commute (regionShell E G S A r) (regionCharge q Finset.univ) := by
  have h := commute_expectation_regionCharge (E := E) hq hA hAq
  cases r with
  | zero => exact h _
  | succ r => exact (h _).sub_left (h _)

end ManyBody
