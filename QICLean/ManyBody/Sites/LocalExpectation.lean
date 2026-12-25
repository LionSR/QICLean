/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.LocalNet
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Sites.Twirl

/-!
# Localizing expectations of an observable net

The dynamics of a finite system is localized with a family of contractions `E_D`, one for every
region `D`, which map the observables onto those of `D`. The only quantitative input is the error
bound `‖B - E_D(B)‖ ≤ ∑_{y ∉ D} ε y`, valid when `B` commutes up to `ε y` with the unitaries of
the field algebra of every single site `y ∉ D`. For a system of sites with finite basis types `E_D`
is the normalized partial trace `ManyBody.regionExpectation`. For lattice fermions it is
`ManyBody.fermionExpectation`, in `QICLean.ManyBody.Sites.FermionExpectation`.

For lattice fermions the unitaries have to be taken from the full algebra of the site and not from
its even part: an operator that commutes with the even operators outside `D` may still contain the
parity of the complement of `D` as a factor.

## Main definitions

* `ManyBody.IsLocalExpectation` — the family `E` localizes the observables of a net.

## Main results

* `ManyBody.isLocalExpectation_regionExpectation` — the region expectations of a system of sites.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, proof of Lemma 4.1
  (`03-quasilocal.tex`, lines 117–124), for the error bound.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The maps `E D` localize the observables of the net `region`: they are linear contractions, the
values on observables are observables of `D`, observables of `D` are fixed, and the error on `B`
is at most the sum over the sites `y ∉ D` of the bounds for the commutators of `B` with the
unitaries of `field {y}`. The net determines `field` and `E`. -/
class IsLocalExpectation {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    (region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ))
    (field : outParam (Finset V → StarSubalgebra ℂ (Matrix n n ℂ)))
    (E : outParam (Finset V → Matrix n n ℂ → Matrix n n ℂ)) : Prop where
  /-- The maps are linear. -/
  isLinearMap : ∀ D, IsLinearMap ℂ (E D)
  /-- The maps do not increase the norm. -/
  norm_le : ∀ D B, ‖E D B‖ ≤ ‖B‖
  /-- The value on an observable is an observable of the region. -/
  mem : ∀ D, ∀ B ∈ region Finset.univ, E D B ∈ region D
  /-- The observables of the region are fixed. -/
  eq_self : ∀ D, ∀ B ∈ region D, E D B = B
  /-- The error is bounded by commutators with the unitaries of the sites outside the region. -/
  norm_sub_le : ∀ (D : Finset V) (B : Matrix n n ℂ) (ε : V → ℝ),
    (∀ y ∉ D, ∀ U ∈ field {y}, U ∈ unitary (Matrix n n ℂ) → ‖B * U - U * B‖ ≤ ε y) →
      ‖B - E D B‖ ≤ ∑ y ∈ Dᶜ, ε y

/-- The region expectations of a system of sites with finite basis types localize its supported
operators. -/
instance isLocalExpectation_regionExpectation {V : Type*} [Fintype V] [DecidableEq V]
    (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] :
    IsLocalExpectation (supportedOperators X) (supportedOperators X) regionExpectation where
  isLinearMap D := (regionExpectationLM D).isLinear
  norm_le _ B := norm_regionExpectation_le B
  mem D B _ := regionExpectation_mem_supportedOperators D B
  eq_self _ _ hB := regionExpectation_of_mem_supportedOperators hB
  norm_sub_le := norm_sub_regionExpectation_le

end ManyBody
