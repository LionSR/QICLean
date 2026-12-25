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

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The maps `E D` localize the observables of the net `region`: they are linear contractions
compatible with the adjoint, the value on an observable of `D'` is an observable of `D ∩ D'`, only
the multiples of the identity are observables of `∅`, observables of `D` are fixed, and the error on
`B` is at most the sum over the sites `y ∉ D` of the bounds for the commutators of `B` with the
unitaries of `field {y}`. The net determines `field` and `E`. -/
class IsLocalExpectation {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    (region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ))
    (field : outParam (Finset V → StarSubalgebra ℂ (Matrix n n ℂ)))
    (E : outParam (Finset V → Matrix n n ℂ → Matrix n n ℂ)) : Prop where
  /-- The maps are linear. -/
  isLinearMap : ∀ D, IsLinearMap ℂ (E D)
  /-- The maps do not increase the norm. -/
  norm_le : ∀ D B, ‖E D B‖ ≤ ‖B‖
  /-- The maps commute with the adjoint. -/
  conjTranspose : ∀ D B, E D Bᴴ = (E D B)ᴴ
  /-- The value on an observable of `D'` is an observable of `D ∩ D'`. -/
  mem_inter : ∀ D D', ∀ B ∈ region D', E D B ∈ region (D ∩ D')
  /-- The observables of the empty region are the multiples of the identity. -/
  exists_eq_smul_one : ∀ B ∈ region ∅, ∃ c : ℂ, B = c • 1
  /-- The observables of the region are fixed. -/
  eq_self : ∀ D, ∀ B ∈ region D, E D B = B
  /-- The error is bounded by commutators with the unitaries of the sites outside the region. -/
  norm_sub_le : ∀ (D : Finset V) (B : Matrix n n ℂ) (ε : V → ℝ),
    (∀ y ∉ D, ∀ U ∈ field {y}, U ∈ unitary (Matrix n n ℂ) → ‖B * U - U * B‖ ≤ ε y) →
      ‖B - E D B‖ ≤ ∑ y ∈ Dᶜ, ε y

namespace IsLocalExpectation

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}
  [IsLocalExpectation 𝓡 𝓕 E]

include 𝓡 𝓕 E

/-- The value on an observable is an observable of the region. -/
theorem mem (D : Finset V) (B : Matrix n n ℂ) (hB : B ∈ 𝓡 Finset.univ) : E D B ∈ 𝓡 D := by
  simpa using mem_inter D Finset.univ B hB

theorem isHermitian (D : Finset V) {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    (E D B).IsHermitian := by
  rw [Matrix.IsHermitian, ← conjTranspose (region := 𝓡), hB.eq]

/-- **Best approximation up to a factor two.** If `B` is an observable of `D`, then
`‖A - E_D(A)‖ ≤ 2 ‖A - B‖`. -/
theorem norm_sub_le_two_mul_norm_sub (D : Finset V) (A : Matrix n n ℂ) {B : Matrix n n ℂ}
    (hB : B ∈ 𝓡 D) : ‖A - E D A‖ ≤ 2 * ‖A - B‖ := by
  have h : A - E D A = (A - B) - E D (A - B) := by
    rw [(isLinearMap (region := 𝓡) (E := E) D).map_sub, eq_self D B hB]
    abel
  rw [h]
  linarith [_root_.norm_sub_le (A - B) (E D (A - B)), norm_le (region := 𝓡) (E := E) D (A - B)]

/-- An observable of a region which is close to an observable of a disjoint region is close to a
multiple of the identity. -/
theorem exists_norm_sub_smul_one_le {S S' : Finset V} (hS : Disjoint S S') {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓡 S') : ∃ c : ℂ, ‖A - c • 1‖ ≤ 2 * ‖A - B‖ := by
  have h := mem_inter S' S A hA
  rw [Finset.disjoint_iff_inter_eq_empty.mp hS.symm] at h
  obtain ⟨c, hc⟩ := exists_eq_smul_one (E := E) _ h
  exact ⟨c, hc ▸ norm_sub_le_two_mul_norm_sub S' A hB⟩

end IsLocalExpectation

/-- The region expectations of a system of sites with finite basis types localize its supported
operators. -/
instance isLocalExpectation_regionExpectation {V : Type*} [Fintype V] [DecidableEq V]
    (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] :
    IsLocalExpectation (supportedOperators X) (supportedOperators X) regionExpectation where
  isLinearMap D := (regionExpectationLM D).isLinear
  norm_le _ B := norm_regionExpectation_le B
  conjTranspose _ B := regionExpectation_conjTranspose B
  mem_inter D D' B hB := by
    -- `E_D(B)` commutes with the operators of every site outside `D` or outside `D'`
    have h := norm_sub_regionExpectation_le (D ∩ D') (regionExpectation D B) 0 fun y hy U hU _ ↦ by
      have hc : regionExpectation D B * U = U * regionExpectation D B := by
        by_cases hyD : y ∈ D
        · have hU' := supportedOperators_mono (Finset.singleton_subset_iff.mpr hyD) hU
          have h1 := regionExpectation_mul_mul (A := B) (one_mem _) hU'
          have h2 := regionExpectation_mul_mul (A := B) hU' (one_mem _)
          rw [one_mul, one_mul] at h1
          rw [mul_one, mul_one] at h2
          rw [← h1, ← h2, (commute_of_mem_supportedOperators_of_disjoint hB hU
            (Finset.disjoint_singleton_right.mpr fun h ↦
              hy (Finset.mem_inter.mpr ⟨hyD, h⟩))).eq]
        · exact (commute_of_mem_supportedOperators_of_disjoint
            (regionExpectation_mem_supportedOperators D B) hU
            (Finset.disjoint_singleton_right.mpr hyD)).eq
      rw [hc, sub_self, norm_zero]
      rfl
    simp only [Pi.zero_apply, Finset.sum_const_zero, norm_le_zero_iff, sub_eq_zero] at h
    rw [h]
    exact regionExpectation_mem_supportedOperators _ _
  exists_eq_smul_one B hB := by
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j ↦
      (commute_of_mem_supportedOperators_of_disjoint (D' := Finset.univ) hB (by simp)
        (Finset.disjoint_empty_left _)).symm
    exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  eq_self _ _ hB := regionExpectation_of_mem_supportedOperators hB
  norm_sub_le := norm_sub_regionExpectation_le

end ManyBody
