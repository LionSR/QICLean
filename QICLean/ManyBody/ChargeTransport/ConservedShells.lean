/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.RegionShell
import QICLean.ManyBody.Sites.Twirl

/-!
# The region expectation and the conserved charge

The region expectation onto `D` is a normalized partial trace over the complement of `D`. It
does not see the commutator with an operator on the complement, and it is a module map for the
operators on `D`. The total charge is a sum of an operator on `D` and one on the complement, so that
the region expectation of an operator commuting with the total charge commutes with it.

## Main results

* `ManyBody.regionExpectation_mul_comm` — `E_D(B A) = E_D(A B)` for `B` supported outside `D`.
* `ManyBody.regionExpectation_mem_of_mem` — the region expectation does not enlarge supports.
* `ManyBody.commute_regionExpectation_regionCharge` — the region expectation preserves charge
  conservation.
* `ManyBody.commute_regionShell_regionCharge` — so do the shells.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D : Finset V}

/-- **The partial trace is cyclic on the complement.** For `B` supported outside `D`,
`E_D(B A) = E_D(A B)`. -/
theorem regionExpectation_mul_comm {D' : Finset V} (hD : Disjoint D' D)
    {B : Matrix (Config X) (Config X) ℂ} (hB : B ∈ supportedOperators X D')
    (A : Matrix (Config X) (Config X) ℂ) :
    regionExpectation D (B * A) = regionExpectation D (A * B) := by
  have htr (M : Matrix (Config X) (Config X) ℂ) {C : Matrix (Config X) (Config X) ℂ}
      (hC : C ∈ supportedOperators X D) :
      (regionExpectation D M * C).trace = (M * C).trace := by
    have h := regionExpectation_mul_mul (A := M) (one_mem (supportedOperators X D)) hC
    rw [one_mul, one_mul] at h
    rw [← h, trace_regionExpectation]
  set Z := regionExpectation D (B * A) - regionExpectation D (A * B) with hZ
  have hZD : Z ∈ supportedOperators X D := sub_mem (regionExpectation_mem_supportedOperators _ _)
    (regionExpectation_mem_supportedOperators _ _)
  have hZs : Zᴴ ∈ supportedOperators X D := star_mem hZD
  have h0 : (Z * Zᴴ).trace = 0 := by
    rw [hZ, sub_mul, trace_sub, htr _ hZs, htr _ hZs, mul_assoc, trace_mul_comm B, mul_assoc,
      mul_assoc, (commute_of_mem_supportedOperators_of_disjoint hB hZs hD).eq, sub_self]
  exact sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp h0)

open scoped Matrix.Norms.L2Operator in
/-- The region expectation does not enlarge the support of an operator. -/
theorem regionExpectation_mem_of_mem {S : Finset V} {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) : regionExpectation D A ∈ supportedOperators X S := by
  have h := norm_sub_regionExpectation_le S (regionExpectation D A) 0 fun y hy U hU _ ↦ by
    have hcomm : regionExpectation D A * U = U * regionExpectation D A := by
      by_cases hyD : y ∈ D
      · have hUD := supportedOperators_mono (Finset.singleton_subset_iff.mpr hyD) hU
        have h1 := regionExpectation_mul_mul (A := A) (one_mem (supportedOperators X D)) hUD
        have h2 := regionExpectation_mul_mul (A := A) hUD (one_mem (supportedOperators X D))
        rw [one_mul, one_mul] at h1
        rw [mul_one, mul_one] at h2
        rw [← h1, ← h2, (commute_of_mem_supportedOperators_of_disjoint hA hU
          (Finset.disjoint_singleton_right.mpr hy)).eq]
      · exact (commute_of_mem_supportedOperators_of_disjoint
          (regionExpectation_mem_supportedOperators D A) hU
          (Finset.disjoint_singleton_right.mpr hyD)).eq
    rw [hcomm, sub_self, norm_zero, Pi.zero_apply]
  simp only [Pi.zero_apply, Finset.sum_const_zero, norm_le_zero_iff, sub_eq_zero] at h
  rw [h]
  exact regionExpectation_mem_supportedOperators S _

variable {q : V → Matrix (Config X) (Config X) ℂ}

/-- The region expectation of an operator that commutes with the total charge commutes with the
total charge. -/
theorem commute_regionExpectation_regionCharge (hq : IsOnSiteCharge q)
    {A : Matrix (Config X) (Config X) ℂ} (hA : Commute A (regionCharge q Finset.univ))
    (D : Finset V) : Commute (regionExpectation D A) (regionCharge q Finset.univ) := by
  have hsplit : regionCharge q Finset.univ = regionCharge q D + regionCharge q Dᶜ := by
    rw [← regionCharge_union _ disjoint_compl_right, Finset.union_compl]
  have hD := hq.regionCharge_mem D
  have hDc := hq.regionCharge_mem Dᶜ
  have h1 : regionExpectation D (A * regionCharge q D) =
      regionExpectation D A * regionCharge q D := by
    simpa using regionExpectation_mul_mul (A := A) (one_mem (supportedOperators X D)) hD
  have h2 : regionExpectation D (regionCharge q D * A) =
      regionCharge q D * regionExpectation D A := by
    simpa using regionExpectation_mul_mul (A := A) hD (one_mem (supportedOperators X D))
  have h3 := congrArg (regionExpectation D) hA.eq
  rw [hsplit, mul_add, add_mul, regionExpectation_add, regionExpectation_add,
    regionExpectation_mul_comm disjoint_compl_left hDc A, h1, h2] at h3
  have h4 := (commute_of_mem_supportedOperators_of_disjoint hDc
    (regionExpectation_mem_supportedOperators D A) disjoint_compl_left).eq
  rw [Commute, SemiconjBy, hsplit, mul_add, add_mul, h4, add_right_cancel h3]

/-- The shells of an operator that commutes with the total charge commute with the total charge. -/
theorem commute_regionShell_regionCharge (hq : IsOnSiteCharge q) (G : SimpleGraph V)
    (S : Finset V) {A : Matrix (Config X) (Config X) ℂ}
    (hA : Commute A (regionCharge q Finset.univ)) (r : ℕ) :
    Commute (regionShell G S A r) (regionCharge q Finset.univ) := by
  cases r with
  | zero => exact commute_regionExpectation_regionCharge hq hA _
  | succ r =>
    exact (commute_regionExpectation_regionCharge hq hA _).sub_left
      (commute_regionExpectation_regionCharge hq hA _)

end ManyBody
