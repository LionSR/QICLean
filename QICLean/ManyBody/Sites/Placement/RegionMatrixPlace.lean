/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Sites.RegionMatrix

/-!
# Placement and regional matrices

The regional matrix `regionMatrix A D`, the partial trace onto the region `D`, is dual to the
placement `place D K = K ⊗ 1` with respect to the trace pairing:
`Tr ((K ⊗ 1) A) = Tr (K Tr_{Dᶜ} A)`. This identity turns a statement about expectation values of
operators supported on `D` into a statement about regional matrices.

## Main results

* `ManyBody.trace_place_mul` — `Tr ((K ⊗ 1) A) = Tr (K Tr_{Dᶜ} A)`.
* `ManyBody.regionMatrix_place` — the regional matrix of `K ⊗ 1` is `K` times the dimension of
  the configurations outside `D`.

Moved from FTQCLean, `FTQCLean/Quantum/Register/RegionMatrix.lean` at commit `951350f2a7`
(Apache-2.0); unchanged.
-/

open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The regional matrix is dual to placement: `Tr ((K ⊗ 1) A) = Tr (K Tr_{Dᶜ} A)`. -/
theorem trace_place_mul (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (A : Matrix (Config X) (Config X) ℂ) :
    (place D K * A).trace = (K * regionMatrix A D).trace := by
  have hK : ∀ (a b : RegionConfig X D) (y z : ComplConfig X D),
      place D K ((cutEquiv X D).symm (a, y)) ((cutEquiv X D).symm (b, z)) =
        if y = z then K a b else 0 := fun a b y z ↦ by
    simp [place, one_apply]
  simp only [trace, diag_apply, mul_apply, regionMatrix_apply, Finset.mul_sum, sum_cutEquiv D, hK,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- The regional matrix on `D` of `K ⊗ 1` is `K` times the number of configurations outside
`D`. -/
theorem regionMatrix_place (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    regionMatrix (place D K) D = (Fintype.card (ComplConfig X D) : ℂ) • K := by
  ext a b
  simp [place_apply_cutEquiv_symm]

end ManyBody
