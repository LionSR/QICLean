/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionProjection

/-!
# The part of an observable missed by two regions

For regions `D,E`, the operator `J = (1-E_D)(1-E_E)` projects
orthogonally onto the common kernel of their expectations. An
interaction has `J H = 0` exactly when it splits into a part on
each region.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder MatrixOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D E S : Finset V} {H K : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- The joint fluctuation outside two (possibly overlapping) regions. -/
noncomputable def jointFluctuation (D E : Finset V) (M : Op) : Op :=
  M - regionExpectation D M - regionExpectation E M + regionExpectation (D ∩ E) M

/-- The regions enter symmetrically. -/
theorem jointFluctuation_comm (D E : Finset V) (M : Op) :
    jointFluctuation D E M = jointFluctuation E D M := by
  rw [jointFluctuation, jointFluctuation, Finset.inter_comm, sub_right_comm]

/-- The product form of the joint fluctuation. -/
theorem jointFluctuation_eq_sub (D E : Finset V) (M : Op) :
    jointFluctuation D E M = (M - regionExpectation E M) -
      regionExpectation D (M - regionExpectation E M) := by
  rw [jointFluctuation, regionExpectation_sub, regionExpectation_inter]
  abel

/-- This operation preserves the support of an observable. -/
theorem jointFluctuation_mem_supportedOperators (D E : Finset V)
    (hH : H ∈ supportedOperators X S) :
    jointFluctuation D E H ∈ supportedOperators X S := by
  have hs (T : Finset V) : regionExpectation T H ∈ supportedOperators X S :=
    supportedOperators_mono Finset.inter_subset_right (regionExpectation_mem_inter hH)
  exact add_mem (sub_mem (sub_mem hH (hs _)) (hs _)) (hs _)

/-- This operation preserves Hermiticity. -/
theorem isHermitian_jointFluctuation (D E : Finset V) (hH : H.IsHermitian) :
    (jointFluctuation D E H).IsHermitian :=
  ((hH.sub (isHermitian_regionExpectation hH)).sub
    (isHermitian_regionExpectation hH)).add (isHermitian_regionExpectation hH)

/-- The first regional expectation vanishes. -/
theorem regionExpectation_jointFluctuation_left (D E : Finset V) (M : Op) :
    regionExpectation D (jointFluctuation D E M) = 0 := by
  rw [jointFluctuation_eq_sub, regionExpectation_sub (D := D) (_ - _),
    regionExpectation_regionExpectation, sub_self]

/-- The second regional expectation vanishes. -/
theorem regionExpectation_jointFluctuation_right (D E : Finset V) (M : Op) :
    regionExpectation E (jointFluctuation D E M) = 0 := by
  rw [jointFluctuation_comm, regionExpectation_jointFluctuation_left]

/-- Splitting on the two regions is equivalent to zero joint fluctuation. -/
theorem jointFluctuation_eq_zero_iff :
    jointFluctuation D E H = 0 ↔ ∃ L ∈ supportedOperators X D,
      ∃ R ∈ supportedOperators X E, H = L + R := by
  rw [jointFluctuation_eq_sub]
  constructor
  · intro h
    refine ⟨_, regionExpectation_mem_supportedOperators D (H - regionExpectation E H),
      _, regionExpectation_mem_supportedOperators E H, ?_⟩
    rw [← sub_eq_zero.mp h, sub_add_cancel]
  · rintro ⟨L, hL, R, hR, rfl⟩
    rw [regionExpectation_add, regionExpectation_of_mem_supportedOperators hR,
      add_sub_add_right_eq_sub]
    exact sub_eq_zero.mpr (regionExpectation_of_mem_supportedOperators
      (sub_mem hL (supportedOperators_mono Finset.inter_subset_right
        (regionExpectation_mem_inter hL)))).symm

/-- Idempotence of the orthogonal projection. -/
theorem jointFluctuation_idem (D E : Finset V) (M : Op) :
    jointFluctuation D E (jointFluctuation D E M) = jointFluctuation D E M := by
  rw [jointFluctuation_eq_sub D E (jointFluctuation _ _ _),
    regionExpectation_jointFluctuation_right, sub_zero,
    regionExpectation_jointFluctuation_left, sub_zero]

/-- Self-adjointness for the bilinear trace pairing. -/
theorem trace_jointFluctuation_mul (D E : Finset V) (M N : Op) :
    (jointFluctuation D E M * N).trace = (M * jointFluctuation D E N).trace := by
  simp only [jointFluctuation, add_mul, sub_mul, mul_add, mul_sub, trace_add, trace_sub,
    trace_regionExpectation_mul_eq]

/-- Trace Pythagoras in inclusion-exclusion form. -/
theorem trace_jointFluctuation_sq (D E : Finset V) (M : Op) :
    ((jointFluctuation D E M) ^ 2).trace = (M ^ 2).trace -
      ((regionExpectation D M) ^ 2).trace - ((regionExpectation E M) ^ 2).trace +
      ((regionExpectation (D ∩ E) M) ^ 2).trace := by
  simp only [sq, trace_jointFluctuation_mul, jointFluctuation_idem,
    trace_regionExpectation_mul_eq, regionExpectation_regionExpectation]
  simp only [jointFluctuation, mul_add, mul_sub, trace_add, trace_sub]

/-- Contraction of the Hilbert–Schmidt square of a Hermitian matrix. -/
theorem re_trace_jointFluctuation_sq_le (D E : Finset V) (hH : H.IsHermitian) :
    ((jointFluctuation D E H) ^ 2).trace.re ≤ (H ^ 2).trace.re := by
  have hp := (posSemidef_conjTranspose_mul_self (H - jointFluctuation D E H)).trace_nonneg
  rw [(hH.sub (isHermitian_jointFluctuation D E hH)).eq, sub_mul, mul_sub, mul_sub,
    trace_sub, trace_sub, trace_sub,
    trace_jointFluctuation_mul, trace_jointFluctuation_mul, jointFluctuation_idem] at hp
  rw [sq, sq, trace_jointFluctuation_mul, jointFluctuation_idem]
  simpa [sub_nonneg] using (Complex.nonneg_iff.mp hp).1

end ManyBody
