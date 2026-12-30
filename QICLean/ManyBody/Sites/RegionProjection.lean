/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.NormalizedTrace
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace
import QICLean.Init.EmptyIndex
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Orthogonal projections onto regions

Regional expectations are commuting trace-orthogonal projections.
Their products correspond to intersections. This file includes the
trace pairings formerly established for thermal chains.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D D' : Finset V}

/-- The normalized trace is multiplicative on operators supported on disjoint regions. -/
theorem normTr_mul_of_disjoint (hD : Disjoint D D') {M N : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X D) (hN : N ∈ supportedOperators X D') (hMh : M.IsHermitian) :
    normTr (M * N) = normTr M * normTr N := by
  rcases isEmpty_or_nonempty (Config X) with h0 | h0
  · simp [normTr]
  have hd : (Fintype.card (Config X) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := congrArg Complex.re (trace_mul_mul_trace_one_of_disjoint hD hM hN)
  rw [trace_one, hMh.trace_eq_ofReal_re, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
    Complex.re_mul_ofReal] at h
  rw [normTr, normTr, normTr, div_mul_div_comm, ← h, mul_div_mul_right _ _ hd]

/-- Pairing with an operator supported on `D` does not see the region expectation onto `D`. -/
theorem trace_regionExpectation_mul (M : Matrix (Config X) (Config X) ℂ)
    {C : Matrix (Config X) (Config X) ℂ} (hC : C ∈ supportedOperators X D) :
    (regionExpectation D M * C).trace = (M * C).trace := by
  have h := regionExpectation_mul_mul (A := M) (one_mem (supportedOperators X D)) hC
  rw [one_mul, one_mul] at h
  rw [← h, trace_regionExpectation]

/-- An operator of `D` is determined by its pairings with the operators of `D`. -/
theorem regionExpectation_eq_of_forall_trace {M Z : Matrix (Config X) (Config X) ℂ}
    (hZ : Z ∈ supportedOperators X D)
    (h : ∀ C ∈ supportedOperators X D, (M * C).trace = (Z * C).trace) :
    regionExpectation D M = Z := by
  have hW : (regionExpectation D M - Z) ∈ supportedOperators X D :=
    sub_mem (regionExpectation_mem_supportedOperators _ _) hZ
  have hs : (regionExpectation D M - Z)ᴴ ∈ supportedOperators X D := star_mem hW
  refine sub_eq_zero.1 (trace_mul_conjTranspose_self_eq_zero_iff.1 ?_)
  rw [sub_mul, trace_sub, trace_regionExpectation_mul _ hs, h _ hs, sub_self]

private theorem regionExpectation_of_disjoint' (hD : Disjoint D' D)
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X D') :
    regionExpectation D M = (M.trace / Fintype.card (Config X)) • 1 := by
  rcases isEmpty_or_nonempty (Config X) with h0 | h0
  · exact Subsingleton.elim _ _
  have hd : (Fintype.card (Config X) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine regionExpectation_eq_of_forall_trace
    (Subalgebra.smul_mem (supportedOperators X D).toSubalgebra (one_mem _) _) fun C hC ↦ ?_
  have h := trace_mul_mul_trace_one_of_disjoint hD hM hC
  rw [trace_one] at h
  rw [smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, div_mul_eq_mul_div, ← h,
    mul_div_cancel_right₀ _ hd]

/-- The region expectation replaces a Hermitian operator supported outside the region by its
normalized trace. -/
theorem regionExpectation_of_disjoint (hD : Disjoint D' D) {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X D') (hMh : M.IsHermitian) :
    regionExpectation D M = normTr M • 1 := by
  rw [regionExpectation_of_disjoint' hD hM, normTr, ← Complex.coe_smul, Complex.ofReal_div,
    ← hMh.trace_eq_ofReal_re, Complex.ofReal_natCast]

/-- The region expectation of an operator supported on `D'` is supported on `D ∩ D'`. -/
theorem regionExpectation_mem_inter {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X D') :
    regionExpectation D M ∈ supportedOperators X (D ∩ D') := by
  induction hM using supportedOperators_induction with
  | prod m hm =>
    have hsplit : piKronecker m = piKronecker (fun v ↦ if v ∈ D then m v else 1) *
        piKronecker (fun v ↦ if v ∈ D then 1 else m v) := by
      rw [piKronecker_mul]
      congr 1
      funext v
      split_ifs <;> simp
    have h1 : piKronecker (fun v ↦ if v ∈ D then m v else 1) ∈ supportedOperators X (D ∩ D') := by
      refine piKronecker_mem_supportedOperators fun v hv ↦ ?_
      split_ifs with h
      · exact hm v fun h' ↦ hv (Finset.mem_inter.2 ⟨h, h'⟩)
      · rfl
    have h2 : piKronecker (fun v ↦ if v ∈ D then 1 else m v) ∈ supportedOperators X Dᶜ :=
      piKronecker_mem_supportedOperators fun v hv ↦ by
        rw [Finset.mem_compl, not_not] at hv
        exact ite_eq_left hv
    have h3 := regionExpectation_mul_mul (D := D)
      (A := piKronecker (fun v ↦ if v ∈ D then 1 else m v))
      (supportedOperators_mono Finset.inter_subset_left h1) (one_mem _)
    rw [mul_one, mul_one, ← hsplit, regionExpectation_of_disjoint' disjoint_compl_left h2,
      mul_smul_comm, mul_one] at h3
    rw [h3]
    exact Subalgebra.smul_mem (supportedOperators X (D ∩ D')).toSubalgebra h1 _
  | add A B _ _ hA hB =>
    rw [regionExpectation_add]
    exact add_mem hA hB
  | smul c A _ hA =>
    rw [regionExpectation_smul]
    exact Subalgebra.smul_mem (supportedOperators X (D ∩ D')).toSubalgebra hA _

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- The expectation commutes with real scalars. -/
theorem regionExpectation_real_smul (r : ℝ) (M : Op) :
    regionExpectation D (r • M) = r • regionExpectation D M := by
  rw [← Complex.coe_smul, regionExpectation_smul, Complex.coe_smul]

/-- The regional expectation is self-adjoint for the trace pairing. -/
theorem trace_regionExpectation_mul_eq (D : Finset V) (M N : Op) :
    (regionExpectation D M * N).trace = (M * regionExpectation D N).trace := by
  rw [← trace_regionExpectation_mul M (regionExpectation_mem_supportedOperators D N),
    trace_mul_comm, trace_mul_comm _ (regionExpectation D N),
    trace_regionExpectation_mul N (regionExpectation_mem_supportedOperators D M)]

/-- Intersecting regions compose their conditional expectations.
This applies to arbitrary overlapping sets of sites. -/
theorem regionExpectation_inter (D D' : Finset V) (M : Op) :
    regionExpectation D (regionExpectation D' M) = regionExpectation (D ∩ D') M := by
  symm
  refine regionExpectation_eq_of_forall_trace
    (regionExpectation_mem_inter (regionExpectation_mem_supportedOperators D' M)) fun C hC ↦ ?_
  rw [trace_regionExpectation_mul _ (supportedOperators_mono Finset.inter_subset_left hC),
    trace_regionExpectation_mul _ (supportedOperators_mono Finset.inter_subset_right hC)]

/-- Orthogonality to operators on the retained region. -/
theorem trace_sub_regionExpectation_mul {N : Matrix (Config X) (Config X) ℂ}
    (M : Op) (hN : N ∈ supportedOperators X D) :
    ((M - regionExpectation D M) * N).trace = 0 := by
  rw [sub_mul, trace_sub, trace_regionExpectation_mul M hN, sub_self]

end ManyBody
