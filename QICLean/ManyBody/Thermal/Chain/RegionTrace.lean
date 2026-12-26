/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.NormalizedTrace
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Init.EmptyIndex
import QICLean.ManyBody.Thermal.Clustering
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace

/-!
# The normalized trace and the region expectation

The normalized trace `τ(M) = Re Tr M / Tr 1` on the operators of a finite system of sites is
multiplicative on disjoint regions, and the region expectation `E_D` onto a region `D` replaces an
operator supported outside `D` by its normalized trace. This gives norm bounds for the positive
maps `Y ↦ E_D(C Y Cᴴ)`.

## Main results

* `ManyBody.normTr_mul_of_disjoint`: the normalized trace is multiplicative on disjoint regions.
* `ManyBody.regionExpectation_of_disjoint`: `E_D(M) = τ(M) 1` for `M` supported outside `D`.
* `ManyBody.regionExpectation_mem_inter`: the region expectation preserves supports.
* `ManyBody.norm_regionExpectation_conj_le`: `‖E_D(C Y Cᴴ)‖ ≤ ‖Y‖ τ(C Cᴴ)`.
* `ManyBody.norm_le_card_mul_normTr`: the norm of a positive operator supported on a region is at
  most the dimension of the region times its normalized trace.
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

/-- The positive map `Y ↦ E_D(C Y Cᴴ)` has norm `τ(C Cᴴ)` on Hermitian operators when `C Cᴴ` is
supported outside `D`. -/
theorem norm_regionExpectation_conj_le (hD : Disjoint D' D)
    {C Y : Matrix (Config X) (Config X) ℂ} (hC : C * Cᴴ ∈ supportedOperators X D')
    (hY : Y.IsHermitian) :
    ‖regionExpectation D (C * Y * Cᴴ)‖ ≤ ‖Y‖ * normTr (C * Cᴴ) := by
  have h0 : regionExpectation D (C * Cᴴ) = normTr (C * Cᴴ) • 1 :=
    regionExpectation_of_disjoint hD hC (isHermitian_mul_conjTranspose_self C)
  have hs (c : ℝ) : regionExpectation D (C * (c • 1) * Cᴴ) =
      (c * normTr (C * Cᴴ)) • (1 : Matrix (Config X) (Config X) ℂ) := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, ← Complex.coe_smul, regionExpectation_smul, h0,
      Complex.coe_smul, smul_smul]
  have hmono {A B : Matrix (Config X) (Config X) ℂ} (h : A ≤ B) :
      regionExpectation D (C * A * Cᴴ) ≤ regionExpectation D (C * B * Cᴴ) :=
    regionExpectation_mono (star_right_conjugate_le_conjugate h C)
  refine norm_le_of_abs_le
    (mul_nonneg (norm_nonneg _) (normTr_nonneg (mul_star_self_nonneg C))) ?_ ?_
  · rw [← hs]
    exact hmono hY.le_norm_smul_one
  · rw [← neg_smul, ← neg_mul, ← hs]
    refine hmono ?_
    rw [neg_smul]
    exact hY.neg_norm_smul_one_le

/-- The norm of a positive operator supported on a region is at most the dimension of the region
times the normalized trace. -/
theorem norm_le_card_mul_normTr {P : Matrix (Config X) (Config X) ℂ}
    (hP : P ∈ supportedOperators X D) (hP0 : 0 ≤ P) :
    ‖P‖ ≤ Fintype.card (RegionConfig X D) * normTr P := by
  classical
  rcases isEmpty_or_nonempty (Config X) with h0 | h0
  · simp [normTr, Subsingleton.elim P 0]
  have (v : V) : Nonempty (X v) := h0.map fun σ ↦ σ v
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hP
  have hK : K.PosSemidef := posSemidef_place_iff.1 (nonneg_iff_posSemidef.1 hP0)
  have hcard : (Fintype.card (Config X) : ℝ) =
      Fintype.card (RegionConfig X D) * Fintype.card (ComplConfig X D) := by
    rw [Fintype.card_congr (cutEquiv X D), Fintype.card_prod, Nat.cast_mul]
  have h1 : (Fintype.card (RegionConfig X D) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : (Fintype.card (ComplConfig X D) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ((norm_place_le K).trans hK.l2_opNorm_le_trace_re).trans_eq ?_
  rw [normTr, trace_place, hcard, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  field_simp

end ManyBody
