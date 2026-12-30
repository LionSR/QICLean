/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionProjection
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Init.EmptyIndex
import QICLean.ManyBody.Thermal.Clustering
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Regional estimates for positive maps

For an operator $C$ supported outside $D$, the map $Y ↦ E_D(C Y Cᴴ)$
has norm $τ(C Cᴴ)$ on Hermitian operators. A positive operator on $D$
has norm at most its normalized trace times the local dimension.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D D' : Finset V}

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
