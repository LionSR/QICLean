/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ProductWitness
public import QICLean.Channel.Entanglement.EntanglementBreaking

/-!
# Product inputs and entanglement breaking

The Choi convention puts the output first and transposes the input.
All tests below can be evaluated directly on the map. Their sharp
threshold on the separable cone extends to unnormalized maps.
-/

@[expose] public section

open ChoiRectangular
open scoped Matrix ComplexOrder Kronecker

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

variable {ι : Type*} {X : ι → Fin a → ℂ} {Y : ι → Fin b → ℂ}

/-- A transition from the conjugated input to the selected output.
Unit length is unnecessary for either test vector. -/
noncomputable def productTransition (E : Mat a →ₗ[ℂ] Mat b)
    (u : Fin a → ℂ) (v : Fin b → ℂ) : ℂ :=
  trace (vecMulVec v (star v) * E (vecMulVec u (star u))ᵀ)

/-- Evaluate a product probe of the normalized Choi matrix. -/
theorem productTransition_eq (E : Mat a →ₗ[ℂ] Mat b) (u : Fin a → ℂ) (v : Fin b → ℂ) :
    productTransition E u v = (a : ℂ) * productProbe (choiMatrix E) v u := by
  rw [productTransition, trace_pairing, transpose_transpose, productProbe]

/-- Zero transitions force an entanglement-breaking map to vanish. -/
theorem ProductUnextendible.eq_zero_of_isEntanglementBreaking [NeZero a]
    (h : ProductUnextendible Y X) (he : IsEntanglementBreaking E)
    (hz : ∀ i, productTransition E (X i) (Y i) = 0) : E = 0 := by
  have hj := isEntanglementBreaking_iff_isSeparable_choiMatrix.mp he
  have h0 := h.eq_zero_of_isSeparable hj fun i => by
    have hi := hz i
    rw [productTransition_eq] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast NeZero.ne a)
  apply choiMatrix_injective
  exact h0.trans (map_zero (choiMatrixLinearMap (d := a) (d' := b))).symm

/-- Only `a+b-1` vanishing product transitions in general position suffice
to refute entanglement breaking. -/
theorem not_isEntanglementBreaking_of_product_transitions [NeZero a] [Fintype ι]
    (hx : FullSpark X) (hy : FullSpark Y) (hc : a + b ≤ Fintype.card ι + 1)
    (hn : E ≠ 0) (hz : ∀ i, productTransition E (X i) (Y i) = 0) :
    ¬ IsEntanglementBreaking E :=
  fun h => hn ((hy.productUnextendible hx (by omega)).eq_zero_of_isEntanglementBreaking h hz)

/-- Quantitative test for entanglement breaking with its dimension
factor absorbed in the trace of the output on the identity. -/
theorem IsEntanglementBreaking.productGap_mul_trace_le [NeZero a] [NeZero b] [Fintype ι]
    (he : IsEntanglementBreaking E) (X : ι → Fin a → ℂ) (Y : ι → Fin b → ℂ) :
    productGap Y X * (E 1).trace.re ≤ ∑ i, (productTransition E (X i) (Y i)).re := by
  have hs := isEntanglementBreaking_iff_isSeparable_choiMatrix.mp he
  have ht : (E 1).trace = (a : ℂ) * (choiMatrix E).trace := by
    simpa only [one_mul, transpose_one, one_kronecker_one, Matrix.mul_one] using
      trace_pairing E 1 1
  rw [ht]
  simp only [productTransition_eq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs.productGap_mul_trace_le Y X) (Nat.cast_nonneg _)

/-- For trace-preserving maps the right normalization is the input dimension. -/
theorem IsEntanglementBreaking.productGap_mul_dim_le [NeZero a] [NeZero b] [Fintype ι]
    (he : IsEntanglementBreaking E) (ht : IsTracePreservingMap E)
    (X : ι → Fin a → ℂ) (Y : ι → Fin b → ℂ) :
    productGap Y X * a ≤ ∑ i, (productTransition E (X i) (Y i)).re := by
  simpa only [ht 1, trace_one, Fintype.card_fin, Complex.natCast_re] using
    he.productGap_mul_trace_le X Y

end Matrix
