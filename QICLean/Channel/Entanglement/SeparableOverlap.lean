/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.Analysis.Norm.MatrixToEuclidean
public import QICLean.Channel.Positive.NPositivityChainStrict
public import QICLean.Channel.Entanglement.SeparableOperation
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Maximally entangled overlap after a separable operation

An input of Schmidt rank at most `r` gives overlap at most `r / d`
with the maximally entangled state of dimension `d` after any separable
operation. The estimate is homogeneous in the output, including for
postselected operations. For mixed inputs the dimension of either local
input space gives a bound. In particular a network cut may group all
parties on each side before this estimate is applied.

Compare Cui, Ji, Yu and Zeng, arXiv:1602.00401v1, Definition 1 and
Section III B. The argument uses the trace inequality for Schmidt
coefficients from the proof of the positivity threshold of the reduction map.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix Kronecker ComplexOrder
namespace QuantumInfo.SeparableOperation

variable {A B : Type} [Fintype A] [Fintype B] {d : ℕ}

/-- A rectangular product Kraus operator cannot increase Schmidt rank. -/
theorem schmidtRank_product_mulVec_le {U V : Type} [Finite V] (L : Matrix U A ℂ)
    (R : Matrix V B ℂ) (ψ : A × B → ℂ) :
    schmidtRank ((L ⊗ₖ R) *ᵥ ψ) ≤ schmidtRank ψ := by
  classical
  let := Fintype.ofFinite V
  have he : L ⊗ₖ R = (L ⊗ₖ (1 : Matrix V V ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ R) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [schmidtRank, he, ← Matrix.mulVec_mulVec, schmidtCoeffMatrix_kronecker_one_mulVec,
    schmidtCoeffMatrix_one_kronecker_mulVec]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

/-- The overlap inequality for one unnormalized vector. -/
theorem omega_overlap_le_rank (hd : 0 < d) (v : Fin d × Fin d → ℂ) :
    (d : ℝ) * (trace (omegaProj d * vecMulVec v (star v))).re ≤
      (schmidtRank v : ℝ) * (trace (vecMulVec v (star v))).re := by
  rw [trace_mul_vecMulVec_star, omegaProj_quadraticForm, Complex.ofReal_re,
    norm_star_omegaVec_dotProduct_sq, mul_inv_cancel_left₀ (by exact_mod_cast hd.ne'),
    trace_vecMulVec, dotProduct_comm, star_dotProduct_eq_trace_conjTranspose_mul]
  exact norm_trace_sq_le_rank_mul _

variable (S : SeparableOperation A B (Fin d) (Fin d))

/-- The factor on the right is the input Schmidt rank, even if an arbitrary
subset of classical records is retained. -/
theorem omega_overlap_pure_le (hd : 0 < d) (ψ : A × B → ℂ) :
    (d : ℝ) * (trace (omegaProj d * S.map (vecMulVec ψ (star ψ)))).re ≤
      (schmidtRank ψ : ℝ) * (trace (S.map (vecMulVec ψ (star ψ)))).re := by
  simp only [map_apply, mul_vecMulVec_mul_conjTranspose, trace_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (omega_overlap_le_rank hd _).trans ?_
  refine mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (schmidtRank_product_mulVec_le _ _ _)) ?_
  rw [trace_vecMulVec, dotProduct_comm, dotProduct_star_self_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A cut bound on the overlap with a maximally entangled state.
No trace-preservation or normalization hypothesis is needed. -/
theorem omega_overlap_le (hd : 0 < d) {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (d : ℝ) * (trace (omegaProj d * S.map ρ)).re ≤
      (min (Fintype.card A) (Fintype.card B) : ℕ) * (trace (S.map ρ)).re := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hρ
  simp only [map_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (S.omega_overlap_pure_le hd _).trans ?_
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (schmidtRank_le_min _)) ?_
  simp only [map_apply, mul_vecMulVec_mul_conjTranspose, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [trace_vecMulVec, dotProduct_comm, dotProduct_star_self_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If the output is a maximally entangled pair, its dimension cannot exceed
the smaller of the two input dimensions. -/
theorem le_card_of_map_eq_omegaProj (hd : 0 < d) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (he : S.map ρ = omegaProj d) :
    d ≤ min (Fintype.card A) (Fintype.card B) := by
  have h := S.omega_overlap_le hd hρ
  rw [he, omegaProj_mul_self, trace_omegaProj hd, Complex.one_re, mul_one, mul_one] at h
  exact_mod_cast h

end QuantumInfo.SeparableOperation
