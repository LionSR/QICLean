/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.CopositiveClosure
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Support of a channel effect

A Kraus operator vanishes on the kernel of the input effect, even when
this effect has rank zero. We also record the exact condition for
passing a single-Kraus input through a support completion.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- A density operator in every nonzero output dimension. -/
theorem exists_posSemidef_trace_one (hb : 0 < b) :
    ∃ ρ : Mat b, ρ.PosSemidef ∧ ρ.trace = 1 := by
  refine ⟨(b : ℂ)⁻¹ • 1, PosSemidef.one.smul (by positivity), ?_⟩
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

/-- Restricting the input of a completed map to an isometrically embedded
sector gives back the original map. Only range containment is needed. -/
theorem supportCompletion_singleKrausMap
    (E : Mat a →ₗ[ℂ] Mat b) {P : Mat a} (hP : IsOrthogonalProjection P)
    (ρ : Mat b) {V : Matrix (Fin a) (Fin d) ℂ} (hV : P * V = V) (X : Mat d) :
    supportCompletion E P ρ (singleKrausMap V X) = E (singleKrausMap V X) := by
  apply supportCompletion_apply_of_supported _ _ _ _ hP.1 hP.2
  have hV' : Vᴴ * P = Vᴴ := by
    simpa only [conjTranspose_mul, hP.1.eq] using congrArg conjTranspose hV
  rw [singleKrausMap_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.mul_assoc,
    hV']

/-- Every Kraus operator is supported on the input effect. A zero on its
complement cannot arise by cancellation, since the trace is a sum of squares. -/
theorem kraus_mul_eq_of_trace_zero {r : ℕ} {K : Fin r → Matrix (Fin b) (Fin a) ℂ}
    (hK : ∀ X, E X = ∑ i, K i * X * (K i)ᴴ) {P : Mat a}
    (hP : (E ((1 - P) * (1 - P)ᴴ)).trace = 0) (i : Fin r) : K i * P = K i := by
  rw [hK, trace_sum] at hP
  have hn (j : Fin r) :
      0 ≤ trace (K j * ((1 - P) * (1 - P)ᴴ) * (K j)ᴴ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (1 - P)ᴴ, ← conjTranspose_mul]
    exact (posSemidef_self_mul_conjTranspose _).trace_nonneg
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hP i (Finset.mem_univ i)
  have hz : K i * (1 - P) = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [trace_mul_comm]
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using ht
  rw [Matrix.mul_sub, Matrix.mul_one] at hz
  exact (sub_eq_zero.mp hz).symm

/-- An input compression has no effect on a CP map if the adjoint image
of the identity is supported there. -/
theorem _root_.IsCPMap.apply_compress_of_traceAdjointMap (hE : IsCPMap E)
    {P : Mat a} (hP : traceAdjointMap E 1 * P = traceAdjointMap E 1) (X : Mat a) :
    E (singleKrausMap P X) = E X := by
  have hz : (E ((1 - P) * (1 - P)ᴴ)).trace = 0 := by
    rw [← Matrix.one_mul (E _), ← trace_traceAdjointMap_mul, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, hP, sub_self, Matrix.zero_mul, trace_zero]
  obtain ⟨r, K, hK⟩ := hE
  rw [hK, hK]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := kraus_mul_eq_of_trace_zero hK hz i
  change singleKrausMap (K i) (singleKrausMap P X) = singleKrausMap (K i) X
  rw [← LinearMap.comp_apply, singleKrausMap_comp, hi]

end Matrix
