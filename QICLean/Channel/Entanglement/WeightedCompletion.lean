/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Choi.Weight
import QICLean.Channel.OperatorMean.MeanDerivative
import Mathlib.Tactic.Ring

/-!
# Exact limits for diagonal rescaling of transpose-invariant matrices

The maximum of the two partial-transpose weights is adapted
from Tomás Correia, *A Rational IPT Quantum Channel in Dimension 10
with Entanglement-Breaking Index Three over Both Real and Complex
Scalars*, 2026, doi:10.5281/zenodo.25113569.
Here the scale, the index sets and the weights are arbitrary. A
first-order positive perturbation absorbs every higher-order
correction. This also gives a characterization of the possible
limiting matrices.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix ComplexOrder MatrixOrder Topology

namespace ChoiRectangular

variable {α β : Type*} {w : α × β → ℕ}
  {H : Matrix (α × β) (α × β) ℂ}

/-- Off-diagonal correction, divided by `t`. The positive difference of
two even weights contributes at least one remaining power of `t`. -/
noncomputable def transposeCorrection (w : α × β → ℕ)
    (H : Matrix (α × β) (α × β) ℂ) (t : ℝ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ =>
    let p := w (a, i) + w (b, j)
    let q := w (b, i) + w (a, j)
    if p < q then (t : ℂ) ^ (2 * (q - p) - 1) * H (b, i) (a, j) else 0

/-- The divided correction vanishes at the origin. -/
theorem transposeCorrection_zero (w : α × β → ℕ) (H : Matrix (α × β) (α × β) ℂ) :
    transposeCorrection w H 0 = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [transposeCorrection, of_apply, Complex.ofReal_zero, Matrix.zero_apply]
  split
  · rw [zero_pow (by omega), zero_mul]
  · rfl

/-- The correction depends continuously on the scale. -/
theorem continuous_transposeCorrection (w : α × β → ℕ)
    (H : Matrix (α × β) (α × β) ℂ) : Continuous (transposeCorrection w H) := by
  apply continuous_matrix
  rintro ⟨a, i⟩ ⟨b, j⟩
  simp only [transposeCorrection, of_apply]
  split
  · exact (Complex.continuous_ofReal.pow _).mul continuous_const
  · exact continuous_const

/-- The correction preserves Hermiticity. -/
theorem isHermitian_transposeCorrection (w : α × β → ℕ)
    (h : H.IsHermitian) (t : ℝ) : (transposeCorrection w H t).IsHermitian := by
  apply IsHermitian.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  simp only [transposeCorrection, of_apply, add_comm (w (b, j)) (w (a, i)),
    add_comm (w (a, j)) (w (b, i))]
  split <;> simp [h.apply, mul_comm]

/-- Necessity of the equalities and vanishing conditions. No regularity
of the family away from the one-sided limit is needed. -/
theorem weightCompatible_of_tendsto {B : ℝ → Matrix (α × β) (α × β) ℂ}
    (hc : Tendsto B (𝓝[>] 0) (𝓝 H))
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), OutputSymmetric (weightMatrix w t (B t))) :
    WeightCompatible w H := by
  intro a b i j hp
  let p := w (a, i) + w (b, j)
  let q := w (b, i) + w (a, j)
  change p ≤ q at hp
  have he : (fun t => B t (a, i) (b, j)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => (t : ℂ) ^ (2 * (q - p)) * B t (b, i) (a, j) := by
    filter_upwards [hs, self_mem_nhdsWithin] with t ht ht'
    apply mul_left_cancel₀ (pow_ne_zero (2 * p)
      (Complex.ofReal_ne_zero.mpr (show 0 < t from ht').ne'))
    rw [← mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hp]
    exact ht a b i j
  have hm (u v : α × β) : Tendsto (fun t => B t u v) (𝓝[>] 0) (𝓝 (H u v)) :=
    ((continuous_id.matrix_elem u v).tendsto _).comp hc
  have hz : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hh := tendsto_nhds_unique ((hm _ _).congr' he)
    ((hz.pow (2 * (q - p))).mul (hm (b, i) (a, j)))
  change H (a, i) (b, j) = if p = q then _ else _
  rw [hh]
  split
  · next h => simp [h]
  · next h => rw [zero_pow (by omega), zero_mul]

variable [DecidableEq α] [DecidableEq β]

/-- Make room for the correction by adding a diagonal of order `t`. -/
noncomputable def completedMatrix (w : α × β → ℕ)
    (H : Matrix (α × β) (α × β) ℂ) (t : ℝ) : Matrix (α × β) (α × β) ℂ :=
  (t : ℂ) • (1 + transposeCorrection w H t) + H

/-- The prescribed initial matrix is recovered exactly. -/
theorem completedMatrix_zero (w : α × β → ℕ) (H : Matrix (α × β) (α × β) ℂ) :
    completedMatrix w H 0 = H := by simp [completedMatrix]

/-- Polynomial dependence on the real scale. -/
theorem continuous_completedMatrix (w : α × β → ℕ)
    (H : Matrix (α × β) (α × β) ℂ) : Continuous (completedMatrix w H) :=
  (Complex.continuous_ofReal.smul
    (continuous_const.add (continuous_transposeCorrection w H))).add continuous_const

private theorem equal_weights (h : WeightCompatible w H) (t : ℝ) {a b : α} {i j : β}
    (he : w (a, i) + w (b, j) = w (b, i) + w (a, j)) :
    completedMatrix w H t (a, i) (b, j) = completedMatrix w H t (b, i) (a, j) := by
  have hz := h a b i j he.le
  rw [ite_eq_left he] at hz
  simp only [completedMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    transposeCorrection, of_apply, hz, he, lt_self_iff_false, ↓reduceIte,
    Prod.mk.injEq, eq_comm (a := a) (b := b)]

private theorem smaller_weight (h : WeightCompatible w H) (t : ℝ) {a b : α} {i j : β}
    (he : w (a, i) + w (b, j) < w (b, i) + w (a, j)) :
    completedMatrix w H t (a, i) (b, j) =
      (t : ℂ) ^ (2 * ((w (b, i) + w (a, j)) - (w (a, i) + w (b, j)))) *
        completedMatrix w H t (b, i) (a, j) := by
  have hz := h a b i j he.le
  rw [ite_eq_right he.ne] at hz
  have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ he
  simp only [completedMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, hab, hab.symm, false_and, ↓reduceIte, transposeCorrection, of_apply,
    he, not_lt_of_ge he.le, zero_add, smul_eq_mul, mul_zero, hz, add_zero]
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- Exact output partial-transpose symmetry at every scale. -/
theorem WeightCompatible.outputSymmetric (h : WeightCompatible w H) (t : ℝ) :
    OutputSymmetric (weightMatrix w t (completedMatrix w H t)) := by
  intro a b i j
  rw [weightMatrix_apply, weightMatrix_apply]
  rcases lt_trichotomy (w (a, i) + w (b, j)) (w (b, i) + w (a, j)) with he | he | he
  · rw [smaller_weight h t he, ← mul_assoc, ← pow_add]
    congr 2
    omega
  · rw [equal_weights h t he, he]
  · rw [smaller_weight h t he, ← mul_assoc, ← pow_add]
    congr 2
    omega

/-- Ordinary transpose symmetry is preserved when the initial data are real
symmetric. Together with output symmetry this gives both partial transposes. -/
theorem weightMatrix_completedMatrix_transpose (w : α × β → ℕ) (h : Hᵀ = H) (t : ℝ) :
    (weightMatrix w t (completedMatrix w H t))ᵀ =
      weightMatrix w t (completedMatrix w H t) := by
  have he (x y : α × β) : H y x = H x y := congrFun (congrFun h x) y
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [transpose_apply, weightMatrix_apply, weightMatrix_apply, add_comm (w (b, j))]
  simp only [completedMatrix, Matrix.add_apply, Matrix.smul_apply, transposeCorrection, of_apply,
    add_comm (w (b, j)) (w (a, i)), add_comm (w (a, j)) (w (b, i)),
    he (a, i) (b, j), he (b, i) (a, j), Matrix.one_apply, eq_comm (a := (b, j)) (b := (a, i))]

variable [Finite α] [Finite β]

/-- Near the origin the divided correction plus the identity is positive
definite. The completed matrix therefore dominates a positive definite matrix. -/
theorem eventually_completedMatrix_posDef (w : α × β → ℕ) (h : H.PosSemidef) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (completedMatrix w H t).PosDef := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let B := fun t => 1 + transposeCorrection w H t
  have ht : Tendsto B (𝓝[>] 0) (𝓝[hermitianSet (α × β)] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun t => isHermitian_one.add
      (isHermitian_transposeCorrection w h.isHermitian t)⟩
    have hc : Continuous B := continuous_const.add (continuous_transposeCorrection w H)
    simpa [B, transposeCorrection_zero] using (hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_posDef_nhdsWithin PosDef.one)]
    with t ht' hb
  have ht₀ : 0 < t := ht'
  exact (hb.smul (show 0 < (t : ℂ) by positivity)).add_posSemidef h

/-- Strictly positive definite realization of every compatible positive limit. -/
theorem eventually_weightMatrix_posDef (w : α × β → ℕ) (h : H.PosSemidef) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (weightMatrix w t (completedMatrix w H t)).PosDef := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  filter_upwards [self_mem_nhdsWithin, eventually_completedMatrix_posDef w h] with t ht hb
  rw [weightMatrix_eq]
  exact hb.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr
    (weightDiagonal_isUnit _ (show 0 < t from ht).ne'))

omit [DecidableEq α] [DecidableEq β] in
/-- Exact characterization of positive limits after undoing a monomial
rescaling. The realizing matrices can be chosen strictly positive definite
arbitrarily close to zero, even when the prescribed limit is singular. -/
theorem weightCompatible_posSemidef_iff :
    WeightCompatible w H ∧ H.PosSemidef ↔
      ∃ B : ℝ → Matrix (α × β) (α × β) ℂ, Tendsto B (𝓝[>] 0) (𝓝 H) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, (B t).PosDef ∧ OutputSymmetric (weightMatrix w t (B t)) := by
  classical
  constructor
  · rintro ⟨hw, hh⟩
    refine ⟨completedMatrix w H, ?_, (eventually_completedMatrix_posDef w hh).mono
      fun t ht => ⟨ht, hw.outputSymmetric t⟩⟩
    simpa only [completedMatrix_zero] using
      ((continuous_completedMatrix w H).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  · rintro ⟨B, ht, hh⟩
    exact ⟨weightCompatible_of_tendsto ht (hh.mono fun _ h => h.2),
      isClosed_setOfPred_posSemidef.mem_of_tendsto ht (hh.mono fun _ h => h.1.posSemidef)⟩

end ChoiRectangular
