/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Choi.Weight
public import QICLean.Channel.KrausMap.KrausCPTP
import Mathlib.Tactic.Ring

/-!
# Diagonal filters and output symmetry in Choi coordinates

A monomial filter before the map adds the input weight to each
Choi coordinate. A filter after the map adds the output weight.
The two identities hold at zero with no divisions.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix ComplexOrder MatrixOrder Topology

namespace ChoiRectangular

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Entry formula for the inverse of the normalized Choi assignment. -/
theorem mapOfChoiMatrix_apply {a b : ℕ} (H : Matrix (Fin b × Fin a) (Fin b × Fin a) ℂ)
    (X : Matrix (Fin a) (Fin a) ℂ) (i j : Fin b) :
    mapOfChoiMatrix H X i j = a * ∑ k, ∑ l, H (i, k) (j, l) * X k l := rfl

/-- A transpose-invariant Choi matrix gives symmetric outputs. -/
theorem OutputSymmetric.transpose_mapOfChoiMatrix {a b : ℕ}
    {H : Matrix (Fin b × Fin a) (Fin b × Fin a) ℂ}
    (h : OutputSymmetric H) (X : Matrix (Fin a) (Fin a) ℂ) :
    (mapOfChoiMatrix H X)ᵀ = mapOfChoiMatrix H X := by
  ext i j
  simp only [mapOfChoiMatrix_apply, transpose_apply]
  exact congrArg ((a : ℂ) * ·) (Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => congrArg (· * X k l) (h j i k l))

/-- The matrix action varies continuously with both the Choi matrix and the input. -/
theorem continuous_mapOfChoiMatrix {α : Type*} [TopologicalSpace α] {a b : ℕ}
    {H : α → Matrix (Fin b × Fin a) (Fin b × Fin a) ℂ}
    {X : α → Matrix (Fin a) (Fin a) ℂ} (hh : Continuous H) (hx : Continuous X) :
    Continuous fun t => mapOfChoiMatrix (H t) (X t) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ =>
      (hh.matrix_elem (i, k) (j, l)).mul (hx.matrix_elem k l))

/-- Entry formula for a single diagonal filter. -/
theorem singleKrausMap_weightDiagonal_apply (m : Fin d → ℕ) (t : ℝ) (X : Mat)
    (i j : Fin d) :
    singleKrausMap (weightDiagonal m t) X i j =
      (t : ℂ) ^ (2 * (m i + m j)) * X i j := by
  rw [singleKrausMap_apply, ← weightMatrix_eq, weightMatrix_apply]

/-- A change of input and output filters intertwines two monomial scalings
of the same Choi matrix. -/
theorem weightMatrix_intertwine {w u : Fin d × Fin d → ℕ} {m n : Fin d → ℕ}
    (he : ∀ a i, w (a, i) + m i = u (a, i) + n a) (H : Joint) (t : ℝ) :
    (mapOfChoiMatrix (weightMatrix w t H)).comp (singleKrausMap (weightDiagonal m t)) =
      (singleKrausMap (weightDiagonal n t)).comp (mapOfChoiMatrix (weightMatrix u t H)) := by
  apply LinearMap.ext
  intro X
  ext a b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_weightDiagonal_apply]
  simp only [mapOfChoiMatrix_apply,
    singleKrausMap_weightDiagonal_apply, weightMatrix_apply]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add]
  congr 3
  have h₁ := he a i
  have h₂ := he b j
  omega

end ChoiRectangular
