/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Choi.Rectangular
import Mathlib.Tactic.Ring

/-!
# Even monomial rescaling and partial-transpose compatibility

The maximum of the two partial-transpose weights is adapted
from Tomás Correia, *A Rational IPT Quantum Channel in Dimension 10
with Entanglement-Breaking Index Three over Both Real and Complex
Scalars*, 2026, doi:10.5281/zenodo.25113569.
Even exponents leave room to raise the diagonal by a first-order
amount while all off-diagonal corrections start at second order.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix ComplexOrder MatrixOrder Topology

namespace ChoiRectangular

variable {α β : Type*}

/-- Diagonal filter with even exponents. At zero this is precisely the
coordinate projection on the zero set of the weight function. -/
noncomputable def weightDiagonal [DecidableEq α] (w : α → ℕ) (t : ℝ) : Matrix α α ℂ :=
  diagonal fun i => (t : ℂ) ^ (2 * w i)

/-- Real weights produce self-adjoint diagonal filters. -/
theorem weightDiagonal_self [DecidableEq α] (w : α → ℕ) (t : ℝ) :
    (weightDiagonal w t)ᴴ = weightDiagonal w t := by
  rw [weightDiagonal, diagonal_conjTranspose]
  congr 1
  ext i
  simp

/-- The filters can be removed at any nonzero parameter. -/
theorem weightDiagonal_isUnit [DecidableEq α] [Fintype α] (w : α → ℕ) {t : ℝ} (ht : t ≠ 0) :
    IsUnit (weightDiagonal w t) :=
  isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ =>
    isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)))

/-- Rescale the rows and columns of a matrix by even powers of `t`. -/
noncomputable def weightMatrix (w : α → ℕ) (t : ℝ) (H : Matrix α α ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => (t : ℂ) ^ (2 * (w i + w j)) * H i j

/-- The exponent on an entry is the sum of the two diagonal exponents. -/
theorem weightMatrix_apply (w : α → ℕ) (t : ℝ) (H : Matrix α α ℂ) (i j : α) :
    weightMatrix w t H i j = (t : ℂ) ^ (2 * (w i + w j)) * H i j := rfl

/-- Entrywise rescaling is a congruence even when the diagonal is singular. -/
theorem weightMatrix_eq [DecidableEq α] [Fintype α] (w : α → ℕ) (t : ℝ) (H : Matrix α α ℂ) :
    weightMatrix w t H = weightDiagonal w t * H * (weightDiagonal w t)ᴴ := by
  ext i j
  rw [weightMatrix_apply, weightDiagonal_self, weightDiagonal, mul_diagonal, diagonal_mul,
    Nat.mul_add, pow_add]
  ring

/-- The limiting matrix keeps the principal submatrix at zero weight. -/
theorem weightMatrix_zero (w : α → ℕ) (H : Matrix α α ℂ) (i j : α) :
    weightMatrix w 0 H i j = if w i = 0 ∧ w j = 0 then H i j else 0 := by
  rw [weightMatrix_apply, Complex.ofReal_zero]
  split
  · next h => simp [h.1, h.2]
  · next h => rw [zero_pow (by omega), zero_mul]

/-- Continuity through zero, including matrix entries of weight zero. -/
theorem continuous_weightMatrix (w : α → ℕ) {H : ℝ → Matrix α α ℂ} (h : Continuous H) :
    Continuous fun t => weightMatrix w t (H t) :=
  continuous_matrix fun i j => (Complex.continuous_ofReal.pow _).mul (h.matrix_elem i j)

/-- The weighted limit of a matrix invariant under output partial
transpose must agree on equal-weight pairs and vanish on the lower
side of every unequal pair. -/
def WeightCompatible {R : Type*} [Zero R] (w : α × β → ℕ)
    (H : Matrix (α × β) (α × β) R) : Prop :=
  ∀ a b i j, w (a, i) + w (b, j) ≤ w (b, i) + w (a, j) →
    H (a, i) (b, j) =
      if w (a, i) + w (b, j) = w (b, i) + w (a, j) then H (b, i) (a, j) else 0

/-- Invariance under the partial transpose of output coordinates. -/
def OutputSymmetric {R : Type*} (H : Matrix (α × β) (α × β) R) : Prop :=
  ∀ a b i j, H (a, i) (b, j) = H (b, i) (a, j)

end ChoiRectangular
