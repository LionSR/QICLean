/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.POVM.Helstrom

/-!
# Projection-valued measures

A projection-valued measure with `n` outcomes is a family of Hermitian matrices
$P_1,\dots,P_n$ with $P_iP_j=\delta_{ij}P_i$ and $\sum_iP_i=\mathbf 1$. Every such family is a
POVM, and the two effects of the Helstrom measurement form one.

## Main definitions

* `PVM` — a projection-valued measure (Definition 1.3).
* `PVM.toPOVM` — the POVM of a projection-valued measure.
* `POVM.helstromPVM` — the Helstrom measurement as a projection-valued measure.

**Corrected (false-source, Definition 1.3):** the notes ask the operators to be positive
definite and to satisfy $P_iP_j=\delta_{ij}\mathbf 1$. Then each $P_i$ is the identity and
$\sum_iP_i=\mathbf 1$ forces a single outcome, which contradicts the notes' use of the Helstrom
measurement as a projective measurement. The permanent corrected conditions are Hermitian
operators with $P_iP_j=\delta_{ij}P_i$, which is what is formalized here. Documented in
`docs/paper-gaps/trivedi26_projective_measurement_and_purified_fidelity.tex`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.3.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Finset

noncomputable section

variable {D n : ℕ}

/-- A **projection-valued measure** with `n` outcomes on `M_D(ℂ)`: Hermitian matrices with
$P_iP_j=\delta_{ij}P_i$ summing to the identity.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.3 (with the correction described
in the module docstring). -/
structure PVM (D n : ℕ) where
  /-- The `n` projections. -/
  ops : Fin n → Matrix (Fin D) (Fin D) ℂ
  /-- Each projection is Hermitian. -/
  isHermitian : ∀ i, (ops i).IsHermitian
  /-- Orthogonality and idempotence: $P_iP_j=\delta_{ij}P_i$. -/
  mul_eq : ∀ i j, ops i * ops j = if i = j then ops i else 0
  /-- Resolution of the identity: the projections sum to `𝟙`. -/
  sum_eq_one : ∑ i, ops i = (1 : Matrix (Fin D) (Fin D) ℂ)

namespace PVM

variable (P : PVM D n)

/-- Each operator of a projection-valued measure is idempotent. -/
theorem mul_self (i : Fin n) : P.ops i * P.ops i = P.ops i := by
  simpa using P.mul_eq i i

/-- Distinct operators of a projection-valued measure are orthogonal. -/
theorem mul_eq_zero {i j : Fin n} (hij : i ≠ j) : P.ops i * P.ops j = 0 := by
  simpa [hij] using P.mul_eq i j

/-- Each operator of a projection-valued measure is positive semidefinite, since
$P_i=P_i^\dagger P_i$. -/
theorem posSemidef (i : Fin n) : (P.ops i).PosSemidef := by
  have h : P.ops i = (P.ops i)ᴴ * P.ops i := by rw [(P.isHermitian i).eq, P.mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- A projection-valued measure is a POVM.

Source: Trivedi, NAT3045 (2026), Preliminaries, remark after Definition 1.3. -/
def toPOVM : POVM D n where
  ops := P.ops
  posSemidef := P.posSemidef
  sum_eq_one := P.sum_eq_one

@[simp]
theorem toPOVM_ops (i : Fin n) : P.toPOVM.ops i = P.ops i := rfl

end PVM

namespace POVM

/-- A POVM whose effects are idempotent and pairwise orthogonal is a projection-valued
measure.

Source: Trivedi, NAT3045 (2026), Preliminaries, remark after Definition 1.3. -/
def toPVM (E : POVM D n) (h : ∀ i j, E.ops i * E.ops j = if i = j then E.ops i else 0) :
    PVM D n where
  ops := E.ops
  isHermitian i := (E.posSemidef i).isHermitian
  mul_eq := h
  sum_eq_one := E.sum_eq_one

/-- The Helstrom measurement of a Hermitian matrix is a projection-valued measure: its two
effects are complementary projections.

Source: Trivedi, NAT3045 (2026), Preliminaries, proof of Theorem 1.13. -/
def helstromPVM {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.IsHermitian) : PVM D 2 :=
  (helstrom hX).toPVM fun i j ↦ by
    have hP := hX.posPartSupportProj_mul_posPartSupportProj
    fin_cases i <;> fin_cases j <;>
      simp [helstrom, Matrix.mul_sub, Matrix.sub_mul, hP]

@[simp]
theorem helstromPVM_toPOVM {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.IsHermitian) :
    (helstromPVM hX).toPOVM = helstrom hX := rfl

end POVM

end
