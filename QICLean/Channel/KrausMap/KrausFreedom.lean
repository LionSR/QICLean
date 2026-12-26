/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.Unitary.MatrixGramUnitary
import Mathlib.Analysis.Matrix.Order

/-!
# Rectangular Kraus freedom (Wolf Theorem 2.1 item 4, necessary direction)

This file proves the necessary direction of the Kraus freedom theorem:
if two Kraus families define the same completely positive map, they are
related by a rectangular isometry.

The results are stated for rectangular Kraus operators
`Kⱼ : Matrix (Fin d') (Fin d) ℂ`, i.e. for maps `T : M_d(ℂ) → M_{d'}(ℂ)`
between matrix algebras of possibly different dimensions; the square
development is the specialization `d = d'`.

## Main results

* `kraus_dual_eq_of_map_eq` — dual map equality from primal map equality
* `kraus_conjTranspose_mul_eq_of_map_eq` — equal Stinespring Gramians
* `kraus_rectangular_freedom` — two Kraus families `{Bα}` and `{Aj}` with
  `∑ Bα X Bα† = ∑ Aj X Aj†` are related by a rectangular isometry `V` satisfying
  `V†V = 1` and `Bα = ∑j Vαj • Aj`

## Proof outline (Wolf Theorem 2.1 item 4)

Equal completely positive maps have equal Gram matrices of the vectorized Kraus operators, by
evaluation on matrix units; two matrices with the same Gram matrix differ by an isometry
(`Matrix.exists_isIsometry_mul_eq_of_conjTranspose_mul_eq`).

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 2.1 item 4][Wolf2012QChannels]
* arXiv:1606.00608, Section 3 (application to RFP characterisation)
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace
open Matrix Finset BigOperators

variable {d d' : ℕ}

/-! ### Auxiliary lemma: dual map equality from primal map equality -/

/-- If two Kraus families define the same Schrödinger map, they also define
the same Heisenberg dual: `∑ Bα† Y Bα = ∑ Aj† Y Aj` for all `Y`.

This follows because a linear map determines its adjoint (w.r.t. the
trace inner product) uniquely. Stated for rectangular Kraus operators
`Matrix (Fin d') (Fin d) ℂ`; the square form is the specialization
`d = d'`. -/
theorem kraus_dual_eq_of_map_eq
    {r₁ r₂ : ℕ}
    (B : Fin r₁ → Matrix (Fin d') (Fin d) ℂ)
    (A : Fin r₂ → Matrix (Fin d') (Fin d) ℂ)
    (h : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      ∑ α : Fin r₁, B α * X * (B α)ᴴ =
      ∑ j : Fin r₂, A j * X * (A j)ᴴ) :
    ∀ Y : Matrix (Fin d') (Fin d') ℂ,
      ∑ α : Fin r₁, (B α)ᴴ * Y * B α =
      ∑ j : Fin r₂, (A j)ᴴ * Y * A j := by
  intro Y
  apply (Matrix.ext_iff_trace_mul_right).2
  intro X
  simp_rw [Finset.sum_mul, Matrix.trace_sum]
  have trace_cycle : ∀ K : Matrix (Fin d') (Fin d) ℂ,
      trace (Kᴴ * Y * K * X) = trace (K * X * Kᴴ * Y) := fun K => by
    rw [Matrix.mul_assoc (Kᴴ * Y) K X, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc (K * X) Kᴴ Y]
  simp_rw [trace_cycle]
  rw [← Matrix.trace_sum, ← Matrix.trace_sum,
      ← Finset.sum_mul, ← Finset.sum_mul]
  rw [h X]

/-- Map equality implies equal Stinespring Gramians:
`∑ Bα†Bα = ∑ Aj†Aj`. -/
theorem kraus_conjTranspose_mul_eq_of_map_eq
    {r₁ r₂ : ℕ}
    (B : Fin r₁ → Matrix (Fin d') (Fin d) ℂ)
    (A : Fin r₂ → Matrix (Fin d') (Fin d) ℂ)
    (h : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      ∑ α : Fin r₁, B α * X * (B α)ᴴ =
      ∑ j : Fin r₂, A j * X * (A j)ᴴ) :
    ∑ α : Fin r₁, (B α)ᴴ * B α =
    ∑ j : Fin r₂, (A j)ᴴ * A j := by
  have hdual := kraus_dual_eq_of_map_eq B A h
  simpa [Matrix.mul_one] using hdual 1

/-! ### Rectangular Kraus freedom -/

/-- **Rectangular Kraus freedom** (Wolf Theorem 2.1 item 4, necessary direction):
if two finite Kraus families define the same completely positive map and the second is no
larger than the first, then the first is a linear combination of the second via an isometry
`V` with `V†V = 1`.

The Kraus operators are rectangular (`Matrix (Fin d') (Fin d) ℂ`), covering maps
`M_d(ℂ) → M_{d'}(ℂ)`; the square form is the specialization `d = d'`.

**Proof**: evaluating the map on matrix units shows that the vectorized families, written as
matrices with rows indexed by the Kraus index, have the same Gram matrix. Hence they differ by
an isometry. -/
theorem kraus_rectangular_freedom'
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B : ι₁ → Matrix (Fin d') (Fin d) ℂ)
    (A : ι₂ → Matrix (Fin d') (Fin d) ℂ)
    (h : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      ∑ α, B α * X * (B α)ᴴ =
      ∑ j, A j * X * (A j)ᴴ)
    (hCard : Fintype.card ι₂ ≤ Fintype.card ι₁) :
    ∃ V : Matrix ι₁ ι₂ ℂ,
      V.conjTranspose * V = 1 ∧
      ∀ α, B α = ∑ j, V α j • A j := by
  have hentry (K : Matrix (Fin d') (Fin d) ℂ) (a c : Fin d') (b e : Fin d) :
      (K * Matrix.single e b (1 : ℂ) * Kᴴ) c a = star (K a b) * K c e := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b, Matrix.mul_single_apply_same,
      Matrix.conjTranspose_apply, mul_one, mul_comm]
    · intro x _ hx
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]
    · simp
  obtain ⟨V, hV, hBA⟩ := Matrix.exists_isIsometry_mul_eq_of_conjTranspose_mul_eq
    (Matrix.of fun α (x : Fin d' × Fin d) ↦ B α x.1 x.2)
    (Matrix.of fun j (x : Fin d' × Fin d) ↦ A j x.1 x.2) (by
      ext ⟨a, b⟩ ⟨c, e⟩
      have hX := congrFun (congrFun (h (Matrix.single e b 1)) c) a
      simp only [Matrix.sum_apply, hentry] at hX
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] using hX) hCard
  refine ⟨V, hV, fun α ↦ ?_⟩
  ext a b
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.of_apply] using congrFun (congrFun hBA α) (a, b)

/-- `kraus_rectangular_freedom'` for families indexed by `Fin r₁` and `Fin r₂`. -/
theorem kraus_rectangular_freedom
    {r₁ r₂ : ℕ}
    (B : Fin r₁ → Matrix (Fin d') (Fin d) ℂ)
    (A : Fin r₂ → Matrix (Fin d') (Fin d) ℂ)
    (h : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      ∑ α : Fin r₁, B α * X * (B α)ᴴ =
      ∑ j : Fin r₂, A j * X * (A j)ᴴ)
    (hCard : r₂ ≤ r₁) :
    ∃ V : Matrix (Fin r₁) (Fin r₂) ℂ,
      V.conjTranspose * V = 1 ∧
      ∀ α : Fin r₁, B α = ∑ j : Fin r₂, V α j • A j :=
  kraus_rectangular_freedom' B A h (by simpa only [Fintype.card_fin] using hCard)
