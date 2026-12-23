/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Order
public import QICLean.Algebra.Kronecker.PiKronecker
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Word.OrderedProduct

/-!
# Kronecker powers of the matrix of a map, and traces of products of sums

For a constant family `u^{⊗N}` of the Kronecker product `Matrix.piKronecker`, when `u` is the
matrix of a map on basis labels, the Kronecker power acts on configurations by applying that map
at every site. The trace of an ordered product of linear combinations expands as a sum over
choice functions.

Moved from TNLean, `TNLean/Algebra/FinKronecker.lean` at commit `49b78ed821` (Apache-2.0).

## Main results

* `Matrix.piKronecker_mul_apply_of_eq_ite`, `Matrix.mul_piKronecker_apply_of_eq_ite`.
* `Matrix.trace_prod_ofFn_sum_smul`.

Moved from TNLean, `TNLean/MPS/Operator/Boundary/Boundary.lean` at commit `021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section ConstantFamily

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Left multiplication by the Kronecker power of the matrix of a map `f` moves the row
configuration along `f`. -/
theorem piKronecker_mul_apply_of_eq_ite {u : Matrix ι ι ℂ} {f : ι → ι}
    (hu : ∀ i j, u i j = if j = f i then 1 else 0) (B : Matrix (Fin N → ι) κ ℂ)
    (σ : Fin N → ι) (τ : κ) :
    ((piKronecker fun _ : Fin N => u) * B) σ τ = B (fun k => f (σ k)) τ := by
  simp only [Matrix.mul_apply, piKronecker_apply, hu, Fintype.prod_boole, ← funext_iff,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Right multiplication by the Kronecker power of the transposed matrix of a map `g` moves
the column configuration along `g`. -/
theorem mul_piKronecker_apply_of_eq_ite {u : Matrix ι ι ℂ} {g : ι → ι}
    (hu : ∀ i j, u i j = if i = g j then 1 else 0) (B : Matrix κ (Fin N → ι) ℂ)
    (σ : κ) (τ : Fin N → ι) :
    (B * piKronecker fun _ : Fin N => u) σ τ = B σ (fun k => g (τ k)) := by
  simp only [Matrix.mul_apply, piKronecker_apply, hu, Fintype.prod_boole, ← funext_iff,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ConstantFamily

/-- Expansion of the trace of an ordered product of linear combinations: the trace of
`∏_l (∑_j f_{l j} B_{l j})` is the sum over choice functions `ch` of
`(∏_l f_{l, ch l}) tr(∏_l B_{l, ch l})`. -/
theorem trace_prod_ofFn_sum_smul {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J] {L : ℕ}
    (f : Fin L → J → ℂ) (B : Fin L → J → Matrix n n ℂ) :
    trace ((List.ofFn fun l => ∑ j, f l j • B l j).prod) =
      ∑ ch : Fin L → J, (∏ l, f l (ch l)) * trace ((List.ofFn fun l => B l (ch l)).prod) := by
  rw [List.prod_ofFn_sum, trace_sum]
  refine Finset.sum_congr rfl fun ch _ => ?_
  rw [List.prod_ofFn_smul, trace_smul, smul_eq_mul]

end Matrix

section

open scoped Matrix ComplexOrder BigOperators Kronecker

namespace Matrix

/-- Expansion of a boundary-weighted trace through a product of linear combinations. -/
theorem trace_mul_prod_ofFn_sum_smul {n J : Type*} [Fintype n] [DecidableEq n]
    [Fintype J] {L : ℕ} (X : Matrix n n ℂ)
    (f : Fin L → J → ℂ) (B : Fin L → J → Matrix n n ℂ) :
    trace (X * (List.ofFn fun l => ∑ j, f l j • B l j).prod) =
      ∑ ch : Fin L → J, (∏ l, f l (ch l)) *
        trace (X * (List.ofFn fun l => B l (ch l)).prod) := by
  rw [List.prod_ofFn_sum, Matrix.mul_sum, trace_sum]
  simp only [List.prod_ofFn_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- Enumerating a finite union of matrix families does not change its members, and scalar weights
in a linear combination can be absorbed into the left Kronecker factors.
Supporting algebra for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
theorem exists_flattened_kronecker_family
    {α μ ν : Type*} [Fintype α]
    (n : α → ℕ) (Wnode : (a : α) → Fin (n a) → Matrix ν ν ℂ) :
    ∃ (N : ℕ) (W : Fin N → Matrix ν ν ℂ),
      N = ∑ a, n a ∧
      (∀ j, ∃ a i, W j = Wnode a i) ∧
      ∀ (Mnode : (a : α) → Fin (n a) → Matrix μ μ ℂ) (c : α → ℂ),
        ∃ M : Fin N → Matrix μ μ ℂ,
          (∑ a, c a • (∑ i, Mnode a i ⊗ₖ Wnode a i)) = ∑ j, M j ⊗ₖ W j := by
  classical
  let N := ∑ a, n a
  let e : (Σ a : α, Fin (n a)) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let W := fun j : Fin N ↦ Wnode (e.symm j).1 (e.symm j).2
  refine ⟨N, W, rfl, fun j ↦ ⟨(e.symm j).1, (e.symm j).2, rfl⟩, ?_⟩
  intro Mnode c
  refine ⟨fun j ↦ c (e.symm j).1 • Mnode (e.symm j).1 (e.symm j).2, ?_⟩
  calc
    (∑ a, c a • (∑ i, Mnode a i ⊗ₖ Wnode a i)) =
        ∑ s : Σ a : α, Fin (n a), (c s.1 • Mnode s.1 s.2) ⊗ₖ Wnode s.1 s.2 := by
      simp only [Fintype.sum_sigma, Matrix.smul_kronecker, Finset.smul_sum]
    _ = _ := (Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)).symm

end Matrix

end
