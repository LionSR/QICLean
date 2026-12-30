/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Prod

/-!
# Local dimension changes by permutation matrices

An exchange of dimensions `m,n` sends `m × n` input letters bijectively to
`n × m` output letters. We only prescribe the change of local dimensions.
The image of an individual letter is free. Its matrix is a sum of at most
`r` Kronecker products of rectangular matrices.

Splitting one input alphabet and the opposite output alphabet adds costs.
Thus a dissection of the rectangle by successive straight cuts into squares
gives a permutation with one product term for each square.
-/

@[expose] public section

namespace Matrix

private def exchangeOn (X Y : Type) [DecidableEq X] [DecidableEq Y] (r : ℕ) : Prop :=
  ∃ (e : X × Y ≃ Y × X) (A : Fin r → Matrix Y X ℂ) (B : Fin r → Matrix X Y ℂ),
    ∀ x y u v, (if e (x, y) = (u, v) then (1 : ℂ) else 0) = ∑ i, A i u x * B i v y

/-- A permutation of the joint basis, exchanging the local dimensions,
with a product expansion of length at most `r` (zero terms are allowed). -/
def Exchange (m n r : ℕ) : Prop :=
  ∃ (e : Fin m × Fin n ≃ Fin n × Fin m)
    (A : Fin r → Matrix (Fin n) (Fin m) ℂ) (B : Fin r → Matrix (Fin m) (Fin n) ℂ),
    ∀ x y u v, (if e (x, y) = (u, v) then (1 : ℂ) else 0) = ∑ i, A i u x * B i v y

namespace Exchange

variable {m n k r s : ℕ}

/-- Padding the expansion with zero terms. -/
theorem mono (h : Exchange m n r) (hrs : r ≤ s) : Exchange m n s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
  obtain ⟨e, A, B, he⟩ := h
  refine ⟨e, fun i ↦ Sum.elim A (fun _ : Fin t ↦ 0) (finSumFinEquiv.symm i),
    fun i ↦ Sum.elim B (fun _ : Fin t ↦ 0) (finSumFinEquiv.symm i), ?_⟩
  intro x y u v
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type, he]

/-- The two parties can be interchanged. -/
theorem symm (h : Exchange m n r) : Exchange n m r := by
  obtain ⟨e, A, B, he⟩ := h
  refine ⟨(Equiv.prodComm _ _).trans (e.trans (Equiv.prodComm _ _)), B, A, ?_⟩
  intro x y u v
  simpa [mul_comm, Prod.ext_iff, and_comm] using he y x v u

/-- Empty rectangles have zero cost. -/
theorem zero_left (n : ℕ) : Exchange 0 n 0 :=
  ⟨Equiv.prodComm _ _, fun _ ↦ 0, fun _ ↦ 0, fun x ↦ Fin.elim0 x⟩

/-- Two equal dimensions require only the identity. -/
theorem square (n : ℕ) : Exchange n n 1 := by
  refine ⟨Equiv.refl _, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  intro x y u v
  by_cases h : x = u <;> by_cases k : y = v <;> simp_all [Matrix.one_apply, eq_comm]

private theorem transport {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X ≃ Fin m) (g : Y ≃ Fin n) (h : exchangeOn X Y r) : Exchange m n r := by
  obtain ⟨e, A, B, he⟩ := h
  refine ⟨(f.symm.prodCongr g.symm).trans (e.trans (g.prodCongr f)),
    fun i ↦ (A i).submatrix g.symm f.symm, fun i ↦ (B i).submatrix f.symm g.symm, ?_⟩
  intro x y u v
  simp only [Equiv.trans_apply, ← (g.prodCongr f).eq_symm_apply]
  exact he (f.symm x) (g.symm y) (g.symm u) (f.symm v)

/-- Join two permutations along one input and the opposite output. -/
theorem add_left (h : Exchange m n r) (h' : Exchange k n s) :
    Exchange (m + k) n (r + s) := by
  obtain ⟨e, A, B, he⟩ := h
  obtain ⟨f, C, D, hf⟩ := h'
  apply transport finSumFinEquiv (Equiv.refl _)
  let L : Fin r ⊕ Fin s → Matrix (Fin n) (Fin m ⊕ Fin k) ℂ :=
    Sum.elim (fun i ↦ of fun u ↦ Sum.elim (A i u) (fun _ ↦ 0))
      (fun i ↦ of fun u ↦ Sum.elim (fun _ ↦ 0) (C i u))
  let R : Fin r ⊕ Fin s → Matrix (Fin m ⊕ Fin k) (Fin n) ℂ :=
    Sum.elim (fun i ↦ of fun v y ↦ Sum.elim (fun w ↦ B i w y) (fun _ ↦ 0) v)
      (fun i ↦ of fun v y ↦ Sum.elim (fun _ ↦ 0) (fun w ↦ D i w y) v)
  refine ⟨(Equiv.sumProdDistrib _ _ _).trans
    ((e.sumCongr f).trans (Equiv.prodSumDistrib _ _ _).symm),
    L ∘ finSumFinEquiv.symm, R ∘ finSumFinEquiv.symm, ?_⟩
  intro x y u v
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Prod.ext_iff] at he hf
  cases x <;> cases v <;>
    simp [Fintype.sum_sum_type, L, R, Equiv.sumProdDistrib, Equiv.prodSumDistrib,
      Prod.ext_iff, he, hf]

/-- A strip made of `k` equal squares. -/
theorem strip (k n : ℕ) : Exchange (k * n) n k := by
  induction k with
  | zero => simpa using zero_left n
  | succ k ih => rw [Nat.succ_mul]; exact ih.add_left (square _)

end Exchange
end Matrix
