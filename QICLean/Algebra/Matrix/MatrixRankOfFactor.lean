/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Rank from a factorization and an identity minor

A matrix that factors through a `k`-dimensional space and contains an identity submatrix of size
`k` has rank exactly `k`: the factorization bounds the rank above and the identity minor bounds it
below.

Moved from TNLean, `TNLean/Algebra/MatrixRankOfFactor.lean`
at commit `49b78ed821` (Apache-2.0).

Moved from TNLean, `TNLean/MPS/MPU/Circuit/Gates/FiniteAlphabetRows.lean` at commit `021ba0bd19`
(Apache-2.0).
-/

@[expose] public section

namespace Matrix

variable {R m n k : Type*} [Field R] [Finite n] [Fintype k] [DecidableEq k]

/-- A matrix `M = A * B` that factors through `k` and has an identity submatrix indexed by `k`
has rank `Fintype.card k`. -/
theorem rank_eq_card_of_eq_mul_of_submatrix_eq_one (M : Matrix m n R) (A : Matrix m k R)
    (B : Matrix k n R) (hM : M = A * B) (r : k → m) (c : k → n)
    (hsub : M.submatrix r c = 1) :
    M.rank = Fintype.card k := by
  refine le_antisymm ?_ ?_
  · rw [hM]
    exact (rank_mul_le_left A B).trans (rank_le_card_width A)
  · have h := rank_submatrix_le M r c
    rwa [hsub, rank_one] at h

end Matrix

section

open Function Module Submodule

namespace Matrix

variable {K m n : Type*} [Field K]

/-- A basis of the column space selects exactly `rank` columns distinguishing all rows. -/
theorem exists_row_separating_columns [Finite n] (M : Matrix m n K) :
    ∃ s : Finset n, s.card = M.rank ∧
      ∀ i i', (∀ j ∈ s, M i j = M i' j) → M i = M i' := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ,
      ← finrank_span_range_col, ← hspan, finrank_span_eq_card hli]
  · intro i i' hij
    ext j
    have hmem : M.col j ∈ span K (Set.range (M.col ∘ a)) :=
      hspan.symm ▸ subset_span ⟨j, rfl⟩
    refine span_induction (p := fun x _ => x i = x i') ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨k, rfl⟩
      exact hij (a k) (Finset.mem_image_of_mem a (Finset.mem_univ k))
    · rfl
    · exact fun x y _ _ hx hy => congrArg₂ (· + ·) hx hy
    · exact fun c x _ hx => congrArg (c * ·) hx

/-- If every entry of `M` lies in the finite set `S`, then `M` has finitely many distinct rows,
and at most `S.card ^ M.rank` of them. -/
theorem card_range_le_pow_rank [Finite n] (M : Matrix m n K) (S : Finset K)
    (hM : ∀ i j, M i j ∈ S) : (Set.range M).Finite ∧ Nat.card (Set.range M) ≤ S.card ^ M.rank := by
  classical
  obtain ⟨s, hs, hsep⟩ := M.exists_row_separating_columns
  have hvalues : ∀ v ∈ Set.range M, ∀ j, v j ∈ S :=
    Set.forall_mem_range.mpr hM
  let f : Set.range M → (s → S) :=
    fun v j => ⟨v.val j.val, hvalues v.val v.property j.val⟩
  have hf : Injective f := by
    rintro ⟨_, i, rfl⟩ ⟨_, i', rfl⟩ h
    apply Subtype.ext
    exact hsep i i' fun j hj => congrArg Subtype.val (congrFun h ⟨j, hj⟩)
  have hcard := Nat.card_le_card_of_injective f hf
  refine ⟨Set.finite_coe_iff.mpr (Finite.of_injective f hf), ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hs] using hcard

/-- A nonempty alphabet and a rank bound give a bound on the number of distinct rows. -/
theorem card_range_le_pow_of_rank_le [Finite n] (M : Matrix m n K) (S : Finset K)
    (hS : S.Nonempty) (hM : ∀ i j, M i j ∈ S) (D : ℕ) (hD : M.rank ≤ D) :
    (Set.range M).Finite ∧ Nat.card (Set.range M) ≤ S.card ^ D := by
  exact ⟨(M.card_range_le_pow_rank S hM).1,
    (M.card_range_le_pow_rank S hM).2.trans
      (pow_le_pow_right' (Finset.one_le_card.mpr hS) hD)⟩

/-- A factorization through a finite bond bounds the number of finite-alphabet cut rows. -/
theorem card_range_mul_le_pow [Finite n] (b : Type*) [Fintype b] (A : Matrix m b K)
    (B : Matrix b n K) (S : Finset K) (hS : S.Nonempty)
    (hM : ∀ i j, (A * B) i j ∈ S) :
    (Set.range (A * B)).Finite ∧
      Nat.card (Set.range (A * B)) ≤ S.card ^ Fintype.card b := by
  let := Fintype.ofFinite n
  exact (A * B).card_range_le_pow_of_rank_le S hS hM _
    ((rank_mul_le_left A B).trans A.rank_le_card_width)

/-- Zero-one cut coefficients give at most `2 ^ D` residual rows for a bond of dimension `D`. -/
theorem card_range_mul_le_two_pow [Finite n] (b : Type*) [Fintype b]
    (A : Matrix m b K) (B : Matrix b n K)
    (hM : ∀ i j, (A * B) i j = 0 ∨ (A * B) i j = 1) :
    (Set.range (A * B)).Finite ∧
      Nat.card (Set.range (A * B)) ≤ 2 ^ Fintype.card b := by
  classical
  simpa using card_range_mul_le_pow b A B {0, 1} (by simp) (by simpa using hM)

end Matrix

end

section

open scoped BigOperators

namespace Matrix

variable {K m n p q : Type*} [Field K] [Fintype p] [Fintype q]

/-- An affine function of the entrywise product of two bond factorizations
factors through the product bond together with one constant coordinate.
This is the factorization step in the proof of Lemma 2 of
`docs/audits/2026-10-02_mpu_diagonal_circuits.tex`. -/
theorem exists_hadamard_affine_factorization (A : Matrix m p K) (B : Matrix p n K)
    (C : Matrix m q K) (E : Matrix q n K) (s t : K) :
    ∃ P : Matrix m ((p × q) ⊕ Unit) K,
      ∃ Q : Matrix ((p × q) ⊕ Unit) n K,
        P * Q = fun i j => s * ((A * B) i j * (C * E) i j) + t := by
  let P : Matrix m ((p × q) ⊕ Unit) K := fun i k =>
    Sum.elim (fun r => s * (A i r.1 * C i r.2)) (fun _ => t) k
  let Q : Matrix ((p × q) ⊕ Unit) n K := fun k j =>
    Sum.elim (fun r => B r.1 j * E r.2 j) (fun _ => 1) k
  refine ⟨P, Q, ?_⟩
  ext i j
  change (∑ k : (p × q) ⊕ Unit, P i k * Q k j) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, P, Q,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, mul_one, Matrix.mul_apply]
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- A zero-one affine product of bond sizes `p` and `q` has at most
`2 ^ (card p * card q + 1)` residual rows, independently of its scalar coefficients.
This is the Boolean-selector estimate in Lemma 2 of
`docs/audits/2026-10-02_mpu_diagonal_circuits.tex`. -/
theorem card_range_hadamard_affine_le_two_pow [Finite n]
    (A : Matrix m p K) (B : Matrix p n K)
    (C : Matrix m q K) (E : Matrix q n K) (s t : K)
    (hM : ∀ i j, s * ((A * B) i j * (C * E) i j) + t = 0 ∨
      s * ((A * B) i j * (C * E) i j) + t = 1) :
    (Set.range (fun i j => s * ((A * B) i j * (C * E) i j) + t)).Finite ∧
      Nat.card (Set.range (fun i j => s * ((A * B) i j * (C * E) i j) + t)) ≤
        2 ^ (Fintype.card p * Fintype.card q + 1) := by
  obtain ⟨P, Q, hPQ⟩ := exists_hadamard_affine_factorization A B C E s t
  have hbool : ∀ i j, (P * Q) i j = 0 ∨ (P * Q) i j = 1 := by
    simpa only [hPQ] using hM
  have h := card_range_mul_le_two_pow ((p × q) ⊕ Unit) P Q hbool
  simpa only [hPQ, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] using h

end Matrix

end
