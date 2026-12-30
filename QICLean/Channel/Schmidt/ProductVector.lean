/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Schmidt.Rank
public import QICLean.Algebra.Kronecker.Vectors

/-!
# Product vectors and Schmidt rank

Only the second index must be finite to factor the coefficient matrix.
The zero vector is included.
-/

@[expose] public section

namespace Matrix

variable {m n : Type*} [Finite n] {ψ : m × n → ℂ}

/-- Rank at most one is equivalent to factorization as a simple tensor. -/
theorem hasSchmidtRankLE_one_iff_exists_vecKronecker :
    HasSchmidtRankLE 1 ψ ↔ ∃ u v, ψ = vecKronecker u v := by
  constructor
  · intro h
    obtain ⟨P, Q, he⟩ := exists_mul_eq_of_rank_le (schmidtCoeffMatrix ψ) h
    refine ⟨fun x => P x 0, fun y => Q 0 y, funext fun ⟨i, j⟩ => ?_⟩
    simpa [Matrix.mul_apply] using congrArg (fun A => A i j) he.symm
  · rintro ⟨u, v, rfl⟩
    exact rank_vecMulVec_le u v

end Matrix
