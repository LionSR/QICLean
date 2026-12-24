/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schwarz.Douglas
public import QICLean.Channel.Schwarz.TwoPositive
import QICLean.Channel.Schwarz.TwoVariableUnconditional
import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain

/-!
# Equality in the two-variable operator Schwarz inequality

This file proves Wolf's equality criterion for the two-variable operator
Schwarz inequality (Eq. (5.4)): for a fixed `B` such that the inequality
holds for every `A`, and for `A` at which equality is attained, the
pseudoinverse sandwich `E(A†B) · pinv(E(B†B)) · E(B†X)` agrees with
`E(A†X)` for *every* `X`, not only `X = A`.

The proof uses Wolf's quadratic argument.  At an equality point `A`, the
constant term in the nonnegative quadratic form associated with `A + c X`
vanishes, so both linear terms vanish
(`SchwarzMap.eq_zero_of_forall_quadratic_posSemidef`).  This is Eq. (5.5).

## Main definitions

* `HasSchwarzInequalityFor`: Wolf's per-`B` hypothesis, Eq. (5.4) held for a
  given `B` and every `A`.
* `equalityAttaining`: the equality-attaining set `𝒜_B`.

## Main results

* `schwarz_equality_criterion`: Wolf's Eq. (5.5), the equality criterion.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5,
  Theorem "Equality in the operator Schwarz inequality"][Wolf2012QChannels]
* Local source: `Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`,
  line 198.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace SchwarzTwoVariable

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Wolf's per-`B` hypothesis for the equality theorem: the two-variable
Schwarz inequality Eq. (5.4) holds for the given `B`, for every `A`.

Source: Wolf, *Quantum Channels & Operations*, Chapter 5, Theorem "Equality
in the operator Schwarz inequality", local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, line 198. -/
def HasSchwarzInequalityFor (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (B : Matrix m m ℂ) : Prop :=
  ∀ A, E (Aᴴ * B) * Douglas.pinv (E (Bᴴ * B)) * E (Bᴴ * A) ≤ E (Aᴴ * A)

/-- The equality-attaining set `𝒜_B` for a given `B`: the `A`'s for which
equality is attained in Eq. (5.4).

Source: Wolf, Ch5, line 198. -/
def equalityAttaining (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (B : Matrix m m ℂ) :
    Set (Matrix m m ℂ) :=
  {A | E (Aᴴ * B) * Douglas.pinv (E (Bᴴ * B)) * E (Bᴴ * A) = E (Aᴴ * A)}

/-- **Equality in the two-variable operator Schwarz inequality**
(Wolf, Theorem "Equality in the operator Schwarz inequality", Eq. (5.5)).

Let `E` be a positive linear map such that for a given `B` the two-variable
Schwarz inequality holds for all `A` (`hSchwarz`). Then for every `A` in
the equality-attaining set `equalityAttaining E B` and every `X`:

`E(A†B) · pinv(E(B†B)) · E(B†X) = E(A†X)`.

The `IsPositiveMap E` hypothesis matches Wolf's theorem statement; it is not
needed by this proof, which only uses `hSchwarz` and the equality
hypothesis `hA`. -/
theorem schwarz_equality_criterion (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (B : Matrix m m ℂ)
    (_hE : IsPositiveMap E)
    (hSchwarz : HasSchwarzInequalityFor E B) {A : Matrix m m ℂ} (hA : A ∈ equalityAttaining E B)
    (X : Matrix m m ℂ) :
    E (Aᴴ * B) * Douglas.pinv (E (Bᴴ * B)) * E (Bᴴ * X) = E (Aᴴ * X) := by
  -- `Q U V = E(U†V) - E(U†B) pinv(E(B†B)) E(B†V)` is nonnegative on the diagonal and `Q A A = 0`.
  let Q (U V : Matrix m m ℂ) := E (Uᴴ * V) - E (Uᴴ * B) * Douglas.pinv (E (Bᴴ * B)) * E (Bᴴ * V)
  have h := SchwarzMap.eq_zero_of_forall_quadratic_posSemidef (L := Q A X) (R := Q X A)
    (Q := Q X X) fun c ↦ by
      convert Matrix.le_iff.mp (hSchwarz (A + c • X)) using 1
      simp only [Q, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, map_add, map_smul, ← hA.out]
      module
  exact (sub_eq_zero.mp h.1).symm

/-- **Converse of the equality criterion.** If the Eq. (5.5) identity
`E(A†B) · pinv(E(B†B)) · E(B†X) = E(A†X)` holds for every `X`, then in
particular (at `X = A`) `A` is in the equality-attaining set
`equalityAttaining E B`. The source states only the forward direction
(`schwarz_equality_criterion`); this converse is immediate from it by
specializing at `X = A`. -/
theorem mem_equalityAttaining_of_forall_eq (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (B A : Matrix m m ℂ)
    (hid : ∀ X, E (Aᴴ * B) * Douglas.pinv (E (Bᴴ * B)) * E (Bᴴ * X) = E (Aᴴ * X)) :
    A ∈ equalityAttaining E B :=
  hid A

end SchwarzTwoVariable
