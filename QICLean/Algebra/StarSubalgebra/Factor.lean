/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.StarSubalgebra.FiniteCStarStructure
import QICLean.Algebra.StarSubalgebra.Semisimple

/-!
# A ⋆-subalgebra of complex matrices with scalar centre is a full matrix algebra

Let `S` be a ⋆-subalgebra of a nonzero full complex matrix algebra whose centre consists
exactly of the scalar multiples of the identity. Then `S` is ⋆-isomorphic to one full
complex matrix algebra `M_r(ℂ)` with `r ≥ 1`, and its dimension is `r * r`.

This is the concrete full-matrix specialization of the building-block step in the structure
theorem for finite-dimensional C*-algebras: Schumacher--Werner, arXiv:quant-ph/0405174
(`Papers/quant-ph_0405174/qca.tex` in the consuming TNLean checkout), Proposition `Csform`,
lines 2082--2098, which decomposes such an algebra into a direct sum of full matrix algebras by
cutting with the minimal projections of its centre, the summands being exactly the pieces with
trivial centre. Gross--Nesme--Vogts--Werner, arXiv:0910.3675
(`References/0910.3675/QCI12.tex` there), lines 1278--1282, use precisely this consequence: a
support algebra with trivial centre is isomorphic to a full matrix algebra `M_{r(x)}(ℂ)`.

**Scope restriction (Schumacher--Werner `Csform`):** the declarations in this module treat the
concrete single-block specialization for a ⋆-subalgebra of a matrix algebra with scalar centre.
The full abstract structure theorem for finite-dimensional C⋆-algebras (including the central-cut
decomposition by minimal central projections, uniqueness of sorted block sizes, and the
finite-dimensional Gelfand--Naimark matrix representation) is formalized in
`QICLean.Algebra.StarSubalgebra.FiniteCStarStructure` and
`QICLean.Analysis.Isometry.FiniteCStarIsometry`, resolving
`docs/paper-gaps/sw04_csform_matrix_scope.tex`.

## Main results

* `StarSubalgebra.exists_starAlgEquiv_of_algEquiv_matrix` — an *algebra* isomorphism of a
  ⋆-subalgebra of complex matrices onto a full matrix algebra can be corrected into a ⋆-algebra
  isomorphism.
* `StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral` — a ⋆-subalgebra of a nonzero full
  complex matrix algebra with scalar centre is ⋆-isomorphic to `M_r(ℂ)` with `r ≥ 1`.
* `StarSubalgebra.isSimpleRing_of_isCentral` — a ⋆-subalgebra with scalar centre is a simple ring.
* `StarSubalgebra.finrank_eq_mul_self_of_starAlgEquiv_matrix` — the dimension of such a
  subalgebra is `r * r`.
* `StarSubalgebra.exists_starAlgEquiv_matrix_and_finrank_of_isCentral` — combined full-matrix
  presentation and dimension formula.

All concrete results below are deduced directly from the abstract finite-dimensional proper
⋆-algebra structure theorems in `QICLean.Algebra.StarSubalgebra.FiniteCStarStructure`.

Moved from TNLean, `TNLean/Algebra/CentralStarSubalgebraMatrix.lean` at commit `021ba0bd19`
(Apache-2.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- The Hermitian form of the adjoint matrix is the complex conjugate of the Hermitian form. -/
theorem star_dotProduct_conjTranspose_mulVec {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (v : m → ℂ) :
    star v ⬝ᵥ Aᴴ *ᵥ v = star (star v ⬝ᵥ A *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

end Matrix

namespace StarSubalgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

private instance instIsProperStar (S : StarSubalgebra ℂ (Matrix n n ℂ)) : IsProperStar ↥S :=
  ⟨fun hx ↦ Subtype.ext (IsProperStar.eq_zero_of_star_mul_self_eq_zero (congrArg Subtype.val hx))⟩

/-- **From an algebra isomorphism to a ⋆-algebra isomorphism.** If a ⋆-subalgebra `S` of the
complex matrix algebra is isomorphic, as a `ℂ`-algebra, to a nonzero full matrix algebra, then
it is isomorphic to it as a ⋆-algebra.

This is the concrete specialization of `StarAlgebra.exists_starAlgEquiv_of_algEquiv_matrix`
for Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_starAlgEquiv_of_algEquiv_matrix {m : Type*} [Fintype m] [Nonempty m]
    (S : StarSubalgebra ℂ (Matrix n n ℂ)) (φ : ↥S ≃ₐ[ℂ] Matrix m m ℂ) :
    Nonempty (↥S ≃⋆ₐ[ℂ] Matrix m m ℂ) :=
  StarAlgebra.exists_starAlgEquiv_of_algEquiv_matrix φ

/-- **A ⋆-subalgebra of complex matrices with scalar centre is a full matrix algebra.** Let `S`
be a ⋆-subalgebra of a nonzero full complex matrix algebra whose centre consists of the scalar
multiples of the identity. Then `S` is ⋆-isomorphic to `M_r(ℂ)` for some `r ≥ 1`.

This is the full-matrix specialization of the building-block step of Schumacher--Werner,
arXiv:quant-ph/0405174, `Papers/quant-ph_0405174/qca.tex`, Proposition `Csform`,
lines 2082--2098 -- the summand of a finite-dimensional C*-algebra cut out by a minimal central
projection is a full matrix algebra -- and not a formalization of the direct-sum decomposition
asserted there; see `docs/paper-gaps/sw04_csform_matrix_scope.tex`. It is the consequence used
by Gross--Nesme--Vogts--Werner, arXiv:0910.3675,
`References/0910.3675/QCI12.tex`, lines 1278--1282, where a support algebra with trivial centre
is identified with `M_{r(x)}(ℂ)`. -/
theorem exists_starAlgEquiv_matrix_of_isCentral [Nonempty n]
    (S : StarSubalgebra ℂ (Matrix n n ℂ)) [Algebra.IsCentral ℂ ↥S] :
    ∃ (r : ℕ) (_ : NeZero r), Nonempty (↥S ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) := by
  have : Nontrivial ↥S :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := Matrix n n ℂ) (congrArg Subtype.val h)⟩⟩
  obtain ⟨r, hr, he⟩ := StarAlgebra.exists_starAlgEquiv_matrix_of_isCentral ↥S
  exact ⟨r, ⟨hr.ne'⟩, he⟩

/-- **A ⋆-subalgebra with scalar centre is a simple ring.** Follows from the full-matrix
presentation of a concrete ⋆-subalgebra with scalar centre
(Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098). -/
theorem isSimpleRing_of_isCentral [Nonempty n] (S : StarSubalgebra ℂ (Matrix n n ℂ))
    [Algebra.IsCentral ℂ ↥S] : IsSimpleRing ↥S := by
  obtain ⟨r, hr, ⟨e⟩⟩ := S.exists_starAlgEquiv_matrix_of_isCentral
  have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr.out⟩⟩
  exact IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance

/-- The dimension of a ⋆-subalgebra of complex matrices presented as `M_r(ℂ)` is `r * r`. -/
theorem finrank_eq_mul_self_of_starAlgEquiv_matrix (S : StarSubalgebra ℂ (Matrix n n ℂ))
    {r : ℕ} (e : ↥S ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Module.finrank ℂ ↥S = r * r := by
  rw [e.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix]
  simp

/-- **A star-subalgebra of complex matrices with scalar centre is a full matrix algebra of a
definite size.** Let `S` be a star-subalgebra of a nonzero full complex matrix algebra whose
centre consists of the scalar multiples of its unit. Then there is an `r ≥ 1` with
`S ≃⋆ₐ[ℂ] M_r(ℂ)` and `dim_ℂ S = r * r`.

This is the building-block step of the structure theorem for finite-dimensional C*-algebras,
Schumacher--Werner, quant-ph/0405174, Proposition `Csform`, lines 2082--2098, specialized to an
algebra presented as a star-subalgebra of a matrix algebra; the scope restriction is described
in the module docstring. It is the conclusion invoked by Gross--Nesme--Vogts--Werner,
arXiv:0910.3675, `References/0910.3675v2/QCI12.tex`, lines 1276--1282, where a support algebra is
first shown to have scalar centre, because a central element of it is central in the generated
quasi-local algebra, and is then identified with `M_{r(x)}(ℂ)`. -/
theorem exists_starAlgEquiv_matrix_and_finrank_of_isCentral [Nonempty n]
    (S : StarSubalgebra ℂ (Matrix n n ℂ)) [Algebra.IsCentral ℂ ↥S] :
    ∃ r : ℕ, 0 < r ∧ Nonempty (↥S ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) ∧
      Module.finrank ℂ ↥S = r * r := by
  obtain ⟨r, hr, ⟨e⟩⟩ := S.exists_starAlgEquiv_matrix_of_isCentral
  exact ⟨r, Nat.pos_of_ne_zero hr.out, ⟨e⟩, S.finrank_eq_mul_self_of_starAlgEquiv_matrix e⟩

end StarSubalgebra
