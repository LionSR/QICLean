/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.StarSubalgebra.FiniteCStarStructure

/-!
# Isometric structure theorem and Gelfand--Naimark for finite-dimensional C⋆-algebras

Automatic isometry of injective ⋆-homomorphisms between complex C⋆-algebras upgrades the purely
algebraic structure theorems of `QICLean.Algebra.StarSubalgebra.FiniteCStarStructure` to isometric
statements for the L² operator norm on matrix blocks (and the supremum norm on finite products).

## Main results

* `CStarAlgebra.exists_isometric_starAlgEquiv_pi_matrix` — every abstract finite-dimensional
  complex unital C⋆-algebra is isometrically ⋆-isomorphic to a finite direct sum of full matrix
  algebras with positive non-increasing block sizes.
* `CStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isCentral` — every nontrivial
  finite-dimensional complex unital C⋆-algebra with scalar centre is isometrically ⋆-isomorphic
  to one full matrix algebra `M_r(ℂ)` with `r ≥ 1`.
* `CStarAlgebra.exists_isometric_starAlgHom_matrix` — finite-dimensional Gelfand--Naimark:
  every abstract finite-dimensional complex unital C⋆-algebra admits an isometric unital
  ⋆-representation into `M_D(ℂ)`.

## References

* B. Schumacher and R. F. Werner, *Reversible quantum cellular automata*,
  arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098.
* D. Gross, V. Nesme, H. Vogts, and R. F. Werner, *Index theory of one dimensional quantum walks
  and cellular automata*, arXiv:0910.3675, lines 1278--1282.
-/

@[expose] public section

namespace CStarAlgebra

open scoped Matrix.Norms.L2Operator

/-- **Structure theorem for abstract finite-dimensional C⋆-algebras (Schumacher--Werner
Proposition `Csform`).** Every abstract finite-dimensional complex unital C⋆-algebra `A` is
isometrically ⋆-isomorphic to a finite direct sum `∏ i : Fin K, M_{d i}(ℂ)` with positive
non-increasing block sizes `d 0 ≥ d 1 ≥ ⋯ ≥ 1`, where each matrix factor carries the L² operator
norm and the product carries the supremum norm.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_isometric_starAlgEquiv_pi_matrix (A : Type*) [CStarAlgebra A] [Module.Finite ℂ A] :
    ∃ (K : ℕ) (d : Fin K → ℕ), (∀ i, 0 < d i) ∧ Antitone d ∧
      ∃ e : A ≃⋆ₐ[ℂ] ∀ i : Fin K, Matrix (Fin (d i)) (Fin (d i)) ℂ, Isometry e := by
  obtain ⟨K, d, hd, hant, ⟨e⟩⟩ := StarAlgebra.exists_starAlgEquiv_pi_matrix A
  exact ⟨K, d, hd, hant, e, NonUnitalStarAlgHom.isometry e e.injective⟩

/-- **Single-block isometric structure theorem for finite-dimensional C⋆-algebras.** Every
nontrivial abstract finite-dimensional complex unital C⋆-algebra `A` with scalar centre is
isometrically ⋆-isomorphic to a full matrix algebra `M_r(ℂ)` (`r ≥ 1`) under the L² operator norm.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098;
Gross--Nesme--Vogts--Werner, arXiv:0910.3675, lines 1278--1282. -/
theorem exists_isometric_starAlgEquiv_matrix_of_isCentral (A : Type*) [CStarAlgebra A]
    [Module.Finite ℂ A] [Nontrivial A] [Algebra.IsCentral ℂ A] :
    ∃ (r : ℕ), 0 < r ∧ ∃ e : A ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ, Isometry e := by
  obtain ⟨r, hr, ⟨e⟩⟩ := StarAlgebra.exists_starAlgEquiv_matrix_of_isCentral A
  exact ⟨r, hr, e, NonUnitalStarAlgHom.isometry e e.injective⟩

/-- **Finite-dimensional Gelfand--Naimark theorem.** Every abstract finite-dimensional complex
unital C⋆-algebra `A` admits an isometric unital ⋆-representation `π : A →⋆ₐ[ℂ] M_D(ℂ)` (for the
L² operator norm on `M_D(ℂ)`), realizing `A` as a concrete matrix ⋆-subalgebra.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_isometric_starAlgHom_matrix (A : Type*) [CStarAlgebra A] [Module.Finite ℂ A] :
    ∃ (D : ℕ) (π : A →⋆ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ),
      Isometry π ∧ Nonempty (A ≃⋆ₐ[ℂ] π.range) := by
  obtain ⟨D, π, hπ, heq⟩ := StarAlgebra.exists_injective_starAlgHom_matrix A
  exact ⟨D, π, NonUnitalStarAlgHom.isometry π hπ, heq⟩

end CStarAlgebra
