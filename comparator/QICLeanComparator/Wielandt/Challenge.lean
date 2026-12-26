/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Algebra.Operations

/-!
# The quadratic quantum Wielandt inequality

Let `K` be a family of `D × D` matrices over a field. For a length `n`, consider all products
`K_{i₁} K_{i₂} ⋯ K_{iₙ}` of `n` members of the family. If for some positive length these products
span the whole matrix algebra, then they span it for every length `n ≥ D² + 2D - 3`.

The bound depends on the matrix size only, not on the number of matrices or on the length at which
the products are known to span. For the Kraus operators of a primitive quantum channel it bounds
the quantum Wielandt index, and for the matrices of a normal matrix product state it bounds the
length after which the state is injective. Pérez-García, Verstraete, Wolf and Cirac conjectured a
quadratic bound; the bound of Sanz, Pérez-García, Wolf and Cirac is of order `D⁴`, and that of
Michałek and Shitov of order `D² log D`.

The expression `D ^ 2 + 2 * D - 3` uses subtraction of natural numbers. It is the integer
`D² + 2D - 3` for `D ≥ 1`, and equals `0` for `D ≤ 1`.

Source: Y. Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete, Wolf
and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

public section

namespace QuantumWielandt

/-- **Quadratic quantum Wielandt inequality.** Let `K` be a family of `D × D` matrices over a field,
with any index type. If the products of some positive length `N` span the matrix algebra, then the
products of every length `n ≥ D² + 2D - 3` span it. -/
theorem span_products_eq_top {F ι : Type*} [Field F] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) F) {N n : ℕ} (hN : 0 < N)
    (hspan : Submodule.span F
      (Set.range fun w : Fin N → ι ↦ (List.ofFn fun j ↦ K (w j)).prod) = ⊤)
    (hn : D ^ 2 + 2 * D - 3 ≤ n) :
    Submodule.span F (Set.range fun w : Fin n → ι ↦ (List.ofFn fun j ↦ K (w j)).prod) = ⊤ := by
  sorry

end QuantumWielandt
