/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Shitov.Quadratic

/-!
# The quadratic quantum Wielandt inequality: proof

The products of length `n` are the `n`-th power of the set of matrices, so the statement follows
from `Wielandt.matrixSpan_pow_eq_top_of_shitov_bound`.
-/

public section

open scoped Pointwise

namespace QuantumWielandt

private theorem range_products {M ι : Type*} [Monoid M] (K : ι → M) (n : ℕ) :
    (Set.range fun w : Fin n → ι ↦ (List.ofFn fun j ↦ K (w j)).prod) = Set.range K ^ n := by
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun j ↦ ⟨K (w j), w j, rfl⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    choose w hw using fun j ↦ (f j).property
    exact ⟨w, by simp only [hw]⟩

/-- **Quadratic quantum Wielandt inequality.** Let `K` be a family of `D × D` matrices over a field,
with any index type. If the products of some positive length `N` span the matrix algebra, then the
products of every length `n ≥ D² + 2D - 3` span it. -/
theorem span_products_eq_top {F ι : Type*} [Field F] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) F) {N n : ℕ} (hN : 0 < N)
    (hspan : Submodule.span F
      (Set.range fun w : Fin N → ι ↦ (List.ofFn fun j ↦ K (w j)).prod) = ⊤)
    (hn : D ^ 2 + 2 * D - 3 ≤ n) :
    Submodule.span F (Set.range fun w : Fin n → ι ↦ (List.ofFn fun j ↦ K (w j)).prod) = ⊤ := by
  rw [range_products] at hspan ⊢
  exact Wielandt.matrixSpan_pow_eq_top_of_shitov_bound _ hN hspan
    (by simpa only [Fintype.card_fin] using hn)

end QuantumWielandt
