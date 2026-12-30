/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.LinePosition
public import QICLean.Channel.KrausMap.LineGramMap
public import QICLean.Channel.Entanglement.SingularTransitions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A minimal kernel certificate for Correia's pair

The four six-by-four blocks come
from Tomás Correia, *An Unconditional Dimension-14 Counterexample
to the Real and Complex IPT-Squared Conjecture*, 2026,
doi:10.5281/zenodo.25091375.
The product probes come from a sixteen-element orbit and three
rational directions. Their count attains the lower bound for
unextendibility in local dimensions ten and ten.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix Kronecker

namespace MatrixPencil.Line

/-- Nineteen zero product transitions. Every ten lifted directions are independent. -/
theorem pencil_product_certificate :
    ∃ x : Fin 19 → Fin 4 → ℂ, FullSpark (quadratic ∘ x) ∧
      ∀ i, (pencilMap (vecMulVec (x i) (star (x i)))).det = 0 := by
  obtain ⟨x, hx, hy⟩ := exists_singular_directions (L := ℂ)
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨y, hn, he⟩ := hy i
  exact pencilMap_det_eq_zero hn he

/-- The Choi kernel contains an unextendible product family of minimal size. -/
theorem pencil_minimal_kernel :
    ∃ u : Fin 19 → Fin 10 → ℂ, ProductUnextendible u u ∧
      ∀ i, choiMatrix (exteriorComposition pencilMap) *ᵥ vecKronecker (u i) (u i) = 0 := by
  obtain ⟨x, hx, hz⟩ := pencil_product_certificate
  exact ⟨_, hx.productUnextendible hx (by simp), fun i =>
    exteriorComposition_kernel pencilMap_cp pencilMap_copositive (hz i)⟩

/-- The Choi range contains no nonzero product vectors. -/
theorem pencilComposition_no_product {u v : Fin 10 → ℂ}
    (hm : vecKronecker u v ∈ Set.range (choiMatrix (exteriorComposition pencilMap)).mulVec) :
    u = 0 ∨ v = 0 := by
  obtain ⟨x, hx, hz⟩ := pencil_product_certificate
  exact exteriorComposition_no_product (x := x) pencilMap_cp pencilMap_copositive
    hx (by simp) hz hm

/-- The composition is not entanglement breaking. -/
theorem pencilComposition_not_entanglementBreaking :
    ¬ IsEntanglementBreaking (exteriorComposition pencilMap) := by
  obtain ⟨x, hx, hz⟩ := pencil_product_certificate
  exact exteriorComposition_not_eb hx (by simp) hz (z := Pi.single 2 1)
    (by rw [pencilMap_third_det]; norm_num)

end MatrixPencil.Line
