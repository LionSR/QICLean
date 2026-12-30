/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionIndependence
import QICLean.Analysis.Convexity.ProductUnitaryHull
public import Mathlib.Analysis.Convex.Basic
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Convex transfer for operators on disjoint regions

Any convex constraint on products of two supported unitaries gives
the same constraint on a scaled arbitrary operator of the union.
The scaling is linear in the smaller Hilbert-space dimension.
-/

@[expose] public section

open Matrix Matrix.Grothendieck Finset
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {P Q : Finset Ω}

/-- Transfer a convex constraint on products of supported unitaries to
all operators on their joint support, with the product-test factor. -/
theorem exists_scaled_of_convex_unitary_products (hd : Disjoint P Q)
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X (P ∪ Q))
    {S : Set (Matrix (Config X) (Config X) ℂ)} (hc : Convex ℝ S)
    (hs : ∀ U ∈ supportedOperators X P, U ∈ Matrix.unitaryGroup (Config X) ℂ →
      ∀ V ∈ supportedOperators X Q, V ∈ Matrix.unitaryGroup (Config X) ℂ → U * V ∈ S) :
    ∃ W ∈ S, M = (testCost (min (Fintype.card (RegionConfig X P))
      (Fintype.card (RegionConfig X Q))) * ‖M‖) • W := by
  obtain ⟨K, hk, rfl⟩ := exists_eq_placePair hd hM
  have heq := le_antisymm (norm_placePair_le hd K) hk
  have sm (a : ℝ) (A : Matrix (RegionConfig X P × RegionConfig X Q)
      (RegionConfig X P × RegionConfig X Q) ℂ) : placePair hd (a • A) = a • placePair hd A := by
    rw [← Complex.coe_smul, show placePair hd ((a : ℂ) • A) = (a : ℂ) • placePair hd A from
      place_smul _ _, Complex.coe_smul]
  obtain ⟨W, hw, he⟩ := exists_mem_convexHull_unitaryProducts K
  refine ⟨placePair hd W, ?_, by rw [heq, ← sm]; exact congrArg (placePair hd) he⟩
  refine convexHull_min (t := {A | placePair hd A ∈ S}) ?_ ?_ hw
  · rintro _ ⟨⟨U, V⟩, rfl⟩
    change placePair hd (U.val ⊗ₖ V.val) ∈ S
    rw [placePair_kronecker]
    exact hs _ (place_mem_supportedOperators _) (place_mem_unitaryGroup U.property)
      _ (place_mem_supportedOperators _) (place_mem_unitaryGroup V.property)
  · intro A ha B hb a b ha' hb' hab
    change placePair hd (a • A + b • B) ∈ S
    rw [show placePair hd (a • A + b • B) = placePair hd (a • A) + placePair hd (b • B) from
      place_add _ _, sm, sm]
    exact hc ha hb ha' hb' hab

end ManyBody
