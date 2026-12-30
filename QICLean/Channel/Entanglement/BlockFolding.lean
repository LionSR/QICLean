/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.IntegerKraus

/-!
# Folding a family and its reflected transpose into one square family

We use the three-block pattern of Correia (doi:10.5281/zenodo.25113569)
with arbitrary block sizes, arbitrary multiplicity, and no eigenvalue
calculation. Only the overlap of the masks has to be checked entrywise.
The reflection exchanges the first two blocks and fixes the last block
setwise.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix

namespace Kraus.BlockFolding

variable {I ι : Type*}

/-- Interchange the first two blocks. -/
def exchange : Fin 3 → Fin 3 := ![1, 0, 2]

/-- Relative weights of row and column blocks, in that order. -/
def weight : Matrix (Fin 3) (Fin 3) ℕ :=
  !![1, 0, 0; 1, 1, 1; 4, 3, 2]

/-- Exponents of the outside filter. -/
def outside : Fin 3 → ℕ := ![1, 1, 4]

/-- The cell exponent before filtering. -/
def exponent (g : I → Fin 3) (z : I × I) : ℕ := weight (g z.1) (g z.2)

/-- Residual exponent of the first use. -/
def first (g : I → Fin 3) (z : I × I) : ℕ := exponent g z - (g z.1).val

/-- Residual exponent of the second use. -/
def second (g : I → Fin 3) (z : I × I) : ℕ :=
  exponent g z + (g z.2).val - outside (g z.1)

/-- Transpose with a simultaneous change of block order. -/
def reflect (τ : I → I) (F : ι → Matrix I I ℤ) (k : ι) : Matrix I I ℤ :=
  of fun a i => F k (τ i) (τ a)

/-- Fill the first mask with `F`, and all remaining cells by reflection. -/
def fold (g : I → Fin 3) (τ : I → I) (F : ι → Matrix I I ℤ) (k : ι) :
    Matrix I I ℤ :=
  of fun a i => if first g (a, i) = 0 then F k a i else F k (τ i) (τ a)

/-- The family vanishes outside the first mask and agrees with its
reflection wherever both masks are active. -/
structure Matches (g : I → Fin 3) (τ : I → I) (F : ι → Matrix I I ℤ) : Prop where
  /-- The middle reflection exchanges the first two labels. -/
  blocks : ∀ i, g (τ i) = exchange (g i)
  /-- Reflection is its own inverse. -/
  inv : Function.Involutive τ
  /-- Nonzero entries are visible in the first use. -/
  support : ∀ k a i, first g (a, i) ≠ 0 → F k a i = 0
  /-- Both values of a shared entry agree. -/
  overlap : ∀ k a i, first g (a, i) = 0 → second g (a, i) = 0 → F k a i = F k (τ i) (τ a)

variable {g : I → Fin 3} {τ : I → I} {F : ι → Matrix I I ℤ}

theorem first_add (g : I → Fin 3) (a i : I) :
    exponent g (a, i) = first g (a, i) + (g a).val := by
  have h : ∀ a i : Fin 3, a.val - weight a i = 0 := by decide +kernel
  exact (Nat.sub_add_cancel (Nat.sub_eq_zero_iff_le.mp (h (g a) (g i)))).symm

theorem second_add (g : I → Fin 3) (a i : I) :
    exponent g (a, i) + (g i).val = second g (a, i) + outside (g a) := by
  have h : ∀ a i : Fin 3, outside a ≤ weight a i + i.val := by decide +kernel
  exact (Nat.sub_add_cancel (h (g a) (g i))).symm

/-- Reflection sends one exponent profile to the other. -/
theorem Matches.second_eq (h : Matches g τ F) (a i : I) :
    second g (a, i) = first g (τ i, τ a) := by
  have ht : ∀ a i : Fin 3, weight a i + i.val - outside a =
      weight (exchange i) (exchange a) - (exchange i).val := by decide +kernel
  simp only [first, second, exponent, h.blocks, ht]

/-- Reflection fixes every member of the folded family. -/
theorem Matches.fold_reflect (h : Matches g τ F) (k : ι) (a i : I) :
    fold g τ F k a i = fold g τ F k (τ i) (τ a) := by
  simp only [fold, of_apply, h.inv i, h.inv a, ← h.second_eq]
  split_ifs with hp hq
  · exact h.overlap k a i hp hq
  · rfl
  · rfl
  · rw [h.support k a i hp, h.support k _ _ (show first g (τ i, τ a) ≠ 0 by
      rwa [← h.second_eq])]

/-- The first constant term recovers the supplied family. -/
theorem Matches.first_mask (h : Matches g τ F) :
    zeroMask (first g) ∘ fold g τ F = F := by
  funext k
  ext a i
  by_cases hp : first g (a, i) = 0
  · simp [zeroMask, fold, hp]
  · simp [zeroMask, hp, h.support k a i hp]

/-- The second constant term recovers the reflected transpose. -/
theorem Matches.second_mask (h : Matches g τ F) :
    zeroMask (second g) ∘ fold g τ F = reflect τ F := by
  funext k
  ext a i
  rw [Function.comp_apply, zeroMask, of_apply, h.second_eq, h.fold_reflect, reflect, of_apply]
  exact congrFun (congrFun (congrFun h.first_mask k) (τ i)) (τ a)

end Kraus.BlockFolding
