/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BlockFolding

/-!
# Why folding preserves weighted partial-transpose compatibility

A finite classification of block labels replaces a check over all
rectangles of matrix coordinates. If the two cells are both in the first
mask, partial-transpose symmetry of the given Gram matrix suffices.
Otherwise we use reflection, except for one pattern up to symmetries.
In the exceptional pattern two swaps in the first mask perform the
desired swap. The block weights are from Correia, doi:10.5281/zenodo.25113569.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix

namespace Kraus.BlockFolding

variable {I ι : Type*} [Fintype ι] {g : I → Fin 3} {τ : I → I} {F : ι → Matrix I I ℤ}

private def Covered (a b i j : Fin 3) : Prop :=
  (weight a i - a.val = 0 ∧ weight b j - b.val = 0) ∨
    a = 0 ∧ b = 0 ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))

private theorem cases_of_le : ∀ a b i j : Fin 3,
    weight a i + weight b j ≤ weight b i + weight a j →
      Covered a b i j ∨ Covered (exchange i) (exchange j) (exchange a) (exchange b) := by
  unfold Covered
  decide +kernel

private theorem flip_weights : ∀ a b i j : Fin 3,
    weight a i + weight b j = weight b i + weight a j ↔
    weight (exchange i) (exchange a) + weight (exchange j) (exchange b) =
      weight (exchange j) (exchange a) + weight (exchange i) (exchange b) := by
  decide +kernel

private theorem mask_gram (p : I × I → ℕ) (K : ι → Matrix I I ℤ) (a b i j : I) :
    intChoi (zeroMask p ∘ K) (a, i) (b, j) =
    if p (a, i) = 0 ∧ p (b, j) = 0 then intChoi K (a, i) (b, j) else 0 := by
  by_cases h : p (a, i) = 0 <;> by_cases k : p (b, j) = 0 <;> simp [intChoi, zeroMask, h, k]

private theorem gram_comm (K : ι → Matrix I I ℤ) (a b i j : I) :
    intChoi K (a, i) (b, j) = intChoi K (b, j) (a, i) := by
  simp only [intChoi, of_apply, mul_comm]

local notation "G" => intChoi (fold g τ F)

variable (h : Matches g τ F) (hp : OutputSymmetric (intChoi F))

include h in
private theorem flip_left (a i b j : I) : G (a, i) (b, j) = G (τ i, τ a) (b, j) :=
  Finset.sum_congr rfl fun k _ => congrArg (· * fold g τ F k b j) (h.fold_reflect k a i)

include h in
private theorem flip_both (a i b j : I) : G (a, i) (b, j) = G (τ i, τ a) (τ j, τ b) := by
  rw [flip_left h a, gram_comm, flip_left h b, gram_comm]

include h hp

private theorem mask_swap (a b i j : I) (h₁ : first g (a, i) = 0) (h₂ : first g (b, j) = 0) :
    G (a, i) (b, j) = if first g (b, i) = 0 ∧ first g (a, j) = 0 then G (b, i) (a, j) else 0 := by
  have e := hp a b i j
  rw [← h.first_mask, mask_gram, mask_gram, ite_eq_left ⟨h₁, h₂⟩] at e
  exact e

private theorem inner_swap (a b i j : I)
    (h₀ : first g (a, i) = 0 ∧ first g (b, j) = 0 ∧
      first g (b, i) = 0 ∧ first g (a, j) = 0) :
    G (a, i) (b, j) = G (b, i) (a, j) := by
  rw [mask_swap h hp a b i j h₀.1 h₀.2.1, ite_eq_left h₀.2.2]

private theorem corner_swap (a b i j : I) (ha : g a = 0) (hb : g b = 0)
    (hi : g i = 0) (hj : g j = 2) :
    G (a, i) (b, j) = G (b, i) (a, j) := by
  calc
    _ = G (τ i, τ a) (b, j) := flip_left h _ _ _ _
    _ = G (b, τ a) (τ i, j) := inner_swap h hp _ _ _ _ (by
      simp only [first, exponent, h.blocks, ha, hb, hi, hj]
      decide)
    _ = G (a, τ b) (τ i, j) := by rw [flip_left h b, h.inv a]
    _ = G (τ i, τ b) (a, j) := inner_swap h hp _ _ _ _ (by
      simp only [first, exponent, h.blocks, ha, hb, hi, hj]
      decide)
    _ = G (b, i) (a, j) := (flip_left h _ _ _ _).symm

private theorem covered_swap (a b i j : I) (hc : Covered (g a) (g b) (g i) (g j)) :
    G (a, i) (b, j) = if exponent g (a, i) + exponent g (b, j) =
      exponent g (b, i) + exponent g (a, j) then G (b, i) (a, j) else 0 := by
  rcases hc with ⟨h₁, h₂⟩ | ⟨ha, hb, hj⟩
  · change first g (a, i) = 0 at h₁
    change first g (b, j) = 0 at h₂
    rw [mask_swap h hp a b i j h₁ h₂, first_add g a i, first_add g b j, first_add g b i,
      first_add g a j]
    exact if_congr (by omega) rfl rfl
  · simp only [exponent, ha, hb, ite_true]
    rcases hj with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact corner_swap h hp _ _ _ _ ha hb hi hj
    · rw [gram_comm, corner_swap h hp b a j i hb ha hj hi, gram_comm]

/-- Only the rectangular family's partial-transpose symmetry and the
matching conditions are needed, regardless of the sizes of the blocks. -/
theorem Matches.compatible : WeightCompatible (exponent g) G := by
  intro a b i j hle
  rcases cases_of_le (g a) (g b) (g i) (g j) hle with hc | hc
  · exact covered_swap h hp _ _ _ _ hc
  · simp only [← h.blocks] at hc
    rw [flip_both h a i b j, covered_swap h hp _ _ _ _ hc, flip_both h b i a j,
      gram_comm _ (τ i) (τ j) (τ b) (τ a)]
    simp only [exponent, h.blocks, flip_weights (g a) (g b) (g i) (g j)]

end Kraus.BlockFolding
