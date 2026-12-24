/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Abel

/-!
# Ladder and phase relations

Two relations between elements of an algebra `𝒜` over a commutative ring `𝕜`, both closed under
sums, multiples and (for the second) products, which is how a relation of the on-site operators
passes to the hopping terms built from them.

* **Ladder relations.** `N X - X N = c X` (`IsLadder`), equivalently `N X = X (N + c)`: `X`
  shifts the eigenvalues of `N` by `c`. The creation operator of a site raises its number of
  particles by one, and the hop `ψ†_x U ψ_y` raises the number at `x` by one and lowers that at
  `y` by one. The shifts of two operators `N`, `N'` add up to the shift of `N + N'`.
* **Phase relations.** `V X = ζ X V` (`IsPhased`), so that `V X V⁻¹ = ζ X` for a unit `V`.
  The phases of a product multiply, in `X` and in `V`, and algebra homomorphisms preserve the
  relation. For `V = Π_x u_x^{n_x}` the hop `ψ†_x U ψ_y` is multiplied by `u_x / u_y`.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`, appendix B
(lines 1768–1797 for the ladder relations, lines 1812–1819 for the phase relations).

## Main definitions

* `IsLadder`: `N X - X N = c X`.
* `IsPhased`: `V X = ζ X V`.

## Main results

* `IsLadder.mul_eq`: the ladder relation in the form `N X = X (N + c)`.
* `IsLadder.sum`, `IsLadder.add_left`: sums of operators and of the `N`.
* `IsLadder.mul`, `IsLadder.map`, `IsLadder.add_left`, `IsLadder.sub_left`,
  `IsLadder.sum_left`: products, homomorphisms and sums of the operators `N`.
* `IsPhased.conj_eq`: the phase relation in the form `V X V⁻¹ = ζ X`.
* `IsPhased.mul`, `IsPhased.mul_left`, `IsPhased.map`: products and homomorphisms.
* `IsPhased.dotProduct_mulVec`: a contraction `C ⬝ (W A)` has the product phase.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/LadderPhase.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: the declarations are in the root namespace.
-/

@[expose] public section

open Matrix

section Relations

variable {𝕜 𝒜 ℬ : Type*} [CommRing 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜] [Ring ℬ] [Algebra 𝕜 ℬ]

/-- **`X` shifts the eigenvalues of `N` by `c`**: `N X - X N = c X`, equivalently
`N X = X (N + c)`. The creation operator of a vertex shifts the number of fermions there by one,
and the hop `ψ†_x U ψ_y` shifts the number at `x` by one and that at `y` by minus one. Source:
arXiv:1607.08121, lines 1768–1797. -/
def IsLadder (N : 𝒜) (c : 𝕜) (X : 𝒜) : Prop :=
  N * X - X * N = c • X

namespace IsLadder

variable {N N' X Y : 𝒜} {c d : 𝕜}

/-- The ladder relation in the form `N X = X (N + c)` of appendix B. -/
theorem mul_eq (h : IsLadder N c X) : N * X = X * (N + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← h]
  abel

/-- An operator commuting with `N` shifts its eigenvalues by `0`. -/
theorem of_commute (h : Commute N X) : IsLadder N (0 : 𝕜) X := by
  rw [IsLadder, h.eq, sub_self, zero_smul]

/-- An operator shifting the eigenvalues of `N` by `0` commutes with `N`. -/
theorem commute (h : IsLadder N (0 : 𝕜) X) : Commute N X := by
  rw [IsLadder, zero_smul, sub_eq_zero] at h
  exact h

/-- `0` shifts the eigenvalues of `N` by any amount. -/
theorem zero : IsLadder N c (0 : 𝒜) := by
  simp [IsLadder]

/-- A sum of two ladder operators with the same shift is a ladder operator with that shift. -/
theorem add (hX : IsLadder N c X) (hY : IsLadder N c Y) : IsLadder N c (X + Y) := by
  unfold IsLadder at *
  rw [mul_add, add_mul, smul_add, ← hX, ← hY]
  abel

/-- A multiple of a ladder operator is a ladder operator with the same shift. -/
theorem smul (h : IsLadder N c X) (a : 𝕜) : IsLadder N c (a • X) := by
  unfold IsLadder at *
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_comm]

/-- A finite sum of ladder operators with the same shift is a ladder operator with that shift.
-/
theorem sum {ι : Type*} (s : Finset ι) {X : ι → 𝒜} (h : ∀ i ∈ s, IsLadder N c (X i)) :
    IsLadder N c (∑ i ∈ s, X i) :=
  Finset.sum_induction _ (IsLadder N c) (fun _ _ ↦ add) zero h

/-- **The shifts of a product add up**: if `X` shifts `N` by `c` and `Y` by `d`, then `X Y`
shifts it by `c + d`. The hop `ψ†_x U ψ_y` shifts the Gauss operator of a vertex by the sum of
the shifts of its three factors. -/
theorem mul (hX : IsLadder N c X) (hY : IsLadder N d Y) : IsLadder N (c + d) (X * Y) := by
  unfold IsLadder at *
  rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← hX, ← hY, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- Algebra homomorphisms preserve the ladder relation. -/
theorem map (f : 𝒜 →ₐ[𝕜] ℬ) (h : IsLadder N c X) : IsLadder (f N) c (f X) := by
  unfold IsLadder at *
  rw [← map_mul, ← map_mul, ← map_sub, h, map_smul]

/-- The shifts of `N` and `N'` subtract to the shift of `N - N'`. -/
theorem sub_left (h : IsLadder N c X) (h' : IsLadder N' d X) : IsLadder (N - N') (c - d) X := by
  unfold IsLadder at *
  rw [sub_mul, mul_sub, sub_smul, ← h, ← h']
  abel

/-- The shifts of a finite family of operators add up to the shift of their sum. -/
theorem sum_left {ι : Type*} (s : Finset ι) {N : ι → 𝒜} {c : ι → 𝕜}
    (h : ∀ i ∈ s, IsLadder (N i) (c i) X) : IsLadder (∑ i ∈ s, N i) (∑ i ∈ s, c i) X := by
  unfold IsLadder at *
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
  exact Finset.sum_congr rfl h

/-- The shifts of `N` and `N'` add up to the shift of `N + N'`. -/
theorem add_left (h : IsLadder N c X) (h' : IsLadder N' d X) : IsLadder (N + N') (c + d) X := by
  unfold IsLadder at *
  rw [add_mul, mul_add, add_smul, ← h, ← h']
  abel

end IsLadder

/-- **Conjugation by `V` multiplies `X` by `ζ`**: `V X = ζ X V`, so that `V X V⁻¹ = ζ X` for an
invertible `V`. For `V = Π_x u_x^{n_x}` the hop `ψ†_x U ψ_y` is multiplied by `u_x / u_y`.
Source: arXiv:1607.08121, lines 1812–1819. -/
def IsPhased (V : 𝒜) (ζ : 𝕜) (X : 𝒜) : Prop :=
  V * X = ζ • (X * V)

namespace IsPhased

variable {V V' X Y : 𝒜} {ζ η θ : 𝕜}

/-- The phase relation in the form `V X V⁻¹ = ζ X`. -/
theorem conj_eq (V : 𝒜ˣ) (h : IsPhased (V : 𝒜) ζ X) : ↑V * X * ↑V⁻¹ = ζ • X := by
  rw [h, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- An operator commuting with `V` has the phase `1`. -/
theorem of_commute (h : Commute V X) : IsPhased V (1 : 𝕜) X := by
  rw [IsPhased, h.eq, one_smul]

/-- An operator with the phase `1` commutes with `V`. -/
theorem commute (h : IsPhased V (1 : 𝕜) X) : Commute V X := by
  rw [IsPhased, one_smul] at h
  exact h

/-- `0` has every phase. -/
theorem zero : IsPhased V ζ (0 : 𝒜) := by
  simp [IsPhased]

/-- A sum of two operators with the same phase has that phase. -/
theorem add (hX : IsPhased V ζ X) (hY : IsPhased V ζ Y) : IsPhased V ζ (X + Y) := by
  unfold IsPhased at *
  rw [mul_add, add_mul, smul_add, hX, hY]

/-- A multiple of an operator with a phase has the same phase. -/
theorem smul (h : IsPhased V ζ X) (a : 𝕜) : IsPhased V ζ (a • X) := by
  unfold IsPhased at *
  rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]

/-- A sum of operators with the same phase has that phase. -/
theorem sum {ι : Type*} (s : Finset ι) {X : ι → 𝒜} (h : ∀ i ∈ s, IsPhased V ζ (X i)) :
    IsPhased V ζ (∑ i ∈ s, X i) :=
  Finset.sum_induction _ (IsPhased V ζ) (fun _ _ ↦ add) zero h

/-- **The phases of a product multiply**: `V (XY) = ζ η (XY) V`. Source: arXiv:1607.08121,
lines 1812–1819. -/
theorem mul (hX : IsPhased V ζ X) (hY : IsPhased V η Y) : IsPhased V (ζ * η) (X * Y) := by
  unfold IsPhased at *
  rw [← mul_assoc, hX, smul_mul_assoc, mul_assoc, hY, mul_smul_comm, smul_smul, mul_assoc]

/-- The phases of `V` and `V'` multiply to the phase of `V V'`. -/
theorem mul_left (h : IsPhased V ζ X) (h' : IsPhased V' η X) : IsPhased (V * V') (ζ * η) X := by
  unfold IsPhased at *
  rw [mul_assoc, h', mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc,
    mul_comm η]

/-- Algebra homomorphisms preserve the phase relation. -/
theorem map (f : 𝒜 →ₐ[𝕜] ℬ) (h : IsPhased V ζ X) : IsPhased (f V) ζ (f X) := by
  unfold IsPhased at *
  rw [← map_mul, ← map_mul, h, map_smul]

/-- A contraction `C ⬝ (W A)` of operators with phases has the product phase. -/
theorem dotProduct_mulVec {n : Type*} [Fintype n] {C A : n → 𝒜} {W : Matrix n n 𝒜}
    (hC : ∀ a, IsPhased V ζ (C a)) (hW : ∀ a b, IsPhased V η (W a b))
    (hA : ∀ b, IsPhased V θ (A b)) : IsPhased V (ζ * (η * θ)) (C ⬝ᵥ (W *ᵥ A)) :=
  show IsPhased V _ (∑ a, C a * ∑ b, W a b * A b) from
    sum _ fun a _ ↦ (hC a).mul (sum _ fun b _ ↦ (hW a b).mul (hA b))

end IsPhased

end Relations
