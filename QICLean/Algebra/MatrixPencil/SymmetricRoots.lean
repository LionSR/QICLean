/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.Eliminant
public import QICLean.Algebra.Polynomial.SymmetricParameters
public import QICLean.Algebra.Polynomial.FullSymmetry

/-!
# All permutations of the twenty algebraic parameters

Two Frobenius elements suffice. The first gives a nineteen-cycle.
The second acts without fixed points and its fifteenth power is a
transposition. The final parametrization uses the primitive equation
over a number field and has no integrality requirement.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil

/-- The Galois action on the roots of the monic eliminant is the full
symmetric group, in any finite Galois splitting extension. -/
theorem eliminant_full_symmetric {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : (eliminant.map (algebraMap ℤ K)).Splits) :
    Function.Surjective (MulAction.toPermHom Gal(K/ℚ) (eliminant.rootSet K)) := by
  classical
  let φ := MulAction.toPermHom Gal(K/ℚ) (eliminant.rootSet K)
  have hc := (RootAction.card_rootSet_int eliminant_monic eliminant_separable hp).trans
    eliminant_degree
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨σ, k, _, _, r, hr, he, hσ⟩ := RootAction.exists_frobenius_reduction
    eliminant_monic eliminant_separable hp 13 (by rw [eliminant_mod13]; exact separable_residue13)
  rw [eliminant_mod13] at he
  obtain ⟨hcy, hsize⟩ := cycle_residue13 hc hr he (π := φ σ) hσ
  obtain ⟨δ, l, _, _, s, hs, ht, hδ⟩ := RootAction.exists_frobenius_reduction
    eliminant_monic eliminant_separable hp 19 (by rw [eliminant_mod19]; exact separable_residue19)
  rw [eliminant_mod19] at ht
  exact Perm.surjective_of_cycle_and_power_swap φ hcy (by rw [hsize, hc])
    (no_fixed_residue19 ht (π := φ δ) hδ) (swap_residue19 hc hs ht (π := φ δ) hδ)

/-- Twenty pairwise distinct roots of the original integer equation.
Every permutation is realized by a single automorphism of their common field. -/
theorem exists_symmetric_parameters :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (t : Fin 20 → K),
      Function.Injective t ∧
        (∀ i, (leading : K) * t i ^ 20 = IntHorner.value (t i) lowerTerms) ∧
          ∀ π : Perm (Fin 20), ∃ σ : K ≃+* K, ∀ i, σ (t i) = t (π i) :=
  IntHorner.exists_symmetric_parameters (v := lowerTerms) (by decide : leading ≠ 0)
    eliminant_separable (fun hp => eliminant_full_symmetric hp)

end MatrixPencil
