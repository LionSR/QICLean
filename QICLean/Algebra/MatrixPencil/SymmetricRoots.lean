/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.Eliminant
public import QICLean.Algebra.Polynomial.RootReduction
public import QICLean.Algebra.Polynomial.FullSymmetry
import Mathlib.FieldTheory.SplittingField.Construction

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
          ∀ π : Perm (Fin 20), ∃ σ : K ≃+* K, ∀ i, σ (t i) = t (π i) := by
  classical
  let f := eliminant.map (algebraMap ℤ ℚ)
  let K := f.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsSplittingField ℚ K f := IsSplittingField.splittingField f
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field (p := f) eliminant_separable
  have hp : (eliminant.map (algebraMap ℤ K)).Splits := by
    have h := SplittingField.splits f
    unfold f at h
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K] at h
  have hc := (RootAction.card_rootSet_int eliminant_monic eliminant_separable hp).trans
    eliminant_degree
  let e : Fin 20 ≃ eliminant.rootSet K := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨K, inferInstance, inferInstance, fun i => (e i : K) / leading, ?_,
    fun i => equation_of_root (e i).property, ?_⟩
  · intro i j he
    have hd : (leading : K) ≠ 0 := by exact_mod_cast (by decide : leading ≠ 0)
    exact e.injective (Subtype.ext ((div_left_inj₀ hd).mp he))
  · intro π
    obtain ⟨σ, hσ⟩ := eliminant_full_symmetric hp ((e.symm.trans π).trans e)
    refine ⟨σ.toRingEquiv, fun i => ?_⟩
    rw [map_div₀, map_intCast]
    have h := congrArg (fun q : Perm (eliminant.rootSet K) => (q (e i) : K)) hσ
    change σ (e i : K) = (e (π (e.symm (e i))) : K) at h
    rw [e.symm_apply_apply] at h
    exact congrArg (fun z : K => z / leading) h

end MatrixPencil
