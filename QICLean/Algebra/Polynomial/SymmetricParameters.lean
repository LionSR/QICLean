/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.RootReduction
public import QICLean.Algebra.Polynomial.ScaledMonic
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Symmetric parameters of an integral equation

Pass from the full action on the scaled monic equation to a finite
family for the original equation, in one number field.
-/

@[expose] public section

open Equiv

namespace Polynomial.IntHorner

/-- Enumerate distinct solutions compatibly with every permutation, removing
the leading-coefficient scaling only after the action has been obtained. -/
theorem exists_symmetric_parameters {d : ℤ} {v : List ℤ} (hd : d ≠ 0)
    (hs : ((monicPolynomial d v).map (algebraMap ℤ ℚ)).Separable)
    (hperm : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K],
      ((monicPolynomial d v).map (algebraMap ℤ K)).Splits →
        Function.Surjective (MulAction.toPermHom Gal(K/ℚ) ((monicPolynomial d v).rootSet K))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (t : Fin v.length → K),
      Function.Injective t ∧
        (∀ i, (d : K) * t i ^ v.length = value (t i) v) ∧
          ∀ π : Perm (Fin v.length), ∃ σ : K ≃+* K, ∀ i, σ (t i) = t (π i) := by
  classical
  let g := monicPolynomial d v
  let f := g.map (algebraMap ℤ ℚ)
  let K := f.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsSplittingField ℚ K f := IsSplittingField.splittingField f
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field (p := f) hs
  have he : f.map (algebraMap ℚ K) = g.map (algebraMap ℤ K) := by
    unfold f
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K]
  have hp : (g.map (algebraMap ℤ K)).Splits := he ▸ SplittingField.splits f
  have hsep : (g.map (algebraMap ℤ K)).Separable := by rw [← he]; exact hs.map
  have hc := (RootAction.card_rootSet_int (monic_monicPolynomial _ _) hsep hp).trans
    (natDegree_monicPolynomial d v)
  let e : Fin v.length ≃ g.rootSet K := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨K, inferInstance, inferInstance, fun i => (e i : K) / d, ?_,
    fun i => relation_of_root (v := v) hd (e i).property, ?_⟩
  · intro i j h
    have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
    exact e.injective (Subtype.ext ((div_left_inj₀ hd').mp h))
  · intro π
    obtain ⟨σ, hσ⟩ := hperm hp ((e.symm.trans π).trans e)
    refine ⟨σ.toRingEquiv, fun i => ?_⟩
    rw [map_div₀, map_intCast]
    have h := congrArg (fun q : Perm (g.rootSet K) => (q (e i) : K)) hσ
    change σ (e i : K) = (e (π (e.symm (e i))) : K) at h
    rw [e.symm_apply_apply] at h
    exact congrArg (fun z : K => z / d) h

end Polynomial.IntHorner
