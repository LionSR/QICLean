/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Separability in characteristic zero from one good reduction

The monic hypothesis preserves the first degree in the resultant.
A drop in the degree of the second polynomial costs only a power
of the first leading coefficient, which is one.
-/

@[expose] public section

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] {f : R[X]}

/-- For a monic first argument, the ordinary resultant commutes with
any homomorphism, even if the degree of the second argument drops. -/
theorem Monic.resultant_map (hf : f.Monic) (g : R[X]) (φ : R →+* S) :
    (f.map φ).resultant (g.map φ) = φ (f.resultant g) := by
  have hg : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  rw [← resultant_map_map, ← hf.natDegree_map φ]
  conv_rhs => arg 4; rw [← Nat.add_sub_of_le hg]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,
    (hf.map φ).coeff_natDegree, one_pow, one_mul]

/-- A single separable reduction of a monic polynomial implies
separability over every field reached by an injective map. -/
theorem Monic.separable_of_reduction {K : Type*} [Field K] (hf : f.Monic)
    (φ : R →+* S) (ψ : R →+* K) (hψ : Function.Injective ψ)
    (hs : (f.map φ).Separable) : (f.map ψ).Separable := by
  rw [separable_def, derivative_map] at hs ⊢
  have h := (isUnit_resultant_iff_isCoprime (hf.map φ)).mpr hs
  rw [hf.resultant_map] at h
  apply (isUnit_resultant_iff_isCoprime (hf.map ψ)).mp
  rw [hf.resultant_map, isUnit_iff_ne_zero]
  intro he
  exact h.ne_zero (by rw [hψ (he.trans (map_zero ψ).symm), map_zero])

end Polynomial
