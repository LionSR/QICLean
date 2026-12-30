/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.LineEleven
public import QICLean.Algebra.MatrixPencil.LineThirteen
public import QICLean.Algebra.Polynomial.SeparableReduction
public import QICLean.Algebra.Polynomial.SymmetricParameters
public import QICLean.Algebra.Polynomial.PrimeOrbit

/-!
# The sixteen parameters away from the line

The four six-by-four blocks come
from Tomás Correia, *An Unconditional Dimension-14 Counterexample
to the Real and Complex IPT-Squared Conjecture*, 2026,
doi:10.5281/zenodo.25091375. The ratio of the last two input coordinates gives an
equation with leading coefficient three. No classification of its other
singular directions is required.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil.Line

/-- Leading coefficient of the equation for the ratio. -/
def leading : ℤ := 3

/-- Negated lower coefficients, constant term first. -/
def lowerTerms : List ℤ :=
  [-16, -128, 1952, 1292, -11655, -4307, 26714, 6337,
    -29084, -4459, 15536, 1427, -3716, -161, 290, -1]

open IntHorner

/-- Integral equation in the scaled variable. -/
noncomputable def eliminant : ℤ[X] := monicPolynomial leading lowerTerms

/-- The polynomial is monic. -/
theorem eliminant_monic : eliminant.Monic := monic_monicPolynomial _ _

/-- Degree sixteen, unchanged under base extension. -/
theorem eliminant_degree : eliminant.natDegree = 16 :=
  (natDegree_monicPolynomial _ _).trans rfl

/-- Reduction in any field of characteristic eleven. -/
theorem eliminant_mod11 {R : Type*} [CommRing R] [CharP R 11] :
    eliminant.map (Int.castRingHom R) = relation residue11 :=
  map_monicPolynomial 11 (d := leading) (v := lowerTerms) (by decide +kernel)

/-- Reduction in any field of characteristic thirteen. -/
theorem eliminant_mod13 {R : Type*} [CommRing R] [CharP R 13] :
    eliminant.map (Int.castRingHom R) = relation residue13 :=
  map_monicPolynomial 13 (d := leading) (v := lowerTerms) (by decide +kernel)

/-- The roots are simple over any field of characteristic zero. -/
theorem eliminant_separable {K : Type*} [Field K] [CharZero K] :
    (eliminant.map (algebraMap ℤ K)).Separable := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply eliminant_monic.separable_of_reduction (Int.castRingHom (ZMod 11))
    (algebraMap ℤ K) (by simpa using (Int.cast_injective (α := K)))
  rw [eliminant_mod11]
  exact separable_residue11

/-- The Galois action on these sixteen points is the whole symmetric group. -/
theorem eliminant_full_symmetric {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : (eliminant.map (algebraMap ℤ K)).Splits) :
    Function.Surjective (MulAction.toPermHom Gal(K/ℚ) (eliminant.rootSet K)) := by
  classical
  let φ := MulAction.toPermHom Gal(K/ℚ) (eliminant.rootSet K)
  have hc := (RootAction.card_rootSet_int eliminant_monic eliminant_separable hp).trans
    eliminant_degree
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨σ, k, _, _, r, hr, he, hσ⟩ := RootAction.exists_frobenius_reduction
    eliminant_monic eliminant_separable hp 13 (by rw [eliminant_mod13]; exact separable_residue13)
  rw [eliminant_mod13] at he
  obtain ⟨hcy, ho⟩ := cycle_residue13 hc hr he (π := φ σ) hσ
  obtain ⟨δ, l, _, _, s, hs, ht, hδ⟩ := RootAction.exists_frobenius_reduction
    eliminant_monic eliminant_separable hp 11 (by rw [eliminant_mod11]; exact separable_residue11)
  rw [eliminant_mod11] at ht
  have hmem (n : ℕ) : (φ σ) ^ n ∈ φ.range := φ.range.pow_mem ⟨σ, rfl⟩ n
  exact Perm.surjective_of_prime_cycle_and_images φ (hmem 2) hcy (by rw [ho]; decide)
    (by rw [hc, ho]; decide) (show φ δ ∈ φ.range from ⟨δ, rfl⟩) (n := 4)
    (by rw [hc, ← hcy.orderOf, ho]; decide) (images_residue11 hs ht hδ)
    (hmem 13) (swap_residue13 hc hr he hσ)

/-- All sixteen parameters with full symmetry over one number field. -/
theorem exists_symmetric_parameters :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (t : Fin 16 → K),
      Function.Injective t ∧
        (∀ i, (leading : K) * t i ^ 16 = IntHorner.value (t i) lowerTerms) ∧
          ∀ π : Perm (Fin 16), ∃ σ : K ≃+* K, ∀ i, σ (t i) = t (π i) :=
  IntHorner.exists_symmetric_parameters (v := lowerTerms) (by decide : leading ≠ 0)
    eliminant_separable (fun hp => eliminant_full_symmetric hp)

end MatrixPencil.Line
