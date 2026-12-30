/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Root reduction and Frobenius permutations over number fields

Adapted from the indicated modules of OpenAI, `openai/math`,
`OAI.Analysis.Quantum.DimensionTen` at commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a` (Apache 2.0).
The integral factorization and Frobenius steps from `RootReduction`
and `FrobeniusRoots` are combined into a general existence theorem.
It has no prescribed polynomial, degree or prime.
-/

@[expose] public section

open NumberField

namespace Polynomial.RootAction

private lemma map_eq_prod_rootSet {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (f : R[X]) (hm : f.Monic) (hs : (f.map (algebraMap R K)).Separable)
    (hsp : (f.map (algebraMap R K)).Splits) :
    f.map (algebraMap R K) = ∏ x : f.rootSet K, (X - C (x : K)) := by
  classical
  conv_lhs => rw [hsp.eq_prod_roots_of_monic (hm.map _)]
  have hroot : f.rootSet K = ((f.map (algebraMap R K)).roots.toFinset : Set K) := by
    simp only [rootSet_def, aroots_def]
  have hfin : (f.rootSet K).toFinset = (f.map (algebraMap R K)).roots.toFinset := by
    ext x
    simp only [Set.mem_toFinset, hroot, Finset.mem_coe]
  rw [Finset.prod_set_coe (f := fun x : K => X - C x) (f.rootSet K), hfin]
  change _ = ((f.map (algebraMap R K)).roots.toFinset.val.map (fun x => X - C x)).prod
  simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hs)]

private noncomputable def rootInteger {K : Type*} [Field K] [CharZero K] (f : ℤ[X]) (hm : f.Monic)
    (x : f.rootSet K) : 𝓞 K :=
  ⟨x, ⟨f, hm, (mem_rootSet.mp x.property).2⟩⟩

private lemma map_eq_prod_rootInteger {K : Type*} [Field K] [CharZero K]
    (f : ℤ[X]) (hm : f.Monic) (hs : (f.map (algebraMap ℤ K)).Separable)
    (hsp : (f.map (algebraMap ℤ K)).Splits) :
    f.map (algebraMap ℤ (𝓞 K)) = ∏ x : f.rootSet K, (X - C (rootInteger f hm x)) := by
  classical
  apply Polynomial.map_injective _ (RingOfIntegers.coe_injective (K := K))
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
  exact map_eq_prod_rootSet f hm hs hsp

private lemma reduction_factorization {K k : Type*} [Field K] [CharZero K] [Field k]
    (f : ℤ[X]) (hm : f.Monic) (hs : (f.map (algebraMap ℤ K)).Separable)
    (hsp : (f.map (algebraMap ℤ K)).Splits) (ρ : 𝓞 K →+* k) :
    f.map (Int.castRingHom k) = ∏ x : f.rootSet K, (X - C (ρ (rootInteger f hm x))) := by
  classical
  simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_map, RingHom.eq_intCast'] using
      congrArg (Polynomial.map ρ) (map_eq_prod_rootInteger f hm hs hsp)

private lemma reduction_injective {K k : Type*} [Field K] [CharZero K] [Field k]
    (f : ℤ[X]) (hm : f.Monic) (hs : (f.map (algebraMap ℤ K)).Separable)
    (hsp : (f.map (algebraMap ℤ K)).Splits) (ρ : 𝓞 K →+* k)
    (hred : (f.map (Int.castRingHom k)).Separable) :
    Function.Injective (fun x : f.rootSet K => ρ (rootInteger f hm x)) := by
  rw [reduction_factorization f hm hs hsp ρ] at hred
  exact hred.injective_of_prod_X_sub_C

private theorem numberField_frobenius (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] (p : ℕ) [Fact p.Prime] :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K,
        Ideal.Quotient.mk P (((galRestrict ℤ ℚ K (𝓞 K)) σ) x) =
          (Ideal.Quotient.mk P x) ^ p := by
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(p : ℤ)})
  let := hP
  let := hOver
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P
  refine ⟨P, hP, hOver, σ, ?_⟩
  intro x
  have h := hσ.mk_apply x
  rw [← Ideal.over_def P (Ideal.span {(p : ℤ)}), Int.card_ideal_quot] at h
  exact h

private lemma quotient_charP {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] : CharP (𝓞 K ⧸ P) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  have hp : algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P :=
    (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp (Ideal.subset_span (by simp))
  simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

private lemma rootInteger_gal {K : Type*} [Field K] [NumberField K]
    (f : ℤ[X]) (hm : f.Monic) (σ : Gal(K/ℚ)) (x : f.rootSet K) :
    rootInteger f hm (σ • x) = (galRestrict ℤ ℚ K (𝓞 K) σ) (rootInteger f hm x) := by
  apply RingOfIntegers.coe_injective
  rw [algebraMap_galRestrict_apply]
  rfl

private lemma root_reduction_frobenius {K : Type*} [Field K] [NumberField K]
    (f : ℤ[X]) (hm : f.Monic) (p : ℕ) (P : Ideal (𝓞 K)) (σ : Gal(K/ℚ))
    (hσ : ∀ x : 𝓞 K, Ideal.Quotient.mk P ((galRestrict ℤ ℚ K (𝓞 K) σ) x) =
        (Ideal.Quotient.mk P x) ^ p) (x : f.rootSet K) :
    Ideal.Quotient.mk P (rootInteger f hm (σ • x)) =
        (Ideal.Quotient.mk P (rootInteger f hm x)) ^ p := by
  rw [rootInteger_gal, hσ]

/-- The root count for a split, separable, monic integral polynomial. -/
theorem card_rootSet_int {K : Type*} [Field K] [CharZero K] {f : ℤ[X]} (hm : f.Monic)
    (hs : (f.map (algebraMap ℤ K)).Separable) (hp : (f.map (algebraMap ℤ K)).Splits) :
    Fintype.card (f.rootSet K) = f.natDegree := by
  classical
  have h := congrArg natDegree (map_eq_prod_rootSet f hm hs hp)
  rw [hm.natDegree_map, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)] at h
  simpa using h.symm

/-- At a prime of separable reduction, some Galois automorphism acts
on the distinct reduced roots by Frobenius. -/
theorem exists_frobenius_reduction {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {f : ℤ[X]} (hm : f.Monic) (hs : (f.map (algebraMap ℤ K)).Separable)
    (hp : (f.map (algebraMap ℤ K)).Splits) (p : ℕ) [Fact p.Prime]
    (hsep : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ∃ (σ : Gal(K/ℚ)) (k : Type) (_ : Field k) (_ : CharP k p) (r : f.rootSet K → k),
      Function.Injective r ∧ (∀ i, (f.map (Int.castRingHom k)).eval (r i) = 0) ∧
        ∀ i, r (σ • i) = r i ^ p := by
  classical
  obtain ⟨P, hP, hOver, σ, hσ⟩ := numberField_frobenius K p
  let k := 𝓞 K ⧸ P
  let : Field k := Ideal.Quotient.field P
  let : CharP k p := quotient_charP p P
  let ρ := Ideal.Quotient.mk P
  have hu : (f.map (Int.castRingHom k)).Separable := by
    have h := hsep.map (f := ZMod.castHom dvd_rfl k)
    have he : (ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)) =
        Int.castRingHom k := RingHom.eq_intCast' _
    rwa [map_map, he] at h
  refine ⟨σ, k, inferInstance, inferInstance, fun i => ρ (rootInteger f hm i),
    reduction_injective f hm hs hp ρ hu, ?_, root_reduction_frobenius f hm p P σ hσ⟩
  intro i
  rw [reduction_factorization f hm hs hp ρ, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Polynomial.RootAction
