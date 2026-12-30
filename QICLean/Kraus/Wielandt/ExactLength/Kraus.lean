/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.QuantumWielandt
public import QICLean.Channel.POVM.PVM
import QICLean.Kraus.Wielandt.ExactLength.Matrix
import QICLean.Kraus.Wielandt.KrausIterateChoi

/-!
# The quantum Wielandt bound `D² - 1`

For a trace-preserving family of Kraus operators, testing the Choi matrix of a single
iterate at length `D² - 1` suffices for the primitivity criterion of Wolf, Theorem 6.8.
The exact word span bound itself needs neither trace preservation nor a finite alphabet.
-/

@[expose] public section

open scoped ComplexOrder

namespace Kraus

/-- The exact word span at length `k` is the `k`-th power of the one-letter span. -/
theorem wordSpan_eq_span_range_pow {ι n : Type*} [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (k : ℕ) :
    wordSpan K k = Submodule.span ℂ (Set.range K) ^ k := by
  induction k with
  | zero =>
    rw [wordSpan_zero, pow_zero, Submodule.one_eq_span_one_set]
    rfl
  | succ k ih => rw [wordSpan_succ, ih, wordSpan_one, pow_succ]

variable {ι I : Type*} {D k : ℕ}

/-- The words of every length at least `D² - 1` of a normal family span the full
matrix algebra, where `D` is the size of the matrices. -/
theorem wordSpan_eq_top_of_isNormal_of_sq_sub_one [Fintype I] [DecidableEq I]
    (K : ι → Matrix I I ℂ) (hK : IsNormal K) (hk : Fintype.card I ^ 2 - 1 ≤ k) :
    wordSpan K k = ⊤ := by
  obtain ⟨N, hN, hfull⟩ := hK
  rw [wordSpan_eq_span_range_pow]
  exact Wielandt.matrixSubmodule_pow_eq_top_of_sq_sub_one _ hN
    (by rw [← wordSpan_eq_span_range_pow]; exact hfull) hk

/-- The quantum Wielandt index of a normal family is at most `D² - 1`. -/
theorem wielandtIndex_le_sq_sub_one (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : IsNormal K) :
    wielandtIndex K ≤ D ^ 2 - 1 :=
  wielandtIndex_minimal K fun _ hk ↦
    wordSpan_eq_top_of_isNormal_of_sq_sub_one K hK (by simpa using hk)

/-- If every linear combination of the Kraus operators is singular, a normal
family has full exact word span from length `D² - D + 1` onwards. -/
theorem wordSpan_eq_top_of_isNormal_of_singular [Fintype I] [DecidableEq I]
    (K : ι → Matrix I I ℂ) (hK : IsNormal K)
    (hsing : ∀ B ∈ Submodule.span ℂ (Set.range K), ¬IsUnit B)
    (hk : Fintype.card I ^ 2 - Fintype.card I + 1 ≤ k) : wordSpan K k = ⊤ := by
  obtain ⟨N, hN, hfull⟩ := hK
  rw [wordSpan_eq_span_range_pow]
  exact Wielandt.matrixSubmodule_pow_eq_top_of_singular _ hN
    (by rw [← wordSpan_eq_span_range_pow]; exact hfull) hsing hk

/-- The quantum Wielandt index of a normal singular space is at most `D² - D + 1`. -/
theorem wielandtIndex_le_of_singular (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : IsNormal K)
    (hsing : ∀ B ∈ Submodule.span ℂ (Set.range K), ¬IsUnit B) :
    wielandtIndex K ≤ D ^ 2 - D + 1 :=
  wielandtIndex_minimal K fun _ hk ↦
    wordSpan_eq_top_of_isNormal_of_singular K hK hsing (by simpa using hk)

/-- A normal family with a rank-one linear combination has full word span at
all lengths at least `D² - D + 1`. -/
theorem wordSpan_eq_top_of_isNormal_of_rank_one [Fintype I] [DecidableEq I]
    (K : ι → Matrix I I ℂ) (hK : IsNormal K)
    {B : Matrix I I ℂ} (hB : B ∈ Submodule.span ℂ (Set.range K)) (hr : B.rank = 1)
    (hk : Fintype.card I ^ 2 - Fintype.card I + 1 ≤ k) : wordSpan K k = ⊤ := by
  obtain ⟨N, hN, hfull⟩ := hK
  rw [wordSpan_eq_span_range_pow]
  exact Wielandt.matrixSubmodule_pow_eq_top_of_rank_one _ hN
    (by rw [← wordSpan_eq_span_range_pow]; exact hfull) hB hr hk

/-- The quantum Wielandt index of a normal family with a rank-one linear combination
is at most `D² - D + 1`. -/
theorem wielandtIndex_le_of_rank_one (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : IsNormal K)
    {B : Matrix (Fin D) (Fin D) ℂ} (hB : B ∈ Submodule.span ℂ (Set.range K)) (hr : B.rank = 1) :
    wielandtIndex K ≤ D ^ 2 - D + 1 :=
  wielandtIndex_minimal K fun _ hk ↦
    wordSpan_eq_top_of_isNormal_of_rank_one K hK hB hr (by simpa using hk)

/-- If a normal Kraus span is a right translate of an algebra, the index is at most
`D² - D + 1`. It suffices to check closure on pairs of Kraus operators. -/
theorem wielandtIndex_le_of_algebra_translate (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : IsNormal K) {A : (Matrix (Fin D) (Fin D) ℂ)ˣ}
    (hA : A.val ∈ Submodule.span ℂ (Set.range K))
    (hclosed : ∀ i j, K i * (↑A⁻¹ : Matrix (Fin D) (Fin D) ℂ) * K j ∈
      Submodule.span ℂ (Set.range K)) :
    wielandtIndex K ≤ D ^ 2 - D + 1 := by
  obtain ⟨N, hN, hfull⟩ := hK
  apply wielandtIndex_minimal K
  intro k hk
  change wordSpan K N = ⊤ at hfull
  rw [wordSpan_eq_span_range_pow] at hfull ⊢
  apply Wielandt.matrixSubmodule_pow_eq_top_of_algebra_translate _ hN hfull hA _ (by simpa using hk)
  intro B hB C hC
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _
    ((LinearMap.mul ℂ _).comp (LinearMap.mulRight ℂ (↑A⁻¹ : Matrix (Fin D) (Fin D) ℂ)))
    ?_ B C hB hC
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact hclosed i j

/-- Projective measurement after an invertible step has index at most `D² - D + 1`
whenever the family is normal. The projections may have arbitrary ranks. -/
theorem wielandtIndex_le_of_pvm {m : ℕ} (P : PVM D m) (A : Matrix (Fin D) (Fin D) ℂ)
    (hA : IsUnit A) (hK : IsNormal (fun i ↦ P.ops i * A)) :
    wielandtIndex (fun i ↦ P.ops i * A) ≤ D ^ 2 - D + 1 := by
  obtain ⟨A, rfl⟩ := hA
  let S := Submodule.span ℂ (Set.range fun i ↦ P.ops i * A.val)
  have hm (i : Fin m) : P.ops i * A.val ∈ S := Submodule.subset_span ⟨i, rfl⟩
  refine wielandtIndex_le_of_algebra_translate _ hK (A := A) ?_ ?_
  · have h := S.sum_mem (t := Finset.univ) (fun i _ ↦ hm i)
    rwa [← Finset.sum_mul, P.sum_eq_one, one_mul] at h
  · intro i j
    rw [mul_assoc (P.ops i), Units.mul_inv, mul_one, ← mul_assoc, P.mul_eq]
    split
    · exact hm i
    · rw [zero_mul]
      exact S.zero_mem

/-- A finite trace-preserving Kraus family defines a primitive channel in Wolf's sense
if and only if the Choi matrix of the iterate at `D² - 1` is positive definite.
The same test works at any later length. -/
theorem choiMatrix_mapLM_pow_posDef_iff_primitive_of_sq_sub_one [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hTP : IsTP K) (hk : D ^ 2 - 1 ≤ k) :
    (ChoiRectangular.choiMatrix ((mapLM K) ^ k)).PosDef ↔
      IsIrreducibleMap (mapLM K) ∧ IsPrimitive (mapLM K) := by
  have ht : (IsIrreducibleMap (mapLM K) ∧ IsPrimitive (mapLM K)) ↔
      ∃ q, HasFullWordSpanFrom K q := (wolf_theorem_6_8_tfae K hTP).out 1 3
  rw [choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top, ht]
  constructor
  · exact fun h ↦ ⟨k, fun _ hm ↦ wordSpan_eq_top_of_ge_of_isTP K hTP h hm⟩
  · exact fun h ↦ wordSpan_eq_top_of_isNormal_of_sq_sub_one K
      ((isNormal_iff_exists_hasFullWordSpanFrom K).mpr h) (by simpa using hk)

end Kraus
