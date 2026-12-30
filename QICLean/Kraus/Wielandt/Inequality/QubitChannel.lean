/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Inequality.Qubit
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadPositivity
import QICLean.Channel.KrausMap.KrausMap

/-!
# A qubit channel attaining both length-three bounds

Measure in the computational basis, preparing the unit vectors `(3/5,4/5)`
and `(1,0)`, respectively. Starting at the second basis state, the first
two outputs remain pure. At the third step even the Choi matrix is positive
definite. Thus both the positivity-improving and full-span bounds are sharp.
-/

@[expose] public section

namespace Kraus

open Matrix
open scoped Matrix

/-- The measurement and preparation channel attaining the qubit Wielandt bound. -/
noncomputable def qubitPreparation : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![3/5, 0; 4/5, 0], !![0, 1; 0, 0]]

/-- Both prepared vectors have unit norm. -/
theorem qubitPreparation_isTP : IsTP qubitPreparation := by
  unfold IsTP
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitPreparation, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]

/-- Four length-three words suffice to express an arbitrary matrix. -/
theorem qubitPreparation_wordSpan_three_eq_top : wordSpan qubitPreparation 3 = ⊤ := by
  let A := (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  let B := (!![3, 0; 4, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  have hA : A ∈ wordSpan qubitPreparation 1 := by
    rw [wordSpan_one]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hB : B ∈ wordSpan qubitPreparation 1 := by
    have he : B = (5 : ℂ) • qubitPreparation 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [B, qubitPreparation]
    rw [he, wordSpan_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have triple {U V W} (hu : U ∈ wordSpan qubitPreparation 1)
      (hv : V ∈ wordSpan qubitPreparation 1) (hw : W ∈ wordSpan qubitPreparation 1) :
      U * V * W ∈ wordSpan qubitPreparation 3 := by
    rw [show 3 = 1 + 1 + 1 from rfl, wordSpan_add, wordSpan_add]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hu hv) hw
  refine eq_top_iff.mpr fun X _ ↦ ?_
  have hX : X =
      ((4 * X 0 0 - 3 * X 1 0) / 48) • (A * B * B) +
      ((4 * X 0 1 - 3 * X 1 1) / 16) • (A * B * A) +
      (X 1 0 / 16) • (B * A * B) + (X 1 1 / 12) • (B * B * A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B] <;> ring
  rw [hX]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (triple hA hB hB)) (Submodule.smul_mem _ _ (triple hA hB hA)))
    (Submodule.smul_mem _ _ (triple hB hA hB))) (Submodule.smul_mem _ _ (triple hB hB hA))

/-- Two uses still send the second basis state to a pure state. -/
theorem qubitPreparation_not_isPositivityImproving_sq :
    ¬ IsPositivityImproving (mapLM qubitPreparation ^ 2) := by
  intro h
  let v : Fin 2 → ℂ := ![0, 1]
  have hv : v ≠ 0 := fun hv ↦ one_ne_zero (congrFun hv 1)
  have htop := (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mp h v hv
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    (4 : ℂ) • LinearMap.proj 0 - (3 : ℂ) • LinearMap.proj 1
  have hker : vectorSpreadSpan qubitPreparation v 2 ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hpair (i j : Fin 2) : f ((qubitPreparation i * qubitPreparation j) *ᵥ v) = 0 := by
      fin_cases i <;> fin_cases j <;>
        norm_num [f, v, qubitPreparation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa [List.ofFn_succ, evalWord] using hpair (σ 0) (σ 1)
  rw [htop] at hker
  have := LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := v)))
  norm_num [f, v] at this

/-- The two indices of this trace-preserving, primitive qubit channel are both three. -/
theorem qubitPreparation_indices :
    positivityImprovingIndex (mapLM qubitPreparation) = 3 ∧
      wielandtIndex qubitPreparation = 3 :=
  indices_eq_succ_of_wordSpan_eq_top_of_not_isPositivityImproving
    qubitPreparation qubitPreparation_isTP qubitPreparation_wordSpan_three_eq_top
    qubitPreparation_not_isPositivityImproving_sq

/-- The example satisfies both the irreducibility and peripheral spectrum
parts of the primitive-channel hypothesis. -/
theorem qubitPreparation_irreducible_primitive :
    IsIrreducibleMap (mapLM qubitPreparation) ∧ IsPrimitive (mapLM qubitPreparation) := by
  have h := vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ qubitPreparation_wordSpan_three_eq_top
  exact ⟨isIrreducibleMap_mapLM_of_vectorSpreadSpan_eq_top _ h,
    isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top _ qubitPreparation_isTP h⟩

/-- The identity is not fixed, even though the channel preserves the trace. -/
theorem qubitPreparation_not_unital : mapLM qubitPreparation 1 ≠ 1 := by
  intro he
  have h := congrFun (congrFun he 0) 0
  norm_num [mapLM_apply, map_apply, qubitPreparation, Fin.sum_univ_two, Matrix.mul_apply,
    map_ofNat] at h

/-- The Schwarz hypothesis in primitivity bounds for trace-preserving Schwarz
maps excludes this channel. -/
theorem qubitPreparation_not_schwarz : ¬ IsSchwarzMap (mapLM qubitPreparation) := by
  have h := isChannel_mapLM qubitPreparation qubitPreparation_isTP
  exact fun hs ↦ qubitPreparation_not_unital
    (h.pos.map_one_eq_one_of_tracePreserving_of_isSchwarzMap h.tp hs)

/-- **Optimal universal qubit word length.** This quantifies over arbitrary
alphabets. The lower bound already holds with two trace-preserving Kraus operators. -/
theorem forall_wordSpan_eq_top_fin_two_iff (n : ℕ) :
    (∀ (ι : Type) (K : ι → Matrix (Fin 2) (Fin 2) ℂ), IsNormal K → wordSpan K n = ⊤) ↔
      3 ≤ n := by
  constructor
  · intro h
    have htop := h _ qubitPreparation ⟨3, by decide, qubitPreparation_wordSpan_three_eq_top⟩
    exact qubitPreparation_indices.2 ▸
      wielandtIndex_le_of_wordSpan_eq_top_of_isTP _ qubitPreparation_isTP htop
  · intro hn ι K hK
    exact hasFullWordSpanFrom_wielandtIndex K hK _ ((wielandtIndex_le_three_fin_two K hK).trans hn)

/-- **Optimal universal positivity-improving power for qubit channels.**
Primitivity here includes irreducibility, as in Wolf. -/
theorem forall_isPositivityImproving_pow_fin_two_iff (n : ℕ) :
    (∀ E : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ),
      IsChannel E → IsIrreducibleMap E → IsPrimitive E → IsPositivityImproving (E ^ n)) ↔
      3 ≤ n := by
  constructor
  · intro h
    obtain ⟨hi, hp⟩ := qubitPreparation_irreducible_primitive
    have hpi := h _ (isChannel_mapLM _ qubitPreparation_isTP) hi hp
    exact qubitPreparation_indices.1 ▸ positivityImprovingIndex_le _ hpi
  · intro hn E hE hi hp
    obtain ⟨r, K, rfl, ht⟩ := hE.exists_kraus_map_eq_and_normalized
    have hK := isNormal_of_isIrreducibleMap_of_isPrimitive K ht hi hp
    exact (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mpr
      (vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ ((forall_wordSpan_eq_top_fin_two_iff n).mpr
        hn _ K hK))

end Kraus
