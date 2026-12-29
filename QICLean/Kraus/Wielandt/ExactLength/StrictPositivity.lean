/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.ShiftReset
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Channel.Schwarz.Basic
public import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadPositivity
import QICLean.Channel.Schwarz.Closure
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Strict positivity of the shift and reset

The first strictly positive power of the channel and of its unital adjoint
is the same as the first full word span. In dimension two this power is three.
This gives a counterexample at `D = 2` to Theorems A and B of O. Ekblad,
*A note on the quantum Wielandt inequality*, arXiv:2504.21638v3,
DOI 10.1016/j.laa.2025.11.014. The index in (3.1) is the first power taking
every nonzero positive semidefinite input to a positive definite output.
See `docs/paper-gaps/ekblad26_qubit_index.tex` for the calculation and the
distinction between ordinary rank and weight in a faithful state.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

section Duality

variable {I : Type*} [Fintype I] {E : Module.End ℂ (Matrix I I ℂ)}

/-- Strict positivity is preserved by taking the trace adjoint. -/
theorem IsPositivityImproving.traceAdjointMap (h : IsPositivityImproving E) :
    IsPositivityImproving (Matrix.traceAdjointMap E) := by
  have hp : IsPositiveMap E := by
    intro X hX
    by_cases hx : X = 0
    · rw [hx, map_zero]
      exact PosSemidef.zero
    · exact (h X hX hx).posSemidef
  intro Y hY hy
  refine PosDef.of_dotProduct_mulVec_pos (hp.traceAdjointMap Y hY).1 ?_
  intro v hv
  rw [← trace_mul_vecMulVec_star, trace_traceAdjointMap_mul]
  exact hY.trace_mul_pos_of_ne_zero_of_posDef hy
    (h _ (posSemidef_vecMulVec_self_star v) (vecMulVec_ne_zero hv (by simpa using hv)))

/-- A map and its trace adjoint have exactly the same strictly positive powers. -/
theorem isPositivityImproving_traceAdjointMap_pow_iff (E : Module.End ℂ (Matrix I I ℂ)) (k : ℕ) :
    IsPositivityImproving (traceAdjointMap E ^ k) ↔ IsPositivityImproving (E ^ k) := by
  rw [← traceAdjointMap_pow]
  exact ⟨fun h ↦ by rw [← traceAdjointMap_traceAdjointMap (E ^ k)]; exact h.traceAdjointMap,
    fun h ↦ h.traceAdjointMap⟩

end Duality

namespace Kraus

variable {d k : ℕ}

/-- A normal finite family gives a strictly positive power
at every length at least `D² - 1`. -/
theorem isPositivityImproving_pow_of_sq_sub_one {D : ℕ}
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : IsNormal K) (hk : D ^ 2 - 1 ≤ k) : IsPositivityImproving (mapLM K ^ k) := by
  rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
  exact vectorSpreadSpan_eq_top_of_wordSpan_eq_top K
    (wordSpan_eq_top_of_isNormal_of_sq_sub_one K hK (by simpa using hk))

/-- The shift and reset turn every nonzero positive input into a positive definite
matrix precisely from step `d * (d + 1) + 1` onwards. -/
theorem shiftReset_isPositivityImproving_pow_iff (hd : 0 < d) (k : ℕ) :
    IsPositivityImproving (mapLM (shiftReset d) ^ k) ↔ d * (d + 1) + 1 ≤ k := by
  constructor
  · intro h
    by_contra! hlt
    have hm := h.pow_of_ge (isPositiveMap_mapLM _)
      (isTracePreservingMap_mapLM_of_isTP _ (shiftReset_isTP hd))
      (show k ≤ d * (d + 1) by omega)
    rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan] at hm
    exact shiftReset_vectorSpreadSpan_ne_top hd (hm _ (by simp))
  · intro hk
    rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
    exact vectorSpreadSpan_eq_top_of_wordSpan_eq_top _
      (wordSpan_eq_top_of_ge_of_isTP _ (shiftReset_isTP hd) (shiftReset_wordSpan_eq_top hd) hk)

/-- The strict positivity index of the shift and reset equals its injectivity length. -/
theorem shiftReset_positivityImprovingIndex (hd : 0 < d) :
    positivityImprovingIndex (mapLM (shiftReset d)) = d * (d + 1) + 1 := by
  have h := (shiftReset_isPositivityImproving_pow_iff hd _).mpr le_rfl
  exact le_antisymm (positivityImprovingIndex_le _ h)
    ((shiftReset_isPositivityImproving_pow_iff hd _).mp
      (isPositivityImproving_pow_positivityImprovingIndex ⟨_, h⟩))

/-- In dimension two a single unital completely positive map violates the proposed
bound `2 * (D - 1)²` for primitive unital Schwarz maps and for primitive 2-positive
maps. See Ekblad, arXiv:2504.21638v3, Theorems A and B and definition (3.1). -/
theorem exists_qubit_unital_schwarz_index_three :
    ∃ E : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ), E 1 = 1 ∧ IsCPMap E ∧
      IsSchwarzMap E ∧ Is2PositiveMap E ∧ IsPositivityImproving (E ^ 3) ∧
      ¬ IsPositivityImproving (E ^ 2) ∧ positivityImprovingIndex E = 3 := by
  let E := traceAdjointMap (mapLM (shiftReset 1))
  have he : E = mapLM (fun i ↦ (shiftReset 1 i)ᴴ) :=
    traceAdjointMap_mapLM_eq_mapLM_conjTranspose _
  have huni : IsUnital (fun i ↦ (shiftReset 1 i)ᴴ) := by
    unfold IsUnital
    simp only [conjTranspose_conjTranspose]
    exact shiftReset_isTP (by decide)
  have hcp : IsCPMap E := he.symm ▸ isCPMap_mapLM _
  have hi (k : ℕ) : IsPositivityImproving (E ^ k) ↔ 3 ≤ k :=
    (isPositivityImproving_traceAdjointMap_pow_iff _ _).trans
      (shiftReset_isPositivityImproving_pow_iff (by decide : 0 < 1) _)
  have h3 := (hi 3).mpr le_rfl
  refine ⟨E, ?_, hcp, ?_, hcp.isNPositiveMap 2, h3,
    fun h ↦ (by decide : ¬3 ≤ 2) ((hi 2).mp h), ?_⟩
  · rw [he]
    exact map_one_of_isUnital _ huni
  · rw [he]
    exact mapLM_isSchwarzMap _ huni
  · exact le_antisymm (positivityImprovingIndex_le _ h3)
      ((hi _).mp (isPositivityImproving_pow_positivityImprovingIndex ⟨_, h3⟩))

end Kraus

/-- A primitive quantum channel in dimension `D > 0` has primitivity index at most
`D² - 1`. Primitivity means that some iterate sends every nonzero positive input
to a positive definite matrix, as in Cirac, Garre-Rubio and Pérez-García,
*Mathematical open problems in Projected Entangled Pair States*, Question 2,
arXiv:1903.09439. -/
theorem IsChannel.positivityImprovingIndex_le_sq_sub_one {D : ℕ} [NeZero D]
    {E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hE : IsChannel E)
    (h : ∃ n : ℕ, IsPositivityImproving (E ^ n)) :
    positivityImprovingIndex E ≤ D ^ 2 - 1 := by
  obtain ⟨r, K, rfl, htp⟩ := hE.exists_kraus_map_eq_and_normalized
  obtain ⟨n, hn⟩ := h
  rw [Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan] at hn
  have hK := Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive K htp
    (Kraus.isIrreducibleMap_mapLM_of_vectorSpreadSpan_eq_top K hn)
    (Kraus.isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top K htp hn)
  exact positivityImprovingIndex_le _
    (Kraus.isPositivityImproving_pow_of_sq_sub_one K hK le_rfl)
