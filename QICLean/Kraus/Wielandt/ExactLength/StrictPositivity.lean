/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.ShiftReset
public import QICLean.Kraus.Wielandt.ExactLength.Sharp
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Channel.Schwarz.Basic
public import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive
import QICLean.Kraus.Wielandt.Inequality.Shitov
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadPositivity
import QICLean.Channel.Schwarz.Closure
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The sharp strict-positivity index for quantum channels

In dimension `D ≥ 2`, the first strictly positive power is at most `D² - D + 1`.
A two-Kraus shift and reset attains this bound. For that family the first strictly positive
power of the channel and of its unital adjoint is the first full word span.
In dimension two this power is three.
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

/-- For every nonzero input, the exact words of a normal finite-dimensional
family span all output vectors after `D² - D + 1` steps. -/
theorem vectorSpreadSpan_eq_top_of_sq_sub_dim_add_one {D : ℕ}
    {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : IsNormal K) (hk : D ^ 2 - D + 1 ≤ k)
    (x : Fin D → ℂ) (hx : x ≠ 0) : vectorSpreadSpan K x k = ⊤ := by
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin D → ℂ) := Matrix.toLinAlgEquiv'
  let S := (Submodule.span ℂ (Set.range K)).map e.toAlgHom.toLinearMap
  have hpow (i : ℕ) : S ^ i = (wordSpan K i).map e.toAlgHom.toLinearMap := by
    rw [wordSpan_eq_span_range_pow, Submodule.map_pow _ e.toAlgHom]
  obtain ⟨N, hN, hfull⟩ := hK
  have htop : S ^ N = ⊤ := by
    rw [hpow]
    exact (Submodule.map_eq_top_iff (e := e.toLinearEquiv)).mpr hfull
  have he : (S ^ k).map (LinearMap.applyₗ (R := ℂ) x) = vectorSpreadSpan K x k := by
    rw [hpow, ← Submodule.map_comp, wordSpan, vectorSpreadSpan, Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, rfl⟩
  rw [← he]
  apply top_unique
  intro y _
  exact Wielandt.exists_pow_apply_eq_of_sharp S hN htop (by simpa using hk) hx y

/-- At the sharp length, every normal finite family gives a strictly positive power. -/
theorem isPositivityImproving_pow_of_sq_sub_dim_add_one {D : ℕ}
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : IsNormal K) (hk : D ^ 2 - D + 1 ≤ k) : IsPositivityImproving (mapLM K ^ k) := by
  rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
  exact vectorSpreadSpan_eq_top_of_sq_sub_dim_add_one K hK hk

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
`D² - D + 1`. Primitivity means that some iterate sends every nonzero positive input
to a positive definite matrix, as in Cirac, Garre-Rubio and Pérez-García,
*Mathematical open problems in Projected Entangled Pair States*, Question 2,
arXiv:1903.09439. -/
theorem IsChannel.positivityImprovingIndex_le_sq_sub_dim_add_one {D : ℕ} [NeZero D]
    {E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hE : IsChannel E)
    (h : ∃ n : ℕ, IsPositivityImproving (E ^ n)) :
    positivityImprovingIndex E ≤ D ^ 2 - D + 1 := by
  obtain ⟨r, K, rfl, htp⟩ := hE.exists_kraus_map_eq_and_normalized
  obtain ⟨n, hn⟩ := h
  rw [Kraus.isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan] at hn
  have hK := Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive K htp
    (Kraus.isIrreducibleMap_mapLM_of_vectorSpreadSpan_eq_top K hn)
    (Kraus.isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top K htp hn)
  exact positivityImprovingIndex_le _
    (Kraus.isPositivityImproving_pow_of_sq_sub_dim_add_one K hK le_rfl)

/-- The exact worst strict-positivity index in each dimension at least two.
This is the optimization in Cirac, Garre-Rubio and Pérez-García,
*Mathematical open problems in Projected Entangled Pair States*, Question 2.
The two-Kraus shift and reset attains the upper bound. -/
theorem isGreatest_positivityImprovingIndex {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {q : ℕ | ∃ E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel E ∧ (∃ n : ℕ, IsPositivityImproving (E ^ n)) ∧ positivityImprovingIndex E = q}
      (D ^ 2 - D + 1) := by
  have : NeZero D := ⟨by omega⟩
  constructor
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
    have hd : 0 < d := by omega
    refine ⟨Kraus.mapLM (Kraus.shiftReset d), Kraus.isChannel_mapLM _ (Kraus.shiftReset_isTP hd),
      ⟨_, (Kraus.shiftReset_isPositivityImproving_pow_iff hd _).mpr le_rfl⟩, ?_⟩
    rw [Kraus.shiftReset_positivityImprovingIndex hd, pow_two, Nat.succ_mul, Nat.add_sub_cancel]
  · rintro _ ⟨E, hE, hp, rfl⟩
    exact hE.positivityImprovingIndex_le_sq_sub_dim_add_one hp
