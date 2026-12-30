/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.CopositiveTensor
public import QICLean.Channel.KrausMap.DiagonalFilters
import QICLean.Channel.Entanglement.DecomposableWitness

/-!
# Complete positivity and invariance under both partial transposes

The two Choi symmetries are expressed directly on a map. Real local
filters preserve both conditions, as do composition, adjunction and
nonnegative combinations.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {α β γ : Type*} [Fintype α]
  {S T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
  {U : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ}

/-- Complete positivity and invariance under partial transpose on
either leg of the Choi matrix, in the chosen bases. -/
structure IsIPTMap (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop where
  /-- The underlying transformation is completely positive. -/
  cp : IsCPMap T
  /-- Input transpose does not change the output. -/
  input : ∀ X, T Xᵀ = T X
  /-- Every output is symmetric. -/
  output : ∀ X, (T X)ᵀ = T X

/-- Either one of the two symmetries already suffices for copositivity. -/
theorem IsIPTMap.copositive (h : IsIPTMap T) : IsCompletelyCopositiveMap T := by
  unfold IsCompletelyCopositiveMap
  convert h.cp using 1
  exact LinearMap.ext h.input

/-- Invariance under partial transpose is a conic condition. -/
theorem IsIPTMap.add (h : IsIPTMap S) (g : IsIPTMap T) : IsIPTMap (S + T) :=
  ⟨h.cp.add g.cp, fun X => by simp only [LinearMap.add_apply, h.input, g.input],
    fun X => by simp only [LinearMap.add_apply, transpose_add, h.output, g.output]⟩

/-- A nonnegative multiple stays in the same cone. -/
theorem IsIPTMap.smul_nonneg (h : IsIPTMap T) {r : ℝ} (hr : 0 ≤ r) :
    IsIPTMap ((r : ℂ) • T) :=
  ⟨h.cp.smul_nonneg hr, fun X => by simp only [LinearMap.smul_apply, h.input],
    fun X => by simp only [LinearMap.smul_apply, transpose_smul, h.output]⟩

variable [Fintype β]

/-- In a composition the input and output conditions follow from the
first and last maps, respectively. -/
theorem IsIPTMap.comp (h : IsIPTMap U) (g : IsIPTMap T) : IsIPTMap (U.comp T) :=
  ⟨h.cp.comp g.cp, fun X => congrArg U (g.input X), fun _ => h.output _⟩

/-- The trace adjoint interchanges the two symmetries. -/
theorem IsIPTMap.adjoint (h : IsIPTMap T) : IsIPTMap (traceAdjointMap T) := by
  have hi : T.comp (transposeLinearMapComplex α) = T := LinearMap.ext h.input
  have ho : (transposeLinearMapComplex β).comp T = T := LinearMap.ext h.output
  have ha := congrArg traceAdjointMap hi
  have hb := congrArg traceAdjointMap ho
  rw [traceAdjointMap_comp, traceAdjointMap_transposeLinearMapComplex] at ha hb
  exact ⟨h.cp.traceAdjointMap, DFunLike.congr_fun hb, DFunLike.congr_fun ha⟩

/-- A real single Kraus operator commutes with transpose. -/
theorem singleKrausMap_transpose_of_real {A : Matrix β α ℂ} (h : Aᴴ = Aᵀ)
    (X : Matrix α α ℂ) : singleKrausMap A Xᵀ = (singleKrausMap A X)ᵀ := by
  rw [singleKrausMap_apply, singleKrausMap_apply, h, transpose_mul,
    transpose_transpose, transpose_mul, Matrix.mul_assoc]

/-- Real pre- and post-filters preserve both partial transposes. -/
theorem IsIPTMap.filter [Fintype γ] {δ : Type*} [Fintype δ] (h : IsIPTMap T)
    {A : Matrix γ β ℂ} {B : Matrix α δ ℂ} (hA : Aᴴ = Aᵀ) (hB : Bᴴ = Bᵀ) :
    IsIPTMap ((singleKrausMap A).comp (T.comp (singleKrausMap B))) := by
  refine ⟨(singleKrausMap_isCPMap A).comp (h.cp.comp (singleKrausMap_isCPMap B)), ?_, ?_⟩
  · intro X
    simp only [LinearMap.comp_apply, singleKrausMap_transpose_of_real hB, h.input]
  · intro X
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← singleKrausMap_transpose_of_real hA,
      h.output]

/-- Replacement by a symmetric positive matrix has both symmetries. -/
theorem isIPTMap_tracePrepareMap [DecidableEq α] [DecidableEq β]
    {ρ : Matrix β β ℂ} (hρ : ρ.PosSemidef) (hs : ρᵀ = ρ) :
    IsIPTMap (tracePrepareMap (α := α) ρ) :=
  ⟨tracePrepareMap_isCPMap ρ hρ, fun X => by rw [tracePrepareMap_apply, tracePrepareMap_apply,
    trace_transpose], fun X => by rw [tracePrepareMap_apply, transpose_smul, hs]⟩

open ChoiRectangular

/-- Test both partial transposes using ordinary transpose and the output
partial transpose on the Choi matrix. -/
theorem isIPTMap_of_choiMatrix {a b : ℕ} {H : Matrix (Fin b × Fin a) (Fin b × Fin a) ℂ}
    (h : H.PosSemidef) (ho : OutputSymmetric H) (ht : Hᵀ = H) :
    IsIPTMap (mapOfChoiMatrix H) := by
  refine ⟨(isCPMap_iff_choiMatrix_posSemidef _).mpr (by
    rw [choiMatrix_mapOfChoiMatrix]; exact h), ?_, ho.transpose_mapOfChoiMatrix⟩
  intro X
  ext i j
  rw [mapOfChoiMatrix_apply, mapOfChoiMatrix_apply, Finset.sum_comm]
  refine congrArg ((a : ℂ) * ·) (Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_)
  have he : H (i, l) (j, k) = H (j, k) (i, l) := congrFun (congrFun ht (j, k)) (i, l)
  rw [he, ho j i k l, transpose_apply]

end Matrix
