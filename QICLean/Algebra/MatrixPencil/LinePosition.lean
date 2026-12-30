/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.LineSpan
public import QICLean.Algebra.MatrixPencil.LineKernel
public import QICLean.Algebra.Matrix.FixedColumns
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FinCases

/-!
# Nineteen singular inputs with full spark quadratic lifts

The sixteen algebraic inputs are freely permutable. Three rational
points on the remaining projective line complete the configuration.
The three new inputs deliberately have the same null vector.
-/

@[expose] public section

open Matrix

namespace MatrixPencil.Line

variable {K L : Type*} [Field K] [Field L]

/-- Two coordinate axes and their sum on the line of singular inputs. -/
def linePoint (i : Fin 3) : Fin 4 → K :=
  ![![1, 0, 1] i, ![0, 1, 1] i, 0, 0]

/-- Every field embedding respects the rational points on the line. -/
theorem map_linePoint (φ : K →+* L) (i : Fin 3) (j : Fin 4) :
    φ (linePoint i j) = linePoint i j := by
  fin_cases i <;> fin_cases j <;> simp [linePoint]

/-- The three quadratic lifts are independent in every characteristic. -/
theorem linePoint_quadratic_independent :
    LinearIndependent K (fun i => quadratic (linePoint (K := K) i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h (i : Fin 10) := congrFun hc i
  have h₂ : c 2 = 0 := by
    simpa [Fin.sum_univ_succ, quadratic, symmetricPairs, linePoint] using h 1
  have h₀ : c 0 = 0 := by
    simpa [Fin.sum_univ_succ, quadratic, symmetricPairs, linePoint, h₂] using h 0
  have h₁ : c 1 = 0 := by
    simpa [Fin.sum_univ_succ, quadratic, symmetricPairs, linePoint, h₂] using h 4
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

open Polynomial.IntHorner

/-- Combining the algebraic and rational contributions requires only a
single full-rank test over the algebraic orbit. -/
theorem fullSpark_mixed (φ : K →+* L) [CharZero K] {t : Fin 16 → K}
    (ht : Function.Injective t)
    (he : ∀ i, (leading : K) * t i ^ 16 = value (t i) lowerTerms)
    (hs : ∀ π : Equiv.Perm (Fin 16), ∃ σ : K ≃+* K, ∀ i, σ (t i) = t (π i)) :
    FullSpark (quadratic ∘ Sum.elim (fun i => inputPoint (φ (t i))) linePoint) := by
  have hline : FullSpark (fun i => quadratic (linePoint (K := K) i)) :=
    fun _ _ a ha => linePoint_quadratic_independent.comp a ha
  have h := fullSpark_sum_of_symmetric_columns _ (inputQuadratic_surjective ht he) hline
    (by
      intro π
      obtain ⟨σ, hσ⟩ := hs π
      refine ⟨σ, ?_, ?_⟩
      · intro i j
        have hmap (i : Fin 4) : σ (inputPoint (t j) i) = inputPoint (t (π j)) i :=
          (map_inputPoint σ.toRingHom _ _).trans
            (congrArg (fun s => inputPoint s i) (hσ j))
        simp only [of_apply, quadratic, map_mul, hmap]
      · intro i j
        change σ.toRingHom _ = _
        rw [quadratic, map_mul, map_linePoint, map_linePoint])
  refine h.map (by simp) φ ?_
  rintro (i | i) j
  · simp [quadratic, map_inputPoint]
  · simp [quadratic, map_linePoint]

/-- Nineteen singular directions in quadratic general position. -/
theorem exists_singular_directions [CharZero L] [IsAlgClosed L] :
    ∃ x : Fin 19 → Fin 4 → L, FullSpark (quadratic ∘ x) ∧
      ∀ i, ∃ y, y ≠ 0 ∧ pencil (x i) *ᵥ y = 0 := by
  obtain ⟨F, _, _, t, ht, he, hs⟩ := exists_symmetric_parameters
  let φ : F →+* L := (IsAlgClosed.lift (R := ℚ) : F →ₐ[ℚ] L).toRingHom
  have hy : FullSpark (fun i => kernelPoint (φ (t i))) := by
    refine fullSpark_of_symmetric_columns φ (by simp) _ (kernel_surjective ht) ?_
      (fun i j => map_kernelPoint φ (t j) i)
    intro π
    obtain ⟨σ, hσ⟩ := hs π
    exact ⟨σ, fun i j => (map_kernelPoint σ.toRingHom _ _).trans
      (congrArg (fun s => kernelPoint s i) (hσ j))⟩
  let e : Fin 19 ≃ Fin 16 ⊕ Fin 3 := (@finSumFinEquiv 16 3).symm
  let x : Fin 16 ⊕ Fin 3 → Fin 4 → L :=
    Sum.elim (fun i => inputPoint (φ (t i))) linePoint
  refine ⟨x ∘ e, (fullSpark_mixed φ ht he hs).reindex e.injective, fun i => ?_⟩
  rw [Function.comp_apply]
  cases e i with
  | inl j =>
    refine ⟨_, hy.ne_zero (by decide) j, pencil_mulVec_kernelPoint ?_⟩
    simpa only [map_mul, map_intCast, map_pow, map_value] using congrArg φ (he j)
  | inr j =>
    exact ⟨Pi.single 3 1, by simp, pencil_line_mulVec _ _⟩

end MatrixPencil.Line
