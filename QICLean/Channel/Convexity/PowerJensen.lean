/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import QICLean.Channel.Basic
public import QICLean.Channel.Convexity.OperatorConvexJensen
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Channel.Convexity.OperatorMonotoneJensen
import QICLean.Channel.Convexity.OperatorPerspective

/-!
# Operator Jensen inequalities for powers, the logarithm and `x log x`

The special cases of the operator Jensen inequalities for positive maps between
matrix algebras `M_m → M_n` that Wolf lists in Corollaries 5.1 and 5.2. Each is the
general theorem for operator-monotone or operator-convex functions
(`Matrix.IsOperatorMonotoneOn.jensen_subunital`,
`Matrix.IsOperatorConvexOn.jensen_subunital`, `Matrix.IsOperatorConvexOn.jensen_unital`)
applied to one function.

## Main results

* `posMap_rpow_concave_jensen`: `T(A ^ p) ≤ (T A) ^ p` for `p ∈ [0, 1]`.
* `posMap_rpow_convex_jensen`: `(T A) ^ p ≤ T(A ^ p)` for `p ∈ [1, 2]`.
* `posMap_log_concave_jensen`: `T(log A) ≤ log (T A)` for unital `T` and `A > 0`.
* `IsPositiveMap.entropic_jensen_subunital`, `IsPositiveMap.entropic_jensen`:
  `T ρ * log (T ρ) ≤ T (ρ * log ρ)`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorems 5.11 and 5.13,
  Corollaries 5.1 and 5.2][Wolf2012QChannels]
* [F. Hansen, G. K. Pedersen, *Jensen's operator inequality*, 2003]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- **Operator Jensen for concave `rpow`** (Wolf Theorem 5.13 and Corollary 5.2, `p ∈ [0, 1]`):
`T(A ^ p) ≤ (T A) ^ p` for a positive subunital map `T` and `A ≥ 0`. -/
theorem posMap_rpow_concave_jensen (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {A : Matrix m m ℂ} (hA : 0 ≤ A) :
    T (A ^ p) ≤ (T A) ^ p := by
  have hA' := Matrix.nonneg_iff_posSemidef.mp hA
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real (hT A hA').nonneg]
  exact (isOperatorMonotoneOn_rpow hp).jensen_subunital (Real.rpow_nonneg le_rfl p) hT hSub hA'

/-- **Operator Jensen for convex `rpow`** (Wolf Theorem 5.11 and Corollary 5.2, `p ∈ [1, 2]`):
`(T A) ^ p ≤ T(A ^ p)` for a positive subunital map `T` and `A ≥ 0`. -/
theorem posMap_rpow_convex_jensen (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) {A : Matrix m m ℂ} (hA : 0 ≤ A) :
    (T A) ^ p ≤ T (A ^ p) := by
  have hA' := Matrix.nonneg_iff_posSemidef.mp hA
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real (hT A hA').nonneg]
  exact (isOperatorConvexOn_rpow hp).jensen_subunital Set.self_mem_Ici
    (Real.zero_rpow (by linarith [hp.1])).le hT hSub hA'.isHermitian
    fun _ hx ↦ spectrum_nonneg_of_nonneg hA hx

/-- `x ↦ -log x` is operator convex on `(0, ∞)`. -/
theorem Matrix.isOperatorConvexOn_neg_log :
    IsOperatorConvexOn (Set.Ioi (0 : ℝ)) (fun x ↦ -Real.log x) := by
  intro d A B hA hB hspA hspB t ht
  have hpos {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
      (hsp : spectrum ℝ M ⊆ Set.Ioi 0) : IsStrictlyPositive M :=
    (hM.posDef_iff_eigenvalues_pos.mpr fun i ↦
      hsp (hM.eigenvalues_mem_spectrum_real i)).isStrictlyPositive
  have h := (CFC.concaveOn_log (A := Matrix (Fin d) (Fin d) ℂ)).2 (hpos hA hspA) (hpos hB hspB)
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [cfc_neg, smul_neg, ← neg_add]
  exact neg_le_neg h

/-- **Operator Jensen for concave `log`** (Wolf Corollary 5.2(3), corrected):
`T(log A) ≤ log(T A)` for a positive **unital** map `T` and positive-definite `A`.

**Corrected (false-source, unital logarithm inequality):** Wolf Corollary 5.2(3)
states the result for a positive subunital map. That hypothesis is insufficient: in
dimension one, `T(x) = c * x` with `0 < c < 1` and `A = 1` would give
`0 = T(log A) ≤ log(T A) = log c`, which is false. See
`docs/paper-gaps/wolf_ch5_operator_jensen_lieb.tex`. -/
theorem posMap_log_concave_jensen (hT : IsPositiveMap T) (hUnit : T 1 = 1)
    {A : Matrix m m ℂ} (hA : A.PosDef) :
    T (CFC.log A) ≤ CFC.log (T A) := by
  have h := isOperatorConvexOn_neg_log.jensen_unital hT hUnit hA.isHermitian fun _ hx ↦ by
    obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hA.eigenvalues_pos i
  simpa only [CFC.log, cfc_neg, map_neg, neg_le_neg_iff] using h

private theorem mul_log_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * CFC.log A = cfc (fun x : ℝ ↦ x * Real.log x) A := by
  rw [hA.cfc_eq, CFC.log, hA.cfc_eq, hA.self_mul_cfc]

/-- **Entropic operator Jensen inequality** for a positive subunital map between matrix
algebras and an arbitrary `A ≥ 0`. This strengthens Wolf's Equation (5.33) from unital to
subunital maps, since `x log x` vanishes at zero. -/
theorem IsPositiveMap.entropic_jensen_subunital (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    T A * CFC.log (T A) ≤ T (A * CFC.log A) := by
  rw [mul_log_eq_cfc hA.isHermitian, mul_log_eq_cfc (hT A hA).isHermitian]
  exact isOperatorConvexOn_mul_log.jensen_subunital Set.self_mem_Ici (by simp) hT hSub
    hA.isHermitian fun _ hx ↦ spectrum_nonneg_of_nonneg hA.nonneg hx

/-- **Wolf, Corollary 5.1 (entropic operator inequality), Equation (5.33).**
For a positive unital map `T : M_d → M_d'` and every positive semidefinite `ρ`,
`T ρ * log (T ρ) ≤ T (ρ * log ρ)`, with `0 log 0 = 0`.

Source: `Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 699--705. -/
theorem IsPositiveMap.entropic_jensen (hT : IsPositiveMap T) (hUnit : T 1 = 1)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    T ρ * CFC.log (T ρ) ≤ T (ρ * CFC.log ρ) :=
  hT.entropic_jensen_subunital hUnit.le hρ
