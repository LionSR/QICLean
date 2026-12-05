/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.SubmatrixTraceNorm
import QICLean.Algebra.Kronecker.TensorMap

/-!
# Sharp separation between density and arbitrary inputs

The qubit coordinate selector takes the upper off-diagonal entry. Its
amplification extracts the corresponding reference block. It has norm one
on arbitrary inputs but only one half on normalized positive inputs, for
every nonempty finite reference. Both bounds are attained by product inputs.
This gives a concrete counterexample to removing the adjoint-preserving
hypothesis in the density-input reduction.
-/

open scoped Matrix ComplexOrder

noncomputable section

namespace Matrix

/-- The linear functional selecting an entry, regarded as a map to a
one-dimensional matrix algebra. -/
def entrySelector {a : Type*} (i j : a) :
    Matrix a a ℂ →ₗ[ℂ] Matrix Unit Unit ℂ where
  toFun X := fun _ _ ↦ X i j
  map_add' X Y := by ext; rfl
  map_smul' c X := by ext; rfl

@[simp]
theorem entrySelector_apply {a : Type*} (i j : a) (X : Matrix a a ℂ) (u v : Unit) :
    entrySelector i j X u v = X i j := rfl

variable {a r : Type*}

/-- Amplifying a coordinate selector just restricts the two system
coordinates; the reference coordinates are unchanged. -/
theorem tensorMapId_entrySelector (i j : a) (X : Matrix (a × r) (a × r) ℂ) :
    tensorMapId (entrySelector i j) X =
      X.submatrix (fun u : Unit × r ↦ (i, u.2)) (fun v : Unit × r ↦ (j, v.2)) := by
  ext ⟨u₀, u⟩ ⟨v₀, v⟩
  rfl

/-- A coordinate selector is a trace-norm contraction at every reference size. -/
theorem rectangularTraceNorm_tensorMapId_entrySelector_le
    [Fintype a] [Fintype r] [DecidableEq a] [DecidableEq r]
    (i j : a) (X : Matrix (a × r) (a × r) ℂ) :
    rectangularTraceNorm (tensorMapId (entrySelector i j) X) ≤ rectangularTraceNorm X := by
  rw [tensorMapId_entrySelector]
  refine rectangularTraceNorm_submatrix_le_of_injective _ _ _ ?_ ?_ <;>
    intro ⟨x₀, x⟩ ⟨y₀, y⟩ h <;>
    exact Prod.ext (Subsingleton.elim x₀ y₀) (congrArg (@Prod.snd a r) h)

/-- Distinct system blocks of a positive matrix have nuclear norm at most half
the total trace. No trace normalization or rank assumption is needed. -/
theorem rectangularTraceNorm_tensorMapId_entrySelector_le_half_trace
    [Fintype a] [Fintype r] [DecidableEq r]
    {i j : a} (hij : i ≠ j) {P : Matrix (a × r) (a × r) ℂ} (hP : P.PosSemidef) :
    rectangularTraceNorm (tensorMapId (entrySelector i j) P) ≤ P.trace.re / 2 := by
  classical
  rw [tensorMapId_entrySelector]
  refine (rectangularTraceNorm_submatrix_le_half_trace_sum hP _ _).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Complex.re_sum,
    Fintype.sum_prod_type, Fintype.sum_unique]
  let t (k : a) := ∑ x : r, (P (k, x) (k, x)).re
  change t i + t j ≤ ∑ k, t k
  rw [← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ ↦
    Finset.sum_nonneg fun x _ ↦ (Complex.nonneg_iff.mp (hP.diag_nonneg (i := (k, x)))).1)

/-- The arbitrary-input bound is attained on a matrix unit with any fixed
reference coordinate. -/
theorem exists_entrySelector_unit_traceNorm_attainment
    [Fintype a] [Fintype r] [DecidableEq a] [DecidableEq r] [Nonempty r] (i j : a) :
    ∃ X : Matrix (a × r) (a × r) ℂ, rectangularTraceNorm X = 1 ∧
      rectangularTraceNorm (tensorMapId (entrySelector i j) X) = 1 := by
  let x : r := Classical.choice inferInstance
  let X := single (i, x) (j, x) (1 : ℂ)
  have heq : tensorMapId (entrySelector i j) X = single ((), x) ((), x) 1 := by
    rw [tensorMapId_entrySelector]
    ext ⟨u₀, u⟩ ⟨v₀, v⟩
    cases u₀
    cases v₀
    simp [X, Matrix.single_apply]
  refine ⟨X, rectangularTraceNorm_single_one_eq_one _ _, ?_⟩
  rw [heq, rectangularTraceNorm_single_one_eq_one]

/-- A qubit in an equal superposition tensored with a reference basis state
attains the density-input bound at every nonempty finite reference. -/
theorem exists_qubit_entrySelector_density_attainment
    [Fintype r] [DecidableEq r] [Nonempty r] :
    ∃ P : Matrix (Fin 2 × r) (Fin 2 × r) ℂ, P.PosSemidef ∧ P.trace = 1 ∧
      rectangularTraceNorm (tensorMapId (entrySelector (0 : Fin 2) 1) P) = 1 / 2 := by
  let x : r := Classical.choice inferInstance
  let z : Fin 2 × r → ℂ := fun u ↦ if u.2 = x then 1 else 0
  let P := (1 / 2 : ℝ) • vecMulVec z (star z)
  have hp : P.PosSemidef := (posSemidef_vecMulVec_self_star z).smul (by norm_num)
  have htrace : P.trace = 1 := by
    simp [P, z, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
      Matrix.smul_apply, Complex.real_smul, apply_ite]
  have heq : tensorMapId (entrySelector (0 : Fin 2) 1) P =
      (1 / 2 : ℂ) • single ((), x) ((), x) 1 := by
    rw [tensorMapId_entrySelector]
    ext ⟨u₀, u⟩ ⟨v₀, v⟩
    cases u₀
    cases v₀
    by_cases hu : u = x <;> by_cases hv : v = x <;>
      simp [P, z, hu, hv, Matrix.single_apply, Matrix.vecMulVec_apply, Complex.real_smul] <;> aesop
  refine ⟨P, hp, htrace, ?_⟩
  rw [heq, rectangularTraceNorm_smul, rectangularTraceNorm_single_one_eq_one, mul_one]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

/-- The least homogeneous all-input bound for an amplified coordinate
selector is one, with arbitrary nonempty finite system and reference spaces
containing the selected coordinates. -/
theorem tensorMapId_entrySelector_bound_iff
    [Fintype a] [Fintype r] [DecidableEq a] [DecidableEq r] [Nonempty r]
    (i j : a) (c : ℝ) :
    (∀ X : Matrix (a × r) (a × r) ℂ,
      rectangularTraceNorm (tensorMapId (entrySelector i j) X) ≤
        c * rectangularTraceNorm X) ↔ 1 ≤ c := by
  constructor
  · intro h
    obtain ⟨X, hX, hTX⟩ := exists_entrySelector_unit_traceNorm_attainment (r := r) i j
    simpa only [hX, hTX, mul_one] using h X
  · intro hc X
    exact (rectangularTraceNorm_tensorMapId_entrySelector_le i j X).trans
      (le_mul_of_one_le_left (rectangularTraceNorm_nonneg X) hc)

/-- The least density-input bound for the same qubit selector is one half,
even with a nonempty finite reference of any size. -/
theorem tensorMapId_qubit_entrySelector_density_bound_iff
    [Fintype r] [DecidableEq r] [Nonempty r] (c : ℝ) :
    (∀ P : Matrix (Fin 2 × r) (Fin 2 × r) ℂ, P.PosSemidef → P.trace = 1 →
      rectangularTraceNorm (tensorMapId (entrySelector (0 : Fin 2) 1) P) ≤ c) ↔
      1 / 2 ≤ c := by
  constructor
  · intro h
    obtain ⟨P, hp, ht, hval⟩ := exists_qubit_entrySelector_density_attainment (r := r)
    simpa only [hval] using h P hp ht
  · intro hc P hp ht
    have h := rectangularTraceNorm_tensorMapId_entrySelector_le_half_trace
      (i := (0 : Fin 2)) (j := 1) (by decide) hp
    rw [ht, Complex.one_re] at h
    exact h.trans hc

/-- The qubit selector does not commute with the adjoint: the adjoint
of an upper off-diagonal matrix unit has zero upper off-diagonal entry. -/
theorem qubit_entrySelector_not_adjoint_preserving :
    ¬ ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      entrySelector (0 : Fin 2) 1 Xᴴ = (entrySelector (0 : Fin 2) 1 X)ᴴ := by
  intro h
  have h' := congrFun (congrFun (h (single 0 1 1)) ()) ()
  norm_num [Matrix.single_apply, Matrix.conjTranspose_apply] at h'

end Matrix
