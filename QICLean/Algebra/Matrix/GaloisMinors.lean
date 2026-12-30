/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fintype

/-!
# All maximal minors by a transitive action on selections

Adapted from the indicated modules of OpenAI, `openai/math`,
`OAI.Analysis.Quantum.DimensionTen` at commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a` (Apache 2.0).
The choice of a basis in `IndependentMinor` and the automorphism
argument of `EvaluationMinors` are generalized to arbitrary full
row rank matrices. The symmetry can depend on the two selections.
-/

@[expose] public section

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] {m : ℕ}

/-- A surjective matrix contains a nonsingular square selection of columns. -/
theorem exists_nonsingular_columns
    (A : Matrix (Fin m) ι K) (hA : Function.Surjective A.mulVec) :
    ∃ a : Fin m → ι, Function.Injective a ∧ (A.submatrix id a).det ≠ 0 := by
  classical
  have hsp : Submodule.span K (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hA
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K A.col
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Fin m → K) := Module.Basis.mk hl (by rw [hs, hsp])
  have hc : Fintype.card κ = m := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hh : LinearIndependent K (A.submatrix id (a ∘ e)).col := hl.comp e e.injective
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hh))

/-- If all ordered selections of columns are conjugate under field
automorphisms, full row rank makes every such selection a basis. -/
theorem det_ne_zero_of_conjugate_columns (A : Matrix (Fin m) ι K)
    (hA : Function.Surjective A.mulVec)
    (hs : ∀ a b : Fin m → ι, Function.Injective a → Function.Injective b →
      ∃ σ : K ≃+* K, ∀ i j, σ (A i (a j)) = A i (b j))
    (b : Fin m → ι) (hb : Function.Injective b) : (A.submatrix id b).det ≠ 0 := by
  obtain ⟨a, ha, hd⟩ := exists_nonsingular_columns A hA
  obtain ⟨σ, hσ⟩ := hs a b ha hb
  have hm : σ.toRingHom.mapMatrix (A.submatrix id a) = A.submatrix id b :=
    Matrix.ext hσ
  rw [← hm, ← RingHom.map_det]
  exact (map_ne_zero _).mpr hd

/-- A full permutation action on columns suffices in every size. -/
theorem det_ne_zero_of_symmetric_columns (A : Matrix (Fin m) ι K)
    (hA : Function.Surjective A.mulVec)
    (hs : ∀ π : Equiv.Perm ι, ∃ σ : K ≃+* K, ∀ i j, σ (A i j) = A i (π j))
    (b : Fin m → ι) (hb : Function.Injective b) : (A.submatrix id b).det ≠ 0 := by
  refine det_ne_zero_of_conjugate_columns A hA ?_ b hb
  intro u v hu hv
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair u v hu hv
  obtain ⟨σ, hσ⟩ := hs π
  exact ⟨σ, fun i j => (hσ i (u j)).trans (congrArg (A i) (hπ j))⟩

/-- An embedding into another field preserves every nonvanishing minor. -/
theorem linearIndependent_of_map_det {L : Type*} [Field L] (φ : K →+* L)
    {A : Matrix (Fin m) (Fin m) K} (h : A.det ≠ 0) {x : Fin m → Fin m → L}
    (he : ∀ i j, φ (A i j) = x j i) : LinearIndependent L x := by
  have hc : (φ.mapMatrix A).col = x := funext fun j => funext fun i => he i j
  rw [← hc, linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det,
    ← RingHom.map_det, isUnit_iff_ne_zero]
  exact (map_ne_zero _).mpr h

end Matrix
