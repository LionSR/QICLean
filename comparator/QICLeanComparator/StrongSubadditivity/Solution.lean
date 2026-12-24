/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.StrongSubadditivity.StrongSubadditivityPosDef

/-!
# Strong subadditivity of the von Neumann entropy: proof

The definitions repeat those of the challenge. The bases are numbered, which changes no entropy, and
the statement becomes `strong_subadditivity_general`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace StrongSubadditivity

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The **von Neumann entropy** `S(ρ) = -∑ᵢ λᵢ log λᵢ` of a Hermitian matrix with eigenvalues `λᵢ`
(natural logarithm, `0 log 0 = 0`). For a density matrix it is `-tr (ρ log ρ)`. -/
noncomputable def entropy {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

/-- A **density matrix**: positive semidefinite with trace one. -/
def IsDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The reduced matrix `ρ_AB = tr_C ρ`. -/
def reduceAB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q ↦ ∑ c, ρ (p.1, p.2, c) (q.1, q.2, c)

/-- The reduced matrix `ρ_BC = tr_A ρ`. -/
def reduceBC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  Matrix.of fun p q ↦ ∑ a, ρ (a, p) (a, q)

/-- The reduced matrix `ρ_B = tr_{AC} ρ`. -/
def reduceB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b b' ↦ ∑ a, ∑ c, ρ (a, b, c) (a, b', c)

omit [Fintype A] [Fintype B] in
/-- The reduced matrix `ρ_AB` of a Hermitian matrix is Hermitian. -/
theorem reduceAB_isHermitian {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.IsHermitian) :
    (reduceAB ρ).IsHermitian := by
  ext p q
  simp only [reduceAB, conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun c _ ↦ hρ.apply _ _

omit [Fintype B] [Fintype C] in
/-- The reduced matrix `ρ_BC` of a Hermitian matrix is Hermitian. -/
theorem reduceBC_isHermitian {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.IsHermitian) :
    (reduceBC ρ).IsHermitian := by
  ext p q
  simp only [reduceBC, conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ hρ.apply _ _

omit [Fintype B] in
/-- The reduced matrix `ρ_B` of a Hermitian matrix is Hermitian. -/
theorem reduceB_isHermitian {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.IsHermitian) :
    (reduceB ρ).IsHermitian := by
  ext p q
  simp only [reduceB, conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ hρ.apply _ _

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

private theorem entropy_eq_of_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {ρ : Matrix n n ℂ} {σ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (h : σ = ρ.submatrix e e) : vonNeumannEntropy σ hσ = entropy hρ := by
  subst h
  exact vonNeumannEntropy_submatrix_equiv e ρ hρ

/-- **Strong subadditivity of the von Neumann entropy** (Lieb–Ruskai). Every density matrix `ρ` on
a finite-dimensional tripartite system satisfies `S(ρ) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`. -/
theorem entropy_add_entropy_le (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    entropy hρ.1.isHermitian + entropy (reduceB_isHermitian hρ.1.isHermitian) ≤
      entropy (reduceAB_isHermitian hρ.1.isHermitian) +
        entropy (reduceBC_isHermitian hρ.1.isHermitian) := by
  let eA := (Fintype.equivFin A).symm
  let eB := (Fintype.equivFin B).symm
  let eC := (Fintype.equivFin C).symm
  let e := eA.prodCongr (eB.prodCongr eC)
  have hσ : (ρ.submatrix e e).PosSemidef ∧ (ρ.submatrix e e).trace = 1 :=
    ⟨hρ.1.submatrix e, by rw [← hρ.2]; exact e.sum_comp fun x ↦ ρ x x⟩
  have hB : traceAC_ABC (ρ.submatrix e e) = (reduceB ρ).submatrix eB eB := by
    ext p q
    exact (eA.sum_comp fun a ↦ ∑ c, ρ (a, eB p, eC c) (a, eB q, eC c)).trans
      (Finset.sum_congr rfl fun a _ ↦ eC.sum_comp fun c ↦ ρ (a, eB p, c) (a, eB q, c))
  have hAB : traceC_ABC (ρ.submatrix e e) =
      (reduceAB ρ).submatrix (eA.prodCongr eB) (eA.prodCongr eB) := by
    ext p q
    exact eC.sum_comp fun c ↦ ρ (eA p.1, eB p.2, c) (eA q.1, eB q.2, c)
  have hBC : traceA_ABC (ρ.submatrix e e) =
      (reduceBC ρ).submatrix (eB.prodCongr eC) (eB.prodCongr eC) := by
    ext p q
    exact eA.sum_comp fun a ↦ ρ (a, eB p.1, eC p.2) (a, eB q.1, eC q.2)
  have h := strong_subadditivity_general (ρ.submatrix e e) hσ
  rwa [entropy_eq_of_submatrix e hρ.1.isHermitian _ rfl,
    entropy_eq_of_submatrix eB (reduceB_isHermitian hρ.1.isHermitian) _ hB,
    entropy_eq_of_submatrix (eA.prodCongr eB) (reduceAB_isHermitian hρ.1.isHermitian) _ hAB,
    entropy_eq_of_submatrix (eB.prodCongr eC) (reduceBC_isHermitian hρ.1.isHermitian) _ hBC] at h

end StrongSubadditivity
