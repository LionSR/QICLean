/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SupportedGroundCutoff
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Joint eigenvalues from disjoint supports

It suffices to localize a witness to an eigenvalue. The operators
themselves may have arbitrary supports. Their witnesses commute, so
the product can start with any chosen factor.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D S : Finset V} {A B P U : Matrix (Config X) (Config X) ℂ} {z : ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A supported matrix of nonzero trace whose columns are eigenvectors
or zero. The operator need not be Hermitian. -/
def HasLocalEigenvalue (S : Finset V) (A : Op) (z : ℂ) : Prop :=
  ∃ P ∈ supportedOperators X S, trace P ≠ 0 ∧ A * P = z • P

namespace HasLocalEigenvalue

theorem smul (h : HasLocalEigenvalue S A z) (t : ℂ) :
    HasLocalEigenvalue S (t • A) (t * z) := by
  obtain ⟨P, hp, ht, he⟩ := h
  exact ⟨P, hp, ht, by rw [smul_mul_assoc, he, smul_smul]⟩

theorem neg (h : HasLocalEigenvalue S A z) :
    HasLocalEigenvalue S (-A) (-z) := by
  simpa using h.smul (-1)

theorem le_norm (h : HasLocalEigenvalue S A z) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨P, _, ht, he⟩ := h
  have hn : P ≠ 0 := fun he' ↦ ht (by rw [he', trace_zero])
  exact le_of_mul_le_mul_right (by rw [← norm_smul, ← he]; exact norm_mul_le _ _)
    (norm_pos_iff.mpr hn)

variable [∀ v, Nonempty (X v)]

theorem zero (S : Finset V) : HasLocalEigenvalue (X := X) S 0 0 :=
  ⟨1, one_mem _, by rw [trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero, by simp⟩

variable {ι : Type*} {T : ι → Finset V} {F : ι → Matrix (Config X) (Config X) ℂ}
  {I : Finset ι} {a : ι → ℂ}

/-- Simultaneous eigenvalues, on arbitrarily many disjoint regions. -/
theorem joint (h : ∀ i ∈ I, HasLocalEigenvalue (T i) (F i) (a i))
    (hd : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)) :
    ∃ P ∈ supportedOperators X (I.biUnion T), trace P ≠ 0 ∧
      ∀ i ∈ I, F i * P = a i • P := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, by rw [trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
      by simp⟩
  | @insert i I hi ih =>
    obtain ⟨P, hp, ht, he⟩ := h i (mem_insert_self _ _)
    have hs : (↑I : Set ι) ⊆ ↑(insert i I) := coe_subset.mpr (subset_insert _ _)
    obtain ⟨Q, hq, ht', he'⟩ := ih (fun j hj ↦ h j (hs hj)) (hd.mono hs)
    have hdis : Disjoint (T i) (I.biUnion T) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj ↦ hd (mem_insert_self _ _)
        (hs hj) (fun hij ↦ hi (hij ▸ hj))
    have hc := (commute_of_mem_supportedOperators_of_disjoint hp hq hdis).eq
    refine ⟨P * Q, ?_, trace_mul_ne_zero_of_disjoint hdis hp hq ht ht', ?_⟩
    · rw [biUnion_insert]
      exact mul_mem (supportedOperators_mono subset_union_left hp)
        (supportedOperators_mono subset_union_right hq)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj'
    · rw [← mul_assoc, he, smul_mul_assoc]
    rw [hc, ← mul_assoc, he' j hj', smul_mul_assoc]

theorem sum (h : ∀ i ∈ I, HasLocalEigenvalue (T i) (F i) (a i))
    (hd : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)) :
    HasLocalEigenvalue (I.biUnion T) (∑ i ∈ I, F i) (∑ i ∈ I, a i) := by
  obtain ⟨P, hp, ht, he⟩ := joint h hd
  refine ⟨P, hp, ht, ?_⟩
  rw [Finset.sum_mul, Finset.sum_smul]
  exact sum_congr rfl he

/-- If the phases of local norming eigenvalues agree the triangle
inequality is an identity, without commutativity of the operators. -/
theorem norm_sum_eq {u : ℂ} (hu : ‖u‖ = 1)
    (h : ∀ i ∈ I, HasLocalEigenvalue (T i) (F i) (u * ‖F i‖))
    (hd : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)) :
    ‖∑ i ∈ I, F i‖ = ∑ i ∈ I, ‖F i‖ := by
  refine (norm_sum_le _ _).antisymm ?_
  have ht := (sum h hd).le_norm
  rwa [← Finset.mul_sum, ← Complex.ofReal_sum, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)] at ht

end HasLocalEigenvalue

end ManyBody
