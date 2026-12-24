/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.Classes
import QICLean.Analysis.Order.WeylMonotonicity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Continuous spectral projections along a path of Hermitian matrices

Let `H(s)` be a continuous family of Hermitian matrices and let two consecutive ordered
eigenvalues stay at distance at least `δ > 0`. Then the spectral projections onto the energies below
the gap depend continuously on `s`: they are the values of one continuous function at the matrices
`H(s) - m(s)`, where `m(s)` is the middle of the gap, and the ordered eigenvalues are continuous.
In this form an isolated spectral patch extends along the path as long as the gap stays open.

## Main results

* `Matrix.cfc_mulVec_of_mulVec_eq_smul` — the functional calculus on an eigenvector.
* `Matrix.IsHermitian.exists_eigenvalues₀_eq_of_mulVec_eq_smul`,
  `Matrix.IsHermitian.exists_mulVec_eq_eigenvalues₀_smul` — the ordered eigenvalues are exactly the
  eigenvalues.
* `Matrix.IsHermitian.continuousOn_eigenvalues₀` — the ordered eigenvalues along a path.
* `Matrix.exists_continuousOn_spectralProjection_of_gap` — the continuous spectral projections.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:theorem`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On an eigenvector with eigenvalue `x`, the functional calculus `f(A)` acts as `f x`. -/
theorem cfc_mulVec_of_mulVec_eq_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    {x : ℝ} {v : n → ℂ} (hv : A *ᵥ v = (x : ℂ) • v) : cfc f A *ᵥ v = (f x : ℂ) • v := by
  have hfin : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ A) := fun g ↦
    (finite_real_spectrum (A := A)).continuousOn g
  have h1 : cfc f A = cfc (fun t ↦ (f t - f x) / (t - x)) A * cfc (fun t ↦ t - x) A +
      cfc (fun _ ↦ f x) A := by
    rw [← cfc_mul _ _ A (hfin _) (hfin _), ← cfc_add (a := A) _ _ (hfin _) (hfin _)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t = x
    · simp [ht]
    · simp [div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
  have hconst (a : ℝ) : cfc (fun _ ↦ a) A = (a : ℂ) • (1 : Matrix n n ℂ) := by
    rw [cfc_const a A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have h2 : cfc (fun t ↦ t - x) A *ᵥ v = 0 := by
    rw [cfc_sub (a := A) _ _ (hfin _) (hfin _), cfc_id' ℝ A (ha := hA.isSelfAdjoint), hconst,
      sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self]
  rw [h1, add_mulVec, ← mulVec_mulVec, h2, mulVec_zero, zero_add, hconst, smul_mulVec, one_mulVec]

/-- Every eigenvalue of a Hermitian matrix is one of its ordered eigenvalues. -/
theorem IsHermitian.exists_eigenvalues₀_eq_of_mulVec_eq_smul {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {x : ℝ} {v : n → ℂ} (hv0 : v ≠ 0) (hv : A *ᵥ v = (x : ℂ) • v) :
    ∃ i, hA.eigenvalues₀ i = x := by
  by_contra! h
  have h1 := cfc_mulVec_of_mulVec_eq_smul hA (fun t ↦ if t = x then 1 else 0) hv
  have h2 : cfc (fun t : ℝ ↦ if t = x then (1 : ℝ) else 0) A = 0 := by
    rw [cfc_congr (g := fun _ ↦ 0) fun t ht ↦ ?_]
    · exact cfc_zero ℝ A
    · rw [hA.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨j, rfl⟩ := ht
      simp [show hA.eigenvalues j ≠ x from h _]
  rw [h2, zero_mulVec] at h1
  exact hv0 (by simpa using h1.symm)

/-- Every ordered eigenvalue of a Hermitian matrix has an eigenvector. -/
theorem IsHermitian.exists_mulVec_eq_eigenvalues₀_smul {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = (hA.eigenvalues₀ i : ℂ) • v := by
  set j := Fintype.equivOfCardEq (Fintype.card_fin _) i with hj
  refine ⟨hA.eigenvectorBasis j, fun h ↦ hA.eigenvectorBasis.orthonormal.ne_zero j
    (WithLp.ofLp_injective 2 h), ?_⟩
  rw [hA.mulVec_eigenvectorBasis, Complex.coe_smul, IsHermitian.eigenvalues, hj,
    Equiv.symm_apply_apply]

omit [DecidableEq n] in
/-- Two matrices that agree on the eigenvectors of a Hermitian matrix are equal. -/
theorem IsHermitian.ext_of_mulVec_eigenvector {A M N : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ (x : ℝ) (v : n → ℂ), v ≠ 0 → A *ᵥ v = (x : ℂ) • v → M *ᵥ v = N *ᵥ v) : M = N := by
  classical
  refine (toEuclideanLin (𝕜 := ℂ) (m := n) (n := n)).injective
    (hA.eigenvectorBasis.toBasis.ext fun j ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis, toLpLin_apply, toLpLin_apply]
  refine congrArg _ (h (hA.eigenvalues j) _ (fun h0 ↦
    hA.eigenvectorBasis.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h0)) ?_)
  rw [hA.mulVec_eigenvectorBasis, Complex.coe_smul]

variable {Y : Type*} [TopologicalSpace Y] {H : Y → Matrix n n ℂ} {I : Set Y}

/-- The ordered eigenvalues are continuous along a continuous path of Hermitian matrices. -/
theorem IsHermitian.continuousOn_eigenvalues₀ (hH : ∀ s, (H s).IsHermitian)
    (hc : ContinuousOn H I) (i : Fin (Fintype.card n)) :
    ContinuousOn (fun s ↦ (hH s).eigenvalues₀ i) I := fun s hs ↦
  IsHermitian.eigenvalues₀_tendsto hH (hH s) (hc s hs) i

/-- **Continuous spectral projections.** Along a continuous path of Hermitian matrices whose
consecutive ordered eigenvalues `λ₁ ≤ λ₀` keep the distance `δ > 0`, the projections onto the span
of the eigenvectors with eigenvalue at most `λ₁` depend continuously on the parameter. This is the
extension of an isolated spectral patch used in Michalakis and Zwolak, arXiv:1109.1588,
Section `sec:theorem`. -/
theorem exists_continuousOn_spectralProjection_of_gap (hH : ∀ s, (H s).IsHermitian)
    (hc : ContinuousOn H I) {i₀ i₁ : Fin (Fintype.card n)} (hi : (i₁ : ℕ) = i₀ + 1) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ s ∈ I, (hH s).eigenvalues₀ i₁ + δ ≤ (hH s).eigenvalues₀ i₀) :
    ∃ P : Y → Matrix n n ℂ, ContinuousOn P I ∧ ∀ s ∈ I,
      IsStarProjection (P s) ∧ Commute (H s) (P s) ∧
      ∀ (x : ℝ) (v : n → ℂ), v ≠ 0 → H s *ᵥ v = (x : ℂ) • v →
        (x ≤ (hH s).eigenvalues₀ i₁ ∧ P s *ᵥ v = v) ∨
          ((hH s).eigenvalues₀ i₀ ≤ x ∧ P s *ᵥ v = 0) := by
  set m : Y → ℝ := fun s ↦ ((hH s).eigenvalues₀ i₁ + (hH s).eigenvalues₀ i₀) / 2 with hm
  set φ : ℝ → ℝ := fun t ↦ max 0 (min 1 (1 / 2 - t / δ)) with hφ
  have hφc : Continuous φ := by fun_prop
  have hmc : ContinuousOn m I := ((IsHermitian.continuousOn_eigenvalues₀ hH hc i₁).add
    (IsHermitian.continuousOn_eigenvalues₀ hH hc i₀)).div_const 2
  have hlow {t : ℝ} (ht : t ≤ -(δ / 2)) : φ t = 1 := by
    have h1 : t / δ ≤ -(1 / 2) := by rw [div_le_iff₀ hδ]; linarith
    simp only [hφ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hhigh {t : ℝ} (ht : δ / 2 ≤ t) : φ t = 0 := by
    have h1 : 1 / 2 ≤ t / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [hφ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hdich (s : Y) (hs : s ∈ I) (i : Fin (Fintype.card n)) :
      ((hH s).eigenvalues₀ i ≤ (hH s).eigenvalues₀ i₁ ∧ φ ((hH s).eigenvalues₀ i - m s) = 1) ∨
        ((hH s).eigenvalues₀ i₀ ≤ (hH s).eigenvalues₀ i ∧
          φ ((hH s).eigenvalues₀ i - m s) = 0) := by
    have hg := hgap s hs
    rcases le_or_gt i₁ i with h | h
    · have h1 := (hH s).eigenvalues₀_antitone h
      exact Or.inl ⟨h1, hlow (by simp only [hm]; linarith)⟩
    · have h1 := (hH s).eigenvalues₀_antitone (show i ≤ i₀ from by omega)
      exact Or.inr ⟨h1, hhigh (by simp only [hm]; linarith)⟩
  have hfin (s : Y) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ (H s)) :=
    (finite_real_spectrum (A := H s)).continuousOn g
  refine ⟨fun s ↦ cfc (fun t ↦ φ (t - m s)) (H s), ?_, fun s hs ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · have h1 (s : Y) : cfc (fun t ↦ φ (t - m s)) (H s) = cfc φ (H s - algebraMap ℝ _ (m s)) := by
      have h2 : H s - algebraMap ℝ _ (m s) = cfc (fun t ↦ t - m s) (H s) := by
        rw [cfc_sub (a := H s) _ _ (hfin s _) (hfin s _),
          cfc_id' ℝ (H s) (ha := (hH s).isSelfAdjoint), cfc_const _ _ (hH s).isSelfAdjoint]
      rw [h2]
      exact cfc_comp' φ (fun t ↦ t - m s) (H s) hφc.continuousOn (hfin s _) (hH s).isSelfAdjoint
    simp only [h1]
    refine ContinuousOn.cfc_of_mem_nhdsSet φ (s := Set.univ) Filter.univ_mem
      (hc.sub ((continuous_algebraMap ℝ (Matrix n n ℂ)).comp_continuousOn hmc))
      (fun s _ ↦ (hH s).isSelfAdjoint.sub (.algebraMap _ (.all _))) hφc.continuousOn
  · rw [IsIdempotentElem, ← cfc_mul _ _ (H s) (hfin s _) (hfin s _)]
    refine cfc_congr fun t ht ↦ ?_
    rw [(hH s).spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨j, rfl⟩ := ht
    rcases hdich s hs ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) with h | h
    · simp [IsHermitian.eigenvalues, h.2]
    · simp [IsHermitian.eigenvalues, h.2]
  · exact cfc_predicate _ _
  · exact (Commute.cfc_real (Commute.refl (H s)) _).symm
  · intro x v hv0 hv
    obtain ⟨i, rfl⟩ := (hH s).exists_eigenvalues₀_eq_of_mulVec_eq_smul hv0 hv
    rw [cfc_mulVec_of_mulVec_eq_smul (hH s) _ hv]
    exact (hdich s hs i).imp (fun h ↦ ⟨h.1, by simp [h.2]⟩) fun h ↦ ⟨h.1, by simp [h.2]⟩

end Matrix
