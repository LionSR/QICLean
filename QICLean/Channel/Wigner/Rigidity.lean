/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Wigner.ProjectivePureState
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.Hermitian.EigenvalueTracePower
import QICLean.Channel.Wigner.PureStatePreserver
import QICLean.Spectral.Perturbation.ClusterNormPerturbation

/-!
# Wigner's theorem and Hermitian spectrum preservers

A map of the rays of `ℂ^d` that preserves transition probabilities is implemented by a unitary,
possibly after coordinatewise conjugation. Such a map extends to a complex-linear map of `M_d(ℂ)`:
a linear relation between pure states `P_p` also holds between their images, because the trace
pairing of the images is that of the `P_p`. The extension preserves pure states and their
orthogonality, and `QICLean.Channel.Wigner.PureStatePreserver` classifies such maps.

The conclusion is a disjunction, not an exclusive alternative. In dimension zero the domain is
empty; in dimension one it is a singleton and the two alternatives coincide. No uniqueness of the
implementing unitary is asserted.

## Main declarations

* `Projectivization.wigner_rigidity_fin`: Wigner's theorem on projective rays.
* `Projectivization.wolf_wigner_pureStateMatrix`: Wigner's theorem on pure-state matrices.
* `Projectivization.exists_unitary_conj_or_transpose_of_preserves_hermitian_spectrum`:
  classification of Hermitian spectrum preservers.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix ComplexOrder

namespace Projectivization

section Rigidity

variable {d : ℕ}

/-- A map of rays that preserves transition probabilities extends linearly to all matrices. -/
private theorem exists_linearMap_pureStateMatrix
    {f : ℙ ℂ (Fin d → ℂ) → ℙ ℂ (Fin d → ℂ)}
    (hf : ∀ p q, transitionProbability (f p) (f q) = transitionProbability p q) :
    ∃ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      ∀ p, T (pureStateMatrix p) = pureStateMatrix (f p) := by
  let φ := Finsupp.linearCombination ℂ (pureStateMatrix (d := d))
  let ψ := Finsupp.linearCombination ℂ fun p ↦ pureStateMatrix (f p)
  have hpair (c e : ℙ ℂ (Fin d → ℂ) →₀ ℂ) :
      (ψ c * ψ e).trace = (φ c * φ e).trace := by
    simp only [φ, ψ, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum,
      Matrix.trace_sum, smul_mul_smul_comm, Matrix.trace_smul,
      trace_pureStateMatrix_mul_pureStateMatrix, hf]
  have hstar (c : ℙ ℂ (Fin d → ℂ) →₀ ℂ) : ∃ e, ψ e = (ψ c)ᴴ := by
    refine ⟨c.mapRange star (star_zero _), ?_⟩
    simp only [ψ, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Matrix.conjTranspose_smul, (isOrthogonalProjection_pureStateMatrix _).1.eq]
  have hker (c) (hc : φ c = 0) : ψ c = 0 := by
    obtain ⟨e, he⟩ := hstar c
    rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff, ← he, hpair, hc, zero_mul,
      Matrix.trace_zero]
  have hφ : LinearMap.range φ = ⊤ := by
    rw [Finsupp.range_linearCombination, ← Submodule.ker_mkQ (Submodule.span ℂ _),
      LinearMap.ker_eq_top]
    exact linearMap_eq_of_eq_on_pureStateMatrix _ 0 fun p ↦
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨p, rfl⟩)
  obtain ⟨g, hg⟩ := φ.exists_rightInverse_of_surjective hφ
  refine ⟨ψ ∘ₗ g, fun p ↦ ?_⟩
  have h := hker (g (pureStateMatrix p) - Finsupp.single p 1) (by
    rw [map_sub, ← LinearMap.comp_apply, hg]
    simp [φ])
  simpa [ψ, sub_eq_zero] using h

/-- **Wigner's theorem on rays.** A map of the rays of `ℂ^d` that preserves transition
probabilities is the action of a unitary, possibly after coordinatewise conjugation. -/
theorem wigner_rigidity_fin
    {f : ℙ ℂ (Fin d → ℂ) → ℙ ℂ (Fin d → ℂ)}
    (hf : ∀ p q, transitionProbability (f p) (f q) =
      transitionProbability p q) :
    (∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∀ p, f p = unitaryAction U p) ∨
    (∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∀ p, f p = unitaryAction U (coordinateConjugation p)) := by
  obtain ⟨T, hT⟩ := exists_linearMap_pureStateMatrix hf
  obtain ⟨U, hU | hU⟩ := exists_unitary_conj_or_transpose_of_map_pureStateMatrix T
    (fun p ↦ ⟨f p, (hT p).symm⟩) fun p q hpq ↦ by
      rw [hT, hT]
      refine Matrix.PosSemidef.mul_eq_zero_of_trace_mul_eq_zero
        (isOrthogonalProjection_posSemidef (isOrthogonalProjection_pureStateMatrix _))
        (isOrthogonalProjection_posSemidef (isOrthogonalProjection_pureStateMatrix _)) ?_
      rw [trace_pureStateMatrix_mul_pureStateMatrix, hf,
        ← trace_pureStateMatrix_mul_pureStateMatrix, hpq, Matrix.trace_zero]
  · exact Or.inl ⟨U, fun p ↦ pureStateMatrix_injective (by
      rw [← hT, hU, pureStateMatrix_unitaryAction])⟩
  · exact Or.inr ⟨U, fun p ↦ pureStateMatrix_injective (by
      rw [← hT, hU, pureStateMatrix_unitaryAction, pureStateMatrix_coordinateConjugation])⟩

/-- Normalized pure-state matrices, represented intrinsically as the range of
the projective pure-state realization. -/
noncomputable def PureStateMatrix (d : ℕ) :=
  Set.range
    (pureStateMatrix : ℙ ℂ (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ)

/-- Projective rays are equivalent to normalized pure-state matrices in their
range realization. -/
noncomputable def pureStateMatrixEquiv :
    ℙ ℂ (Fin d → ℂ) ≃ PureStateMatrix d where
  toFun p := ⟨pureStateMatrix p, p, rfl⟩
  invFun P := Classical.choose P.property
  left_inv p := pureStateMatrix_injective (Classical.choose_spec (show
    (pureStateMatrix p) ∈ Set.range
      (pureStateMatrix : ℙ ℂ (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ) from
        ⟨p, rfl⟩))
  right_inv P := Subtype.ext (Classical.choose_spec P.property)

/-- The range equivalence sends a ray to its normalized pure-state matrix. -/
@[simp]
theorem pureStateMatrixEquiv_val (p : ℙ ℂ (Fin d → ℂ)) :
    (pureStateMatrixEquiv p).val = pureStateMatrix p := rfl

/-- The ray corresponding to a matrix in the range realizes that matrix. -/
@[simp]
theorem pureStateMatrix_pureStateMatrixEquiv_symm (P : PureStateMatrix d) :
    pureStateMatrix (pureStateMatrixEquiv.symm P) = P.val := by
  exact congrArg Subtype.val (pureStateMatrixEquiv.apply_symm_apply P)

/-- Wolf's matrix-facing Wigner theorem for normalized pure states.

The bijectivity hypothesis is retained exactly as in Wolf, Theorem 1.1, although
the adapted projective rigidity theorem proves the classification from
transition-probability preservation alone. -/
theorem wolf_wigner_pureStateMatrix
    (F : PureStateMatrix d → PureStateMatrix d)
    (_hbijective : Function.Bijective F)
    (htransition : ∀ P Q,
      Matrix.trace ((F P).val * (F Q).val) = Matrix.trace (P.val * Q.val)) :
    (∃ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ P,
      (F P).val = (U : Matrix (Fin d) (Fin d) ℂ) * P.val *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ∨
    (∃ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ P,
      (F P).val = (U : Matrix (Fin d) (Fin d) ℂ) * P.valᵀ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
  let e := pureStateMatrixEquiv (d := d)
  let f : ℙ ℂ (Fin d → ℂ) → ℙ ℂ (Fin d → ℂ) := fun p ↦ e.symm (F (e p))
  have hf : ∀ p q, transitionProbability (f p) (f q) =
      transitionProbability p q := by
    intro p q
    rw [← trace_pureStateMatrix_mul_pureStateMatrix,
      ← trace_pureStateMatrix_mul_pureStateMatrix]
    simpa [f, e] using htransition (e p) (e q)
  rcases wigner_rigidity_fin hf with ⟨U, hU⟩ | ⟨U, hU⟩
  · exact Or.inl ⟨U, fun P ↦ by
      let p := e.symm P
      calc
        (F P).val = pureStateMatrix (f p) := by simp [f, p, e]
        _ = pureStateMatrix (unitaryAction U p) := congrArg pureStateMatrix (hU p)
        _ = (U : Matrix (Fin d) (Fin d) ℂ) * pureStateMatrix p *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := pureStateMatrix_unitaryAction U p
        _ = (U : Matrix (Fin d) (Fin d) ℂ) * P.val *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp [p, e]⟩
  · exact Or.inr ⟨U, fun P ↦ by
      let p := e.symm P
      calc
        (F P).val = pureStateMatrix (f p) := by simp [f, p, e]
        _ = pureStateMatrix (unitaryAction U (coordinateConjugation p)) :=
          congrArg pureStateMatrix (hU p)
        _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            pureStateMatrix (coordinateConjugation p) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ :=
          pureStateMatrix_unitaryAction U (coordinateConjugation p)
        _ = (U : Matrix (Fin d) (Fin d) ℂ) * (pureStateMatrix p)ᵀ *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          rw [pureStateMatrix_coordinateConjugation]
        _ = (U : Matrix (Fin d) (Fin d) ℂ) * P.valᵀ *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp [p, e]⟩

end Rigidity

section SpectrumPreserver

/-!
## Classification of Hermitian spectrum preservers

A complex-linear map on square complex matrices that commutes with the adjoint and preserves the
spectrum as a set on Hermitian matrices is either unitary conjugation or unitary conjugation after
transposition: it preserves characteristic polynomials of Hermitian matrices, hence pure states and
the trace of the square of `P_p + P_q`, and therefore the orthogonality of pure states.

### Main declaration

* `Projectivization.exists_unitary_conj_or_transpose_of_preserves_hermitian_spectrum`
-/

variable {d : ℕ}

/-- A complex-linear adjoint-preserving map that preserves the complex spectrum as a set on every
Hermitian matrix is either unitary conjugation or unitary conjugation after transposition.

This is the corollary "Spectrum preserving maps" in Wolf, Chapter 1, lines 289--296. The
hypothesis `hstar` is Wolf's definition of a Hermitian map at line 290. -/
theorem exists_unitary_conj_or_transpose_of_preserves_hermitian_spectrum
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hstar : ∀ X : Matrix (Fin d) (Fin d) ℂ, T (Xᴴ) = (T X)ᴴ)
    (hSpectrum : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsHermitian → spectrum ℂ (T A) = spectrum ℂ A) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∀ X, T X = (U : Matrix (Fin d) (Fin d) ℂ) * X *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ∨
      (∀ X, T X = (U : Matrix (Fin d) (Fin d) ℂ) * Xᵀ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
  have hHermitian : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsHermitian → (T A).IsHermitian := by
    intro A hA
    rw [Matrix.IsHermitian, ← hstar A, hA]
  have hcharpoly : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsHermitian → (T A).charpoly = A.charpoly :=
    Matrix.charpoly_map_eq_of_preserves_hermitian_spectrum T hHermitian hSpectrum
  have himage : ∀ p : ℙ ℂ (Fin d → ℂ),
      ∃ q : ℙ ℂ (Fin d → ℂ), pureStateMatrix q = T (pureStateMatrix p) := by
    intro p
    have hp : (pureStateMatrix p).IsHermitian :=
      (isOrthogonalProjection_pureStateMatrix p).1
    exact exists_pureStateMatrix_eq_of_isHermitian_charpoly_eq
      (T (pureStateMatrix p)) p (hHermitian _ hp) (hcharpoly _ hp)
  have hsq (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
      (T A * T A).trace = (A * A).trace := by
    have heig := ((hHermitian A hA).eigenvalues_eq_eigenvalues_iff hA).2 (hcharpoly A hA)
    rw [← sq, ← sq, (hHermitian A hA).trace_pow_eq_sum_eigenvalues_pow,
      hA.trace_pow_eq_sum_eigenvalues_pow, heig]
  refine exists_unitary_conj_or_transpose_of_map_pureStateMatrix T himage fun p q hpq ↦ ?_
  obtain ⟨p', hp'⟩ := himage p
  obtain ⟨q', hq'⟩ := himage q
  have h (r) := isOrthogonalProjection_pureStateMatrix (d := d) r
  have hsum := hsq _ ((h p).1.add (h q).1)
  rw [map_add, ← hp', ← hq'] at hsum
  simp only [add_mul, mul_add, Matrix.trace_add, (h _).2, trace_pureStateMatrix,
    Matrix.trace_mul_comm (pureStateMatrix q), Matrix.trace_mul_comm (pureStateMatrix q'), hpq,
    Matrix.trace_zero] at hsum
  rw [← hp', ← hq']
  exact (isOrthogonalProjection_posSemidef (h p')).mul_eq_zero_of_trace_mul_eq_zero
    (isOrthogonalProjection_posSemidef (h q')) (by linear_combination hsum / 2)

end SpectrumPreserver

end Projectivization
