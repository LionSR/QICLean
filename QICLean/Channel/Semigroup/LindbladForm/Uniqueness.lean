/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.LindbladForm.Basic
public import QICLean.Channel.Choi.Jamiolkowski
public import QICLean.Channel.KrausMap.KrausUnitaryFreedom

/-!
# Freedom between traceless generator representations

This file formalizes Wolf Proposition 7.4(2) for arbitrary generator
decompositions. If two pairs `(φ, κ)` and `(φ', κ')` define the same generator
and both completely positive parts are displayed by traceless Kraus families,
then

* the dissipative CP parts coincide, and
* the drift matrices agree up to an imaginary scalar multiple of the identity,
  with the two zero-padded Kraus families related by a unitary matrix.

## Main result

* `generatorDecomp_traceless_representation_freedom` — Wolf Proposition 7.4(2),
  with the source signs, zero padding, and unitary orientation.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix

noncomputable section

variable {D : ℕ}

section LindbladForms

/-- If the completely positive part of a generator has traceless Kraus operators, its Choi matrix
annihilates `Ω`, and it is the projected Choi matrix of the generator. -/
private theorem GeneratorDecomp.projectedChoiMatrix_toLinearMap_of_traceless
    (G : GeneratorDecomp D) {r : ℕ} (K : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (hK : ∀ ρ, G.φ ρ = ∑ i, K i * ρ * (K i)ᴴ) (htr : ∀ i, trace (K i) = 0) :
    ChoiJamiolkowski.projectedChoiMatrix G.toLinearMap = ChoiRectangular.choiMatrix G.φ := by
  have hright : ChoiRectangular.choiMatrix G.φ * Matrix.omegaProj D = 0 := by
    rw [Channel.choiMatrix_eq_sum_vecMulVec_of_kraus K G.φ hK, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdot : (star fun p : Fin D × Fin D ↦ ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) * K j p.1 p.2) ⬝ᵥ
        Matrix.omegaVec D = 0 := by
      have hstar : ∑ i, starRingEnd ℂ (K j i i) = 0 := by
        simpa [Matrix.trace] using congrArg (starRingEnd ℂ) (htr j)
      simp [dotProduct, Fintype.sum_prod_type, Matrix.omegaVec_apply, ← Finset.sum_mul,
        ← Finset.mul_sum, hstar]
    rw [Matrix.omegaProj, Matrix.vecMulVec_mul_vecMulVec, hdot]
    simp
  have hleft : Matrix.omegaProj D * ChoiRectangular.choiMatrix G.φ = 0 := by
    simpa [(ChoiRectangular.choiMatrix_of_kraus_posSemidef K G.φ hK).1.eq,
      Matrix.omegaProj_conjTranspose] using congrArg conjTranspose hright
  rw [G.toLinearMap_eq_sub_mulLeft_mulRight, ChoiJamiolkowski.projectedChoiMatrix_sub,
    ChoiJamiolkowski.projectedChoiMatrix_sub, ChoiJamiolkowski.projectedChoiMatrix_mulLeft_eq_zero,
    ChoiJamiolkowski.projectedChoiMatrix_mulRight_eq_zero, sub_zero, sub_zero,
    ChoiJamiolkowski.projectedChoiMatrix, sub_mul, one_mul, hleft, sub_zero, mul_sub, mul_one,
    hright, sub_zero]

/-- **Wolf Proposition 7.4(2), freedom in representation of generators.**

Suppose two pairs `(φ, κ)` and `(φ', κ')` define the same generator and
the displayed families `L` and `L'` are traceless Kraus representations of
`φ` and `φ'`. Then `φ = φ'`, `κ = κ' + iλ·𝟙` for some real `λ`, and,
after the smaller Kraus family is padded with zeros, there is a unitary matrix
with `L'ᵢ = ∑ⱼ Uᵢⱼ Lⱼ`.

The signs, primed-to-unprimed unitary orientation, and zero padding follow
`Notes/WolfNoteTexSource/ch07_semigroup_structure.tex`, lines 223–236. -/
theorem generatorDecomp_traceless_representation_freedom
    (G G' : GeneratorDecomp D)
    {r r' : ℕ}
    (L : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (L' : Fin r' → Matrix (Fin D) (Fin D) ℂ)
    (hK : ∀ ρ, G.φ ρ = ∑ i, L i * ρ * (L i)ᴴ)
    (hK' : ∀ ρ, G'.φ ρ = ∑ i, L' i * ρ * (L' i)ᴴ)
    (hG : G.toLinearMap = G'.toLinearMap)
    (htr : ∀ i, trace (L i) = 0)
    (htr' : ∀ i, trace (L' i) = 0) :
    G.φ = G'.φ ∧
      (∃ l : ℝ,
        G.κ = G'.κ + (Complex.I * (l : ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ)) ∧
      ∃ U : Matrix.unitaryGroup (Fin (max r r')) ℂ,
        ∀ i, Kraus.zeroPad L' i =
          ∑ j, (U : Matrix (Fin (max r r')) (Fin (max r r')) ℂ) i j •
            Kraus.zeroPad L j := by
  have hφ : G.φ = G'.φ := by
    obtain rfl | hD := eq_or_ne D 0
    · exact Subsingleton.elim _ _
    · have : NeZero D := ⟨hD⟩
      apply ChoiRectangular.choiMatrix_injective
      rw [← G.projectedChoiMatrix_toLinearMap_of_traceless L hK htr, hG,
        G'.projectedChoiMatrix_toLinearMap_of_traceless L' hK' htr']
  refine ⟨hφ, ?_, (kraus_unitary_freedom_iff_of_zeroPad L' L).mp fun X ↦ by
    rw [← hK' X, ← hK X, hφ]⟩
  have hΔ (ρ : Matrix (Fin D) (Fin D) ℂ) : (G.κ - G'.κ) * ρ + ρ * (G.κ - G'.κ)ᴴ = 0 := by
    have h := LinearMap.congr_fun hG ρ
    rw [GeneratorDecomp.toLinearMap_apply, GeneratorDecomp.toLinearMap_apply, hφ, sub_sub,
      sub_sub, sub_right_inj] at h
    rw [conjTranspose_sub, sub_mul, mul_sub, sub_add_sub_comm, h, sub_self]
  have hskew : (G.κ - G'.κ)ᴴ = -(G.κ - G'.κ) :=
    eq_neg_of_add_eq_zero_right (by simpa using hΔ 1)
  obtain ⟨d, hd⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
    fun i j ↦ (add_neg_eq_zero.1 (by
      simpa only [hskew, mul_neg] using hΔ (Matrix.single i j 1))).symm
  have hd' : G.κ - G'.κ = d • 1 := by rw [← hd, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hre : (d + star d) • (1 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
    rw [hd', conjTranspose_smul, conjTranspose_one] at hskew
    rw [add_smul, hskew, add_neg_cancel]
  refine ⟨d.im, eq_add_of_sub_eq' (hd'.trans ?_)⟩
  rw [← add_zero ((Complex.I * (d.im : ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ)),
    ← smul_zero (1/2 : ℂ), ← hre, smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp
  ring

end LindbladForms

end -- noncomputable section
