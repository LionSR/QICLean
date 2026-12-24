/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.LindbladForm.GKSLTheorem
public import QICLean.Channel.Semigroup.ReducibleQDS.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Generator-Level Compression Preservation (Wolf Proposition 7.6, (3) ↔ (4))

This file proves that the semigroup-level invariant compression implies
block-upper-triangular Lindblad form ((3) → (4)), and vice versa ((4) → (3)).
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix Finset

attribute [local instance 1001]
  Matrix.linftyOpNormedAddCommGroup
  Matrix.linftyOpNormedSpace

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ## (3) → (4): Invariant compression → block-upper-triangular Lindblad

The key algebraic step: if `T_t` preserves the compressed algebra `P M_d P`,
then the Lindblad operators and κ must be block-upper-triangular.
-/

/-- If `L(ρ) = φ(ρ) - κρ - ρκ†` preserves the compression by `P`, then `(1-P) φ(P) = (1-P) κ P`. -/
private theorem one_sub_mul_apply_eq_of_generatorPreservesCompression
    {P : Mat} (hP : IsOrthogonalProjection P) (F : LindbladForm D)
    (hgen : GeneratorPreservesCompression F.toLinearMap P) :
    (1 - P) * ∑ j : Fin F.r, F.L j * P * (F.L j)ᴴ = (1 - P) * F.toGeneratorDecomp.κ * P := by
  have hQP := IsIdempotentElem.one_sub_mul_self hP.2
  have h := hgen 1
  rw [mul_one, hP.2, F.toLinearMap_eq_generatorDecomp] at h
  have hQ : (1 - P) * F.toGeneratorDecomp.toLinearMap P = 0 := by
    rw [← h, Matrix.mul_assoc P, ← Matrix.mul_assoc, hQP, Matrix.zero_mul]
  rw [GeneratorDecomp.toLinearMap_apply, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc _ P,
    hQP, Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc] at hQ
  exact sub_eq_zero.mp hQ

/-- If the generator preserves the compression, then all Lindblad operators
are block-upper-triangular: `(1-P)*Lⱼ*P = 0` for every `j`. This is the
key algebraic step in Wolf Proposition 7.6. -/
theorem lindblad_block_of_generatorPreservesCompression
    {P : Mat} (hP : IsOrthogonalProjection P) (F : LindbladForm D)
    (hgen : GeneratorPreservesCompression F.toLinearMap P) :
    ∀ j : Fin F.r, (1 - P) * F.L j * P = 0 := by
  refine Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero _ ?_
  calc ∑ j : Fin F.r, ((1 - P) * F.L j * P) * ((1 - P) * F.L j * P)ᴴ
      = (1 - P) * (∑ j : Fin F.r, F.L j * P * (F.L j)ᴴ) * (1 - P) := by
        rw [mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP.1.eq,
          Matrix.mul_assoc _ P, ← Matrix.mul_assoc P P, hP.2]
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [one_sub_mul_apply_eq_of_generatorPreservesCompression hP F hgen, Matrix.mul_assoc _ P,
          IsIdempotentElem.mul_one_sub_self hP.2, Matrix.mul_zero]

/-- If the generator preserves the compression and all Lindblad operators
satisfy `(1-P)*Lⱼ*P = 0`, then the effective Hamiltonian `κ` also satisfies
`(1-P)*κ*P = 0`. This is a shared step used in both Wolf Proposition 7.6 and
Corollary 7.2(1). -/
theorem kappa_block_of_generatorPreservesCompression
    {P : Mat} (hP : IsOrthogonalProjection P) (F : LindbladForm D)
    (hgen : GeneratorPreservesCompression F.toLinearMap P)
    (hblock : ∀ j : Fin F.r, (1 - P) * F.L j * P = 0) :
    (1 - P) * F.toGeneratorDecomp.κ * P = 0 := by
  rw [← one_sub_mul_apply_eq_of_generatorPreservesCompression hP F hgen, mul_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hblock j, Matrix.zero_mul]

/-- If the semigroup preserves the compression, then the generator does too.
This follows from differentiating `(1-P) T_t(PXP) = 0` at `t = 0`. -/
theorem generatorPreservesCompression_of_semigroupPreservesCompression
    {L : Mat →ₗ[ℂ] Mat} {P : Mat}
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ X : Mat,
      P * (expSemigroup L t (P * X * P)) * P = expSemigroup L t (P * X * P)) :
    GeneratorPreservesCompression L P := by
  intro X
  exact generator_apply_mem_of_forall_expSemigroup_apply_mem L
    (W := LinearMap.eqLocus ((LinearMap.mulRight ℝ P).comp (LinearMap.mulLeft ℝ P)) .id)
    fun t ht ↦ hT t ht X

/-- **Wolf Proposition 7.6, (3) → (4)**: If `T_t` preserves a nontrivial
compressed algebra `P M_d P`, then the Lindblad operators and `κ` are
block-upper-triangular with respect to `P`. -/
theorem hasBlockUpperTriangularLindblad_of_hasInvariantCompression
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L)
    (h : HasInvariantCompression L) :
    HasBlockUpperTriangularLindblad L := by
  obtain ⟨F, hL_eq⟩ := (gksl_iff_lindbladForm L).mp hGKSL
  obtain ⟨P, hP_nt, hT⟩ := h
  have hP := hP_nt.1
  have hgen : GeneratorPreservesCompression L P :=
    generatorPreservesCompression_of_semigroupPreservesCompression hT
  have hL_block : ∀ j : Fin F.r, (1 - P) * F.L j * P = 0 :=
    lindblad_block_of_generatorPreservesCompression hP F (hL_eq ▸ hgen)
  have hκ_block : (1 - P) * F.toGeneratorDecomp.κ * P = 0 :=
    kappa_block_of_generatorPreservesCompression hP F (hL_eq ▸ hgen) hL_block
  exact ⟨P, F, hP_nt, hL_eq, hL_block, hκ_block⟩

/-! ## (4) → (3): Block-upper-triangular → invariant compression -/

/-- If `AP = PAP` and `PB = PBP`, then `X ↦ A X B` preserves `P M_d P`. -/
private lemma compress_mul_mul_eq {P A B : Mat} (hP : P * P = P) (hA : A * P = P * A * P)
    (hB : P * B = P * B * P) (X : Mat) :
    P * (A * (P * X * P) * B) * P = A * (P * X * P) * B := by
  have h : A * (P * X * P) * B = P * A * P * X * (P * B * P) := by
    rw [← hA, ← hB]
    simp only [Matrix.mul_assoc]
  have h1 : P * (P * A * P * X * (P * B * P)) = P * A * P * X * (P * B * P) := by
    simp only [← Matrix.mul_assoc, hP]
  rw [h, h1, Matrix.mul_assoc _ (P * B * P) P, Matrix.mul_assoc (P * B) P P, hP]

/-- **Algebraic core**: If `(1-P)LⱼP = 0` for all `j` and `(1-P)κP = 0`,
then `L` maps the compressed algebra `P M_d P` into itself. -/
theorem generator_preserves_compression_of_blockUpperTriangular
    {P : Mat} (hP : IsOrthogonalProjection P)
    {F : LindbladForm D}
    (hL_block : ∀ j : Fin F.r, (1 - P) * F.L j * P = 0)
    (hκ_block : (1 - P) * (Complex.I • F.H +
      (1/2 : ℂ) • ∑ j : Fin F.r, (F.L j)ᴴ * F.L j) * P = 0) :
    GeneratorPreservesCompression F.toLinearMap P := by
  -- Right multiplication by `P` of a block-upper-triangular matrix, and its adjoint.
  have hright {A : Mat} (hA : (1 - P) * A * P = 0) : A * P = P * A * P :=
    sub_eq_zero.1 (by simpa only [sub_mul, one_mul] using hA)
  have hleft {A : Mat} (hA : (1 - P) * A * P = 0) : P * Aᴴ = P * Aᴴ * P := by
    simpa only [conjTranspose_mul, hP.1.eq, Matrix.mul_assoc] using
      congrArg conjTranspose (hright hA)
  have hone : P * 1 = P * 1 * P := by rw [mul_one, hP.2]
  intro X
  let W : Submodule ℂ Mat :=
    LinearMap.eqLocus ((LinearMap.mulRight ℂ P).comp (LinearMap.mulLeft ℂ P)) .id
  have hW {Y : Mat} (hY : P * Y * P = Y) : Y ∈ W := hY
  have h₁ : F.toGeneratorDecomp.φ (P * X * P) ∈ W := by
    have h (j : Fin F.r) : F.L j * (P * X * P) * (F.L j)ᴴ ∈ W :=
      hW (compress_mul_mul_eq hP.2 (hright (hL_block j)) (hleft (hL_block j)) X)
    change Kraus.mapLM F.L (P * X * P) ∈ W
    rw [Kraus.mapLM_apply]
    exact W.sum_mem fun j _ ↦ h j
  have h₂ : F.toGeneratorDecomp.κ * (P * X * P) ∈ W := hW <| by
    have h := compress_mul_mul_eq hP.2 (hright hκ_block) hone X
    rwa [mul_one] at h
  have h₃ : P * X * P * F.toGeneratorDecomp.κᴴ ∈ W := hW <| by
    have h := compress_mul_mul_eq (A := 1) hP.2 (by rw [one_mul, mul_one, hP.2]) (hleft hκ_block) X
    rwa [one_mul] at h
  rw [F.toLinearMap_eq_generatorDecomp, GeneratorDecomp.toLinearMap_apply]
  exact W.sub_mem (W.sub_mem h₁ h₂) h₃

/-- **Exp-semigroup invariance from generator invariance**: If `L` preserves
the compressed algebra `P M_d P`, then so does `exp(tL)` for all `t ≥ 0`. -/
theorem semigroup_preserves_compression_of_generator
    {L : Mat →ₗ[ℂ] Mat} {P : Mat} (hP : IsOrthogonalProjection P)
    (hgen : GeneratorPreservesCompression L P) :
    ∀ t : ℝ, 0 ≤ t → ∀ X : Mat,
      P * (expSemigroup L t (P * X * P)) * P = expSemigroup L t (P * X * P) := by
  intro t _ht X
  refine expSemigroup_apply_mem_of_forall_apply_mem L
    (W := LinearMap.eqLocus ((LinearMap.mulRight ℂ P).comp (LinearMap.mulLeft ℂ P)) .id)
    (fun Y hY ↦ ?_) t ?_
  · have hY' : P * Y * P = Y := hY
    have h := hgen Y
    rwa [hY'] at h
  · change P * (P * X * P) * P = P * X * P
    simp only [Matrix.mul_assoc, hP.2]
    rw [← Matrix.mul_assoc, hP.2]

/-- **Wolf Proposition 7.6, (4) → (3)**: Block-upper-triangular Lindblad
operators imply the semigroup preserves the compressed algebra. -/
theorem hasInvariantCompression_of_hasBlockUpperTriangularLindblad
    {L : Mat →ₗ[ℂ] Mat}
    (h : HasBlockUpperTriangularLindblad L) :
    HasInvariantCompression L := by
  obtain ⟨P, F, hP_nt, hL_eq, hL_block, hκ_block⟩ := h
  refine ⟨P, hP_nt, fun t ht X => ?_⟩
  have hgen := generator_preserves_compression_of_blockUpperTriangular
    hP_nt.1 hL_block hκ_block
  rw [hL_eq]
  exact semigroup_preserves_compression_of_generator hP_nt.1 hgen t ht X

end -- noncomputable section
