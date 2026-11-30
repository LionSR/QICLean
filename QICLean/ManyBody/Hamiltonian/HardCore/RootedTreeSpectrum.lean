/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeAdjoint

/-!
# The vertex-space spectral gap of the rooted-tree incidence

A nonzero-eigenvalue eigenvector of the vertex Gram matrix maps to a
nonzero eigenvector of the edge Gram matrix under the incidence map.
This transfers the lower bound established on the edge space.

Source: Section 2 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace ManyBody.HardCore.RootedTree

/-- Every nonzero eigenvalue of the Hastings vertex Gram matrix is at least `49/64`. -/
theorem hastings_vertexGram_eigenvalue_ge {L : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    {v : Site 256 L → ℂ} (hv : v ≠ 0)
    (he :
      let D : Matrix (Edge 256 L) (Site 256 L) ℂ := incidenceMatrix (1 / 128)
      (Dᴴ * D).mulVec v = μ • v) :
    49 / 64 ≤ μ := by
  let D : Matrix (Edge 256 L) (Site 256 L) ℂ := incidenceMatrix (1 / 128)
  change (Dᴴ * D).mulVec v = μ • v at he
  let y := D.mulVec v
  have hy : y ≠ 0 := by
    intro hz
    rw [← Matrix.mulVec_mulVec, show D.mulVec v = 0 from hz, Matrix.mulVec_zero] at he
    exact hv ((smul_eq_zero.mp he.symm).resolve_left hμ)
  have he' : (D * Dᴴ).mulVec y = μ • y := by
    change (D * Dᴴ).mulVec (D.mulVec v) = μ • D.mulVec v
    rw [← Matrix.mulVec_mulVec,
      show Dᴴ.mulVec (D.mulVec v) = μ • v by rw [Matrix.mulVec_mulVec, he], Matrix.mulVec_smul]
  have h := hastings_incidenceMatrix_adjoint_gram_ge y
  change (49 / 64 : ℝ) * ‖WithLp.toLp 2 y‖ ^ 2 ≤
    (star y ⬝ᵥ ((D * Dᴴ).mulVec y)).re at h
  have hself : (star y ⬝ᵥ y).re = ‖WithLp.toLp 2 y‖ ^ 2 :=
    Matrix.re_star_dotProduct_self_eq_norm_sq _
  rw [he', dotProduct_smul, Complex.smul_re, hself] at h
  have hy' : WithLp.toLp 2 y ≠ 0 := by
    intro hz
    apply hy
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp hz
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hy'))

/-- The vertex Gram matrix of the Hastings weighted incidence. -/
noncomputable def hastingsVertexGram (L : ℕ) : Matrix (Site 256 L) (Site 256 L) ℂ :=
  let D : Matrix (Edge 256 L) (Site 256 L) ℂ := incidenceMatrix (1 / 128)
  Dᴴ * D

/-- The vertex Gram matrix is positive semidefinite. -/
theorem hastingsVertexGram_posSemidef (L : ℕ) : (hastingsVertexGram L).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- The vertex Gram matrix dominates `49/64` times its support projection. -/
theorem hastingsVertexGram_gap_on_support (L : ℕ) :
    (49 / 64 : ℝ) • (hastingsVertexGram_posSemidef L).supportProj ≤ hastingsVertexGram L := by
  classical
  let A := hastingsVertexGram L
  let hA := (hastingsVertexGram_posSemidef L).isHermitian
  let U : Matrix (Site 256 L) (Site 256 L) ℂ := hA.eigenvectorUnitary
  let s : Site 256 L → ℂ := fun i ↦ if hA.eigenvalues i ≠ 0 then 1 else 0
  have hdiag (i : Site 256 L) :
      0 ≤ (hA.eigenvalues i : ℂ) - (49 / 64 : ℝ) • s i := by
    by_cases h0 : hA.eigenvalues i = 0
    · simp [s, h0]
    have hv : (⇑(hA.eigenvectorBasis i) : Site 256 L → ℂ) ≠ 0 := by
      intro hz
      apply hA.eigenvectorBasis.orthonormal.ne_zero i
      apply WithLp.ofLp_injective 2
      exact hz
    have hμ := hastings_vertexGram_eigenvalue_ge h0 hv (hA.mulVec_eigenvectorBasis i)
    change 0 ≤ (hA.eigenvalues i : ℂ) - (49 / 64 : ℝ) •
      (if hA.eigenvalues i ≠ 0 then (1 : ℂ) else 0)
    rw [ite_eq_left h0]
    change 0 ≤ (hA.eigenvalues i : ℂ) - ((49 / 64 : ℝ) : ℂ) * 1
    rw [mul_one, ← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hμ, by simp⟩
  let spec : Site 256 L → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hspec : A = U * Matrix.diagonal spec * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hA.spectral_theorem
  have hp : hA.supportProj = U * Matrix.diagonal s * Uᴴ := rfl
  apply Matrix.le_iff.mpr
  change (A - (49 / 64 : ℝ) • hA.supportProj).PosSemidef
  rw [hspec, hp]
  have hd : (Matrix.diagonal spec - (49 / 64 : ℝ) • Matrix.diagonal s).PosSemidef := by
    rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal hdiag
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    using hd.mul_mul_conjTranspose_same U

/-- The normalized real depth profile regarded as a complex site vector. -/
noncomputable def hastingsComplexMode (L : ℕ) : Site 256 L → ℂ :=
  fun v ↦ (hastingsMode v : ℂ)

/-- The complex mode has unit squared norm. -/
theorem hastingsComplexMode_self_dotProduct (L : ℕ) :
    star (hastingsComplexMode L) ⬝ᵥ hastingsComplexMode L = 1 := by
  have h (v : Site 256 L) :
      star (hastingsComplexMode L v) * hastingsComplexMode L v =
        ((hastingsMode v ^ 2 : ℝ) : ℂ) := by
    simp [hastingsComplexMode, pow_two]
  simp only [dotProduct, Pi.star_apply, h, ← Complex.ofReal_sum, sum_hastingsMode_sq,
    Complex.ofReal_one]

/-- The normalized complex mode differs from the depth profile by a nonzero factor. -/
private theorem hastingsComplexMode_eq_smul (L : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ hastingsComplexMode L = c • mode (1 / 128 : ℂ) := by
  let T := ∑ v : Site 256 L, mode (1 / 128 : ℝ) v ^ 2
  have hT : 0 < T := zero_lt_one.trans_le (one_le_sum_mode_sq _)
  refine ⟨(Real.sqrt T)⁻¹, ?_, ?_⟩
  · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hT).ne')
  · ext v
    simp [hastingsComplexMode, hastingsMode, mode, T]

/-- The vertex Gram matrix has exactly the normalized depth mode as its kernel line. -/
theorem hastingsVertexGram_mulVec_eq_zero_iff (L : ℕ) (x : Site 256 L → ℂ) :
    (hastingsVertexGram L).mulVec x = 0 ↔ ∃ z : ℂ, x = z • hastingsComplexMode L := by
  have ⟨c, hc, hψ⟩ := hastingsComplexMode_eq_smul L
  rw [hastingsVertexGram, Matrix.conjTranspose_mul_self_mulVec_eq_zero,
    incidenceMatrix_mulVec_eq_zero_iff, hψ]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z / c, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext v
    simpa [mul_comm] using hz v
  · rintro ⟨z, rfl⟩
    refine ⟨z * c, ?_⟩
    intro v
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The complement of the support is the rank-one projection onto the depth mode. -/
theorem hastingsVertexGram_support_compl (L : ℕ) :
    1 - (hastingsVertexGram_posSemidef L).supportProj =
      Matrix.vecMulVec (hastingsComplexMode L) (star (hastingsComplexMode L)) := by
  let A := hastingsVertexGram L
  let hA := hastingsVertexGram_posSemidef L
  let ψ := hastingsComplexMode L
  let K : Matrix (Site 256 L) (Site 256 L) ℂ := 1 - hA.supportProj
  change K = Matrix.vecMulVec ψ (star ψ)
  have hHerm : K.IsHermitian := hA.isHermitian.one_sub_supportProj_isHermitian
  have hAK : A * K = 0 := by
    change A * (1 - hA.supportProj) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hA.mul_supportProj_self, sub_self]
  have hAψ : A.mulVec ψ = 0 :=
    (hastingsVertexGram_mulVec_eq_zero_iff L ψ).mpr ⟨1, (one_smul ℂ ψ).symm⟩
  have hKψ : K.mulVec ψ = ψ := by
    change (1 - hA.supportProj).mulVec ψ = ψ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA.supportProj_mulVec_eq_zero_of_mulVec_eq_zero ψ hAψ,
      sub_zero]
  have he (x : Site 256 L → ℂ) : K.mulVec x = (Matrix.vecMulVec ψ (star ψ)).mulVec x := by
    have hx : A.mulVec (K.mulVec x) = 0 := by
      rw [Matrix.mulVec_mulVec, hAK, Matrix.zero_mulVec]
    obtain ⟨z, hz⟩ := (hastingsVertexGram_mulVec_eq_zero_iff L (K.mulVec x)).mp hx
    have hzx : star ψ ⬝ᵥ x = z := by
      calc
        star ψ ⬝ᵥ x = star (K.mulVec ψ) ⬝ᵥ x := by rw [hKψ]
        _ = star ψ ⬝ᵥ K.mulVec x := hHerm.star_mulVec_dotProduct ψ x
        _ = z := by
          rw [hz, dotProduct_smul, hastingsComplexMode_self_dotProduct, smul_eq_mul, mul_one]
    rw [Matrix.vecMulVec_mulVec, hzx, hz, op_smul_eq_smul]
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply]
    using congrFun (he (Pi.single j 1)) i

/-- The one-particle operator is bounded below by `49/64` off the normalized depth mode. -/
theorem hastingsVertexGram_gap (L : ℕ) :
    (49 / 64 : ℝ) •
        (1 - Matrix.vecMulVec (hastingsComplexMode L) (star (hastingsComplexMode L))) ≤
      hastingsVertexGram L := by
  rw [← hastingsVertexGram_support_compl, sub_sub_cancel]
  exact hastingsVertexGram_gap_on_support L

end ManyBody.HardCore.RootedTree
