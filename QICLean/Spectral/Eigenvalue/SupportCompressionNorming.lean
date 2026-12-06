/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Compressing an eigenvalue condition to the support of a density matrix

A trace-one positive matrix can be compressed to a full-rank density on a
space of dimension equal to its rank. The same coordinates work for every
trace pairing and every eigenvalue relation of the form `H * ρ = c • ρ`.
In the latter case every vector lifted from the support has eigenvalue `c`.

For the top Gram eigenvalue, every lifted unit vector is norming. This is
the support restriction used with the finite-dimensional maximal numerical
range in Stampfli, *The norm of a derivation*, Lemma 2. The support
restriction alone does not assert pure-state attainment of a mixed
matrix expectation.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Matrix

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- A positive matrix and its support projection have exactly the same
left annihilators, even for rectangular multipliers. -/
theorem mul_posSemidef_eq_zero_iff_mul_supportProj_eq_zero {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) {m : Type*} (B : Matrix m n ℂ) :
    B * ρ = 0 ↔ B * hρ.supportProj = 0 := by
  obtain ⟨W, hW⟩ := hρ.exists_supportProj_eq_mul
  constructor
  · intro h
    rw [hW, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · intro h
    rw [← hρ.supportProj_mul_self, ← Matrix.mul_assoc, h, Matrix.zero_mul]

omit [DecidableEq n] in
private theorem isometry_right_inverse_of_positive_diagonal {ρ : Matrix n n ℂ}
    (U : Matrix n k ℂ) (hU : Uᴴ * U = 1) (a : k → ℝ) (ha : ∀ i, 0 < a i)
    (hfactor : ρ = U * diagonal (fun i ↦ (a i : ℂ)) * Uᴴ) :
    ρ * (U * diagonal (fun i ↦ (a i : ℂ)⁻¹)) = U := by
  have hd : diagonal (fun i ↦ (a i : ℂ)) * diagonal (fun i ↦ (a i : ℂ)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha i).ne')
  calc
    _ = (U * diagonal (fun i ↦ (a i : ℂ))) *
        ((Uᴴ * U) * diagonal (fun i ↦ (a i : ℂ)⁻¹)) := by
      rw [hfactor]
      simp only [Matrix.mul_assoc]
    _ = U := by rw [hU, Matrix.one_mul, Matrix.mul_assoc, hd, Matrix.mul_one]

/-- The factorization by a positive diagonal and an isometric frame
identifies the frame range with the support of the matrix. -/
theorem isometry_mul_conjTranspose_eq_supportProj_of_positive_diagonal
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (U : Matrix n k ℂ) (hU : Uᴴ * U = 1) (a : k → ℝ) (ha : ∀ i, 0 < a i)
    (hfactor : ρ = U * diagonal (fun i ↦ (a i : ℂ)) * Uᴴ) :
    U * Uᴴ = hρ.supportProj := by
  have hleft : hρ.supportProj * U = U := by
    let V := U * diagonal (fun i ↦ (a i : ℂ)⁻¹)
    have hV : ρ * V = U := isometry_right_inverse_of_positive_diagonal U hU a ha hfactor
    calc
      _ = hρ.supportProj * (ρ * V) := congrArg (hρ.supportProj * ·) hV.symm
      _ = ρ * V := by rw [← Matrix.mul_assoc, hρ.supportProj_mul_self]
      _ = _ := hV
  have hright : (U * Uᴴ) * ρ = ρ := by
    conv_lhs => rw [hfactor]
    rw [Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
      hU, Matrix.one_mul, ← Matrix.mul_assoc, ← hfactor]
  obtain ⟨W, hW⟩ := hρ.exists_supportProj_eq_mul
  calc
    U * Uᴴ = hρ.supportProj * (U * Uᴴ) := by rw [← Matrix.mul_assoc, hleft]
    _ = (U * Uᴴ) * hρ.supportProj := by
      have hadj : Uᴴ * hρ.supportProj = Uᴴ := by
        simpa only [conjTranspose_mul, hρ.supportProj_isHermitian.eq] using
          congrArg conjTranspose hleft
      rw [← Matrix.mul_assoc, hleft, Matrix.mul_assoc, hadj]
    _ = hρ.supportProj := by
      conv_lhs => rw [hW]
      rw [← Matrix.mul_assoc, hright, ← hW]


/-- A scalar left action on a positive matrix is exactly the same
scalar action on its support projection. The multiplier need not be Hermitian. -/
theorem mul_posSemidef_eq_smul_iff_mul_supportProj_eq_smul {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (H : Matrix n n ℂ) (c : ℂ) :
    H * ρ = c • ρ ↔ H * hρ.supportProj = c • hρ.supportProj := by
  have hh (X : Matrix n n ℂ) : (H - c • 1) * X = H * X - c • X := by
    rw [sub_mul, smul_mul_assoc, Matrix.one_mul]
  simpa only [hh, sub_eq_zero] using
    mul_posSemidef_eq_zero_iff_mul_supportProj_eq_zero hρ (H - c • (1 : Matrix n n ℂ))

/-- The eigenvalue relation on a density translates to the same scalar
relation on its whole support frame. -/
theorem mul_posSemidef_eq_smul_iff_mul_support_frame {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (U : Matrix n k ℂ) (hU : Uᴴ * U = 1)
    (hs : U * Uᴴ = hρ.supportProj) (H : Matrix n n ℂ) (c : ℂ) :
    H * ρ = c • ρ ↔ H * U = c • U := by
  rw [mul_posSemidef_eq_smul_iff_mul_supportProj_eq_smul hρ, ← hs]
  constructor
  · intro h
    have hh := congrArg (· * U) h
    simpa only [Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one] using hh
  · intro h
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul]

/-- The rank-sized support coordinates of a trace-one PSD matrix carry a
positive definite density. The compression transports every trace
pairing and identifies every scalar left action simultaneously. -/
theorem exists_density_support_compression {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ (D : Matrix (Fin ρ.rank) (Fin ρ.rank) ℂ) (U : Matrix n (Fin ρ.rank) ℂ),
      D.PosDef ∧ D.trace = 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = hρ.supportProj ∧
      ρ = U * D * Uᴴ ∧
      (∀ B : Matrix n n ℂ, (ρ * B).trace = (D * (Uᴴ * B * U)).trace) ∧
      (∀ (H : Matrix n n ℂ) (c : ℂ), H * ρ = c • ρ ↔ H * U = c • U) := by
  obtain ⟨a, U, ha, hU, hf⟩ := hρ.exists_compact_spectral_isometry
  let D := diagonal (fun i ↦ (a i : ℂ))
  have hs := isometry_mul_conjTranspose_eq_supportProj_of_positive_diagonal hρ U hU a ha hf
  have hD : D.PosDef := posDef_diagonal_iff.mpr (fun i ↦ by simpa [D] using ha i)
  have he (B : Matrix n n ℂ) := isometricDensityExpansion_trace_and_energy U hU ρ D hf B
  exact ⟨D, U, hD, (he 0).1.trans htr, hU, hs, hf, fun B ↦ (he B).2,
    fun H c ↦ mul_posSemidef_eq_smul_iff_mul_support_frame hρ U hU hs H c⟩

omit [DecidableEq n] [DecidableEq k] in
/-- Lifting a vector along a rectangular frame preserves its quadratic
expectation when the matrix is compressed by the same frame. -/
theorem star_dotProduct_compression_mulVec (U : Matrix n k ℂ) (B : Matrix n n ℂ)
    (w : k → ℂ) :
    star (U *ᵥ w) ⬝ᵥ (B *ᵥ (U *ᵥ w)) =
      star w ⬝ᵥ ((Uᴴ * B * U) *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- A lifted unit vector has unit norm, preserves its compressed
expectations, and obeys every scalar action of the support frame. -/
theorem support_frame_lift_unit_vector (U : Matrix n k ℂ) (hU : Uᴴ * U = 1)
    {w : EuclideanSpace ℂ k} (hw : ‖w‖ = 1) :
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 (U *ᵥ w.ofLp)
    ‖v‖ = 1 ∧
      (∀ B : Matrix n n ℂ, star v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) =
        star w.ofLp ⬝ᵥ ((Uᴴ * B * U) *ᵥ w.ofLp)) ∧
      (∀ (H : Matrix n n ℂ) (c : ℂ), H * U = c • U → H *ᵥ v.ofLp = c • v.ofLp) := by
  classical
  dsimp only
  refine ⟨(norm_toLp_mulVec_of_isometry U hU w).trans hw,
    fun B ↦ star_dotProduct_compression_mulVec U B w.ofLp, fun H c h ↦ ?_⟩
  change H *ᵥ (U *ᵥ w.ofLp) = c • (U *ᵥ w.ofLp)
  rw [mulVec_mulVec, h, smul_mulVec]

omit [DecidableEq n] [DecidableEq k] in
/-- A trace-one positive matrix has a nonempty rank index, including
when nonemptiness was not assumed for the original index. -/
theorem density_support_rank_pos {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : 0 < ρ.rank := by
  classical
  obtain ⟨D, _, _, hD, _, _, _, _, _⟩ := exists_density_support_compression hρ htr
  by_contra! h
  let _ : IsEmpty (Fin ρ.rank) := ⟨fun i ↦ (Nat.not_lt_zero i.val) (i.isLt.trans_le h)⟩
  have hz : D.trace = 0 := by simp [Matrix.trace]
  exact zero_ne_one (hz.symm.trans hD)

/-- A unit vector in the top Gram eigenspace is norming, also for
rectangular matrices. -/
theorem norm_mulVec_eq_l2_opNorm_of_top_gram_mulVec
    {m : Type*} [Fintype m] (A : Matrix m n ℂ) {v : EuclideanSpace ℂ n}
    (hv : ‖v‖ = 1) (hG : (Aᴴ * A) *ᵥ v.ofLp = ((‖A‖ ^ 2 : ℝ) : ℂ) • v.ofLp) :
    ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ m)‖ = ‖A‖ := by
  let z : EuclideanSpace ℂ m := WithLp.toLp 2 (A *ᵥ v.ofLp)
  have he : ⟪z, z⟫_ℂ = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hG, dotProduct_smul,
      EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hv, smul_eq_mul, mul_one]
  rw [inner_self_eq_norm_sq_to_K] at he
  have hs : ‖z‖ ^ 2 = ‖A‖ ^ 2 :=
    Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans he)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- If the density is supported on the top Gram eigenspace, every unit
vector in its rank-sized support coordinates lifts to a norming vector.
The same coordinates retain the trace and all matrix expectations. -/
theorem exists_density_compression_lifting_norming_vectors
    {m : Type*} [Fintype m] (A : Matrix m n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hG : (Aᴴ * A) * ρ = ((‖A‖ ^ 2 : ℝ) : ℂ) • ρ) :
    ∃ (D : Matrix (Fin ρ.rank) (Fin ρ.rank) ℂ) (U : Matrix n (Fin ρ.rank) ℂ),
      D.PosDef ∧ D.trace = 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = hρ.supportProj ∧
      ρ = U * D * Uᴴ ∧
      (∀ B : Matrix n n ℂ, (ρ * B).trace = (D * (Uᴴ * B * U)).trace) ∧
      (∀ w : EuclideanSpace ℂ (Fin ρ.rank), ‖w‖ = 1 →
        let v : EuclideanSpace ℂ n := WithLp.toLp 2 (U *ᵥ w.ofLp)
        ‖v‖ = 1 ∧ ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ m)‖ = ‖A‖ ∧
          ∀ B : Matrix n n ℂ, star v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) =
            star w.ofLp ⬝ᵥ ((Uᴴ * B * U) *ᵥ w.ofLp)) := by
  obtain ⟨D, U, hD, hDt, hU, hS, hf, he, hact⟩ := exists_density_support_compression hρ htr
  refine ⟨D, U, hD, hDt, hU, hS, hf, he, fun w hw ↦ ?_⟩
  obtain ⟨hv, hvE, hvG⟩ := support_frame_lift_unit_vector U hU hw
  have htop := (hact (Aᴴ * A) ((‖A‖ ^ 2 : ℝ) : ℂ)).mp hG
  exact ⟨hv, norm_mulVec_eq_l2_opNorm_of_top_gram_mulVec A hv (hvG _ _ htop), hvE⟩

end Matrix
