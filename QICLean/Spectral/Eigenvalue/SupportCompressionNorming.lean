/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
public import QICLean.Analysis.Isometry.IsometricDomainExtension
public import QICLean.Analysis.Norm.MatrixToEuclidean
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp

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

Also includes `Matrix.exists_kraus_state_effect_coupling_max_rank`, which
constructs a rectangular Kraus family of cardinality at most `max A.rank B.rank`
coupling a Hermitian prepared matrix to positive output and effect matrices of
compatible positive total mass via compact spectral isometries (Wolf, Section 2.1).
-/

@[expose] public section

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

section KrausStateEffectCoupling

open scoped BigOperators

/-- Injective labels in a finite additive group combine the weighted matrix
units into one Kraus operator per group element. Their effect is scalar,
and on diagonal inputs their sum is trace preparation. The weights need
not be normalized. This is the algebraic matching construction for the
Kraus representation in Wolf, Section 2.1. -/
private theorem exists_matching_kraus_diagonal_identities
    {G α β : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (row : α → G) (col : β → G)
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    (w : α → ℂ) :
    ∃ K : G → Matrix α β ℂ,
      (∀ k i j, K k i j = if row i - col j = k then w i else 0) ∧
      (∑ k, (K k)ᴴ * K k) = (∑ i, star (w i) * w i) • (1 : Matrix β β ℂ) ∧
      (∀ d : β → ℂ,
        (∑ k, K k * Matrix.diagonal d * (K k)ᴴ) =
          (∑ j, d j) • Matrix.diagonal (fun i => w i * star (w i))) := by
  let K : G → Matrix α β ℂ :=
    fun k i j => if row i - col j = k then w i else 0
  have hEffectEntry (k : G) (j l : β) :
      ((K k)ᴴ * K k) j l = ∑ i, star (K k i j) * K k i l := rfl
  have hPreparedEntry (k : G) (d : β → ℂ) (i l : α) :
      (K k * Matrix.diagonal d * (K k)ᴴ) i l =
        ∑ j, (K k i j * d j) * star (K k l j) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  refine ⟨K, fun _ _ _ => rfl, ?_, ?_⟩
  · ext j l : 2
    simp only [Matrix.sum_apply, hEffectEntry, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hjl : j = l
    · subst l
      simp only [ite_true, mul_one]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp [K, mul_ite]
    · have hZero : (∑ k, ∑ i, star (K k i j) * K k i l) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        apply Finset.sum_eq_zero
        intro i _
        by_cases hFirst : row i - col j = k
        · have hSecond : row i - col l ≠ k := by
            intro h
            apply hjl
            apply hcol
            have h' := congrArg (fun x => row i - x) (hFirst.trans h.symm)
            simpa using h'
          simp [K, hFirst, hSecond]
        · simp [K, hFirst]
      simpa [hjl] using hZero
  · intro d
    ext i l : 2
    simp only [Matrix.sum_apply, hPreparedEntry, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases hil : i = l
    · subst l
      simp only [ite_true]
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      calc
        (∑ k, (K k i j * d j) * star (K k i j)) =
            (w i * d j) * star (w i) := by
          simp [K, ite_mul]
        _ = d j * (w i * star (w i)) := by ring
    · have hZero : (∑ k, ∑ j, (K k i j * d j) * star (K k l j)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        apply Finset.sum_eq_zero
        intro j _
        by_cases hFirst : row i - col j = k
        · have hSecond : row l - col j ≠ k := by
            intro h
            apply hil
            apply hrow
            have h' := congrArg (fun x => x + col j) (hFirst.trans h.symm)
            simpa using h'
          simp [K, hFirst, hSecond]
        · simp [K, hFirst]
      simpa [hil] using hZero

/-- A Hermitian prepared matrix and positive output and effect matrices
with the same positive total mass admit a rectangular Kraus family with
at most the larger of the output and effect ranks. No positivity,
normalization or faithfulness assumption is imposed on the prepared
matrix. The construction uses the Kraus representation of Wolf,
Section 2.1. -/
theorem exists_kraus_state_effect_coupling_max_rank {m n : Type*}
    [Fintype m] [Fintype n]
    {ρ B : Matrix m m ℂ} {A : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hTrace : A.trace = (B * ρ).trace) (hPos : 0 < A.trace.re) :
    ∃ K : Fin (max A.rank B.rank) → Matrix n m ℂ,
      (∑ k, K k * ρ * (K k)ᴴ) = A ∧ (∑ k, (K k)ᴴ * K k) = B := by
  classical
  obtain ⟨a, U, ha, hU, hAeq⟩ := hA.exists_compact_spectral_isometry
  obtain ⟨b, Z, hb, _hZ, hBeq⟩ := hB.exists_compact_spectral_isometry
  let T : ℝ := ∑ i, a i
  have hATrace : A.trace = (T : ℂ) :=
    (congrArg Matrix.trace hAeq).trans (trace_eq_sum_spectral_weights U hU a)
  have hT : 0 < T := by simpa only [hATrace, Complex.ofReal_re] using hPos
  let d : Fin B.rank → ℂ := fun j => (Real.sqrt (b j) : ℂ)
  have hD : Matrix.diagonal d * (Matrix.diagonal d)ᴴ =
      Matrix.diagonal (fun j => (b j : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    have hr : Real.sqrt (b j) * Real.sqrt (b j) = b j := by
      simpa only [pow_two] using Real.sq_sqrt (hb j).le
    simpa [d] using congrArg Complex.ofReal hr
  let S : Matrix m (Fin B.rank) ℂ := Z * Matrix.diagonal d
  have hSS : S * Sᴴ = B := by
    calc
      S * Sᴴ = Z * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * Zᴴ := by
        simp only [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B := by rw [hD, ← hBeq]
  let σ := Sᴴ * ρ * S
  have hσ : σ.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S hρ
  let V := hσ.eigenvectorUnitary
  let Vm : Matrix (Fin B.rank) (Fin B.rank) ℂ := V
  let eigen : Fin B.rank → ℂ := RCLike.ofReal ∘ hσ.eigenvalues
  have hVL : Vmᴴ * Vm = 1 := by
    simpa only [Vm, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hVR : Vm * Vmᴴ = 1 := by
    simpa only [Vm, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self V
  have hσeq : σ = Vm * Matrix.diagonal eigen * Vmᴴ := by
    simpa only [Vm, V, eigen, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def] using hσ.spectral_theorem
  let W : Matrix m (Fin B.rank) ℂ := S * Vm
  have hWW : W * Wᴴ = B := by
    calc
      W * Wᴴ = S * (Vm * Vmᴴ) * Sᴴ := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B := by rw [hVR, Matrix.mul_one, hSS]
  have hPrepared : Wᴴ * ρ * W = Matrix.diagonal eigen := by
    calc
      Wᴴ * ρ * W = Vmᴴ * σ * Vm := by
        simp only [W, σ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal eigen := by
        rw [hσeq]
        calc
          _ = Vmᴴ * Vm * Matrix.diagonal eigen * (Vmᴴ * Vm) := by
            simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal eigen := by rw [hVL, Matrix.one_mul, Matrix.mul_one]
  have hMass : ∑ j, eigen j = (T : ℂ) := by
    have h := congrArg Matrix.trace hPrepared
    rw [Matrix.trace_mul_cycle, hWW, Matrix.trace_diagonal] at h
    exact h.symm.trans (hTrace.symm.trans hATrace)
  let w : Fin A.rank → ℂ := fun i => (Real.sqrt (a i / T) : ℂ)
  have hw (i : Fin A.rank) : star (w i) * w i = ((a i / T : ℝ) : ℂ) := by
    have hr : Real.sqrt (a i / T) * Real.sqrt (a i / T) = a i / T := by
      simpa only [pow_two] using Real.sq_sqrt (div_nonneg (ha i).le hT.le)
    simpa [w] using congrArg Complex.ofReal hr
  have hw' (i : Fin A.rank) : w i * star (w i) = ((a i / T : ℝ) : ℂ) := by
    rw [mul_comm]
    exact hw i
  have hNorm : ∑ i, star (w i) * w i = 1 := by
    simp_rw [hw]
    have hr : ∑ i, a i / T = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change T * T⁻¹ = 1
      exact mul_inv_cancel₀ hT.ne'
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using congrArg Complex.ofReal hr
  have hDiag : (T : ℂ) • Matrix.diagonal (fun i => w i * star (w i)) =
      Matrix.diagonal (fun i => (a i : ℂ)) := by
    ext i j : 2
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul, hw']
      have hr : T * (a i / T) = a i := by field_simp [hT.ne']
      exact_mod_cast hr
    · simp [hij]
  let N := max A.rank B.rank
  have hNA : Nonempty (Fin A.rank) := by
    by_contra h
    let : IsEmpty (Fin A.rank) := not_nonempty_iff.mp h
    have hZero : T = 0 := by simp [T]
    exact hT.ne' hZero
  obtain ⟨i₀⟩ := hNA
  have hN : 0 < N :=
    (lt_of_le_of_lt (Nat.zero_le i₀.val) i₀.isLt).trans_le (Nat.le_max_left _ _)
  let : NeZero N := ⟨hN.ne'⟩
  let e := (ZMod.finEquiv N).toEquiv
  let row : Fin A.rank → ZMod N := fun i => e (Fin.castLE (Nat.le_max_left _ _) i)
  let col : Fin B.rank → ZMod N := fun j => e (Fin.castLE (Nat.le_max_right _ _) j)
  have hrow : Function.Injective row := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin N => k.val) (e.injective h)
  have hcol : Function.Injective col := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin N => k.val) (e.injective h)
  obtain ⟨R, _, hEffect, hState⟩ :=
    exists_matching_kraus_diagonal_identities row col hrow hcol w
  let K : ZMod N → Matrix n m ℂ := fun k => U * R k * Wᴴ
  have hKState (k : ZMod N) : K k * ρ * (K k)ᴴ =
      U * (R k * Matrix.diagonal eigen * (R k)ᴴ) * Uᴴ := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = U * (R k * (Wᴴ * ρ * W) * (R k)ᴴ) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPrepared]
  have hKEffect (k : ZMod N) : (K k)ᴴ * K k = W * ((R k)ᴴ * R k) * Wᴴ := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = W * ((R k)ᴴ * (Uᴴ * U) * R k) * Wᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  have hSumState : (∑ k, K k * ρ * (K k)ᴴ) = A := by
    simp_rw [hKState]
    calc
      _ = U * (∑ k, R k * Matrix.diagonal eigen * (R k)ᴴ) * Uᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = A := by rw [hState eigen, hMass, hDiag, ← hAeq]
  have hSumEffect : (∑ k, (K k)ᴴ * K k) = B := by
    simp_rw [hKEffect]
    calc
      _ = W * (∑ k, (R k)ᴴ * R k) * Wᴴ := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = B := by rw [hEffect, hNorm, one_smul, Matrix.mul_one, hWW]
  refine ⟨fun k => K (e k), ?_, ?_⟩
  · exact (Fintype.sum_equiv e _ _ (fun k => rfl)).trans hSumState
  · exact (Fintype.sum_equiv e _ _ (fun k => rfl)).trans hSumEffect

end KrausStateEffectCoupling

end Matrix
