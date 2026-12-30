/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.Exponential.CommutingTransport
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.OrthogonalPart

/-!
# Compression of nearly commuting unitary matrices to a subspace

Let `V` be an isometry onto a subspace with the projection `P = V Vᴴ`. The compression of a matrix
`A` is `Vᴴ A V`. The matrix `(1 - P) A V` measures how far `A` moves the subspace. When it is small
the compression is almost multiplicative, and the compression of a unitary matrix is almost
unitary. If a product of two unitary matrices `A` and `B` preserves the subspace and the
compression is almost multiplicative on this product, then `A` preserves the subspace.

## Main definitions

* `Matrix.leakage` — the matrix `(1 - V Vᴴ) A V`.

## Main results

* `Matrix.norm_leakage_sq_le_of_mul` — a factor of a product that preserves the subspace.
* `Matrix.norm_det_sub_det_le` — the determinant is Lipschitz on contractions.
* `Matrix.det_hermitianUnitaryPath` — `det e^{itH} = e^{it tr H}`.
* `Matrix.exists_int_trace_mul_eq` — a conserved charge has an integer trace against a projection.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `subsec: prelim to proof`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator Nat

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

local notation "e" => hermitianUnitaryPath

/-- **The leakage** `(1 - V Vᴴ) A V` of a matrix `A` out of the range of an isometry `V`. -/
def leakage (V : Matrix n p ℂ) (A : Matrix n n ℂ) : Matrix n p ℂ := A * V - V * (Vᴴ * A * V)

section Leakage

variable {V : Matrix n p ℂ}

open scoped MatrixOrder in
private theorem norm_le_norm_of_posSemidef {A B : Matrix p p ℂ} (hA : A.PosSemidef)
    (hAB : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.mpr hAB) hA.nonneg

omit [DecidableEq n] in
private theorem norm_complement_mul_le (hV : Vᴴ * V = 1) (X : Matrix n p ℂ) :
    ‖X - V * (Vᴴ * X)‖ ≤ ‖X‖ := by
  have h1 : (X - V * (Vᴴ * X))ᴴ * (X - V * (Vᴴ * X)) = Xᴴ * X - (Vᴴ * X)ᴴ * (Vᴴ * X) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    abel
  have h2 : ‖Xᴴ * X - (Vᴴ * X)ᴴ * (Vᴴ * X)‖ ≤ ‖Xᴴ * X‖ := by
    refine norm_le_norm_of_posSemidef ?_ ?_
    · rw [← h1]
      exact posSemidef_conjTranspose_mul_self _
    · rw [sub_sub_cancel]
      exact posSemidef_conjTranspose_mul_self _
  rw [← h1, l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose_mul_self] at h2
  exact abs_le_of_sq_le_sq' (by simpa only [sq] using h2) (norm_nonneg _) |>.2

/-- The leakage is at most the norm. -/
theorem norm_leakage_le (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) : ‖leakage V A‖ ≤ ‖A‖ := by
  have h := norm_complement_mul_le hV (A * V)
  rw [← Matrix.mul_assoc Vᴴ] at h
  refine h.trans ((l2_opNorm_mul _ _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _)
    (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV)

omit [DecidableEq n] [DecidableEq p] in
/-- The leakage is linear in the matrix. -/
theorem leakage_sub (A B : Matrix n n ℂ) : leakage V (A - B) = leakage V A - leakage V B := by
  simp only [leakage, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- The leakage changes little under perturbations. -/
theorem norm_leakage_le_add (hV : Vᴴ * V = 1) (A B : Matrix n n ℂ) :
    ‖leakage V A‖ ≤ ‖A - B‖ + ‖leakage V B‖ := by
  have h : leakage V A = leakage V (A - B) + leakage V B := by rw [leakage_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans (by gcongr; exact norm_leakage_le hV _)

omit [DecidableEq n] in
/-- A matrix that commutes with the projection has no leakage. -/
theorem leakage_eq_zero (hV : Vᴴ * V = 1) {A : Matrix n n ℂ} (hA : Commute A (V * Vᴴ)) :
    leakage V A = 0 := by
  have h : A * V = V * (Vᴴ * A * V) := by
    calc A * V = A * (V * Vᴴ) * V := by
          rw [Matrix.mul_assoc A, Matrix.mul_assoc V, hV, Matrix.mul_one]
      _ = _ := by rw [hA.eq]; simp only [Matrix.mul_assoc]
  rw [leakage, ← h, sub_self]

/-- The leakage is bounded by the commutator with the projection. -/
theorem norm_leakage_le_commutator (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) :
    ‖leakage V A‖ ≤ ‖A * (V * Vᴴ) - V * Vᴴ * A‖ := by
  have h : leakage V A = (A * (V * Vᴴ) - V * Vᴴ * A) * V := by
    rw [leakage, Matrix.sub_mul, Matrix.mul_assoc A, Matrix.mul_assoc V Vᴴ V, hV, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV))

/-- The leakage of the adjoint is bounded by the commutator with the projection. -/
theorem norm_leakage_conjTranspose_le_commutator (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) :
    ‖leakage V Aᴴ‖ ≤ ‖A * (V * Vᴴ) - V * Vᴴ * A‖ := by
  refine (norm_leakage_le_commutator hV Aᴴ).trans_eq ?_
  have hP : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have h : Aᴴ * (V * Vᴴ) - V * Vᴴ * Aᴴ = (V * Vᴴ * A - A * (V * Vᴴ))ᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul (V * Vᴴ), conjTranspose_mul A, hP]
  rw [h, l2_opNorm_conjTranspose, norm_sub_rev]

/-- The compression is multiplicative up to the leakage of the right factor. -/
theorem norm_compression_mul_sub_le (hV : Vᴴ * V = 1) (X A : Matrix n n ℂ) :
    ‖Vᴴ * (X * A) * V - Vᴴ * X * V * (Vᴴ * A * V)‖ ≤ ‖X‖ * ‖leakage V A‖ := by
  have h : Vᴴ * (X * A) * V - Vᴴ * X * V * (Vᴴ * A * V) = Vᴴ * (X * leakage V A) := by
    simp only [leakage, Matrix.mul_sub, Matrix.mul_assoc]
  rw [h]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV)).trans (l2_opNorm_mul _ _)

/-- The compression is multiplicative up to the leakage of the adjoint of the left factor. -/
theorem norm_compression_mul_sub_le' (hV : Vᴴ * V = 1) (A X : Matrix n n ℂ) :
    ‖Vᴴ * (A * X) * V - Vᴴ * A * V * (Vᴴ * X * V)‖ ≤ ‖leakage V Aᴴ‖ * ‖X‖ := by
  have h := norm_compression_mul_sub_le hV Xᴴ Aᴴ
  rw [← l2_opNorm_conjTranspose, l2_opNorm_conjTranspose X, mul_comm] at h
  simpa only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc] using h

/-- The leakage of a product. -/
theorem norm_leakage_mul_le (hV : Vᴴ * V = 1) (X A : Matrix n n ℂ) :
    ‖leakage V (X * A)‖ ≤ ‖X‖ * ‖leakage V A‖ + ‖leakage V X‖ * ‖A‖ := by
  have h : leakage V (X * A) = (X * leakage V A - V * (Vᴴ * (X * leakage V A))) +
      leakage V X * (Vᴴ * A * V) := by
    simp only [leakage, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ((norm_complement_mul_le hV _).trans
    (l2_opNorm_mul _ _)) ((l2_opNorm_mul _ _).trans ?_))
  gcongr
  exact l2_opNorm_isometricCompression_le _ hV A

/-- The leakage of a product of contractions. -/
theorem norm_leakage_mul_le_add (hV : Vᴴ * V = 1) {X A : Matrix n n ℂ} (hX : ‖X‖ ≤ 1)
    (hA : ‖A‖ ≤ 1) : ‖leakage V (X * A)‖ ≤ ‖leakage V X‖ + ‖leakage V A‖ := by
  have h := norm_leakage_mul_le hV X A
  have h1 := mul_le_of_le_one_left (norm_nonneg (leakage V A)) hX
  have h2 := mul_le_of_le_one_right (norm_nonneg (leakage V X)) hA
  linarith

/-- **The defect of the compression of a unitary matrix.** -/
theorem conjTranspose_leakage_mul_self (hV : Vᴴ * V = 1) {A : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) :
    (leakage V A)ᴴ * leakage V A = 1 - (Vᴴ * A * V)ᴴ * (Vᴴ * A * V) := by
  have hAA : Aᴴ * A = 1 := mem_unitaryGroup_iff'.mp hA
  have h1 : Vᴴ * (Aᴴ * (A * V)) = 1 := by
    rw [← Matrix.mul_assoc Aᴴ, hAA, Matrix.one_mul, hV]
  simp only [leakage, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [h1, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  abel

/-- The compression of a unitary matrix is unitary up to the square of the leakage. -/
theorem norm_compression_conjTranspose_mul_self_sub_one (hV : Vᴴ * V = 1) {A : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) :
    ‖(Vᴴ * A * V)ᴴ * (Vᴴ * A * V) - 1‖ = ‖leakage V A‖ ^ 2 := by
  rw [norm_sub_rev, ← conjTranspose_leakage_mul_self hV hA, l2_opNorm_conjTranspose_mul_self, sq]

/-- The sharp planar constraint on one factor. Resolve the isometry
`B A V` and its orthogonal component `B (1 - V Vᴴ) A V` along the range
of `V` and its complement. -/
theorem norm_leakage_of_mul_bounds (hV : Vᴴ * V = 1) {A B : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ) {η ζ : ℝ}
    (hη : ‖leakage V (B * A)‖ ≤ η)
    (hζ : ‖Vᴴ * (B * A) * V - Vᴴ * B * V * (Vᴴ * A * V)‖ ≤ ζ) :
    ‖leakage V A‖ ^ 2 ≤ ζ + η * ‖leakage V A‖ ∧
      ‖leakage V A‖ ^ 2 * √(1 - η ^ 2) ≤
        ζ + η * (‖leakage V A‖ * √(1 - ‖leakage V A‖ ^ 2)) := by
  let X := B * leakage V A
  let Y := B * A * V
  have hB₁ : Bᴴ * B = 1 := hB.1
  have hY : Yᴴ * Y = 1 := by
    rw [show Y = B * A * V from rfl, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (B * A)ᴴ, show (B * A)ᴴ * (B * A) = 1 from (mul_mem hB hA).1,
      Matrix.one_mul, hV]
  have hv : Vᴴ * leakage V A = 0 := by
    rw [leakage, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul,
      sub_self]
  have ho : Xᴴ * Y = Xᴴ * X := by
    have hl : (leakage V A)ᴴ * V = 0 := by
      simpa using congrArg Matrix.conjTranspose hv
    have he : Y - X = B * (V * (Vᴴ * A * V)) := by
      rw [show Y = B * A * V from rfl, show X = B * leakage V A from rfl, leakage,
        Matrix.mul_assoc B A V, Matrix.mul_sub, sub_sub_cancel]
    rw [← sub_eq_zero, ← Matrix.mul_sub, he]
    unfold X
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᴴ B, hB₁,
      Matrix.mul_one, ← Matrix.mul_assoc, hl, Matrix.zero_mul]
  have hz : ‖Vᴴ * X‖ ≤ ζ := by
    simpa only [X, leakage, Matrix.mul_sub, Matrix.mul_assoc] using hζ
  have ht : ‖Y - V * (Vᴴ * Y)‖ ≤ η := by
    simpa only [Y, leakage, Matrix.mul_assoc] using hη
  have hn : ‖X‖ = ‖leakage V A‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self]
    unfold X
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᴴ B, hB₁, Matrix.mul_one]
  simpa only [hn] using (norm_orthogonal_part_le hV hY ho ht hz).2

/-- **Factors of a unitary matrix that preserves a subspace.** Let `A` and `B` be unitary matrices.
If `B A` has leakage at most `η` and the compression is multiplicative on `B A` up to `ζ`, then the
square of the leakage of `A` is at most `η² + 2 ζ`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, Lemma `lemma: V- Invariance`. -/
theorem norm_leakage_sq_le_of_mul (hV : Vᴴ * V = 1) {A B : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) (hB : B ∈ unitaryGroup n ℂ) {η ζ : ℝ}
    (hη : ‖leakage V (B * A)‖ ≤ η)
    (hζ : ‖Vᴴ * (B * A) * V - Vᴴ * B * V * (Vᴴ * A * V)‖ ≤ ζ) :
    ‖leakage V A‖ ^ 2 ≤ η ^ 2 + 2 * ζ := by
  have hb := (norm_leakage_of_mul_bounds hV hA hB hη hζ).1
  nlinarith [sq_nonneg (η - ‖leakage V A‖)]

end Leakage

section Exponential

omit [DecidableEq p] in
/-- Matrices intertwined by `V` have exponentials intertwined by `V`. -/
theorem hermitianUnitaryPath_mul_of_intertwine [DecidableEq p] {H : Matrix n n ℂ}
    {h : Matrix p p ℂ} {V : Matrix n p ℂ} (hH : H * V = V * h) (t : ℝ) :
    e H t * V = V * e h t := by
  set X : Matrix n n ℂ := t • Complex.I • H
  set Y : Matrix p p ℂ := t • Complex.I • h
  have hXY : X * V = V * Y := by simp only [X, Y, Matrix.smul_mul, Matrix.mul_smul, hH]
  have hpow (k : ℕ) : X ^ k * V = V * Y ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hXY, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map
    (AddMonoidHom.mk' (fun M : Matrix n n ℂ ↦ M * V) fun _ _ ↦ Matrix.add_mul _ _ _)
    (continuous_id.matrix_mul continuous_const)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y).map
    (AddMonoidHom.mk' (fun M : Matrix p p ℂ ↦ V * M) fun _ _ ↦ Matrix.mul_add _ _ _)
    (continuous_const.matrix_mul continuous_id)
  have h3 : HasSum (fun k : ℕ ↦ ((k ! : ℂ)⁻¹ • X ^ k) * V) (e H t * V) := h1
  have h4 : HasSum (fun k : ℕ ↦ V * ((k ! : ℂ)⁻¹ • Y ^ k)) (V * e h t) := h2
  simp only [Matrix.smul_mul, Matrix.mul_smul, hpow] at h3 h4
  exact h3.unique h4

/-- **The determinant of the exponential** `det e^{itH} = e^{it tr H}` of a Hermitian matrix. -/
theorem det_hermitianUnitaryPath {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (e H t).det = Complex.exp (Complex.I * t * H.trace) := by
  have hW : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) ∈ unitaryGroup n ℂ :=
    Unitary.star_mem hH.eigenvectorUnitary.property
  set W := star (hH.eigenvectorUnitary : Matrix n n ℂ) with hWdef
  set D : Matrix n n ℂ := diagonal fun i ↦ (hH.eigenvalues i : ℂ) with hD
  have h1 : H = Wᴴ * D * W := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [hWdef, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact this
  have hdet : (Wᴴ).det * W.det = 1 := by
    rw [← det_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hW, det_one]
  have h2 : (e D t).det = Complex.exp (Complex.I * t * H.trace) := by
    have h3 : (t • Complex.I • D : Matrix n n ℂ) =
        diagonal fun i ↦ Complex.I * t * (hH.eigenvalues i : ℂ) := by
      rw [hD, ← Complex.coe_smul, smul_smul, ← diagonal_smul]
      congr 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hermitianUnitaryPath, h3, exp_diagonal, det_diagonal, hH.trace_eq_sum_eigenvalues,
      Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_eq_exp_ℂ, Pi.coe_exp]
    rfl
  conv_lhs => rw [h1, hermitianUnitaryPath_conjTranspose_mul_mul hW]
  rw [det_mul, det_mul, mul_right_comm, hdet, one_mul, h2]

end Exponential

section Determinant

/-- **The determinant is Lipschitz on contractions.** -/
theorem norm_det_sub_det_le {A B : Matrix p p ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A.det - B.det‖ ≤ (Fintype.card p)! * Fintype.card p * ‖A - B‖ := by
  have hprod (s : Finset p) {a b : p → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
      ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have h1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
          (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
      have h2 : ‖∏ j ∈ s, a j‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ha j
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) h2
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih
  rw [det_apply, det_apply, ← Finset.sum_sub_distrib]
  have hterm (σ : Equiv.Perm p) : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i -
      Equiv.Perm.sign σ • ∏ i, B (σ i) i‖ ≤ Fintype.card p * ‖A - B‖ := by
    have h1 : ‖Equiv.Perm.sign σ • (∏ i, A (σ i) i - ∏ i, B (σ i) i)‖ =
        ‖∏ i, A (σ i) i - ∏ i, B (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_sub_rev]
    rw [← smul_sub, h1]
    refine (hprod Finset.univ (fun i ↦ (norm_apply_le_l2_opNorm A _ _).trans hA)
      fun i ↦ (norm_apply_le_l2_opNorm B _ _).trans hB).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ‖A - B‖ fun i _ ↦
      norm_apply_le_l2_opNorm (A - B) (σ i) i).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]
  refine (norm_sum_le_of_le _ fun σ _ ↦ hterm σ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

end Determinant

omit [DecidableEq n] in
/-- The trace of a Hermitian matrix against a projection is a real number. -/
theorem exists_real_trace_mul {P A : Matrix n n ℂ}
    (hP : IsStarProjection P) (hA : A.IsHermitian) : ∃ x : ℝ, (P * A).trace = x := by
  have h : star (P * A).trace = (P * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, show Pᴴ = P from hP.isSelfAdjoint,
      trace_mul_comm]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp h
  exact ⟨x, hx⟩

omit [DecidableEq n] in
/-- The trace of a Hermitian matrix against a projection is real, hence within `1` of an integer. -/
theorem exists_int_norm_trace_mul_sub_le_one {P A : Matrix n n ℂ} (hP : IsStarProjection P)
    (hA : A.IsHermitian) : ∃ k : ℤ, ‖(P * A).trace - k‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_real_trace_mul hP hA
  refine ⟨round x, ?_⟩
  rw [hx, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_sub_round x]

/-- **A conserved charge in a subspace.** Let `Q` be a Hermitian matrix with integer eigenvalues, in
the form `e^{2πi Q} = 1`, that commutes with a projection `P`. Then `tr(P Q)` is an integer. -/
theorem exists_int_trace_mul_eq {P Q : Matrix n n ℂ} (hP : IsStarProjection P)
    (hQ : Q.IsHermitian) (hone : hermitianUnitaryPath Q (2 * Real.pi) = 1) (hcomm : Commute Q P) :
    ∃ k : ℤ, (P * Q).trace = k := by
  obtain ⟨r, V, hV, hVP⟩ := hP.exists_matrix_range_isometry
  have hint : Q * V = V * (Vᴴ * Q * V) := by
    calc Q * V = Q * (V * Vᴴ) * V := by
          rw [Matrix.mul_assoc Q, Matrix.mul_assoc V, hV, Matrix.mul_one]
      _ = _ := by rw [hVP, hcomm.eq, ← hVP]; simp only [Matrix.mul_assoc]
  have h1 := hermitianUnitaryPath_mul_of_intertwine hint (2 * Real.pi)
  rw [hone, Matrix.one_mul] at h1
  have h2 : hermitianUnitaryPath (Vᴴ * Q * V) (2 * Real.pi) = 1 := by
    have h3 := congrArg (Vᴴ * ·) h1
    simpa only [← Matrix.mul_assoc, hV, Matrix.one_mul] using h3.symm
  have h4 := det_hermitianUnitaryPath (isHermitian_conjTranspose_mul_mul V hQ) (2 * Real.pi)
  rw [h2, det_one] at h4
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h4.symm
  refine ⟨k, ?_⟩
  have h5 : (P * Q).trace = (Vᴴ * Q * V).trace := by
    rw [trace_mul_comm (Vᴴ * Q), ← Matrix.mul_assoc, hVP]
  rw [h5]
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  push_cast at hk
  linear_combination hk

end Matrix
