/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.Kernel
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Channel.Choi.OperatorNormFrobenius
import QICLean.ManyBody.Hamiltonian.NegativeFrequency
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.Exponential.ProjectionCompression

/-!
# Connected correlations in a low-energy spectral patch

Let `P` be the projection onto the eigenvectors of a Hermitian matrix `H` with energies in an
interval of width `w`, below a gap `γ > 2 w`. For matrices `A` and `B` the part `P A (1 - P) B P` of
their product which passes through the high energies is, up to a Gaussian error, the compression of
a commutator `[F, B]`, where `F` is a time average of the Heisenberg evolution of `A`. The
frequencies are shifted by half of the gap, which separates the energy differences inside the patch
from those across the gap.

## Main definitions

* `ManyBody.IsLowEnergyPatch` — the projection onto the lowest energies, of width `w` below a gap.

## Main results

* `ManyBody.IsLowEnergyPatch.norm_connected_le` — the bound on `P A (1 - P) B P` from a
  Lieb–Robinson bound.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: gap`, Proposition
  `prop:clustering` and its proof in the appendix `A:Clustering`.
* Hastings and Koma, arXiv:math-ph/0507008, Section 3, Lemma 3.1.
-/

@[expose] public section

open Matrix GaussianFilter
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A low-energy spectral patch.** The projection `P` is the spectral projection of `H` onto the
energies in an interval of length `w`, and all other energies exceed those by at least `γ`. For the
`p` lowest eigenvalues `E₁ ≤ … ≤ E_p` this is `E_p - E₁ ≤ w` and `E_{p+1} - E_p ≥ γ`. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: gap`, where `w` is called `Δ`; the
condition `γ > 2 Δ` is a separate hypothesis. -/
structure IsLowEnergyPatch (H P : Matrix n n ℂ) (w γ : ℝ) : Prop where
  /-- `P` is an orthogonal projection. -/
  isStarProjection : IsStarProjection P
  /-- `P` commutes with `H`. -/
  commute : Commute H P
  /-- The energies in the patch differ by at most `w`. -/
  width_le : ∀ (a b : ℝ) (v u : n → ℂ), v ≠ 0 → u ≠ 0 → H *ᵥ v = (a : ℂ) • v → P *ᵥ v = v →
    H *ᵥ u = (b : ℂ) • u → P *ᵥ u = u → a - b ≤ w
  /-- The other energies lie above those of the patch by at least `γ`. -/
  gap_le : ∀ (a b : ℝ) (v u : n → ℂ), v ≠ 0 → u ≠ 0 → H *ᵥ v = (a : ℂ) • v → P *ᵥ v = v →
    H *ᵥ u = (b : ℂ) • u → P *ᵥ u = 0 → a + γ ≤ b

omit [DecidableEq n] in
/-- A low-energy patch is a spectral patch separated by its gap. -/
theorem IsLowEnergyPatch.isSpectralPatch {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) : IsSpectralPatch H P γ where
  isStarProjection := hP.isStarProjection
  commute := hP.commute
  separated a b v u hv hu hHv hPv hHu hPu := by
    rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr (hP.gap_le a b v u hv hu hHv hPv hHu hPu)).trans (le_abs_self _)

/-- A frequency shift multiplies the evolution by a phase. -/
private theorem hermitianUnitaryPath_add_smul_one (H : Matrix n n ℂ) (μ t : ℝ) :
    hermitianUnitaryPath (H + (μ : ℂ) • 1) t =
      Complex.exp (Complex.I * (t * μ : ℝ)) • hermitianUnitaryPath H t := by
  have h2 : t • Complex.I • ((μ : ℂ) • 1 : Matrix n n ℂ) =
      algebraMap ℂ _ (Complex.I * (t * μ : ℝ)) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have h1 : hermitianUnitaryPath ((μ : ℂ) • 1 : Matrix n n ℂ) t =
      Complex.exp (Complex.I * (t * μ : ℝ)) • 1 := by
    rw [hermitianUnitaryPath, h2, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      Algebra.algebraMap_eq_smul_one]
  rw [hermitianUnitaryPath_add_of_commute _ _ ((Commute.one_right _).smul_right _), h1,
    mul_smul_comm, mul_one]

/-- **The regularized filter with a frequency shift.** For every shift `μ` there is a matrix `F`
whose elements between eigenvectors of `H` with the energies `E` and `E'` are those of `A`
multiplied by the regularized Gaussian step function at `E + μ - E'`, and whose commutator with `B`
is bounded by a Lieb–Robinson bound for `A` and `B`. It is an off-diagonal block of the filter for
the Hamiltonian `(H + μ) ⊕ H`. Hastings and Koma, arXiv:math-ph/0507008, equation (3.8). -/
private theorem exists_shifted_filter (h : ℝ≥0) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (A B : Matrix n n ℂ) (μ : ℝ) {ε T C v : ℝ} (hε : 0 < ε) (hT : 0 < T) (hC : 0 ≤ C) (hv : 0 ≤ v)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      C * (Real.exp (v * |t|) - 1)) :
    ∃ F : Matrix n n ℂ,
      (∀ (x y : n → ℂ) (E E' : ℝ), H *ᵥ x = (E : ℂ) • x → H *ᵥ y = (E' : ℂ) • y →
        star x ⬝ᵥ (F *ᵥ y) = (kernel h⁻¹ 0 : ℂ) * gaussianCauchyTransform h ε (E + μ - E') *
          (star x ⬝ᵥ (A *ᵥ y))) ∧
      ‖F * B - B * F‖ ≤ kernel h⁻¹ 0 * (C * v * Real.exp (v * T) +
        (4 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * (h : ℝ)))) := by
  set J₁ : Matrix (n ⊕ n) n ℂ := fromRows 1 0 with hJ₁
  set J₂ : Matrix (n ⊕ n) n ℂ := fromRows 0 1 with hJ₂
  have h11 : J₁ᴴ * J₁ = 1 := by
    rw [hJ₁, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  have h22 : J₂ᴴ * J₂ = 1 := by
    rw [hJ₂, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  have h12 : J₁ᴴ * J₂ = 0 := by
    rw [hJ₁, hJ₂, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  have h21 : J₂ᴴ * J₁ = 0 := by
    rw [hJ₁, hJ₂, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  have hn1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one h11
  have hn2 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one h22
  have hsand {J K : Matrix (n ⊕ n) n ℂ} (hJ : ‖J‖ ≤ 1) (hK : ‖K‖ ≤ 1) (M : Matrix n n ℂ) :
      ‖J * M * Kᴴ‖ ≤ ‖M‖ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) hK).trans
      ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hJ))
  have hsand' {J K : Matrix (n ⊕ n) n ℂ} (hJ : ‖J‖ ≤ 1) (hK : ‖K‖ ≤ 1)
      (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) : ‖Jᴴ * M * K‖ ≤ ‖M‖ := by
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hK).trans
      ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)))
    rwa [l2_opNorm_conjTranspose]
  set H₁ : Matrix n n ℂ := H + (μ : ℂ) • 1 with hH₁
  have hH₁H : H₁.IsHermitian := hH.add (isHermitian_one.smul (Complex.conj_ofReal μ))
  set H' := J₁ * H₁ * J₁ᴴ + J₂ * H * J₂ᴴ with hH'
  set A' := J₁ * A * J₂ᴴ with hA'
  set B' := J₁ * B * J₁ᴴ + J₂ * B * J₂ᴴ with hB'
  have hH'H : H'.IsHermitian := by
    rw [IsHermitian, hH']
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, hH₁H.eq, hH.eq,
      Matrix.mul_assoc]
  have hi1 (M N : Matrix n n ℂ) : (J₁ * M * J₁ᴴ + J₂ * N * J₂ᴴ) * J₁ = J₁ * M := by
    rw [Matrix.add_mul, Matrix.mul_assoc _ J₁ᴴ, h11, Matrix.mul_assoc _ J₂ᴴ, h21]
    simp
  have hi2 (M N : Matrix n n ℂ) : (J₁ * M * J₁ᴴ + J₂ * N * J₂ᴴ) * J₂ = J₂ * N := by
    rw [Matrix.add_mul, Matrix.mul_assoc _ J₁ᴴ, h12, Matrix.mul_assoc _ J₂ᴴ, h22]
    simp
  have hj1 (M N : Matrix n n ℂ) : J₁ᴴ * (J₁ * M * J₁ᴴ + J₂ * N * J₂ᴴ) = M * J₁ᴴ := by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, h11, h12, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  have hj2 (M N : Matrix n n ℂ) : J₂ᴴ * (J₁ * M * J₁ᴴ + J₂ * N * J₂ᴴ) = N * J₂ᴴ := by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, h21, h22, Matrix.one_mul, Matrix.zero_mul,
      zero_add]
  -- the evolution of `A'`
  have hev (t : ℝ) : heisenbergEvolution H' t A' =
      Complex.exp (Complex.I * (t * μ : ℝ)) • (J₁ * heisenbergEvolution H t A * J₂ᴴ) := by
    have h1 : hermitianUnitaryPath H' t * J₁ = J₁ * hermitianUnitaryPath H₁ t :=
      hermitianUnitaryPath_mul_of_intertwine (hi1 _ _) t
    have h2 : J₂ᴴ * hermitianUnitaryPath H' (-t) = hermitianUnitaryPath H (-t) * J₂ᴴ := by
      have h3 := congrArg conjTranspose (hermitianUnitaryPath_mul_of_intertwine (hi2 H₁ H) t)
      rwa [conjTranspose_mul, conjTranspose_mul,
        SpectralFilter.hermitianUnitaryPath_conjTranspose hH'H,
        SpectralFilter.hermitianUnitaryPath_conjTranspose hH] at h3
    calc hermitianUnitaryPath H' t * A' * hermitianUnitaryPath H' (-t) =
        (hermitianUnitaryPath H' t * J₁) * A * (J₂ᴴ * hermitianUnitaryPath H' (-t)) := by
          rw [hA']; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, h2, hH₁, hermitianUnitaryPath_add_smul_one, heisenbergEvolution]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hLR' (t : ℝ) : ‖heisenbergEvolution H' t A' * B' - B' * heisenbergEvolution H' t A'‖ ≤
      C * (Real.exp (v * |t|) - 1) := by
    have h1 : heisenbergEvolution H' t A' * B' - B' * heisenbergEvolution H' t A' =
        Complex.exp (Complex.I * (t * μ : ℝ)) • (J₁ * (heisenbergEvolution H t A * B -
          B * heisenbergEvolution H t A) * J₂ᴴ) := by
      have h2 (Y : Matrix n n ℂ) : J₁ * Y * J₂ᴴ * B' = J₁ * (Y * B) * J₂ᴴ := by
        rw [Matrix.mul_assoc _ J₂ᴴ, hB', hj2]
        simp only [Matrix.mul_assoc]
      have h3 (Y : Matrix n n ℂ) : B' * (J₁ * Y * J₂ᴴ) = J₁ * (B * Y) * J₂ᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB', hi1]
        simp only [Matrix.mul_assoc]
      rw [hev, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, h2, h3, Matrix.mul_sub,
        Matrix.sub_mul]
    rw [h1, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact (hsand hn1 hn2 _).trans (hLR t)
  have hAn : ‖A'‖ ≤ ‖A‖ := hsand hn1 hn2 A
  have hBn : ‖B'‖ ≤ 2 * ‖B‖ := by
    refine (norm_add_le _ _).trans ?_
    linarith [hsand hn1 hn1 B, hsand hn2 hn2 B]
  have hcomm := norm_commutator_gaussianNegativeFrequencyOperator_le h hH'H A' B' hε hT hC hv hLR'
  set F' := gaussianNegativeFrequencyOperator h ε H' A'
  refine ⟨J₁ᴴ * F' * J₂, fun x y E E' hx hy ↦ ?_, ?_⟩
  · have hdot (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
        star x ⬝ᵥ ((J₁ᴴ * M * J₂) *ᵥ y) = star (J₁ *ᵥ x) ⬝ᵥ (M *ᵥ (J₂ *ᵥ y)) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hx' : H' *ᵥ (J₁ *ᵥ x) = ((E + μ : ℝ) : ℂ) • (J₁ *ᵥ x) := by
      rw [mulVec_mulVec, hi1, ← mulVec_mulVec, hH₁, add_mulVec, hx, smul_mulVec, one_mulVec,
        ← add_smul, mulVec_smul, Complex.ofReal_add]
    have hy' : H' *ᵥ (J₂ *ᵥ y) = (E' : ℂ) • (J₂ *ᵥ y) := by
      rw [mulVec_mulVec, hi2, ← mulVec_mulVec, hy, mulVec_smul]
    have hAA : J₁ᴴ * A' * J₂ = A := by
      rw [hA', Matrix.mul_assoc J₁, ← Matrix.mul_assoc, h11, Matrix.one_mul, Matrix.mul_assoc, h22,
        Matrix.mul_one]
    rw [hdot, dotProduct_gaussianNegativeFrequencyOperator_mulVec h hH'H A' hε hx' hy', ← hdot, hAA]
  · have h1 : J₁ᴴ * F' * J₂ * B - B * (J₁ᴴ * F' * J₂) = J₁ᴴ * (F' * B' - B' * F') * J₂ := by
      have h2 : B' * J₂ = J₂ * B := hi2 B B
      have h3 : J₁ᴴ * B' = B * J₁ᴴ := hj1 B B
      calc _ = J₁ᴴ * F' * (J₂ * B) - B * J₁ᴴ * F' * J₂ := by simp only [Matrix.mul_assoc]
        _ = J₁ᴴ * F' * (B' * J₂) - J₁ᴴ * B' * F' * J₂ := by rw [h2, h3]
        _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [h1]
    refine (hsand' hn1 hn2 _).trans (hcomm.trans ?_)
    have h2 : 2 * ‖A'‖ * ‖B'‖ ≤ 4 * ‖A‖ * ‖B‖ := by
      calc 2 * ‖A'‖ * ‖B'‖ ≤ 2 * ‖A‖ * (2 * ‖B‖) := by gcongr
        _ = _ := by ring
    have := kernel_nonneg h⁻¹ 0
    gcongr

/-- The product of a row and a column of two matrices, with absolute values. -/
private theorem sum_norm_mul_norm_le (A B : Matrix n n ℂ) (k l : n) :
    ∑ i, ‖A k i‖ * ‖B i l‖ ≤ ‖A‖ * ‖B‖ := by
  have hcol (M : Matrix n n ℂ) (l : n) : √(∑ i, ‖M i l‖ ^ 2) ≤ ‖M‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, sum_column_norm_sq_le_norm_sq M l⟩
  have hrow : √(∑ i, ‖A k i‖ ^ 2) ≤ ‖A‖ := by
    have h := hcol Aᴴ k
    simpa only [conjTranspose_apply, norm_star, l2_opNorm_conjTranspose] using h
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul hrow (hcol B l) (Real.sqrt_nonneg _) (norm_nonneg _))

private theorem norm_conj_le_of_unitary {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) (M : Matrix n n ℂ) :
    ‖Wᴴ * M * W‖ ≤ ‖M‖ := by
  have hW1 : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hW
  have hW1' : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW1).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hW1')))

/-- A Hermitian matrix and a commuting projection have a common orthonormal eigenbasis. -/
private theorem exists_common_eigenbasis {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) :
    ∃ (W : Matrix n n ℂ) (a b : n → ℝ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      P = W * diagonal (fun j ↦ (b j : ℂ)) * Wᴴ ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
      (∀ k, W.col k ≠ 0) ∧ (∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k) ∧
      ∀ k, P *ᵥ W.col k = (b k : ℂ) • W.col k := by
  have hPh : P.IsHermitian := hP.isSelfAdjoint
  have hPP : P * P = P := hP.isIdempotentElem.eq
  obtain ⟨W, a, b, hW, hW', hHd, hPd⟩ : ∃ (W : Matrix n n ℂ) (a b : n → ℝ), Wᴴ * W = 1 ∧
      W * Wᴴ = 1 ∧ H = W * diagonal (fun j ↦ (a j : ℂ)) * Wᴴ ∧
        P = W * diagonal (fun j ↦ (b j : ℂ)) * Wᴴ := by
    obtain ⟨W, c, hW, hW', h⟩ := exists_unitary_diagonal_of_pairwise_commute
      (fun i : Bool ↦ if i then H else P) (by rintro (_ | _) <;> simpa)
      (by
        rintro (_ | _) (_ | _)
        exacts [Commute.refl _, hc.symm, hc, Commute.refl _])
    exact ⟨W, c true, c false, hW, hW', h true, h false⟩
  have hcol {M : Matrix n n ℂ} {c : n → ℝ} (hM : M = W * diagonal (fun j ↦ (c j : ℂ)) * Wᴴ)
      (k : n) : M *ᵥ W.col k = (c k : ℂ) • W.col k := by
    have h1 : M * W = W * diagonal (fun j ↦ (c j : ℂ)) := by rw [hM, mul_assoc, hW, mul_one]
    ext i
    have h2 := congrFun (congrFun h1 i) k
    rw [mul_diagonal, mul_comm] at h2
    exact h2
  have hne (k : n) : W.col k ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hW k) k
    rw [Matrix.mul_apply, one_apply_eq] at h1
    refine zero_ne_one (α := ℂ) (Eq.trans (Finset.sum_eq_zero fun i _ ↦ ?_).symm h1)
    rw [show W i k = 0 from congrFun h0 i, mul_zero]
  set D : Matrix n n ℂ := diagonal (fun j ↦ (b j : ℂ)) with hD
  have hDD : D * D = D := by
    have h1 : Wᴴ * P * W = D := by
      rw [hPd, mul_assoc, mul_assoc, hW, mul_one, ← mul_assoc, hW, one_mul]
    calc D * D = Wᴴ * P * (W * Wᴴ) * P * W := by rw [← h1]; simp only [mul_assoc]
      _ = D := by rw [hW', mul_one, mul_assoc Wᴴ, hPP, h1]
  have hb (k : n) : b k = 0 ∨ b k = 1 := by
    have h1 := congrFun (congrFun hDD k) k
    rw [hD, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h1
    have h2 : b k * b k = b k := by exact_mod_cast h1
    rcases eq_or_ne (b k) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (h2.trans (mul_one _).symm))
  exact ⟨W, a, b, hW, hW', hPd, hb, hne, hcol hHd, hcol hPd⟩

/-- The matrix elements of `A (1 - P) B` between two eigenvectors of the patch. -/
private theorem norm_patch_entry_le {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) {q η T C v : ℝ} (hq : 0 < q) (hη : 0 < η)
    (hηγ : η ≤ γ / 2 - w) (hT : 0 < T) (hC : 0 ≤ C) (hv : 0 ≤ v) (A B : Matrix n n ℂ)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      C * (Real.exp (v * |t|) - 1)) {W : Matrix n n ℂ} {a b : n → ℝ} (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) (hb : ∀ k, b k = 0 ∨ b k = 1) (hne : ∀ k, W.col k ≠ 0)
    (hHv : ∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k)
    (hPv : ∀ k, P *ᵥ W.col k = (b k : ℂ) • W.col k) {k l : n} (hk : b k = 1) (hl : b l = 1) :
    ‖∑ i, (Wᴴ * A * W) k i * ((1 - b i : ℝ) : ℂ) * (Wᴴ * B * W) i l‖ ≤
      2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) +
        kernel (q / η ^ 2).toNNReal⁻¹ 0 * (C * v * Real.exp (v * T) +
          (4 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * ((q / η ^ 2).toNNReal : ℝ)))) := by
  have hnorm := norm_conj_le_of_unitary hW
  set A' := Wᴴ * A * W with hA'
  set B' := Wᴴ * B * W with hB'
  set K : ℝ := kernel (q / η ^ 2).toNNReal⁻¹ 0 * (C * v * Real.exp (v * T) +
    (4 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * ((q / η ^ 2).toNNReal : ℝ)))) with hK
  set c : ℝ → ℝ := gaussianNegativeFrequencyCutoff q η with hc
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ ∑ i,
      (((kernel (q / η ^ 2).toNNReal⁻¹ 0 : ℂ) *
          gaussianCauchyTransform (q / η ^ 2).toNNReal ε (a k + γ / 2 - a i) * A' k i) * B' i l -
        B' k i * ((kernel (q / η ^ 2).toNNReal⁻¹ 0 : ℂ) *
          gaussianCauchyTransform (q / η ^ 2).toNNReal ε (a i + γ / 2 - a l) * A' i l)))
      (𝓝[>] 0) (𝓝 (∑ i, (((c (a k + γ / 2 - a i) : ℂ) * A' k i) * B' i l -
        B' k i * ((c (a i + γ / 2 - a l) : ℂ) * A' i l)))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (((tendsto_normalized_gaussianCauchyTransform_cutoff hq hη _).mul_const _).mul_const
      _).sub (((tendsto_normalized_gaussianCauchyTransform_cutoff hq hη _).mul_const _).const_mul
        _)
  have hz : ‖∑ i, (((c (a k + γ / 2 - a i) : ℂ) * A' k i) * B' i l -
      B' k i * ((c (a i + γ / 2 - a l) : ℂ) * A' i l))‖ ≤ K := by
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨F, hF, hFB⟩ := exists_shifted_filter (q / η ^ 2).toNNReal hH A B (γ / 2) hε hT hC hv
      hLR
    have hFe (i j : n) : (Wᴴ * F * W) i j = (kernel (q / η ^ 2).toNNReal⁻¹ 0 : ℂ) *
        gaussianCauchyTransform (q / η ^ 2).toNNReal ε (a i + γ / 2 - a j) * A' i j := by
      rw [hA', ← star_eq_conjTranspose]
      refine (SpectralFilter.star_mul_mul_apply W F i j).trans ?_
      refine (hF _ _ _ _ (hHv i) (hHv j)).trans ?_
      exact congrArg _ (SpectralFilter.star_mul_mul_apply W A i j).symm
    have h1 : Wᴴ * (F * B - B * F) * W = Wᴴ * F * W * B' - B' * (Wᴴ * F * W) := by
      have h2 (M N : Matrix n n ℂ) : Wᴴ * M * W * (Wᴴ * N * W) = Wᴴ * (M * N) * W := by
        calc _ = Wᴴ * M * (W * Wᴴ) * N * W := by simp only [mul_assoc]
          _ = _ := by rw [hW', mul_one]; simp only [mul_assoc]
      rw [hB', h2, h2, mul_sub, sub_mul]
    have h3 := ((norm_apply_le_l2_opNorm _ k l).trans (hnorm (F * B - B * F))).trans hFB
    rw [h1, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib] at h3
    simpa only [hFe] using h3
  -- the multiplier separates the energies
  have he := (Real.exp_pos (-q / 2)).le
  have hin (i : n) (hi : b i = 1) : η ≤ a k + γ / 2 - a i ∧ η ≤ a i + γ / 2 - a l := by
    have hPi (j : n) (hj : b j = 1) : P *ᵥ W.col j = W.col j := by rw [hPv, hj]; simp
    have h1 := hP.width_le _ _ _ _ (hne i) (hne k) (hHv i) (hPi i hi) (hHv k) (hPi k hk)
    have h2 := hP.width_le _ _ _ _ (hne l) (hne i) (hHv l) (hPi l hl) (hHv i) (hPi i hi)
    constructor <;> linarith
  have hout (i : n) (hi : b i = 0) : a k + γ / 2 - a i ≤ -η ∧ η ≤ a i + γ / 2 - a l := by
    have hPi (j : n) (hj : b j = 1) : P *ᵥ W.col j = W.col j := by rw [hPv, hj]; simp
    have h0 : P *ᵥ W.col i = 0 := by rw [hPv, hi]; simp
    have h1 := hP.gap_le _ _ _ _ (hne k) (hne i) (hHv k) (hPi k hk) (hHv i) h0
    have h2 := hP.gap_le _ _ _ _ (hne l) (hne i) (hHv l) (hPi l hl) (hHv i) h0
    have h3 := hP.width_le _ _ _ _ (hne k) (hne k) (hHv k) (hPi k hk) (hHv k) (hPi k hk)
    constructor <;> linarith
  have hterm (i : n) : ‖A' k i * ((1 - b i : ℝ) : ℂ) * B' i l -
      (((c (a k + γ / 2 - a i) : ℂ) * A' k i) * B' i l -
        B' k i * ((c (a i + γ / 2 - a l) : ℂ) * A' i l))‖ ≤
      Real.exp (-q / 2) * (‖A' k i‖ * ‖B' i l‖) + Real.exp (-q / 2) * (‖B' k i‖ * ‖A' i l‖) := by
    have h1 : |1 - b i - c (a k + γ / 2 - a i)| ≤ Real.exp (-q / 2) := by
      rcases hb i with hi | hi
      · rw [hi, sub_zero]
        exact abs_one_sub_gaussianNegativeFrequencyCutoff_le_exp_of_gap hq hη (hout i hi).1
      · rw [hi, sub_self, zero_sub, abs_neg,
          abs_of_nonneg (gaussianNegativeFrequencyCutoff_nonneg _ _ _)]
        exact gaussianNegativeFrequencyCutoff_le_exp_of_gap hq hη (hin i hi).1
    have h2 : |c (a i + γ / 2 - a l)| ≤ Real.exp (-q / 2) := by
      rw [abs_of_nonneg (gaussianNegativeFrequencyCutoff_nonneg _ _ _)]
      refine gaussianNegativeFrequencyCutoff_le_exp_of_gap hq hη ?_
      rcases hb i with hi | hi
      exacts [(hout i hi).2, (hin i hi).2]
    have h3 : A' k i * ((1 - b i : ℝ) : ℂ) * B' i l -
        (((c (a k + γ / 2 - a i) : ℂ) * A' k i) * B' i l -
          B' k i * ((c (a i + γ / 2 - a l) : ℂ) * A' i l)) =
        ((1 - b i - c (a k + γ / 2 - a i) : ℝ) : ℂ) * (A' k i * B' i l) +
          (c (a i + γ / 2 - a l) : ℂ) * (B' k i * A' i l) := by
      push_cast
      ring
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
      gcongr
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
      gcongr
  have hdiff := norm_sum_le_of_le Finset.univ fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hdiff
  have h4 := sum_norm_mul_norm_le A' B' k l
  have h5 := sum_norm_mul_norm_le B' A' k l
  have h6 : ‖A'‖ * ‖B'‖ ≤ ‖A‖ * ‖B‖ := by
    gcongr
    exacts [hnorm A, hnorm B]
  have h7 : Real.exp (-q / 2) * ∑ i, ‖A' k i‖ * ‖B' i l‖ ≤
      Real.exp (-q / 2) * (‖A‖ * ‖B‖) := by gcongr; exact h4.trans h6
  have h8 : Real.exp (-q / 2) * ∑ i, ‖B' k i‖ * ‖A' i l‖ ≤
      Real.exp (-q / 2) * (‖A‖ * ‖B‖) := by
    gcongr
    rw [mul_comm] at h6
    exact h5.trans h6
  have h9 := norm_sub_norm_le (∑ i, A' k i * ((1 - b i : ℝ) : ℂ) * B' i l)
    (∑ i, (((c (a k + γ / 2 - a i) : ℂ) * A' k i) * B' i l -
      B' k i * ((c (a i + γ / 2 - a l) : ℂ) * A' i l)))
  linarith

/-- **Correlations through the high energies.** Let `P` be a low-energy patch of `H` of width `w`
below a gap `γ`, and `0 < η ≤ γ / 2 - w`. If `‖[A(t), B]‖ ≤ C (e^{v |t|} - 1)` for the Heisenberg
evolution, then for all `q, T > 0`, with `h = q / η²`, the norm `‖P A (1 - P) B P‖` is at most
`(tr P)² (2 e^{-q/2} ‖A‖ ‖B‖ + c_h (C v e^{v T} + (4 ‖A‖ ‖B‖ / T) e^{-T²/(2h)}))`, where `c_h` is
the density at the origin of the Gaussian of variance `1 / h`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, proof of Proposition `prop:clustering`, with the Gaussian filter of Hastings and
Koma in place of the filter `g`. -/
theorem IsLowEnergyPatch.norm_connected_le {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) {q η T C v : ℝ} (hq : 0 < q) (hη : 0 < η)
    (hηγ : η ≤ γ / 2 - w) (hT : 0 < T) (hC : 0 ≤ C) (hv : 0 ≤ v) (A B : Matrix n n ℂ)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      C * (Real.exp (v * |t|) - 1)) :
    ‖P * A * (1 - P) * B * P‖ ≤ P.trace.re ^ 2 * (2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) +
      kernel (q / η ^ 2).toNNReal⁻¹ 0 * (C * v * Real.exp (v * T) +
        (4 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * ((q / η ^ 2).toNNReal : ℝ))))) := by
  classical
  obtain ⟨W, a, b, hW, hW', hPd, hb, hne, hHv, hPv⟩ :=
    exists_common_eigenbasis hH hP.isStarProjection hP.commute
  set D : Matrix n n ℂ := diagonal (fun j ↦ (b j : ℂ)) with hD
  have htr : P.trace.re = ∑ k, b k := by
    rw [hPd, trace_mul_comm, ← mul_assoc, hW, one_mul, trace_diagonal]
    simp
  -- the matrices in the common eigenbasis
  set A' := Wᴴ * A * W with hA'
  set B' := Wᴴ * B * W with hB'
  set K : ℝ := kernel (q / η ^ 2).toNNReal⁻¹ 0 * (C * v * Real.exp (v * T) +
    (4 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * ((q / η ^ 2).toNNReal : ℝ)))) with hK
  have hK0 : 0 ≤ K := by
    have := kernel_nonneg (q / η ^ 2).toNNReal⁻¹ 0
    positivity
  -- summation over the entries
  set E : Matrix n n ℂ := D * A' * (1 - D) * B' * D with hE
  have hPE : P * A * (1 - P) * B * P = W * E * Wᴴ := by
    have h1 : W * (1 - D) * Wᴴ = 1 - P := by rw [mul_sub, sub_mul, mul_one, hW', ← hPd]
    calc P * A * (1 - P) * B * P = W * D * Wᴴ * A * (W * (1 - D) * Wᴴ) * B * (W * D * Wᴴ) := by
          rw [h1, ← hPd]
      _ = _ := by rw [hE, hA', hB']; simp only [mul_assoc]
  have hEe (k l : n) : ‖E k l‖ ≤ b k * b l * (2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) + K) := by
    have h1 : E k l = (b k : ℂ) * (∑ i, A' k i * ((1 - b i : ℝ) : ℂ) * B' i l) * b l := by
      have h2 : (1 : Matrix n n ℂ) - D = diagonal fun i ↦ ((1 - b i : ℝ) : ℂ) := by
        rw [hD, ← diagonal_one, diagonal_sub]
        push_cast
        rfl
      rw [hE, hD, mul_diagonal, mul_assoc (diagonal _ : Matrix n n ℂ),
        mul_assoc (diagonal _ : Matrix n n ℂ), diagonal_mul, ← hD, h2, Matrix.mul_apply]
      simp only [mul_diagonal]
    rcases hb k with hk | hk
    · rw [h1, hk]; simp
    rcases hb l with hl | hl
    · rw [h1, hl]; simp
    rw [h1, hk, hl]
    rw [Complex.ofReal_one, one_mul, mul_one, mul_one, one_mul]
    exact norm_patch_entry_le hP hH hq hη hηγ hT hC hv A B hLR hW hW' hb hne hHv hPv hk hl
  have hEn : ‖E‖ ≤ ∑ k, ∑ l, ‖E k l‖ := by
    refine (l2_opNorm_le_sum_norm_entry E).trans (Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (l2_opNorm_single_one k l).le
  rw [hPE]
  calc ‖W * E * Wᴴ‖ ≤ ‖E‖ := by
        have h1 := norm_conj_le_of_unitary (W := Wᴴ) (by rwa [conjTranspose_conjTranspose]) E
        rwa [conjTranspose_conjTranspose] at h1
    _ ≤ ∑ k, ∑ l, b k * b l * (2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) + K) :=
        hEn.trans (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hEe k l)
    _ = _ := by
        rw [htr, sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]

end ManyBody
