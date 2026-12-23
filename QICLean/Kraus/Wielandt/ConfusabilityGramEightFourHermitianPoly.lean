/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hermitian quartic singularity and quadratic eigenvector extraction

Provides the elementary Hermitian matrix-polynomial tools used to close the degenerate
\(4\mathrm{B}\)-\(0\mathrm{a}\) branch at \((8, 4)\):

1. **Entrywise quadratic-form bound (`Kraus.abs_re_dotProduct_mulVec_le`):** for any
   \(M \in M_n(\mathbb{C})\) and \(v \in \mathbb{C}^n\),
   \(\bigl|\operatorname{Re}(\bar v \cdot M v)\bigr| \le
   \bigl(\sum_{i, j} \|M_{ij}\|\bigr) \sum_k \|v_k\|^2\).
2. **Positive singular point of a Hermitian quartic
   (`Kraus.exists_pos_singular_of_hermitian_quartic`):** for Hermitian matrices
   \(H_0, H_1, H_2, H_3 \in M_4(\mathbb{C})\) with \(H_0\) strictly positive definite, the
   monic-negative quartic pencil
   \(H(s) = H_0 + s H_1 + s^2 H_2 + s^3 H_3 - s^4 I_4\) becomes singular at the positive
   infimum \(s_0 = \inf\{s > 0 : \exists v \neq 0,\, \operatorname{Re}(\bar v \cdot H(s) v) \le 0\}
   > 0\), yielding a nonzero vector \(u\) with \(H(s_0) u = 0\).
3. **Quadratic matrix-polynomial eigenvector extraction
   (`Kraus.exists_eigenvector_root_of_quad_eval_mulVec_eq_zero`):** if
   \((a M^2 + b M + c_0 I_4) u = 0\) with \(a \neq 0\) and \(u \neq 0\), factoring the complex
   quadratic yields a root \(x_1 \in \mathbb{C}\) and nonzero eigenvector \(w\) of \(M\) with
   \(M w = x_1 w\) and \(a x_1^2 + b x_1 + c_0 = 0\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the Hermitian quartic singularity
and quadratic eigenvector tools for closing the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\)
branch at \((8, 4)\); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.abs_re_dotProduct_mulVec_le`
* `Kraus.exists_pos_singular_of_hermitian_quartic`
* `Kraus.exists_eigenvector_root_of_quad_eval_mulVec_eq_zero`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

/-! ### Entrywise quadratic-form Lipschitz bound -/

/-- **Entrywise quadratic-form bound.** For every \(M \in M_n(\mathbb{C})\) and
\(v \in \mathbb{C}^n\),
\(\bigl|\operatorname{Re}(\bar v \cdot M v)\bigr| \le
\bigl(\sum_{i, j} \|M_{ij}\|\bigr) \sum_k \|v_k\|^2\). -/
lemma abs_re_dotProduct_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    |(star v ⬝ᵥ M *ᵥ v).re| ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) * (∑ k : Fin n, ‖v k‖ ^ 2) := by
  have hsum_eq : star v ⬝ᵥ M *ᵥ v = ∑ i : Fin n, ∑ j : Fin n, star (v i) * M i j * v j := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod_le : ∀ i j : Fin n, ‖v i‖ * ‖v j‖ ≤ ∑ k : Fin n, ‖v k‖ ^ 2 := fun i j ↦ by
    have hi : ‖v i‖ ^ 2 ≤ ∑ k : Fin n, ‖v k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hj : ‖v j‖ ^ 2 ≤ ∑ k : Fin n, ‖v k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
  calc |(star v ⬝ᵥ M *ᵥ v).re|
      ≤ ‖star v ⬝ᵥ M *ᵥ v‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : Fin n, ∑ j : Fin n, star (v i) * M i j * v j‖ := by rw [hsum_eq]
    _ ≤ ∑ i : Fin n, ‖∑ j : Fin n, star (v i) * M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖star (v i) * M i j * v j‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ * (∑ k : Fin n, ‖v k‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star]
        have h1 : ‖v i‖ * ‖M i j‖ * ‖v j‖ = ‖M i j‖ * (‖v i‖ * ‖v j‖) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_left (hprod_le i j) (norm_nonneg _)
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) * (∑ k : Fin n, ‖v k‖ ^ 2) := by
        simp only [Finset.sum_mul]

/-! ### Positive singular point of a Hermitian quartic pencil -/

private lemma star_dotProduct_hermitian_im_zero {H : Mat4} (hH : H.IsHermitian) (v : Fin 4 → ℂ) :
    (star v ⬝ᵥ H *ᵥ v).im = 0 := by
  have hstar : star (star v ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ v := by
    calc star (star v ⬝ᵥ H *ᵥ v)
        = star (H *ᵥ v) ⬝ᵥ v := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by rw [star_mulVec]
      _ = star v ⬝ᵥ Hᴴ *ᵥ v := (dotProduct_mulVec (star v) Hᴴ v).symm
      _ = star v ⬝ᵥ H *ᵥ v := by rw [hH.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma dotProduct_star_self_eq_sum_norm_sq (v : Fin 4 → ℂ) :
    star v ⬝ᵥ v = ((∑ k : Fin 4, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma exists_pos_quad_lb_of_eigenvalues_pos {A : Mat4} (hA : A.IsHermitian)
    (heig_pos : ∀ r : Fin 4, 0 < hA.eigenvalues r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v : Fin 4 → ℂ, μ * (∑ k : Fin 4, ‖v k‖ ^ 2) ≤ (star v ⬝ᵥ A *ᵥ v).re := by
  let U : Mat4 := hA.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.spectral_theorem
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ heig_pos r
  have hμ_le : ∀ r : Fin 4, μ ≤ hA.eigenvalues r := fun r ↦ Finset.inf'_le _ (Finset.mem_univ r)
  refine ⟨μ, hμ_pos, fun v ↦ ?_⟩
  let w : Fin 4 → ℂ := Uᴴ *ᵥ v
  have hwnorm : ∑ r : Fin 4, ‖w r‖ ^ 2 = ∑ k : Fin 4, ‖v k‖ ^ 2 := by
    have hC : ((∑ r : Fin 4, ‖w r‖ ^ 2 : ℝ) : ℂ) = ((∑ k : Fin 4, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← dotProduct_star_self_eq_sum_norm_sq, ← dotProduct_star_self_eq_sum_norm_sq]
      calc star w ⬝ᵥ w = (star v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by
              simp only [w, star_mulVec, conjTranspose_conjTranspose]
        _ = star v ⬝ᵥ (U * Uᴴ) *ᵥ v := by
              rw [← dotProduct_mulVec (star v) U (Uᴴ *ᵥ v), mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hUUh, one_mulVec]
    exact_mod_cast hC
  have hre_spec : (star v ⬝ᵥ A *ᵥ v).re = ∑ r : Fin 4, hA.eigenvalues r * ‖w r‖ ^ 2 := by
    have hC : star v ⬝ᵥ A *ᵥ v = ((∑ r : Fin 4, hA.eigenvalues r * ‖w r‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hspec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        show star v ᵥ* U = star w by simp only [w, star_mulVec, conjTranspose_conjTranspose]]
      simp only [mulVec_diagonal, dotProduct, Pi.star_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ (w r)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]
  rw [hre_spec, ← hwnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hμ_le r) (sq_nonneg _)

private lemma exists_mulVec_eq_zero_of_eigenvalue_eq_zero {A : Mat4} (hA : A.IsHermitian)
    {r₀ : Fin 4} (hr₀ : hA.eigenvalues r₀ = 0) : ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ A *ᵥ u = 0 := by
  let U : Mat4 := hA.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.spectral_theorem
  let u : Fin 4 → ℂ := U.col r₀
  have hune : u ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 := congrFun (congrFun hUhU r₀) r₀
    rw [Matrix.mul_apply, one_apply_eq] at h1
    have h2 : ∑ k : Fin 4, Uᴴ r₀ k * U k r₀ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by have hk : U k r₀ = 0 := congrFun h0 k; rw [hk, mul_zero]
    rw [h2] at h1; exact h1.symm
  have hAu : A *ᵥ u = 0 := by
    have hAU : A * U = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hUhU, Matrix.mul_one]
    have hcol : A *ᵥ u = (A * U).col r₀ := by ext i; rfl
    rw [hcol, hAU]; ext i
    simp [Matrix.col_apply, mul_diagonal, hr₀]
  exact ⟨u, hune, hAu⟩

private lemma quartic_real_nonpos_large (a₀ a₁ a₂ a₃ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ a₀ + R * a₁ + R ^ 2 * a₂ + R ^ 3 * a₃ - R ^ 4 ≤ 0 := by
  let R : ℝ := 1 + |a₀| + |a₁| + |a₂| + |a₃|
  have hR1 : 1 ≤ R := by
    have h0 := abs_nonneg a₀; have h1 := abs_nonneg a₁
    have h2 := abs_nonneg a₂; have h3 := abs_nonneg a₃
    dsimp only [R]; linarith only [h0, h1, h2, h3]
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hR2 : R ≤ R ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hR0 hR1
  have hR3 : R ^ 2 ≤ R ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg R) hR1
  have h1R3 : 1 ≤ R ^ 3 := hR1.trans (hR2.trans hR3)
  refine ⟨R, zero_lt_one.trans_le hR1, ?_⟩
  have h0 : a₀ ≤ |a₀| * R ^ 3 := (le_abs_self a₀).trans (le_mul_of_one_le_right (abs_nonneg _) h1R3)
  have h1 : R * a₁ ≤ |a₁| * R ^ 3 :=
    (mul_le_mul_of_nonneg_left (le_abs_self a₁) hR0).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hR2.trans hR3) (abs_nonneg _)
  have h2 : R ^ 2 * a₂ ≤ |a₂| * R ^ 3 :=
    (mul_le_mul_of_nonneg_left (le_abs_self a₂) (sq_nonneg R)).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hR3 (abs_nonneg _)
  have h3 : R ^ 3 * a₃ ≤ |a₃| * R ^ 3 := by
    rw [mul_comm |a₃|]; exact mul_le_mul_of_nonneg_left (le_abs_self a₃) (pow_nonneg hR0 3)
  have h4 : (1 + |a₀| + |a₁| + |a₂| + |a₃|) * R ^ 3 = R ^ 4 := by dsimp only [R]; ring
  have hR3_nn : 0 ≤ R ^ 3 := pow_nonneg hR0 3
  linarith only [h0, h1, h2, h3, h4, hR3_nn]

private lemma quartic_real_pos_of_small {a₀ a₁ a₂ a₃ N δ L₁ L₂ L₃ s : ℝ}
    (hδ : 0 < δ) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hN : 0 < N)
    (hs_pos : 0 < s) (hs1 : s < 1) (hsC : s * (L₁ + L₂ + L₃ + 1) < δ / 2)
    (h0 : δ * N ≤ a₀) (h1 : -(L₁ * N) ≤ a₁) (h2 : -(L₂ * N) ≤ a₂) (h3 : -(L₃ * N) ≤ a₃) :
    0 < a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ - s ^ 4 * N := by
  have hs2 : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_right hs_pos.le hs1.le
  have hs3 : s ^ 3 ≤ s := by
    rw [pow_succ]; exact (mul_le_mul_of_nonneg_right hs2 hs_pos.le).trans (by rwa [← sq])
  have hs4 : s ^ 4 ≤ s := by
    rw [pow_succ]; exact (mul_le_mul_of_nonneg_right hs3 hs_pos.le).trans (by rwa [← sq])
  have hb1 : -(s * (L₁ * N)) ≤ s * a₁ := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h1 hs_pos.le
  have hb2 : -(s * (L₂ * N)) ≤ s ^ 2 * a₂ := by
    have h2a : -(s ^ 2 * (L₂ * N)) ≤ s ^ 2 * a₂ := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    have h2b : s ^ 2 * (L₂ * N) ≤ s * (L₂ * N) :=
      mul_le_mul_of_nonneg_right hs2 (mul_nonneg hL₂ hN.le)
    linarith
  have hb3 : -(s * (L₃ * N)) ≤ s ^ 3 * a₃ := by
    have h3a : -(s ^ 3 * (L₃ * N)) ≤ s ^ 3 * a₃ := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hs_pos.le 3)
    have h3b : s ^ 3 * (L₃ * N) ≤ s * (L₃ * N) :=
      mul_le_mul_of_nonneg_right hs3 (mul_nonneg hL₃ hN.le)
    linarith
  have h4b : s ^ 4 * N ≤ s * N := mul_le_mul_of_nonneg_right hs4 hN.le
  have hpos : 0 < (δ - s * (L₁ + L₂ + L₃ + 1)) * N := mul_pos (by linarith) hN
  have hlin : (δ - s * (L₁ + L₂ + L₃ + 1)) * N =
      δ * N - s * (L₁ * N) - s * (L₂ * N) - s * (L₃ * N) - s * N := by ring
  linarith

private lemma quartic_real_neg_left {a₀ a₁ a₂ a₃ N s₀ : ℝ}
    (hs₀ : 0 < s₀) (hN : 0 < N)
    (hlt : a₀ + s₀ * a₁ + s₀ ^ 2 * a₂ + s₀ ^ 3 * a₃ - s₀ ^ 4 * N < 0) :
    ∃ s : ℝ, 0 < s ∧ s < s₀ ∧ a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ - s ^ 4 * N ≤ 0 := by
  let M : ℝ := |a₁| + 2 * s₀ * |a₂| + 3 * s₀ ^ 2 * |a₃| + 4 * s₀ ^ 3 * N + 1
  have hM_pos : 0 < M := by
    have h1 := abs_nonneg a₁
    have h2 : 0 ≤ 2 * s₀ * |a₂| := mul_nonneg (by linarith only [hs₀]) (abs_nonneg _)
    have h3 : 0 ≤ 3 * s₀ ^ 2 * |a₃| := mul_nonneg (by positivity) (abs_nonneg _)
    have h4 : 0 ≤ 4 * s₀ ^ 3 * N := mul_nonneg (by positivity) hN.le
    dsimp only [M]; linarith only [h1, h2, h3, h4]
  let val : ℝ := a₀ + s₀ * a₁ + s₀ ^ 2 * a₂ + s₀ ^ 3 * a₃ - s₀ ^ 4 * N
  have hval_neg : val < 0 := hlt
  let d : ℝ := min (s₀ / 2) ((-val) / (2 * M))
  have hd_pos : 0 < d :=
    lt_min (half_pos hs₀) (div_pos (neg_pos.mpr hval_neg) (by linarith only [hM_pos]))
  let s : ℝ := s₀ - d
  have hs_pos : 0 < s := by
    have h1 : d ≤ s₀ / 2 := min_le_left _ _
    dsimp only [s]; linarith only [hs₀, h1]
  have hs_lt : s < s₀ := by dsimp only [s]; linarith only [hd_pos]
  have hdM : M * d ≤ (-val) / 2 := by
    have h1 : d ≤ (-val) / (2 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * M by linarith only [hM_pos])
    rw [mul_div_cancel₀ _ (by linarith only [hM_pos])] at h2; linarith only [h2]
  have h1 : (s - s₀) * a₁ ≤ |a₁| * d := by
    rw [show (s - s₀) * a₁ = d * (-a₁) by dsimp only [s]; ring, mul_comm |a₁| d]
    exact mul_le_mul_of_nonneg_left (neg_le_abs a₁) hd_pos.le
  have h2 : (s ^ 2 - s₀ ^ 2) * a₂ ≤ (2 * s₀ * |a₂|) * d := by
    rw [show (s ^ 2 - s₀ ^ 2) * a₂ = d * (s + s₀) * (-a₂) by dsimp only [s]; ring]
    calc d * (s + s₀) * (-a₂) ≤ d * (s + s₀) * |a₂| :=
          mul_le_mul_of_nonneg_left (neg_le_abs a₂)
            (mul_nonneg hd_pos.le (by linarith only [hs_pos, hs₀]))
      _ ≤ d * (2 * s₀) * |a₂| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hs_lt]) hd_pos.le) (abs_nonneg a₂)
      _ = (2 * s₀ * |a₂|) * d := by ring
  have hsq : s ^ 2 ≤ s₀ ^ 2 := pow_le_pow_left₀ hs_pos.le hs_lt.le 2
  have hss : s * s₀ ≤ s₀ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hs_lt.le hs₀.le
  have h3 : (s ^ 3 - s₀ ^ 3) * a₃ ≤ (3 * s₀ ^ 2 * |a₃|) * d := by
    rw [show (s ^ 3 - s₀ ^ 3) * a₃ = d * (s ^ 2 + s * s₀ + s₀ ^ 2) * (-a₃) by dsimp only [s]; ring]
    calc d * (s ^ 2 + s * s₀ + s₀ ^ 2) * (-a₃)
        ≤ d * (s ^ 2 + s * s₀ + s₀ ^ 2) * |a₃| :=
          mul_le_mul_of_nonneg_left (neg_le_abs a₃) (mul_nonneg hd_pos.le (by positivity))
      _ ≤ d * (3 * s₀ ^ 2) * |a₃| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hsq, hss]) hd_pos.le) (abs_nonneg a₃)
      _ = (3 * s₀ ^ 2 * |a₃|) * d := by ring
  have h4 : (s₀ ^ 4 - s ^ 4) * N ≤ (4 * s₀ ^ 3 * N) * d := by
    have h2a : s₀ ^ 2 * s ≤ s₀ ^ 3 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hs_lt.le (sq_nonneg s₀)
    have h2b : s₀ * s ^ 2 ≤ s₀ ^ 3 := by
      rw [pow_succ' s₀ 2]; exact mul_le_mul_of_nonneg_left hsq hs₀.le
    have h2c : s ^ 3 ≤ s₀ ^ 3 := pow_le_pow_left₀ hs_pos.le hs_lt.le 3
    rw [show (s₀ ^ 4 - s ^ 4) * N =
      d * (s₀ ^ 3 + s₀ ^ 2 * s + s₀ * s ^ 2 + s ^ 3) * N by dsimp only [s]; ring]
    calc d * (s₀ ^ 3 + s₀ ^ 2 * s + s₀ * s ^ 2 + s ^ 3) * N
        ≤ d * (4 * s₀ ^ 3) * N := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [h2a, h2b, h2c]) hd_pos.le) hN.le
      _ = (4 * s₀ ^ 3 * N) * d := by ring
  have hMe : M * d = |a₁| * d + (2 * s₀ * |a₂|) * d + (3 * s₀ ^ 2 * |a₃|) * d +
      (4 * s₀ ^ 3 * N) * d + d := by dsimp only [M]; ring
  have hsub : (a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ - s ^ 4 * N) - val =
      (s - s₀) * a₁ + (s ^ 2 - s₀ ^ 2) * a₂ + (s ^ 3 - s₀ ^ 3) * a₃ + (s₀ ^ 4 - s ^ 4) * N := by
    dsimp only [val]; ring
  exact ⟨s, hs_pos, hs_lt, by linarith only [h1, h2, h3, h4, hMe, hsub, hdM, hd_pos, hval_neg]⟩

private lemma quartic_real_pos_right {a₀ a₁ a₂ a₃ N μ L₁ L₂ L₃ s₀ s : ℝ}
    (hs₀ : 0 < s₀) (hμ : 0 < μ) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hN : 0 < N)
    (hs_ge : s₀ ≤ s) (hs_ub : s ≤ s₀ + 1)
    (hsK : (s - s₀) * (L₁ + 2 * (s₀ + 1) * L₂ + 3 * (s₀ + 1) ^ 2 * L₃ + 4 * (s₀ + 1) ^ 3 + 1) <
      μ / 2)
    (hlb : μ * N ≤ a₀ + s₀ * a₁ + s₀ ^ 2 * a₂ + s₀ ^ 3 * a₃ - s₀ ^ 4 * N)
    (h1 : -a₁ ≤ L₁ * N) (h2 : -a₂ ≤ L₂ * N) (h3 : -a₃ ≤ L₃ * N) :
    0 < a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ - s ^ 4 * N := by
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs_ge
  have hds_nn : 0 ≤ s - s₀ := sub_nonneg.mpr hs_ge
  have hs0_le : s₀ ≤ s₀ + 1 := by linarith only []
  have hsq : s ^ 2 ≤ (s₀ + 1) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_ub 2
  have hs0 : s₀ ^ 2 ≤ (s₀ + 1) ^ 2 := pow_le_pow_left₀ hs₀.le hs0_le 2
  have hd1 : (s₀ - s) * a₁ ≤ (s - s₀) * L₁ * N := by
    rw [show (s₀ - s) * a₁ = (s - s₀) * (-a₁) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hds_nn
  have hd2 : (s₀ ^ 2 - s ^ 2) * a₂ ≤ (s - s₀) * (2 * (s₀ + 1) * L₂) * N := by
    rw [show (s₀ ^ 2 - s ^ 2) * a₂ = (s - s₀) * (s + s₀) * (-a₂) by ring]
    calc (s - s₀) * (s + s₀) * (-a₂) ≤ (s - s₀) * (s + s₀) * (L₂ * N) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hds_nn (by linarith only [hs_pos, hs₀]))
      _ ≤ (s - s₀) * (2 * (s₀ + 1)) * (L₂ * N) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hs_ub]) hds_nn) (mul_nonneg hL₂ hN.le)
      _ = (s - s₀) * (2 * (s₀ + 1) * L₂) * N := by ring
  have hd3 : (s₀ ^ 3 - s ^ 3) * a₃ ≤ (s - s₀) * (3 * (s₀ + 1) ^ 2 * L₃) * N := by
    have hss : s * s₀ ≤ (s₀ + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul hs_ub hs0_le hs₀.le (by linarith only [hs₀])
    rw [show (s₀ ^ 3 - s ^ 3) * a₃ = (s - s₀) * (s ^ 2 + s * s₀ + s₀ ^ 2) * (-a₃) by ring]
    calc (s - s₀) * (s ^ 2 + s * s₀ + s₀ ^ 2) * (-a₃)
        ≤ (s - s₀) * (s ^ 2 + s * s₀ + s₀ ^ 2) * (L₃ * N) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hds_nn (by positivity))
      _ ≤ (s - s₀) * (3 * (s₀ + 1) ^ 2) * (L₃ * N) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hsq, hss, hs0]) hds_nn)
          (mul_nonneg hL₃ hN.le)
      _ = (s - s₀) * (3 * (s₀ + 1) ^ 2 * L₃) * N := by ring
  have hd4 : (s ^ 4 - s₀ ^ 4) * N ≤ (s - s₀) * (4 * (s₀ + 1) ^ 3) * N := by
    have hc1 : s ^ 3 ≤ (s₀ + 1) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_ub 3
    have hc2 : s ^ 2 * s₀ ≤ (s₀ + 1) ^ 3 := by
      rw [pow_succ]; exact mul_le_mul hsq hs0_le hs₀.le (sq_nonneg _)
    have hc3 : s * s₀ ^ 2 ≤ (s₀ + 1) ^ 3 := by
      rw [pow_succ' (s₀ + 1) 2]; exact mul_le_mul hs_ub hs0 (sq_nonneg _) (by linarith only [hs₀])
    have hc4 : s₀ ^ 3 ≤ (s₀ + 1) ^ 3 := pow_le_pow_left₀ hs₀.le hs0_le 3
    rw [show (s ^ 4 - s₀ ^ 4) * N =
      (s - s₀) * (s ^ 3 + s ^ 2 * s₀ + s * s₀ ^ 2 + s₀ ^ 3) * N by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hc1, hc2, hc3, hc4]) hds_nn) hN.le
  set K := L₁ + 2 * (s₀ + 1) * L₂ + 3 * (s₀ + 1) ^ 2 * L₃ + 4 * (s₀ + 1) ^ 3 + 1
  have hKe : (s - s₀) * K * N = (s - s₀) * L₁ * N + (s - s₀) * (2 * (s₀ + 1) * L₂) * N +
      (s - s₀) * (3 * (s₀ + 1) ^ 2 * L₃) * N + (s - s₀) * (4 * (s₀ + 1) ^ 3) * N +
      (s - s₀) * N := by dsimp only [K]; ring
  have hnn : 0 ≤ (s - s₀) * N := mul_nonneg hds_nn hN.le
  have hKN : (s - s₀) * K * N < (μ / 2) * N := mul_lt_mul_of_pos_right hsK hN
  have hμN : 0 < μ * N := mul_pos hμ hN
  have hsub : (a₀ + s₀ * a₁ + s₀ ^ 2 * a₂ + s₀ ^ 3 * a₃ - s₀ ^ 4 * N) -
      (a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ - s ^ 4 * N) =
      (s₀ - s) * a₁ + (s₀ ^ 2 - s ^ 2) * a₂ + (s₀ ^ 3 - s ^ 3) * a₃ + (s ^ 4 - s₀ ^ 4) * N := by
    ring
  linarith only [hd1, hd2, hd3, hd4, hKe, hnn, hKN, hμN, hlb, hsub]

/-- **Positive singular point of a Hermitian quartic pencil.** Let
\(H_0, H_1, H_2, H_3 \in M_4(\mathbb{C})\) be Hermitian with \(H_0\) strictly positive definite
(\(\delta \sum_k \|v_k\|^2 \le \operatorname{Re}(\bar v \cdot H_0 v)\) for some \(\delta > 0\)).
Then there exist \(s_0 > 0\) and a nonzero vector \(u \in \mathbb{C}^4\) such that
\((H_0 + s_0 H_1 + s_0^2 H_2 + s_0^3 H_3 - s_0^4 I_4) u = 0\). -/
theorem exists_pos_singular_of_hermitian_quartic {H₀ H₁ H₂ H₃ : Mat4}
    (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (hH₃ : H₃.IsHermitian)
    {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ v : Fin 4 → ℂ, δ * (∑ k : Fin 4, ‖v k‖ ^ 2) ≤ (star v ⬝ᵥ H₀ *ᵥ v).re) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ u : Fin 4 → ℂ, u ≠ 0 ∧
      (H₀ + (s₀ : ℂ) • H₁ + ((s₀ : ℂ) ^ 2) • H₂ + ((s₀ : ℂ) ^ 3) • H₃ -
        ((s₀ : ℂ) ^ 4) • (1 : Mat4)) *ᵥ u = 0 := by
  let H : ℝ → Mat4 := fun s ↦
    H₀ + (s : ℂ) • H₁ + ((s : ℂ) ^ 2) • H₂ + ((s : ℂ) ^ 3) • H₃ - ((s : ℂ) ^ 4) • (1 : Mat4)
  have hH_herm : ∀ s : ℝ, (H s).IsHermitian := fun s ↦ by
    change (H s)ᴴ = H s
    simp only [H, conjTranspose_sub, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      hH₀.eq, hH₁.eq, hH₂.eq, hH₃.eq, star_pow, Complex.star_def, Complex.conj_ofReal]
  have hquad : ∀ (s : ℝ) (v : Fin 4 → ℂ),
      (star v ⬝ᵥ H s *ᵥ v).re =
        (star v ⬝ᵥ H₀ *ᵥ v).re + s * (star v ⬝ᵥ H₁ *ᵥ v).re +
        s ^ 2 * (star v ⬝ᵥ H₂ *ᵥ v).re + s ^ 3 * (star v ⬝ᵥ H₃ *ᵥ v).re -
        s ^ 4 * (∑ k : Fin 4, ‖v k‖ ^ 2) := fun s v ↦ by
    have hmul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
      simp [Complex.mul_re]
    simp only [H, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, dotProduct_star_self_eq_sum_norm_sq, Complex.sub_re,
      Complex.add_re, ← Complex.ofReal_pow, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm_pos : ∀ v : Fin 4 → ℂ, v ≠ 0 → 0 < ∑ k : Fin 4, ‖v k‖ ^ 2 := fun v hv ↦ by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  let S : Set ℝ := {s : ℝ | 0 < s ∧ ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (star v ⬝ᵥ H s *ᵥ v).re ≤ 0}
  have hSne : S.Nonempty := by
    let e₀ : Fin 4 → ℂ := Pi.single (0 : Fin 4) (1 : ℂ)
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) <| by
      simpa [e₀] using congrFun h0 (0 : Fin 4)
    have he₀_norm : ∑ k : Fin 4, ‖e₀ k‖ ^ 2 = 1 := by simp [e₀, Fin.sum_univ_four]
    obtain ⟨R, hRpos, hRle⟩ := quartic_real_nonpos_large (star e₀ ⬝ᵥ H₀ *ᵥ e₀).re
      (star e₀ ⬝ᵥ H₁ *ᵥ e₀).re (star e₀ ⬝ᵥ H₂ *ᵥ e₀).re (star e₀ ⬝ᵥ H₃ *ᵥ e₀).re
    exact ⟨R, hRpos, e₀, he₀_ne, by rw [hquad, he₀_norm, mul_one]; exact hRle⟩
  let L₁ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ‖H₁ i j‖
  let L₂ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ‖H₂ i j‖
  let L₃ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ‖H₃ i j‖
  have hL₁ : 0 ≤ L₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL₂ : 0 ≤ L₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL₃ : 0 ≤ L₃ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C : ℝ := L₁ + L₂ + L₃ + 1
  have hC : 0 < C := by linarith only [hL₁, hL₂, hL₃]
  let ε : ℝ := min 1 (δ / (2 * C))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith only [hC]))
  have hε_lb : ∀ s ∈ S, ε ≤ s := fun s ⟨hs_pos, v, hvne, hle0⟩ ↦ by
    by_contra hlt; push Not at hlt
    have hs1 : s < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hsδ : s < δ / (2 * C) := lt_of_lt_of_le hlt (min_le_right _ _)
    have hsC : s * C < δ / 2 := by
      have h1 := mul_lt_mul_of_pos_right hsδ (show 0 < 2 * C by linarith only [hC])
      rw [div_mul_cancel₀ _ (by linarith only [hC])] at h1; linarith only [h1]
    have hgt := quartic_real_pos_of_small hδ hL₂ hL₃ (hnorm_pos v hvne) hs_pos hs1 hsC
      (hpos v) (abs_le.mp (abs_re_dotProduct_mulVec_le H₁ v)).1
      (abs_le.mp (abs_re_dotProduct_mulVec_le H₂ v)).1
      (abs_le.mp (abs_re_dotProduct_mulVec_le H₃ v)).1
    rw [← hquad] at hgt; exact not_lt_of_ge hle0 hgt
  have hSbd : BddBelow S := ⟨ε, hε_lb⟩
  let s₀ : ℝ := sInf S
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hε_pos (le_csInf hSne hε_lb)
  have hre_nn : ∀ v : Fin 4 → ℂ, 0 ≤ (star v ⬝ᵥ H s₀ *ᵥ v).re := fun v ↦ by
    by_contra hlt; push Not at hlt
    have hvne : v ≠ 0 := fun h0 ↦ by
      rw [h0, mulVec_zero, dotProduct_zero, Complex.zero_re] at hlt; exact lt_irrefl 0 hlt
    rw [hquad] at hlt
    obtain ⟨s, hs_pos, hs_lt, hs_le⟩ := quartic_real_neg_left hs₀_pos (hnorm_pos v hvne) hlt
    have hs_mem : s ∈ S := ⟨hs_pos, v, hvne, by rw [hquad]; exact hs_le⟩
    exact not_lt_of_ge (csInf_le hSbd hs_mem) hs_lt
  have hpsd : (H s₀).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hH_herm s₀, fun v ↦ by
      rw [Complex.le_def]
      exact ⟨hre_nn v, (star_dotProduct_hermitian_im_zero (hH_herm s₀) v).symm⟩⟩
  have heig_nn : ∀ r : Fin 4, 0 ≤ (hH_herm s₀).eigenvalues r :=
    (hH_herm s₀).posSemidef_iff_eigenvalues_nonneg.mp hpsd
  have hex_zero : ∃ r₀ : Fin 4, (hH_herm s₀).eigenvalues r₀ = 0 := by
    by_contra hall; push Not at hall
    obtain ⟨μ, hμ_pos, hlb⟩ := exists_pos_quad_lb_of_eigenvalues_pos (hH_herm s₀)
      (fun r ↦ lt_of_le_of_ne (heig_nn r) (Ne.symm (hall r)))
    let K : ℝ := L₁ + 2 * (s₀ + 1) * L₂ + 3 * (s₀ + 1) ^ 2 * L₃ + 4 * (s₀ + 1) ^ 3 + 1
    have hK_pos : 0 < K := by positivity
    let η : ℝ := min 1 (μ / (2 * K))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hμ_pos (by linarith only [hK_pos]))
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right s₀ hη_pos)
    have hs_ge : s₀ ≤ s := csInf_le hSbd hsS
    have hs_ub : s ≤ s₀ + 1 :=
      le_of_lt (lt_of_lt_of_le hs_lt (add_le_add le_rfl (min_le_left _ _)))
    have hsK : (s - s₀) * K < μ / 2 := by
      have h1 : s - s₀ < μ / (2 * K) :=
        lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hs_lt) (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 2 * K by linarith only [hK_pos])
      rw [div_mul_cancel₀ _ (by linarith only [hK_pos])] at h2; linarith only [h2]
    obtain ⟨_, v, hvne, hle0⟩ := hsS
    have hlbv := hlb v; rw [hquad] at hlbv
    have hgt := quartic_real_pos_right hs₀_pos hμ_pos hL₂ hL₃ (hnorm_pos v hvne)
      hs_ge hs_ub hsK hlbv
      (neg_le.mp (abs_le.mp (abs_re_dotProduct_mulVec_le H₁ v)).1)
      (neg_le.mp (abs_le.mp (abs_re_dotProduct_mulVec_le H₂ v)).1)
      (neg_le.mp (abs_le.mp (abs_re_dotProduct_mulVec_le H₃ v)).1)
    rw [← hquad] at hgt; exact not_lt_of_ge hle0 hgt
  obtain ⟨r₀, hr₀⟩ := hex_zero
  obtain ⟨u, hune, hHu⟩ := exists_mulVec_eq_zero_of_eigenvalue_eq_zero (hH_herm s₀) hr₀
  exact ⟨s₀, hs₀_pos, u, hune, hHu⟩

/-! ### Quadratic eigenvector extraction -/

/-- **Quadratic matrix-polynomial eigenvector extraction.** If
\((a M^2 + b M + c_0 I_4) u = 0\) with \(a \neq 0\) and \(u \neq 0\), then there exist
\(x_1 \in \mathbb{C}\) and \(w \in \mathbb{C}^4 \setminus \{0\}\) such that
\(M w = x_1 w\) and \(a x_1^2 + b x_1 + c_0 = 0\). -/
theorem exists_eigenvector_root_of_quad_eval_mulVec_eq_zero {a b c₀ : ℂ} (ha : a ≠ 0)
    {M : Mat4} {u : Fin 4 → ℂ} (hu : u ≠ 0)
    (heval : (a • (M * M) + b • M + c₀ • (1 : Mat4)) *ᵥ u = 0) :
    ∃ x₁ : ℂ, ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ M *ᵥ w = x₁ • w ∧
      a * x₁ ^ 2 + b * x₁ + c₀ = 0 := by
  let P : Polynomial ℂ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c₀
  have hP2 : P.coeff 2 = a := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hPpos : 0 < P.degree := by
    have hne : P ≠ 0 := fun h0 ↦ ha (by rw [← hP2, h0, Polynomial.coeff_zero])
    have hle : 2 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hP2]; exact ha)
    rw [Polynomial.degree_eq_natDegree hne]; exact_mod_cast (by omega : 0 < P.natDegree)
  obtain ⟨r₁, hr₁⟩ := Complex.exists_root hPpos
  have hr₁_eq : a * r₁ ^ 2 + b * r₁ + c₀ = 0 := by
    simpa [Polynomial.IsRoot, P] using hr₁
  let r₂ : ℂ := -(b / a) - r₁
  have hr₂_eq : a * r₂ ^ 2 + b * r₂ + c₀ = 0 := by
    calc a * r₂ ^ 2 + b * r₂ + c₀
        = a * r₁ ^ 2 + b * r₁ + c₀ := by dsimp only [r₂]; field_simp [ha]; ring
      _ = 0 := hr₁_eq
  have hfac : a • (M * M) + b • M + c₀ • (1 : Mat4) =
      a • ((M - r₁ • (1 : Mat4)) * (M - r₂ • (1 : Mat4))) := by
    have hsum : a * (r₁ + r₂) = -b := by dsimp only [r₂]; field_simp [ha]; ring
    have hprod : a * (r₁ * r₂) = c₀ := by
      calc a * (r₁ * r₂) = -(a * r₁ ^ 2 + b * r₁) := by dsimp only [r₂]; field_simp [ha]; ring
        _ = c₀ := by linear_combination -hr₁_eq
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    clear_value r₂
    linear_combination (M i j) * hsum - ((1 : Mat4) i j) * hprod
  rw [hfac, smul_mulVec, ← mulVec_mulVec] at heval
  have hprod0 : (M - r₁ • (1 : Mat4)) *ᵥ ((M - r₂ • (1 : Mat4)) *ᵥ u) = 0 :=
    (smul_eq_zero.mp heval).resolve_left ha
  by_cases hw : (M - r₂ • (1 : Mat4)) *ᵥ u = 0
  · refine ⟨r₂, u, hu, ?_, hr₂_eq⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hw; exact hw
  · refine ⟨r₁, (M - r₂ • (1 : Mat4)) *ᵥ u, hw, ?_, hr₁_eq⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hprod0; exact hprod0

end Kraus

end
