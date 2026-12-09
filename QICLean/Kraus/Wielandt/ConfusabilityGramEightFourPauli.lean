/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDimThree

/-!
# Pauli-tensor Gram inclusion and Hermitian \(\mathfrak{su}(2)\) obstruction at \((8, 4)\)

Analyzes the scalar \(P = I_4, \dim_{\mathbb{C}} T = 4\) branch of the \((8, 4)\)
constant-rank-\(4\) Gram-span obstruction:

1. **Pauli-tensor Gram inclusion:** for \([I_4; 0], [0; I_4], [M; N], [L; M] \in K\),
   setting \(X_1 = \frac{1}{2}(L - N)\), \(X_2 = \frac{i}{2}(L + N)\), \(X_3 = M\), the four
   blocks of \(W^\dagger W\) for \(W = \sigma_x \otimes X_1 + \sigma_y \otimes X_2 +
   \sigma_z \otimes X_3\) lie in \(T\); when \(X_1, X_2, X_3\) are Hermitian,
   \(X_1^2 + X_2^2 + X_3^2\) and the three commutators
   \(i[X_2, X_3], i[X_3, X_1], i[X_1, X_2]\) lie in \(T\).
2. **Highest-weight common-eigenvector theorem for \(\mathfrak{su}(2)\) in \(M_4(\mathbb{C})\):**
   for any Hermitian triple \((J_1, J_2, J_3)\) in \(M_4(\mathbb{C})\) obeying
   \([J_1, J_2] = i J_3\) cyclically and any \(u, p, q \in \mathbb{C}^3\), there exists
   \((\alpha, \beta) \neq (0, 0)\) such that \(J(\alpha u + \beta p)\) and
   \(J(\alpha q + \beta u)\) share a nonzero common eigenvector in \(\mathbb{C}^4\).
3. **Closure of the Hermitian Pauli-tensor branch:** when \(X_1, X_2, X_3\) are Hermitian and
   \(\dim_{\mathbb{C}} T \le 4\), the traceless Hermitian parts either have dimension \(\le 2\)
   (closed by quotient generalized eigenvalues), commute, or generate a \(4\)-dimensional
   representation of \(\mathfrak{su}(2)\), in every case yielding a common eigenvector that
   contradicts constant rank \(4\).

**Scope restriction (general dimension \(D \ge 6\)):** closes the Hermitian Pauli-tensor
scalar branch of the \((8, 4)\) Gram-span obstruction; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.pauliTensor_mem_of_scalar_gramSpan_eq_four`
* `Kraus.exists_common_eigenvector_of_su2_rep`
* `Kraus.not_hermitian_pauliTensor_of_eq_eight_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Pauli-tensor Gram inclusion in the scalar \((8, 4)\) branch -/

private lemma pauli_recover_LN (L N : Mat4) :
    L = (2⁻¹ : ℂ) • (L - N) - Complex.I • ((2⁻¹ * Complex.I) • (L + N)) ∧
    N = -((2⁻¹ : ℂ) • (L - N) + Complex.I • ((2⁻¹ * Complex.I) • (L + N))) := by
  constructor
  · ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    linear_combination ((L i j + N i j) / 2) * Complex.I_sq
  · ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ← mul_assoc]
    linear_combination ((L i j + N i j) / 2) * Complex.I_sq

/-- **Pauli-tensor Gram inclusion in the scalar \((8, 4)\) branch.** When
\(A_0 = [I_4; 0]\), \(A_1 = [0; I_4]\), \(A_2 = [M; N]\), and \(A_3 = [L; M]\) lie in a
subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) with Gram span \(T\), setting
\(X_1 = \frac{1}{2}(L - N)\), \(X_2 = \frac{i}{2}(L + N)\), \(X_3 = M\), the Gram blocks
\(M^\dagger M + N^\dagger N\), \(L^\dagger L + M^\dagger M\), \(M^\dagger L + N^\dagger M\),
and \(L^\dagger M + M^\dagger N\) lie in \(T\); whenever \(X_1, X_2, X_3\) are Hermitian,
\(I_4, X_1, X_2, X_3, X_1^2 + X_2^2 + X_3^2\) and the three commutators
\(i[X_2, X_3], i[X_3, X_1], i[X_1, X_2]\) all lie in \(T\). -/
theorem pauliTensor_mem_of_scalar_gramSpan_eq_four
    {Ksub : Submodule ℂ Mat84} {L M N : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 M N ∈ Ksub) (hA₃ : stackMat4 L M ∈ Ksub) :
    let T : Submodule ℂ Mat4 :=
      Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
    let X₁ : Mat4 := (2⁻¹ : ℂ) • (L - N)
    let X₂ : Mat4 := (2⁻¹ * Complex.I) • (L + N)
    let X₃ : Mat4 := M
    (1 : Mat4) ∈ T ∧ X₁ ∈ T ∧ X₂ ∈ T ∧ X₃ ∈ T ∧
    (Mᴴ * M + Nᴴ * N) ∈ T ∧ (Lᴴ * L + Mᴴ * M) ∈ T ∧
    (Mᴴ * L + Nᴴ * M) ∈ T ∧ (Lᴴ * M + Mᴴ * N) ∈ T ∧
    (X₁ᴴ = X₁ → X₂ᴴ = X₂ → X₃ᴴ = X₃ →
      (X₁ * X₁ + X₂ * X₂ + X₃ * X₃) ∈ T ∧
      Complex.I • (X₂ * X₃ - X₃ * X₂) ∈ T ∧
      Complex.I • (X₃ * X₁ - X₁ * X₃) ∈ T ∧
      Complex.I • (X₁ * X₂ - X₂ * X₁) ∈ T) := by
  intro T X₁ X₂ X₃
  have hgram : ∀ U₁ V₁ U₂ V₂ : Mat4, stackMat4 U₁ V₁ ∈ Ksub → stackMat4 U₂ V₂ ∈ Ksub →
      U₁ᴴ * U₂ + V₁ᴴ * V₂ ∈ T := fun U₁ V₁ U₂ V₂ h1 h2 ↦
    Submodule.subset_span ⟨stackMat4 U₁ V₁, h1, stackMat4 U₂ V₂, h2,
      (stackMat4_conjTranspose_mul U₁ V₁ U₂ V₂).symm⟩
  have hI : (1 : Mat4) ∈ T := by simpa using hgram 1 0 1 0 hA₀ hA₀
  have hM : M ∈ T := by simpa using hgram 1 0 M N hA₀ hA₂
  have hN : N ∈ T := by simpa using hgram 0 1 M N hA₁ hA₂
  have hL : L ∈ T := by simpa using hgram 1 0 L M hA₀ hA₃
  have hX₁ : X₁ ∈ T := T.smul_mem _ (T.sub_mem hL hN)
  have hX₂ : X₂ ∈ T := T.smul_mem _ (T.add_mem hL hN)
  have hG22 : Mᴴ * M + Nᴴ * N ∈ T := hgram M N M N hA₂ hA₂
  have hG33 : Lᴴ * L + Mᴴ * M ∈ T := hgram L M L M hA₃ hA₃
  have hG23 : Mᴴ * L + Nᴴ * M ∈ T := hgram M N L M hA₂ hA₃
  have hG32 : Lᴴ * M + Mᴴ * N ∈ T := hgram L M M N hA₃ hA₂
  refine ⟨hI, hX₁, hX₂, hM, hG22, hG33, hG23, hG32, fun h1h h2h h3h ↦ ?_⟩
  obtain ⟨hL_eq, hN_eq⟩ := pauli_recover_LN L N
  change L = X₁ - Complex.I • X₂ at hL_eq
  change N = -(X₁ + Complex.I • X₂) at hN_eq
  have hLh : Lᴴ = -N := by
    rw [hL_eq, hN_eq, conjTranspose_sub, h1h, conjTranspose_smul, h2h, Complex.star_def,
      Complex.conj_I]
    simp [sub_eq_add_neg]
  have hNh : Nᴴ = -L := by
    have h := congrArg conjTranspose hLh
    simp only [conjTranspose_conjTranspose, conjTranspose_neg] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hI2 : (Complex.I • X₂) * (Complex.I • X₂) = -(X₂ * X₂) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hB11 : Mᴴ * M + Nᴴ * N =
      (X₁ * X₁ + X₂ * X₂ + X₃ * X₃) + Complex.I • (X₁ * X₂ - X₂ * X₁) := by
    rw [h3h, hNh, Matrix.neg_mul, hL_eq, hN_eq, Matrix.mul_neg, neg_neg, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_add, hI2, Matrix.smul_mul Complex.I X₂ X₁,
      Matrix.mul_smul X₁ Complex.I X₂]
    change X₃ * X₃ + _ = _; module
  have hB22 : Lᴴ * L + Mᴴ * M =
      (X₁ * X₁ + X₂ * X₂ + X₃ * X₃) - Complex.I • (X₁ * X₂ - X₂ * X₁) := by
    rw [h3h, hLh, Matrix.neg_mul, hL_eq, hN_eq, Matrix.neg_mul, neg_neg, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_sub, hI2, Matrix.smul_mul Complex.I X₂ X₁,
      Matrix.mul_smul X₁ Complex.I X₂]
    change _ + X₃ * X₃ = _; module
  have hB12 : Mᴴ * L + Nᴴ * M =
      Complex.I • (X₂ * X₃ - X₃ * X₂) + (X₃ * X₁ - X₁ * X₃) := by
    rw [h3h, hNh, Matrix.neg_mul, hL_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, X₃]; module
  have hB21 : Lᴴ * M + Mᴴ * N =
      Complex.I • (X₂ * X₃ - X₃ * X₂) - (X₃ * X₁ - X₁ * X₃) := by
    rw [h3h, hLh, Matrix.neg_mul, hN_eq, Matrix.neg_mul, neg_neg, Matrix.mul_neg]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, X₃]; module
  have hsq : X₁ * X₁ + X₂ * X₂ + X₃ * X₃ =
      (2⁻¹ : ℂ) • ((Mᴴ * M + Nᴴ * N) + (Lᴴ * L + Mᴴ * M)) := by rw [hB11, hB22]; module
  have hc12 : Complex.I • (X₁ * X₂ - X₂ * X₁) =
      (2⁻¹ : ℂ) • ((Mᴴ * M + Nᴴ * N) - (Lᴴ * L + Mᴴ * M)) := by rw [hB11, hB22]; module
  have hc23 : Complex.I • (X₂ * X₃ - X₃ * X₂) =
      (2⁻¹ : ℂ) • ((Mᴴ * L + Nᴴ * M) + (Lᴴ * M + Mᴴ * N)) := by rw [hB12, hB21]; module
  have hc31 : Complex.I • (X₃ * X₁ - X₁ * X₃) =
      (2⁻¹ * Complex.I) • ((Mᴴ * L + Nᴴ * M) - (Lᴴ * M + Mᴴ * N)) := by rw [hB12, hB21]; module
  exact ⟨hsq ▸ T.smul_mem _ (T.add_mem hG22 hG33),
    hc23 ▸ T.smul_mem _ (T.add_mem hG23 hG32),
    hc31 ▸ T.smul_mem _ (T.sub_mem hG23 hG32),
    hc12 ▸ T.smul_mem _ (T.sub_mem hG22 hG33)⟩

/-! ### Highest-weight common-eigenvector theorem for \(\mathfrak{su}(2)\) in \(M_4(\mathbb{C})\) -/

/-- Two orthonormal real vectors and their cross product form an orthonormal frame. -/
private lemma orthonormal_cross_frame_pa {e₁ e₂ : Fin 3 → ℝ}
    (he11 : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1) (he22 : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1)
    (he12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0) :
    let e₃ : Fin 3 → ℝ :=
      ![e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1, e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2, e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0]
    ∀ a b : Fin 3, e₁ a * e₁ b + e₂ a * e₂ b + e₃ a * e₃ b = if a = b then 1 else 0 := by
  intro e₃
  have he30 : e₃ 0 = e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 := rfl
  have he31 : e₃ 1 = e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2 := rfl
  have he32 : e₃ 2 = e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 := rfl
  let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![e₁, e₂, e₃] j i
  have hOtO : Oᵀ * O = 1 := by
    have he13 : e₁ 0 * e₃ 0 + e₁ 1 * e₃ 1 + e₁ 2 * e₃ 2 = 0 := by rw [he30, he31, he32]; ring
    have he23 : e₂ 0 * e₃ 0 + e₂ 1 * e₃ 1 + e₂ 2 * e₃ 2 = 0 := by rw [he30, he31, he32]; ring
    have he33 : e₃ 0 * e₃ 0 + e₃ 1 * e₃ 1 + e₃ 2 * e₃ 2 = 1 := by
      rw [he30, he31, he32]
      linear_combination (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2) * he11 + he22 -
        (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) * he12
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    match i, j with
    | 0, 0 => change e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = 1; linear_combination he11
    | 0, 1 => change e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0; exact he12
    | 0, 2 => change e₁ 0 * e₃ 0 + e₁ 1 * e₃ 1 + e₁ 2 * e₃ 2 = 0; exact he13
    | 1, 0 => change e₂ 0 * e₁ 0 + e₂ 1 * e₁ 1 + e₂ 2 * e₁ 2 = 0; linear_combination he12
    | 1, 1 => change e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 + e₂ 2 * e₂ 2 = 1; linear_combination he22
    | 1, 2 => change e₂ 0 * e₃ 0 + e₂ 1 * e₃ 1 + e₂ 2 * e₃ 2 = 0; exact he23
    | 2, 0 => change e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2 = 0; linear_combination he13
    | 2, 1 => change e₃ 0 * e₂ 0 + e₃ 1 * e₂ 1 + e₃ 2 * e₂ 2 = 0; linear_combination he23
    | 2, 2 => change e₃ 0 * e₃ 0 + e₃ 1 * e₃ 1 + e₃ 2 * e₃ 2 = 1; exact he33
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hOtO
  intro a b
  simpa [Matrix.mul_apply, transpose_apply, O, Fin.sum_univ_three, Matrix.one_apply,
    Function.swap] using
    congrFun (congrFun hOOt a) b

/-- A top eigenvector of a Hermitian \(K_3\) is annihilated by a raising operator \(K_+\)
with \([K_3, K_+] = K_+\). -/
private lemma exists_eigvec_raising_eq_zero_pa {K₃ Kp : Mat4} (hK₃h : K₃.IsHermitian)
    (hK₃Kp : K₃ * Kp = Kp * K₃ + Kp) :
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ ∃ lam : ℝ, K₃ *ᵥ v = (lam : ℂ) • v ∧ Kp *ᵥ v = 0 := by
  obtain ⟨idx, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    hK₃h.eigenvalues Finset.univ_nonempty
  let U₃ : Mat4 := hK₃h.eigenvectorUnitary
  have hU₃hU₃ : U₃ᴴ * U₃ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hK₃h.eigenvectorUnitary.property
  have hK₃spec : K₃ = U₃ * diagonal (RCLike.ofReal ∘ hK₃h.eigenvalues) * U₃ᴴ := by
    simpa only [U₃, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      using hK₃h.spectral_theorem
  let v : Fin 4 → ℂ := U₃.col idx
  have hvne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (U₃ᴴ *ᵥ ·) h0
    rw [mulVec_zero, show U₃ᴴ *ᵥ v = Pi.single idx (1 : ℂ) by
      rw [show v = U₃ *ᵥ Pi.single idx 1 from (mulVec_single_one U₃ idx).symm,
        mulVec_mulVec, hU₃hU₃, one_mulVec]] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h1 idx)
  let lam : ℝ := hK₃h.eigenvalues idx
  have hK₃v : K₃ *ᵥ v = (lam : ℂ) • v := by
    conv_lhs => rw [hK₃spec]
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      show U₃ᴴ *ᵥ v = Pi.single idx (1 : ℂ) by
        rw [show v = U₃ *ᵥ Pi.single idx 1 from (mulVec_single_one U₃ idx).symm,
          mulVec_mulVec, hU₃hU₃, one_mulVec],
      show diagonal (RCLike.ofReal ∘ hK₃h.eigenvalues) *ᵥ Pi.single idx (1 : ℂ) =
        (lam : ℂ) • Pi.single idx (1 : ℂ) by
          ext j; by_cases hj : j = idx <;> simp [hj, lam],
      mulVec_smul, mulVec_single_one]
  have hKpv : Kp *ᵥ v = 0 := by
    by_contra hne
    let w := Kp *ᵥ v
    have hK₃w : K₃ *ᵥ w = ((lam + 1 : ℝ) : ℂ) • w := by
      dsimp only [w]
      rw [mulVec_mulVec, hK₃Kp, add_mulVec, ← mulVec_mulVec, hK₃v, mulVec_smul,
        Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    let y := U₃ᴴ *ᵥ w
    have hy_norm : 0 < ∑ j : Fin 4, ‖y j‖ ^ 2 := by
      have hyne : y ≠ 0 := fun h0 ↦ hne <| by
        have h1 := congrArg (U₃ *ᵥ ·) h0
        rwa [mulVec_mulVec, mul_eq_one_comm.mp hU₃hU₃, one_mulVec, mulVec_zero] at h1
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hyne
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖y j‖)
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
    have hquad1 : (dotProduct (star w) (K₃ *ᵥ w)).re =
        (lam + 1) * ∑ j : Fin 4, ‖y j‖ ^ 2 := by
      have hwy : dotProduct (star w) w = dotProduct (star y) y := by
        rw [← vecMul_one (star w), ← mul_eq_one_comm.mp hU₃hU₃, ← vecMul_vecMul,
          ← dotProduct_mulVec, show star w ᵥ* U₃ = star y by simp [y, star_mulVec]]
      rw [hK₃w, dotProduct_smul, smul_eq_mul, hwy,
        show dotProduct (star y) y = ((∑ j : Fin 4, ‖y j‖ ^ 2 : ℝ) : ℂ) by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def],
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hquad2 : (dotProduct (star w) (K₃ *ᵥ w)).re =
        ∑ j : Fin 4, hK₃h.eigenvalues j * ‖y j‖ ^ 2 := by
      have hEq : dotProduct (star w) (K₃ *ᵥ w) =
          ∑ j : Fin 4, ((hK₃h.eigenvalues j * ‖y j‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hK₃spec]
        rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          show star w ᵥ* U₃ = star y by simp [y, star_mulVec]]
        change dotProduct (star y) (diagonal (RCLike.ofReal ∘ hK₃h.eigenvalues) *ᵥ y) = _
        simp only [dotProduct, mulVec_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]; ring
      rw [hEq, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hle : ∑ j : Fin 4, hK₃h.eigenvalues j * ‖y j‖ ^ 2 ≤
        lam * ∑ j : Fin 4, ‖y j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hmax j (Finset.mem_univ j)) (sq_nonneg ‖y j‖)
    linarith
  exact ⟨v, hvne, lam, hK₃v, hKpv⟩


/-- **Highest-weight common-eigenvector theorem for \(\mathfrak{su}(2)\) in \(M_4(\mathbb{C})\).**
For any Hermitian matrices \(J_1, J_2, J_3 \in M_4(\mathbb{C})\) satisfying
\([J_1, J_2] = i J_3\), \([J_2, J_3] = i J_1\), \([J_3, J_1] = i J_2\) and any
\(u, p, q \in \mathbb{C}^3\), there exist \((\alpha, \beta) \neq (0, 0)\) and a nonzero vector
\(v \in \mathbb{C}^4\) that is a common eigenvector of \(J(\alpha u + \beta p)\) and
\(J(\alpha q + \beta u)\). -/
theorem exists_common_eigenvector_of_su2_rep {J₁ J₂ J₃ : Mat4}
    (h1h : J₁ᴴ = J₁) (h2h : J₂ᴴ = J₂) (h3h : J₃ᴴ = J₃)
    (h12 : J₁ * J₂ - J₂ * J₁ = Complex.I • J₃)
    (h23 : J₂ * J₃ - J₃ * J₂ = Complex.I • J₁)
    (h31 : J₃ * J₁ - J₁ * J₃ = Complex.I • J₂)
    (u p q : Fin 3 → ℂ) :
    let Jlin : (Fin 3 → ℂ) → Mat4 := fun x ↦ x 0 • J₁ + x 1 • J₂ + x 2 • J₃
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        (∃ μ : ℂ, Jlin (α • u + β • p) *ᵥ v = μ • v) ∧
        (∃ ν : ℂ, Jlin (α • q + β • u) *ᵥ v = ν • v) := by
  intro Jlin
  let cross : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun x y ↦
    ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]
  have hcomm_J : ∀ x y : Fin 3 → ℂ,
      Jlin x * Jlin y - Jlin y * Jlin x = Complex.I • Jlin (cross x y) := fun x y ↦ by
    have h1 : Jlin x * Jlin y - Jlin y * Jlin x =
        (x 1 * y 2 - x 2 * y 1) • (J₂ * J₃ - J₃ * J₂) +
        (x 2 * y 0 - x 0 * y 2) • (J₃ * J₁ - J₁ * J₃) +
        (x 0 * y 1 - x 1 * y 0) • (J₁ * J₂ - J₂ * J₁) := by
      simp only [Jlin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_add, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, h23, h31, h12]
    change _ = Complex.I • ((x 1 * y 2 - x 2 * y 1) • J₁ +
      (x 2 * y 0 - x 0 * y 2) • J₂ + (x 0 * y 1 - x 1 * y 0) • J₃)
    module
  let eA := cross u q; let eB := cross p q; let eC := cross p u
  have hcross_ab : ∀ α β : ℂ,
      cross (α • u + β • p) (α • q + β • u) =
        (α ^ 2) • eA + (α * β) • eB + (β ^ 2) • eC := fun α β ↦ by
    ext k; fin_cases k <;> simp [cross, eA, eB, eC] <;> ring
  have hex_iso : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      let e := cross (α • u + β • p) (α • q + β • u)
      e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 0 := by
    by_cases hC0 : eC 0 ^ 2 + eC 1 ^ 2 + eC 2 ^ 2 = 0
    · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      dsimp only; rw [hcross_ab 0 1]; simpa using hC0
    · let c4 : ℂ := eC 0 ^ 2 + eC 1 ^ 2 + eC 2 ^ 2
      let P : Polynomial ℂ :=
        (Polynomial.C (eA 0) + Polynomial.C (eB 0) * Polynomial.X +
          Polynomial.C (eC 0) * Polynomial.X ^ 2) ^ 2 +
        (Polynomial.C (eA 1) + Polynomial.C (eB 1) * Polynomial.X +
          Polynomial.C (eC 1) * Polynomial.X ^ 2) ^ 2 +
        (Polynomial.C (eA 2) + Polynomial.C (eB 2) * Polynomial.X +
          Polynomial.C (eC 2) * Polynomial.X ^ 2) ^ 2
      have hP4 : P.coeff 4 = c4 := by
        have hsq4 : ∀ a b c : ℂ,
            ((Polynomial.C a + Polynomial.C b * Polynomial.X +
              Polynomial.C c * Polynomial.X ^ 2) ^ 2).coeff 4 = c ^ 2 := fun a b c ↦ by
          rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp [Finset.sum_range_succ, sq, Polynomial.coeff_X]
        simp [P, c4, hsq4]
      have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 4) (Polynomial.le_natDegree_of_ne_zero (hP4.symm ▸ hC0)))
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg
      refine ⟨1, z, Or.inl one_ne_zero, ?_⟩
      dsimp only; rw [hcross_ab 1 z]
      simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hz
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_pow, one_mul]
      linear_combination hz
  obtain ⟨α, β, hab, hiso⟩ := hex_iso
  set U := α • u + β • p; set W := α • q + β • u; set e := cross U W
  by_cases he0 : e = 0
  · have hcomm : Jlin U * Jlin W = Jlin W * Jlin U :=
      sub_eq_zero.mp (by rw [hcomm_J U W, show cross U W = 0 from he0]; simp [Jlin])
    obtain ⟨v, hvne, hμ, hν⟩ := exists_common_eigenvector_of_comm hcomm
    exact ⟨α, β, hab, v, hvne, hμ, hν⟩
  · let a : Fin 3 → ℝ := fun k ↦ (e k).re
    let b : Fin 3 → ℝ := fun k ↦ (e k).im
    have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 := by
      have hre := congrArg Complex.re hiso
      simp only [Complex.add_re, Complex.zero_re, sq, Complex.mul_re] at hre
      dsimp only [a, b]; linarith
    have hab_dot : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
      have him := congrArg Complex.im hiso
      simp only [Complex.add_im, Complex.zero_im, sq, Complex.mul_im] at him
      dsimp only [a, b]; linarith
    have ha_pos : 0 < a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
      by_contra hle; push Not at hle
      have hsq0 : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0 :=
        fun x y z h ↦
          ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg y, sq_nonneg z]) (sq_nonneg x)),
           sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg x, sq_nonneg z]) (sq_nonneg y)),
           sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg z))⟩
      have ha0 := hsq0 (a 0) (a 1) (a 2) hle
      have hb0 := hsq0 (b 0) (b 1) (b 2) (by linarith)
      exact he0 (funext fun k ↦ Complex.ext (by fin_cases k <;> simp [a, ha0])
        (by fin_cases k <;> simp [b, hb0]))
    let r : ℝ := Real.sqrt (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
    have hr_sq : r ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := Real.sq_sqrt ha_pos.le
    let e₁ : Fin 3 → ℝ := fun k ↦ a k / r
    let e₂ : Fin 3 → ℝ := fun k ↦ b k / r
    let e₃ : Fin 3 → ℝ :=
      ![e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1, e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2,
        e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0]
    have he11 : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
      simp only [e₁]; field_simp [hr_pos.ne']; linarith
    have he22 : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
      simp only [e₂]; field_simp [hr_pos.ne']; linarith
    have he12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
      simp only [e₁, e₂]; field_simp [hr_pos.ne']; linarith
    let e₁C : Fin 3 → ℂ := fun k ↦ (e₁ k : ℂ)
    let e₂C : Fin 3 → ℂ := fun k ↦ (e₂ k : ℂ)
    let e₃C : Fin 3 → ℂ := fun k ↦ (e₃ k : ℂ)
    let K₁ := Jlin e₁C; let K₂ := Jlin e₂C; let K₃ := Jlin e₃C
    have hK₃h : K₃.IsHermitian := by
      simp [IsHermitian, K₃, Jlin, e₃C, conjTranspose_add, conjTranspose_smul, h1h, h2h, h3h]
    have he30 : e₃ 0 = e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 := rfl
    have he31 : e₃ 1 = e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2 := rfl
    have he32 : e₃ 2 = e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 := rfl
    have hc31 : cross e₃C e₁C = e₂C := by
      ext k
      match k with
      | 0 =>
        change (e₃ 1 : ℂ) * e₁ 2 - (e₃ 2 : ℂ) * e₁ 1 = e₂ 0
        exact_mod_cast (by rw [he31, he32]; linear_combination e₂ 0 * he11 - e₁ 0 * he12 :
          e₃ 1 * e₁ 2 - e₃ 2 * e₁ 1 = e₂ 0)
      | 1 =>
        change (e₃ 2 : ℂ) * e₁ 0 - (e₃ 0 : ℂ) * e₁ 2 = e₂ 1
        exact_mod_cast (by rw [he32, he30]; linear_combination e₂ 1 * he11 - e₁ 1 * he12 :
          e₃ 2 * e₁ 0 - e₃ 0 * e₁ 2 = e₂ 1)
      | 2 =>
        change (e₃ 0 : ℂ) * e₁ 1 - (e₃ 1 : ℂ) * e₁ 0 = e₂ 2
        exact_mod_cast (by rw [he30, he31]; linear_combination e₂ 2 * he11 - e₁ 2 * he12 :
          e₃ 0 * e₁ 1 - e₃ 1 * e₁ 0 = e₂ 2)
    have hc32 : cross e₃C e₂C = -e₁C := by
      ext k
      match k with
      | 0 =>
        change (e₃ 1 : ℂ) * e₂ 2 - (e₃ 2 : ℂ) * e₂ 1 = -(e₁ 0 : ℂ)
        exact_mod_cast (by rw [he31, he32]; linear_combination e₂ 0 * he12 - e₁ 0 * he22 :
          e₃ 1 * e₂ 2 - e₃ 2 * e₂ 1 = -e₁ 0)
      | 1 =>
        change (e₃ 2 : ℂ) * e₂ 0 - (e₃ 0 : ℂ) * e₂ 2 = -(e₁ 1 : ℂ)
        exact_mod_cast (by rw [he32, he30]; linear_combination e₂ 1 * he12 - e₁ 1 * he22 :
          e₃ 2 * e₂ 0 - e₃ 0 * e₂ 2 = -e₁ 1)
      | 2 =>
        change (e₃ 0 : ℂ) * e₂ 1 - (e₃ 1 : ℂ) * e₂ 0 = -(e₁ 2 : ℂ)
        exact_mod_cast (by rw [he30, he31]; linear_combination e₂ 2 * he12 - e₁ 2 * he22 :
          e₃ 0 * e₂ 1 - e₃ 1 * e₂ 0 = -e₁ 2)
    let Kp := K₁ + Complex.I • K₂
    have hK₃Kp : K₃ * Kp = Kp * K₃ + Kp := by
      have h1 : K₃ * K₁ - K₁ * K₃ = Complex.I • K₂ := by rw [hcomm_J, hc31]
      have h2 : K₃ * K₂ - K₂ * K₃ = -(Complex.I • K₁) := by
        rw [hcomm_J, hc32]; simp only [Jlin, K₁, Pi.neg_apply, neg_smul]; module
      have h3 : K₃ * Kp - Kp * K₃ = Kp := by
        simp only [Kp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [show K₃ * K₁ + Complex.I • (K₃ * K₂) - (K₁ * K₃ + Complex.I • (K₂ * K₃)) =
              (K₃ * K₁ - K₁ * K₃) + Complex.I • (K₃ * K₂ - K₂ * K₃) by rw [smul_sub]; abel,
          h1, h2, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, add_comm]
      exact sub_eq_iff_eq_add'.mp h3
    obtain ⟨v, hvne, lam, hK₃v, hKpv⟩ := exists_eigvec_raising_eq_zero_pa hK₃h hK₃Kp
    have hortho : ∀ a b : Fin 3,
        e₁ a * e₁ b + e₂ a * e₂ b + e₃ a * e₃ b =
          if a = b then 1 else 0 := orthonormal_cross_frame_pa he11 he22 he12
    have heig_of_orth : ∀ x : Fin 3 → ℂ,
        x 0 * e 0 + x 1 * e 1 + x 2 * e 2 = 0 →
        ∃ μ : ℂ, Jlin x *ᵥ v = μ • v := fun x hxe ↦ by
      let c1 : ℂ := x 0 * e₁C 0 + x 1 * e₁C 1 + x 2 * e₁C 2
      let c2 : ℂ := x 0 * e₂C 0 + x 1 * e₂C 1 + x 2 * e₂C 2
      let c3 : ℂ := x 0 * e₃C 0 + x 1 * e₃C 1 + x 2 * e₃C 2
      have hrecon : x = c1 • e₁C + c2 • e₂C + c3 • e₃C := by
        ext k
        have hdot : ∀ a : Fin 3,
            e₁C a * e₁C k + e₂C a * e₂C k + e₃C a * e₃C k =
              if a = k then 1 else 0 := fun a ↦ by
          by_cases hak : a = k <;>
            simpa [e₁C, e₂C, e₃C, hak] using congrArg (fun r : ℝ ↦ (r : ℂ)) (hortho a k)
        have hcomb : (c1 • e₁C + c2 • e₂C + c3 • e₃C) k =
            x 0 * (e₁C 0 * e₁C k + e₂C 0 * e₂C k + e₃C 0 * e₃C k) +
            x 1 * (e₁C 1 * e₁C k + e₂C 1 * e₂C k + e₃C 1 * e₃C k) +
            x 2 * (e₁C 2 * e₁C k + e₂C 2 * e₂C k + e₃C 2 * e₃C k) := by
          simp only [c1, c2, c3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcomb, hdot 0, hdot 1, hdot 2]; fin_cases k <;> simp
      have hc12 : c1 + Complex.I * c2 = 0 := by
        have he_eq :
            ∀ k : Fin 3, e k = (r : ℂ) * (e₁C k + Complex.I * e₂C k) := fun k ↦ by
          apply Complex.ext
          · simp [e₁C, e₂C, e₁, e₂, a, mul_div_cancel₀ _ hr_pos.ne']
          · simp [e₁C, e₂C, e₁, e₂, b, mul_div_cancel₀ _ hr_pos.ne']
        have hmul : (r : ℂ) * (c1 + Complex.I * c2) = 0 := by
          have : (r : ℂ) * (c1 + Complex.I * c2) = x 0 * e 0 + x 1 * e 1 + x 2 * e 2 := by
            simp only [c1, c2, he_eq 0, he_eq 1, he_eq 2]; ring
          rw [this, hxe]
        exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      have hc2_eq : c2 = Complex.I * c1 := by
        have := congrArg (Complex.I * ·) hc12
        linear_combination -this + c2 * Complex.I_sq
      have hJeq : Jlin x = c1 • Kp + c3 • K₃ := by
        rw [hrecon, hc2_eq]
        simp only [Jlin, Kp, K₁, K₂, K₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; module
      refine ⟨c3 * (lam : ℂ), ?_⟩
      rw [hJeq, add_mulVec, smul_mulVec, smul_mulVec, hKpv, hK₃v, smul_zero, zero_add, smul_smul]
    exact ⟨α, β, hab, v, hvne,
      heig_of_orth U (by simp [e, cross]; ring),
      heig_of_orth W (by simp [e, cross]; ring)⟩

/-! ### Closure of the Hermitian Pauli-tensor branch at \((8, 4)\) -/

/-- A Hermitian matrix has real trace. -/
private lemma trace_eq_ofReal_re_pa (A : Mat4) (hAh : Aᴴ = A) :
    A.trace = ((A.trace.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · have hst : star A.trace = A.trace := by rw [← trace_conjTranspose, hAh]
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]; linarith

/-- The commutator \(i[A, B]\) is trace-orthogonal to \(A\) and to \(B\). -/
private lemma re_trace_comm_mul_pa (A B : Mat4) :
    ((Complex.I • (A * B - B * A)) * A).trace.re = 0 ∧
      ((Complex.I • (A * B - B * A)) * B).trace.re = 0 := by
  constructor <;> simp only [Matrix.smul_mul, Matrix.sub_mul, trace_smul, trace_sub]
  · rw [mul_assoc A B A, trace_mul_comm A (B * A), sub_self, smul_zero, Complex.zero_re]
  · rw [mul_assoc B A B, trace_mul_comm B (A * B), sub_self, smul_zero, Complex.zero_re]

/-- Constant rank \(4\) excludes a common eigenvector of the two pencils of \(K\). -/
private lemma no_common_eigvec_pa {Ksub : Submodule ℂ Mat84} {L M N : Mat4}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 M N ∈ Ksub) (hA₃ : stackMat4 L M ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M]) :
    ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (α • M + β • L) *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (α • N + β • M) *ᵥ v = ν • v)) := by
  rintro α β hab v hvne ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩
  let Dcomb :=
    α • stackMat4 M N + β • stackMat4 L M - μ • stackMat4 1 0 - ν • stackMat4 0 1
  have hDmem : Dcomb ∈ Ksub := Ksub.sub_mem (Ksub.sub_mem (Ksub.add_mem (Ksub.smul_mem α hA₂)
    (Ksub.smul_mem β hA₃)) (Ksub.smul_mem μ hA₀)) (Ksub.smul_mem ν hA₁)
  have hDne : Dcomb ≠ 0 := fun h0 ↦ by
    have hlin := Fintype.linearIndependent_iff.mp hli ![-μ, -ν, α, β] (by
      simpa [Fin.sum_univ_four, Dcomb, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
        using h0)
    rcases hab with hα | hβ
    · exact hα (hlin 2)
    · exact hβ (hlin 3)
  have hDeq :
      Dcomb = stackMat4 (α • M + β • L - μ • 1) (α • N + β • M - ν • 1) := by
    ext i j; by_cases hi : i.val < 4 <;> simp [Dcomb, stackMat4, hi]
  have hkill : Dcomb *ᵥ v = 0 := by
    rw [hDeq, stackMat4_mulVec_eq_zero_iff]
    exact ⟨by rw [sub_mulVec, hμ, smul_mulVec, one_mulVec, sub_self],
      by rw [sub_mulVec, hν, smul_mulVec, one_mulVec, sub_self]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Dcomb.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  simp only [Matrix.finrank_range_mulVecLin] at hrn; change Dcomb.rank + _ = 4 at hrn
  rw [hrank Dcomb hDmem hDne] at hrn
  have hker0 : LinearMap.ker Dcomb.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hvne ((Submodule.mem_bot ℂ).mp (hker0 ▸ hkill))

/-- The commutator bracket \(i[A, B]\) preserves the real span of \(H_1, H_2, H_3\) once it
preserves it on the generators. -/
private lemma comm_mem_of_span_range_pa {TH0 : Submodule ℝ Mat4} {H₁ H₂ H₃ : Mat4}
    (hTH0_eq : Submodule.span ℝ (Set.range ![H₁, H₂, H₃]) = TH0)
    (hpair : ∀ i j : Fin 3, Complex.I • (![H₁, H₂, H₃] i * ![H₁, H₂, H₃] j -
      ![H₁, H₂, H₃] j * ![H₁, H₂, H₃] i) ∈ TH0) :
    ∀ A B : Mat4, A ∈ TH0 → B ∈ TH0 → Complex.I • (A * B - B * A) ∈ TH0 := by
  intro A B hA hB
  rw [← hTH0_eq, Submodule.mem_span_range_iff_exists_fun] at hA hB
  obtain ⟨a, rfl⟩ := hA; obtain ⟨b, rfl⟩ := hB
  have hEq : Complex.I •
      ((∑ i, a i • ![H₁, H₂, H₃] i) * (∑ j, b j • ![H₁, H₂, H₃] j) -
       (∑ j, b j • ![H₁, H₂, H₃] j) * (∑ i, a i • ![H₁, H₂, H₃] i)) =
      ∑ i : Fin 3, ∑ j : Fin 3, (a i * b j) •
        (Complex.I • (![H₁, H₂, H₃] i * ![H₁, H₂, H₃] j -
          ![H₁, H₂, H₃] j * ![H₁, H₂, H₃] i)) := by
    have h1 : (∑ i : Fin 3, a i • ![H₁, H₂, H₃] i) * (∑ j : Fin 3, b j • ![H₁, H₂, H₃] j) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (a i * b j) • (![H₁, H₂, H₃] i * ![H₁, H₂, H₃] j) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (b j)]
    have h2 : (∑ j : Fin 3, b j • ![H₁, H₂, H₃] j) * (∑ i : Fin 3, a i • ![H₁, H₂, H₃] i) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (a i * b j) • (![H₁, H₂, H₃] j * ![H₁, H₂, H₃] i) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]
  rw [hEq]
  exact TH0.sum_mem fun i _ ↦ TH0.sum_mem fun j _ ↦ TH0.smul_mem _ (hpair i j)

/-- Real linear dependence of \(H_1, H_2, H_3\) bounds \(\dim \operatorname{span}\{I, H_1, H_2,
    H_3\}\)
by \(3\). -/
private lemma finrank_span_le_three_of_dep_pa {H₁ H₂ H₃ : Mat4}
    (hliH : ¬ LinearIndependent ℝ ![H₁, H₂, H₃]) :
    Module.finrank ℂ (Submodule.span ℂ ({(1 : Mat4), H₁, H₂, H₃} : Set Mat4)) ≤ 3 := by
  rw [Fintype.linearIndependent_iff] at hliH; push Not at hliH
  obtain ⟨r, hrsum, k₀, hrk₀⟩ := hliH
  let S : Submodule ℂ Mat4 := Submodule.span ℂ ({(1 : Mat4), H₁, H₂, H₃} : Set Mat4)
  change Module.finrank ℂ S ≤ 3
  have hHdep : (r 0 : ℂ) • H₁ + (r 1 : ℂ) • H₂ + (r 2 : ℂ) • H₃ = 0 := by
    simpa [Fin.sum_univ_three, Complex.real_smul] using hrsum
  have hsolve : ∀ (c₀ c₁ c₂ : ℂ) (X₀ X₁ X₂ : Mat4), c₀ ≠ 0 →
      c₀ • X₀ + c₁ • X₁ + c₂ • X₂ = 0 →
      X₀ ∈ Submodule.span ℂ ({(1 : Mat4), X₁, X₂} : Set Mat4) :=
    fun c₀ c₁ c₂ X₀ X₁ X₂ hc₀ h ↦ by
      have hEq : X₀ = (-(c₁ / c₀)) • X₁ + (-(c₂ / c₀)) • X₂ := by
        ext i j; have hij := congrFun (congrFun h i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] at hij ⊢
        field_simp [hc₀]; linear_combination hij
      rw [hEq]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hdrop : ∃ A B : Mat4, S ≤ Submodule.span ℂ ({(1 : Mat4), A, B} : Set Mat4) := by
    fin_cases k₀
    · refine ⟨H₂, H₃, Submodule.span_le.mpr ?_⟩
      rintro Z (hZ | hZ | hZ | hZ) <;> rw [hZ]
      · exact Submodule.subset_span (Or.inl rfl)
      · exact hsolve (r 0 : ℂ) (r 1 : ℂ) (r 2 : ℂ) H₁ H₂ H₃
          (Complex.ofReal_ne_zero.mpr hrk₀) hHdep
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · exact Submodule.subset_span (Or.inr (Or.inr rfl))
    · refine ⟨H₁, H₃, Submodule.span_le.mpr ?_⟩
      rintro Z (hZ | hZ | hZ | hZ) <;> rw [hZ]
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · exact hsolve (r 1 : ℂ) (r 0 : ℂ) (r 2 : ℂ) H₂ H₁ H₃
          (Complex.ofReal_ne_zero.mpr hrk₀) (by rw [← hHdep]; module)
      · exact Submodule.subset_span (Or.inr (Or.inr rfl))
    · refine ⟨H₁, H₂, Submodule.span_le.mpr ?_⟩
      rintro Z (hZ | hZ | hZ | hZ) <;> rw [hZ]
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · exact Submodule.subset_span (Or.inr (Or.inr rfl))
      · exact hsolve (r 2 : ℂ) (r 0 : ℂ) (r 1 : ℂ) H₃ H₁ H₂
          (Complex.ofReal_ne_zero.mpr hrk₀) (by rw [← hHdep]; module)
  obtain ⟨A, B, hSle⟩ := hdrop
  have h3 : Module.finrank ℂ (Submodule.span ℂ ({(1 : Mat4), A, B} : Set Mat4)) ≤ 3 := by
    rw [show Submodule.span ℂ ({(1 : Mat4), A, B} : Set Mat4) =
          LinearMap.range (Fintype.linearCombination ℂ ![(1 : Mat4), A, B]) by
        rw [Fintype.range_linearCombination]; congr 1; ext x
        simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
          Set.mem_singleton_iff, eq_comm]]
    exact (LinearMap.finrank_range_le _).trans (by simp)
  exact (Submodule.finrank_mono hSle).trans h3

/-- A common eigenvector for the pencil of \(M, L, N\) expanded in an \(\mathfrak{su}(2)\)-type
basis \(B_1, B_2, B_3\). -/
private lemma exists_common_eigvec_of_su2_basis_pa {B₁ B₂ B₃ L M N : Mat4} {γ : ℝ}
    (h1 : B₁ᴴ = B₁) (h2 : B₂ᴴ = B₂) (h3 : B₃ᴴ = B₃)
    (hB12_eq : Complex.I • (B₁ * B₂ - B₂ * B₁) = γ • B₃)
    (hB23_eq : Complex.I • (B₂ * B₃ - B₃ * B₂) = γ • B₁)
    (hB31_eq : Complex.I • (B₃ * B₁ - B₁ * B₃) = γ • B₂)
    {m₀ l₀ n₀ : ℂ} {u p q : Fin 3 → ℂ}
    (hM_eq : M = m₀ • (1 : Mat4) + u 0 • B₁ + u 1 • B₂ + u 2 • B₃)
    (hL_eq : L = l₀ • (1 : Mat4) + p 0 • B₁ + p 1 • B₂ + p 2 • B₃)
    (hN_eq : N = n₀ • (1 : Mat4) + q 0 • B₁ + q 1 • B₂ + q 2 • B₃) :
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
      (∃ μ : ℂ, (α • M + β • L) *ᵥ v = μ • v) ∧ (∃ ν : ℂ, (α • N + β • M) *ᵥ v = ν • v) := by
  by_cases hγ : γ = 0
  · have hcomm_of_zero :
        ∀ A B C : Mat4, Complex.I • (A * B - B * A) = γ • C → A * B = B * A :=
      fun A B C hEq ↦ sub_eq_zero.mp (by
        have := congrArg (Complex.I • ·) hEq
        rw [hγ, zero_smul, smul_zero, smul_smul, Complex.I_mul_I, neg_one_smul,
          neg_eq_zero] at this
        exact this)
    have hc12 := hcomm_of_zero B₁ B₂ B₃ hB12_eq
    have hc23 := hcomm_of_zero B₂ B₃ B₁ hB23_eq
    have hc31 := hcomm_of_zero B₃ B₁ B₂ hB31_eq
    have hMN : M * N = N * M := by
      rw [hM_eq, hN_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one,
        one_mul, hc12, hc23, hc31]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    obtain ⟨v, hvne, hμ, hν⟩ := exists_common_eigenvector_of_comm hMN
    exact ⟨1, 0, Or.inl one_ne_zero, v, hvne, by simpa using hμ, by simpa using hν⟩
  · have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    let cγ : ℂ := -((γ : ℂ)⁻¹); let J₁ := cγ • B₁; let J₂ := cγ • B₂; let J₃ := cγ • B₃
    have hcγ_st : star cγ = cγ := by
      simp only [cγ, star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hJ_h : J₁ᴴ = J₁ ∧ J₂ᴴ = J₂ ∧ J₃ᴴ = J₃ :=
      ⟨by rw [conjTranspose_smul, hcγ_st, h1],
       by rw [conjTranspose_smul, hcγ_st, h2],
       by rw [conjTranspose_smul, hcγ_st, h3]⟩
    have hJ_comm : ∀ (A B C : Mat4), Complex.I • (A * B - B * A) = γ • C →
        (cγ • A) * (cγ • B) - (cγ • B) * (cγ • A) =
          Complex.I • (cγ • C) := fun A B C hEq ↦ by
      have hEq' : Complex.I • (A * B - B * A) = (γ : ℂ) • C := by
        rw [hEq]; ext i j; simp [Complex.real_smul]
      have hAB : A * B - B * A = (-(Complex.I * (γ : ℂ))) • C := by
        have h := congrArg ((-Complex.I) • ·) hEq'
        simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h; exact h
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub, hAB]
      refine congrArg (· • C) ?_
      simp only [cγ]; field_simp [hγC]
    let svec : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun x k ↦ (-(γ : ℂ)) * x k
    obtain ⟨α, β, hab, v, hvne, ⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
      exists_common_eigenvector_of_su2_rep hJ_h.1 hJ_h.2.1 hJ_h.2.2
        (hJ_comm B₁ B₂ B₃ hB12_eq) (hJ_comm B₂ B₃ B₁ hB23_eq)
        (hJ_comm B₃ B₁ B₂ hB31_eq) (svec u) (svec p) (svec q)
    have hcomb : ∀ (A B : Mat4) (a₀ b₀ : ℂ) (x y : Fin 3 → ℂ),
        A = a₀ • (1 : Mat4) + x 0 • B₁ + x 1 • B₂ + x 2 • B₃ →
        B = b₀ • (1 : Mat4) + y 0 • B₁ + y 1 • B₂ + y 2 • B₃ →
        α • A + β • B = (α * a₀ + β * b₀) • (1 : Mat4) +
          ((α • svec x + β • svec y) 0 • J₁ + (α • svec x + β • svec y) 1 • J₂ +
           (α • svec x + β • svec y) 2 • J₃) := fun A B a₀ b₀ x y hA hB ↦ by
        rw [hA, hB]; ext i j
        simp only [J₁, J₂, J₃, cγ, svec, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        field_simp [hγC]; ring
    refine ⟨α, β, hab, v, hvne,
      ⟨α * m₀ + β * l₀ + μ, ?_⟩, ⟨α * n₀ + β * m₀ + ν, ?_⟩⟩
    · rw [hcomb M L m₀ l₀ u p hM_eq hL_eq, add_mulVec, smul_mulVec, one_mulVec, hμ]; module
    · rw [hcomb N M n₀ m₀ q u hN_eq hM_eq, add_mulVec, smul_mulVec, one_mulVec, hν]; module


/-- **Closure of the Hermitian Pauli-tensor scalar \(\dim T = 4\) branch at \((8, 4)\).** If
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) has constant rank \(4\) on \(K \setminus \{0\}\),
contains linearly independent \(A_0 = [I_4; 0]\), \(A_1 = [0; I_4]\), \(A_2 = [M; N]\),
\(A_3 = [L; M]\), has Gram span \(T\) of dimension at most \(4\), and
\(X_1 = \frac{1}{2}(L - N)\), \(X_2 = \frac{i}{2}(L + N)\), \(X_3 = M\) are all Hermitian,
then a contradiction follows. -/
theorem not_hermitian_pauliTensor_of_eq_eight_four
    {Ksub : Submodule ℂ Mat84} {L M N : Mat4}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 M N ∈ Ksub) (hA₃ : stackMat4 L M ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M])
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hX₁h : ((2⁻¹ : ℂ) • (L - N))ᴴ = (2⁻¹ : ℂ) • (L - N))
    (hX₂h : ((2⁻¹ * Complex.I) • (L + N))ᴴ = (2⁻¹ * Complex.I) • (L + N))
    (hX₃h : Mᴴ = M) : False := by
  set T : Submodule ℂ Mat4 :=
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  set X₁ : Mat4 := (2⁻¹ : ℂ) • (L - N)
  set X₂ : Mat4 := (2⁻¹ * Complex.I) • (L + N)
  set X₃ : Mat4 := M
  obtain ⟨hI_T, hX₁_T, hX₂_T, hX₃_T, _, _, _, _, hcomm_all⟩ :=
    pauliTensor_mem_of_scalar_gramSpan_eq_four hA₀ hA₁ hA₂ hA₃
  obtain ⟨_, hc23_T, hc31_T, hc12_T⟩ := hcomm_all hX₁h hX₂h hX₃h
  have hno_common := no_common_eigvec_pa hrank hA₀ hA₁ hA₂ hA₃ hli
  let t1 : ℝ := X₁.trace.re / 4
  let t2 : ℝ := X₂.trace.re / 4
  let t3 : ℝ := X₃.trace.re / 4
  let H₁ : Mat4 := X₁ - (t1 : ℂ) • (1 : Mat4)
  let H₂ : Mat4 := X₂ - (t2 : ℂ) • (1 : Mat4)
  let H₃ : Mat4 := X₃ - (t3 : ℂ) • (1 : Mat4)
  have hH_h : H₁ᴴ = H₁ ∧ H₂ᴴ = H₂ ∧ H₃ᴴ = H₃ :=
    ⟨by simp [H₁, hX₁h], by simp [H₂, hX₂h], by simp [H₃, hX₃h]⟩
  have hH_tr : H₁.trace = 0 ∧ H₂.trace = 0 ∧ H₃.trace = 0 := by
    have htr0 : ∀ X : Mat4, Xᴴ = X →
        (X - ((X.trace.re / 4 : ℝ) : ℂ) • (1 : Mat4)).trace = 0 := fun X hXh ↦ by
      let t : ℝ := X.trace.re / 4
      change (X - (t : ℂ) • (1 : Mat4)).trace = 0
      rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
          trace_eq_ofReal_re_pa X hXh]
      simp only [t, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    exact ⟨htr0 X₁ hX₁h, htr0 X₂ hX₂h, htr0 X₃ hX₃h⟩
  have hH_T : H₁ ∈ T ∧ H₂ ∈ T ∧ H₃ ∈ T :=
    ⟨T.sub_mem hX₁_T (T.smul_mem _ hI_T), T.sub_mem hX₂_T (T.smul_mem _ hI_T),
      T.sub_mem hX₃_T (T.smul_mem _ hI_T)⟩
  have hLMN_span : ∀ Y ∈ ({L, M, N} : Set Mat4),
      Y ∈ Submodule.span ℂ ({(1 : Mat4), H₁, H₂, H₃} : Set Mat4) := by
    let S := Submodule.span ℂ ({(1 : Mat4), H₁, H₂, H₃} : Set Mat4)
    have h1S : (1 : Mat4) ∈ S := Submodule.subset_span (by simp)
    have hXS : ∀ (X : Mat4) (t : ℝ), X - (t : ℂ) • (1 : Mat4) ∈ S → X ∈ S := fun X t h ↦ by
      rw [show X = (X - (t : ℂ) • (1 : Mat4)) + (t : ℂ) • 1 by abel]
      exact S.add_mem h (S.smul_mem _ h1S)
    have hX1S : X₁ ∈ S := hXS X₁ t1 (show H₁ ∈ S from Submodule.subset_span (by simp))
    have hX2S : X₂ ∈ S := hXS X₂ t2 (show H₂ ∈ S from Submodule.subset_span (by simp))
    have hX3S : M ∈ S := hXS M t3 (show H₃ ∈ S from Submodule.subset_span (by simp))
    obtain ⟨hLeq, hNeq⟩ := pauli_recover_LN L N
    have hLS : L ∈ S := hLeq ▸ S.sub_mem hX1S (S.smul_mem _ hX2S)
    have hNS : N ∈ S := hNeq ▸ S.neg_mem (S.add_mem hX1S (S.smul_mem _ hX2S))
    rintro Y (rfl | rfl | rfl); exacts [hLS, hX3S, hNS]
  by_cases hliH : LinearIndependent ℝ ![H₁, H₂, H₃]
  · have hTadj : ∀ X ∈ T, Xᴴ ∈ T := fun X hX ↦ by
      induction hX using Submodule.span_induction with
      | mem _ hx => obtain ⟨A, hA, B, hB, rfl⟩ := hx
                    exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
      | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
    let TH : Submodule ℝ Mat4 := hermitianSlice T
    have hTH_le4 : Module.finrank ℝ TH ≤ 4 := by
      rw [finrank_hermitianSlice T hTadj]; exact hT4
    let TH0 : Submodule ℝ Mat4 :=
      { carrier := {X | X ∈ TH ∧ X.trace = 0}
        zero_mem' := ⟨TH.zero_mem, by simp⟩
        add_mem' := fun h1 h2 ↦
          ⟨TH.add_mem h1.1 h2.1, by rw [trace_add, h1.2, h2.2, add_zero]⟩
        smul_mem' := fun r X h ↦ ⟨TH.smul_mem r h.1, by
          change ((r : ℂ) • X).trace = 0; rw [trace_smul, h.2, smul_zero]⟩ }
    have hTH0_le3 : Module.finrank ℝ TH0 ≤ 3 := by
      have hlt : TH0 < TH := lt_of_le_of_ne (fun _ h ↦ h.1) fun hEq ↦ by
        have h1 : (1 : Mat4) ∈ TH0 := hEq.symm ▸ (⟨hI_T, conjTranspose_one⟩ : (1 : Mat4) ∈ TH)
        have htr := h1.2
        simp only [trace_one, Fintype.card_fin] at htr; norm_num at htr
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hTH0_eq : Submodule.span ℝ (Set.range ![H₁, H₂, H₃]) = TH0 := by
      have hle : Submodule.span ℝ (Set.range ![H₁, H₂, H₃]) ≤ TH0 := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
        · exact ⟨⟨hH_T.1, hH_h.1⟩, hH_tr.1⟩
        · exact ⟨⟨hH_T.2.1, hH_h.2.1⟩, hH_tr.2.1⟩
        · exact ⟨⟨hH_T.2.2, hH_h.2.2⟩, hH_tr.2.2⟩
      have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![H₁, H₂, H₃])) = 3 := by
        rw [finrank_span_eq_card hliH, Fintype.card_fin]
      exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
    obtain ⟨B₁, B₂, B₃, hB₁_mem, hB₂_mem, hB₃_mem, hB_span, hB_expand⟩ :=
      exists_orthonormal_basis_of_finrank_le_three_hermitian hTH0_le3 (fun _ h ↦ h.1.2)
        ⟨⟨hH_T.1, hH_h.1⟩, hH_tr.1⟩ ⟨⟨hH_T.2.1, hH_h.2.1⟩, hH_tr.2.1⟩
        ⟨⟨hH_T.2.2, hH_h.2.2⟩, hH_tr.2.2⟩ hliH
    have hcomm_H :
        ∀ A B : Mat4, A ∈ TH0 → B ∈ TH0 → Complex.I • (A * B - B * A) ∈ TH0 := by
      have hpair : ∀ i j : Fin 3,
          Complex.I • (![H₁, H₂, H₃] i * ![H₁, H₂, H₃] j -
            ![H₁, H₂, H₃] j * ![H₁, H₂, H₃] i) ∈ TH0 := by
        have hch : ∀ A B : Mat4, Aᴴ = A → Bᴴ = B →
            (Complex.I • (A * B - B * A))ᴴ =
              Complex.I • (A * B - B * A) := fun A B hA hB ↦ by
          simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, Complex.star_def,
            Complex.conj_I, hA, hB, neg_smul, ← smul_neg, neg_sub]
        have hctr : ∀ A B : Mat4, (Complex.I • (A * B - B * A)).trace = 0 := fun A B ↦ by
          rw [trace_smul, trace_sub, trace_mul_comm A B, sub_self, smul_zero]
        have hshift : ∀ (A B : Mat4) (s t : ℂ),
            Complex.I • ((A - s • 1) * (B - t • 1) - (B - t • 1) * (A - s • 1)) =
              Complex.I • (A * B - B * A) := fun A B s t ↦ by
          refine congrArg (Complex.I • ·) ?_
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            mul_one, one_mul]; module
        have hm12 : Complex.I • (H₁ * H₂ - H₂ * H₁) ∈ TH0 :=
          ⟨⟨by rw [(hshift X₁ X₂ t1 t2 : Complex.I • (H₁ * H₂ - H₂ * H₁) = _)]; exact hc12_T,
            hch H₁ H₂ hH_h.1 hH_h.2.1⟩, hctr H₁ H₂⟩
        have hm23 : Complex.I • (H₂ * H₃ - H₃ * H₂) ∈ TH0 :=
          ⟨⟨by rw [(hshift X₂ X₃ t2 t3 : Complex.I • (H₂ * H₃ - H₃ * H₂) = _)]; exact hc23_T,
            hch H₂ H₃ hH_h.2.1 hH_h.2.2⟩, hctr H₂ H₃⟩
        have hm31 : Complex.I • (H₃ * H₁ - H₁ * H₃) ∈ TH0 :=
          ⟨⟨by rw [(hshift X₃ X₁ t3 t1 : Complex.I • (H₃ * H₁ - H₁ * H₃) = _)]; exact hc31_T,
            hch H₃ H₁ hH_h.2.2 hH_h.1⟩, hctr H₃ H₁⟩
        have hswap : ∀ A B : Mat4, Complex.I • (A * B - B * A) ∈ TH0 →
            Complex.I • (B * A - A * B) ∈ TH0 := fun A B h ↦ by
          rw [show Complex.I • (B * A - A * B) = -(Complex.I • (A * B - B * A)) by
            rw [← smul_neg, neg_sub]]
          exact TH0.neg_mem h
        intro i j; fin_cases i <;> fin_cases j
        · change Complex.I • (H₁ * H₁ - H₁ * H₁) ∈ TH0; simp
        · exact hm12
        · exact hswap H₃ H₁ hm31
        · exact hswap H₁ H₂ hm12
        · change Complex.I • (H₂ * H₂ - H₂ * H₂) ∈ TH0; simp
        · exact hm23
        · exact hm31
        · exact hswap H₂ H₃ hm23
        · change Complex.I • (H₃ * H₃ - H₃ * H₃) ∈ TH0; simp
      exact comm_mem_of_span_range_pa hTH0_eq hpair
    let γ : ℝ := ((Complex.I • (B₁ * B₂ - B₂ * B₁)) * B₃).trace.re
    have hB12_eq : Complex.I • (B₁ * B₂ - B₂ * B₁) = γ • B₃ := by
      have h := hB_expand _ (hcomm_H B₁ B₂ hB₁_mem hB₂_mem)
      rw [(re_trace_comm_mul_pa B₁ B₂).1, (re_trace_comm_mul_pa B₁ B₂).2] at h; simpa [γ] using h
    have hB23_eq : Complex.I • (B₂ * B₃ - B₃ * B₂) = γ • B₁ := by
      have h := hB_expand _ (hcomm_H B₂ B₃ hB₂_mem hB₃_mem)
      rw [(re_trace_comm_mul_pa B₂ B₃).1, (re_trace_comm_mul_pa B₂ B₃).2] at h
      have hcyc : ((Complex.I • (B₂ * B₃ - B₃ * B₂)) * B₁).trace.re = γ := by
        simp only [γ, Matrix.smul_mul, Matrix.sub_mul, trace_smul, trace_sub]
        refine congrArg (fun z : ℂ ↦ (Complex.I • z).re) ?_
        rw [trace_mul_comm (B₂ * B₃) B₁, ← mul_assoc B₁ B₂ B₃,
          mul_assoc B₃ B₂ B₁, trace_mul_comm B₃ (B₂ * B₁)]
      simp only [hcyc, zero_smul, add_zero] at h; exact h
    have hB31_eq : Complex.I • (B₃ * B₁ - B₁ * B₃) = γ • B₂ := by
      have h := hB_expand _ (hcomm_H B₃ B₁ hB₃_mem hB₁_mem)
      rw [(re_trace_comm_mul_pa B₃ B₁).1, (re_trace_comm_mul_pa B₃ B₁).2] at h
      have hcyc : ((Complex.I • (B₃ * B₁ - B₁ * B₃)) * B₂).trace.re = γ := by
        simp only [γ, Matrix.smul_mul, Matrix.sub_mul, trace_smul, trace_sub]
        refine congrArg (fun z : ℂ ↦ (Complex.I • z).re) ?_
        rw [mul_assoc B₃ B₁ B₂, trace_mul_comm B₃ (B₁ * B₂),
          trace_mul_comm (B₁ * B₃) B₂, ← mul_assoc B₂ B₁ B₃]
      simp only [hcyc, zero_smul, zero_add, add_zero] at h; exact h
    have hLMN_B : ∀ Y ∈ ({L, M, N} : Set Mat4),
        ∃ c₀ : ℂ, ∃ x : Fin 3 → ℂ,
          Y = c₀ • (1 : Mat4) + x 0 • B₁ + x 1 • B₂ + x 2 • B₃ := by
      intro Y hY
      have hleC : Submodule.span ℂ ({(1 : Mat4), H₁, H₂, H₃} : Set Mat4) ≤
          Submodule.span ℂ (Set.range ![(1 : Mat4), B₁, B₂, B₃]) := by
        have hmemB :
            ∀ Z ∈ TH0, Z ∈ Submodule.span ℂ (Set.range ![(1 : Mat4), B₁, B₂, B₃]) :=
          fun Z hZ ↦ by
            have hZ' : Z ∈ Submodule.span ℝ (Set.range ![B₁, B₂, B₃]) := hB_span.symm ▸ hZ
            rw [Submodule.mem_span_range_iff_exists_fun] at hZ'
            obtain ⟨c, hc⟩ := hZ'
            rw [← hc]; exact Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ (c j : ℂ)
                (Submodule.subset_span ⟨j.succ, by fin_cases j <;> rfl⟩)
        rw [Submodule.span_le]; rintro Z (rfl | rfl | rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact hmemB H₁ ⟨⟨hH_T.1, hH_h.1⟩, hH_tr.1⟩
        · exact hmemB H₂ ⟨⟨hH_T.2.1, hH_h.2.1⟩, hH_tr.2.1⟩
        · exact hmemB H₃ ⟨⟨hH_T.2.2, hH_h.2.2⟩, hH_tr.2.2⟩
      have hY' := hleC (hLMN_span Y hY)
      rw [Submodule.mem_span_range_iff_exists_fun] at hY'
      obtain ⟨c, hc⟩ := hY'
      refine ⟨c 0, ![c 1, c 2, c 3], ?_⟩
      rw [← hc, Fin.sum_univ_four]; simp [add_assoc]
    obtain ⟨m₀, u, hM_eq⟩ := hLMN_B M (by simp)
    obtain ⟨l₀, p, hL_eq⟩ := hLMN_B L (by simp)
    obtain ⟨n₀, q, hN_eq⟩ := hLMN_B N (by simp)
    obtain ⟨α, β, hab, v, hvne, hμ, hν⟩ := exists_common_eigvec_of_su2_basis_pa
      hB₁_mem.1.2 hB₂_mem.1.2 hB₃_mem.1.2 hB12_eq hB23_eq hB31_eq hM_eq hL_eq hN_eq
    exact hno_common α β hab v hvne ⟨hμ, hν⟩
  · let S : Submodule ℂ Mat4 := Submodule.span ℂ ({(1 : Mat4), H₁, H₂, H₃} : Set Mat4)
    have hS3 : Module.finrank ℂ S ≤ 3 := finrank_span_le_three_of_dep_pa hliH
    obtain ⟨α, β, hab, v, hvne, hμ, hν⟩ := exists_common_eigenvector_of_quotient_le_two
      (Submodule.subset_span (by simp) : (1 : Mat4) ∈ S) hS3
      (hLMN_span M (by simp)) (hLMN_span L (by simp))
      (hLMN_span N (by simp)) (hLMN_span M (by simp))
    exact hno_common α β hab v hvne ⟨hμ, hν⟩

end Kraus

end
