/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadratic

/-!
# Hermitian normal form for the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) branch at \((8, 4)\)

Reduces the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) biquadratic output of
`ConfusabilityGramEightFourBiquadratic` (\(M \equiv 0\)) to an explicit Hermitian basis and
proves that the leading coupling coefficient \(g_3\) is nonzero:

1. **Unit-modulus square root (`Kraus.exists_unit_sqrt`):** every \(\beta' \in \mathbb{C}\) with
   \(\overline{\beta'} \beta' = 1\) admits \(\omega \in \mathbb{C}\) with \(\|\omega\| = 1\),
   \(\overline{\omega} \omega = 1\), and \(\omega^2 = \beta'\).
2. **Cubic coefficient vanishing (`Kraus.cubic_coeffs_eq_zero_of_four_roots`):** any complex
   degree-\(\le 3\) polynomial vanishing at four pairwise distinct points has all four coefficients
   equal to zero.
3. **Hermitian degenerate normal form (`Kraus.exists_hermitian_degenerate_normalForm`):** extracts
   a Hermitian matrix \(A = A^\dagger \in M_4(\mathbb{C})\) with connected off-diagonal support
   graph, unit-modulus \(\omega\), basis
   \(\{[I_4; 0], [0; P], [\omega P^2; A P], [-P^{-1} A P^{-1}; \overline{\omega} P^{-1}]\}
   \subseteq K\), Hermitian basis \(\{I_4, P^2, P A P, P^{-1} A P^{-1}\}\) of \(T\), and real
   scalars \(g_0, g_1, g_2, g_3, h_0, h_1, h_2, h_3 \in \mathbb{R}\) satisfying the conjugated
   Gram identities
   \(A^2 = -D + g_0 D^{-1} + g_1 I_4 + g_2 A + g_3 D^{-1} A D^{-1}\) and
   \(A D^{-1} A = -I_4 + h_0 D + h_1 D^2 + h_2 D A D + h_3 A\) (where \(D = P^2\)).
4. **Nonvanishing coupling (`Kraus.g3_ne_zero_of_hermitian_degenerate_normalForm`):** taking the
   commutator \([A, A^2] = 0\) and substituting the second identity forces
   \((1 + g_3 h_2) t_i t_j + (g_0 + g_3 h_3) = 0\) on every off-diagonal edge of \(A\); graph
   connectivity yields a vertex of degree at least \(2\), forcing \(1 + g_3 h_2 = 0\) and hence
   \(g_3 \neq 0\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the Hermitian normal form and
coupling nonvanishing for the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) branch of the \((8, 4)\)
Gram-span obstruction; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_unit_sqrt`
* `Kraus.cubic_coeffs_eq_zero_of_four_roots`
* `Kraus.exists_hermitian_degenerate_normalForm`
* `Kraus.g3_ne_zero_of_hermitian_degenerate_normalForm`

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

/-! ### Unit-modulus square root and cubic vanishing -/

/-- Every complex scalar \(\beta'\) with \(\overline{\beta'} \beta' = 1\) admits a unit-modulus
square root \(\omega \in \mathbb{C}\) satisfying \(\|\omega\| = 1\), \(\overline{\omega} \omega
= 1\), and \(\omega^2 = \beta'\). -/
lemma exists_unit_sqrt {β' : ℂ} (hβ' : star β' * β' = 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ star ω * ω = 1 ∧ ω ^ 2 = β' := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C β'
  have hP2 : P.coeff 2 = 1 := by simp [P, Polynomial.coeff_X_pow]
  have hPpos : 0 < P.degree := by
    have hne : P ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hP2, h0, Polynomial.coeff_zero])
    have hle : 2 ≤ P.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hP2]; exact one_ne_zero)
    rw [Polynomial.degree_eq_natDegree hne]; exact_mod_cast (by omega : 0 < P.natDegree)
  obtain ⟨ω, hω⟩ := Complex.exists_root hPpos
  have hωsq : ω ^ 2 = β' := sub_eq_zero.mp (by simpa [Polynomial.IsRoot, P] using hω)
  have hmul : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsq1 : (‖ω‖ ^ 2) ^ 2 = 1 := by
    have hC : ((‖ω‖ ^ 2 : ℝ) : ℂ) ^ 2 = 1 := by
      calc ((‖ω‖ ^ 2 : ℝ) : ℂ) ^ 2 = (star ω * ω) ^ 2 := by rw [hmul]
        _ = star (ω ^ 2) * (ω ^ 2) := by rw [star_pow]; ring
        _ = 1 := by rw [hωsq, hβ']
    exact_mod_cast hC
  have hn2 : ‖ω‖ ^ 2 = 1 := by nlinarith [sq_nonneg (‖ω‖ ^ 2 - 1), sq_nonneg ‖ω‖]
  have hn1 : ‖ω‖ = 1 := by nlinarith [norm_nonneg ω]
  exact ⟨ω, hn1, by rw [hmul, hn2, Complex.ofReal_one], hωsq⟩

/-- Any complex degree-\(\le 3\) polynomial vanishing at four pairwise distinct points has all four
coefficients equal to zero. -/
lemma cubic_coeffs_eq_zero_of_four_roots {x : Fin 4 → ℂ} (hx : Function.Injective x)
    {c₀ c₁ c₂ c₃ : ℂ} (h : ∀ j : Fin 4, c₀ + c₁ * x j + c₂ * x j ^ 2 + c₃ * x j ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hne : ∀ i j : Fin 4, i ≠ j → x i - x j ≠ 0 :=
    fun i j hij ↦ sub_ne_zero.mpr fun hEq ↦ hij (hx hEq)
  have hdiff1 : ∀ j : Fin 4, j ≠ 0 →
      c₁ + c₂ * (x j + x 0) + c₃ * (x j ^ 2 + x j * x 0 + x 0 ^ 2) = 0 := fun j hj ↦
    (mul_eq_zero.mp (by
      linear_combination h j - h 0 :
        (x j - x 0) * (c₁ + c₂ * (x j + x 0) +
          c₃ * (x j ^ 2 + x j * x 0 + x 0 ^ 2)) = 0)).resolve_left (hne j 0 hj)
  have hd1 := hdiff1 1 (by decide)
  have hd2 := hdiff1 2 (by decide)
  have hd3 := hdiff1 3 (by decide)
  have hdiff2 : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 →
      c₂ + c₃ * (x j + x 1 + x 0) = 0 := fun j hj0 hj1 ↦
    (mul_eq_zero.mp (by
      linear_combination hdiff1 j hj0 - hd1 :
        (x j - x 1) * (c₂ + c₃ * (x j + x 1 + x 0)) = 0)).resolve_left
      (hne j 1 hj1)
  have he2 := hdiff2 2 (by decide) (by decide)
  have he3 := hdiff2 3 (by decide) (by decide)
  have hc3 : c₃ = 0 := (mul_eq_zero.mp (by
    linear_combination he3 - he2 : (x 3 - x 2) * c₃ = 0)).resolve_left (hne 3 2 (by decide))
  have hc2 : c₂ = 0 := by rw [hc3, zero_mul, add_zero] at he2; exact he2
  have hc1 : c₁ = 0 := by rw [hc3, hc2] at hd1; linear_combination hd1
  have hc0 : c₀ = 0 := by have h0 := h 0; rw [hc3, hc2, hc1] at h0; linear_combination h0
  exact ⟨hc0, hc1, hc2, hc3⟩

/-- The scalar coefficients of \(\overline{\omega} L^\dagger - \omega L\) in the basis
\(\{I_4, D\}\) are purely imaginary. -/
private lemma skew_coeffs_dnf {t : Fin 4 → ℝ} (ht_inj : Function.Injective t) {L Dt : Mat4}
    {ω β' u₀ u₁ : ℂ} (hDt : Dt = diagonal fun j ↦ (t j : ℂ)) (hωn : star ω * ω = 1)
    (hωsq : ω ^ 2 = β') (hL_eq : Lᴴ = u₀ • (1 : Mat4) + u₁ • Dt + β' • L) :
    star (star ω * u₀) = -(star ω * u₀) ∧ star (star ω * u₁) = -(star ω * u₁) := by
  have hDt_adj : Dtᴴ = Dt := by rw [hDt]; exact diagonal_conjTranspose_ofReal t
  have hdiff : (star ω • Lᴴ - ω • L) + (star ω • Lᴴ - ω • L)ᴴ = 0 := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_conjTranspose, star_star]
    abel
  have hval : star ω • Lᴴ - ω • L = (star ω * u₀) • (1 : Mat4) + (star ω * u₁) • Dt := by
    rw [hL_eq, ← hωsq]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (L i j * ω) * hωn
  rw [hval, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    hDt_adj] at hdiff
  have hdiag : ∀ j : Fin 4,
      (star ω * u₀ + star (star ω * u₀)) + (star ω * u₁ + star (star ω * u₁)) * (t j : ℂ) = 0 :=
    fun j ↦ by
      have h := congrFun (congrFun hdiff j) j
      simp only [hDt, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
        smul_eq_mul, mul_one, Matrix.zero_apply] at h
      linear_combination h
  have h1 : star ω * u₁ + star (star ω * u₁) = 0 :=
    (mul_eq_zero.mp (by linear_combination hdiag 1 - hdiag 0 :
      (star ω * u₁ + star (star ω * u₁)) * ((t 1 : ℂ) - (t 0 : ℂ)) = 0)).resolve_right
      (sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (ht_inj (Complex.ofReal_injective h)))
  have h0 : star ω * u₀ + star (star ω * u₀) = 0 := by
    have hd := hdiag 0; rw [h1, zero_mul, add_zero] at hd; exact hd
  exact ⟨eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_right h1⟩

/-- Multiplying the \(G_{23}\) relation by \(D^{-1}\) and \(\overline{\omega}\) expresses
\(\overline{\omega} N + D^{-1} \tilde L D^{-1}\) in the span of \(D^{-2}, D^{-1}, I_4\). -/
private lemma diag_rel_dnf {L N Dt Dtinv Lt : Mat4} {ω β' u₀ u₁ a₀ a₁ α₀ α₁ : ℂ}
    (hDtinvDt : Dtinv * Dt = 1) (hDtDtinv : Dt * Dtinv = 1) (hωn : star ω * ω = 1)
    (hωsq : ω ^ 2 = β') (hα₀ : α₀ = (2 : ℂ)⁻¹ * (star ω * u₀))
    (hα₁ : α₁ = (2 : ℂ)⁻¹ * (star ω * u₁)) (hLt : Lt = ω • L + α₀ • (1 : Mat4) + α₁ • Dt)
    (hL_eq : Lᴴ = u₀ • (1 : Mat4) + u₁ • Dt + β' • L)
    (hG23_eq : Dt * N + Lᴴ * Dtinv = a₀ • (1 : Mat4) + a₁ • Dt) :
    star ω • N + Dtinv * Lt * Dtinv =
      (-α₀) • (Dtinv * Dtinv) + (star ω * a₀ - α₁) • Dtinv + (star ω * a₁) • (1 : Mat4) := by
  have h1 : Dtinv * (Dt * N + Lᴴ * Dtinv) = Dtinv * (a₀ • (1 : Mat4) + a₁ • Dt) :=
    congrArg (Dtinv * ·) hG23_eq
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hDtinvDt, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hDtinvDt] at h1
  have hLtilde_rel : star ω • Lᴴ = Lt + α₀ • (1 : Mat4) + α₁ • Dt := by
    rw [hL_eq, ← hωsq]; ext i j
    simp only [hLt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hα₀, hα₁]
    linear_combination (L i j * ω) * hωn
  have h2 := congrArg (star ω • ·) h1
  rw [smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, hLtilde_rel,
    Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, hDtDtinv, Matrix.mul_one, ← Matrix.mul_assoc Dtinv Lt Dtinv,
    smul_add, smul_smul, smul_smul] at h2
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination hij

/-- Comparing the skew-Hermitian parts of the diagonal relation forces \(\alpha_0 = 0\) and
makes \(\overline{\omega} a_0 - \alpha_1\) real. -/
private lemma cubic_dnf {t : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {N X Dt Dtinv : Mat4} {ω β' v₀ v₁ α₀ α₁ a₀ a₁ : ℂ}
    (hDt : Dt = diagonal fun j ↦ (t j : ℂ))
    (hDtinv : Dtinv = diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) (hωn' : ω * star ω = 1)
    (hωsq : ω ^ 2 = β') (hα₀_sk : star α₀ = -α₀) (hX_adj : Xᴴ = X)
    (hN_eq : Nᴴ = v₀ • (1 : Mat4) + v₁ • Dt + star β' • N)
    (hdiag_rel : star ω • N + Dtinv * X * Dtinv =
      (-α₀) • (Dtinv * Dtinv) + (star ω * a₀ - α₁) • Dtinv + (star ω * a₁) • (1 : Mat4)) :
    α₀ = 0 ∧ star (star ω * a₀ - α₁) = star ω * a₀ - α₁ := by
  have hDtinv_adj : Dtinvᴴ = Dtinv := by
    rw [hDtinv]; exact diagonal_conjTranspose_ofReal fun j ↦ (t j)⁻¹
  have htC_inj : Function.Injective (fun j : Fin 4 ↦ (t j : ℂ)) :=
    fun i j h ↦ ht_inj (Complex.ofReal_injective h)
  have hsk := congrArg (fun X : Mat4 ↦ X - Xᴴ) hdiag_rel
  have hLt_conj : (Dtinv * X * Dtinv)ᴴ = Dtinv * X * Dtinv := by
    simp only [conjTranspose_mul, hDtinv_adj, hX_adj, Matrix.mul_assoc]
  have hN_sk : star ω • N - (star ω • N)ᴴ = (-(ω * v₀)) • (1 : Mat4) + (-(ω * v₁)) • Dt := by
    rw [conjTranspose_smul, star_star, hN_eq, ← hωsq, star_pow]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(N i j * star ω) * hωn'
  have h4 : ∀ j : Fin 4,
      (-2 * α₀) + ((star ω * a₀ - α₁) - star (star ω * a₀ - α₁)) * (t j : ℂ) +
      ((star ω * a₁ - star (star ω * a₁)) + ω * v₀) * (t j : ℂ) ^ 2 +
      (ω * v₁) * (t j : ℂ) ^ 3 = 0 := fun j ↦ by
    have hj := congrFun (congrFun hsk j) j
    simp only [Matrix.sub_apply, Matrix.add_apply, conjTranspose_add, hLt_conj,
      conjTranspose_smul, conjTranspose_mul, hDtinv_adj, conjTranspose_one, star_neg,
      hα₀_sk, neg_neg] at hj
    have hNjj := congrFun (congrFun hN_sk j) j
    simp only [Matrix.sub_apply, Matrix.add_apply, conjTranspose_smul, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, smul_eq_mul, mul_one, hDt] at hNjj
    have hDtj : Dtinv j j = ((t j : ℂ)⁻¹) := by simp [hDtinv]
    have hDt2j : (Dtinv * Dtinv) j j = ((t j : ℂ)⁻¹) ^ 2 := by
      rw [hDtinv, diagonal_mul_diagonal]; simp [sq]
    have htj_ne : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos j).ne'
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one, hDtj, hDt2j] at hj
    have hcomb : -(ω * v₀) + -(ω * v₁) * (t j : ℂ) =
        (-2 * α₀) * (t j : ℂ)⁻¹ ^ 2 +
        ((star ω * a₀ - α₁) - star (star ω * a₀ - α₁)) * (t j : ℂ)⁻¹ +
        (star ω * a₁ - star (star ω * a₁)) := by linear_combination hj - hNjj
    have hmul := congrArg (· * (t j : ℂ) ^ 2) hcomb
    field_simp [htj_ne] at hmul
    linear_combination -hmul
  obtain ⟨hc0, hc1, _, _⟩ := cubic_coeffs_eq_zero_of_four_roots htC_inj h4
  exact ⟨by linear_combination -((2 : ℂ)⁻¹) * hc0, (sub_eq_zero.mp hc1).symm⟩

/-- Replacing \(L, N\) by \(\omega L + c D\) and \(-(\overline{\omega} N - e)\) keeps the
basis \(\{I_4, D, L, N\}\) linearly independent. -/
private lemma linearIndependent_basis_dnf {L N Dt M₂ M₃ : Mat4} {ω c₂ e : ℂ}
    (hli : LinearIndependent ℂ ![(1 : Mat4), Dt, L, N]) (hωne : ω ≠ 0)
    (hM₂ : M₂ = ω • L + c₂ • Dt) (hM₃ : -M₃ = star ω • N - e • (1 : Mat4)) :
    LinearIndependent ℂ ![(1 : Mat4), Dt, M₂, M₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hsum : c 0 • (1 : Mat4) + c 1 • Dt + c 2 • M₂ + c 3 • M₃ = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hM₃' : M₃ = -(star ω • N) + e • (1 : Mat4) := by
    have := congrArg Neg.neg hM₃; rw [neg_neg] at this; rw [this]; abel
  rw [hM₂, hM₃'] at hsum
  have h0 := Fintype.linearIndependent_iff.mp hli
    ![c 0 + c 3 * e, c 1 + c 2 * c₂, c 2 * ω, -(c 3 * star ω)] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext i j; have hij := congrFun (congrFun hsum i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hij ⊢
      linear_combination hij)
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (h0 2)).resolve_right hωne
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (h0 3))).resolve_right
    (star_ne_zero.mpr hωne)
  have hc1 : c 1 = 0 := by have h := h0 1; rw [hc2, zero_mul, add_zero] at h; exact h
  have hc0 : c 0 = 0 := by have h := h0 0; rw [hc3, zero_mul, add_zero] at h; exact h
  fin_cases k; exacts [hc0, hc1, hc2, hc3]

/-- The Gram span \(T\) is spanned by \(\{I_4, D, P A P, P^{-1} A P^{-1}\}\). -/
private lemma span_gram_eq_dnf {Ksub : Submodule ℂ Mat84} {P Pinv Dt A : Mat4} {ω : ℂ}
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 P ∈ Ksub)
    (hB₂ : stackMat4 (ω • Dt) (A * P) ∈ Ksub)
    (hB₃ : stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) ∈ Ksub)
    (hP_adj : Pᴴ = P) (hPP : P * P = Dt)
    (hliA : LinearIndependent ℂ ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv]) :
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B} =
      Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv]) := by
  set T := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B} with hT
  have h1T : (1 : Mat4) ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 1 0, hA₀,
    by rw [stackMat4_conjTranspose_mul]; simp⟩
  have hDtT : Dt ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 0 P, hA₁,
    by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, hPP]⟩
  have hPAPT : P * A * P ∈ T := Submodule.subset_span
    ⟨stackMat4 0 P, hA₁, stackMat4 (ω • Dt) (A * P), hB₂,
     by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, Matrix.mul_assoc]⟩
  have hPinvAT : Pinv * A * Pinv ∈ T := by
    have hneg : -(Pinv * A * Pinv) ∈ T := Submodule.subset_span
      ⟨stackMat4 1 0, hA₀, stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv), hB₃,
       by rw [stackMat4_conjTranspose_mul]; simp⟩
    simpa using T.neg_mem hneg
  have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv]) ≤ T := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exacts [h1T, hDtT, hPAPT, hPinvAT]
  have hdimS : Module.finrank ℂ
      (Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv])) = 4 := by
    rw [finrank_span_eq_card hliA, Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hT4.symm)).symm

/-- A Hermitian element of the span of four linearly independent Hermitian matrices has real
coordinates. -/
private lemma exists_real_coeffs_dnf {M₀ M₁ M₂ M₃ X : Mat4}
    (hliA : LinearIndependent ℂ ![M₀, M₁, M₂, M₃])
    (h₀ : M₀ᴴ = M₀) (h₁ : M₁ᴴ = M₁) (h₂ : M₂ᴴ = M₂) (h₃ : M₃ᴴ = M₃)
    (hXT : X ∈ Submodule.span ℂ (Set.range ![M₀, M₁, M₂, M₃])) (hXh : Xᴴ = X) :
    ∃ r₀ r₁' r₂ r₃ : ℝ,
      X = (r₀ : ℂ) • M₀ + (r₁' : ℂ) • M₁ + (r₂ : ℂ) • M₂ + (r₃ : ℂ) • M₃ := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hXT
  obtain ⟨c, hc⟩ := hXT
  have hXeq : X = c 0 • M₀ + c 1 • M₁ + c 2 • M₂ +
      c 3 • M₃ := by simpa [Fin.sum_univ_four, add_assoc] using hc.symm
  have hdiff : (c 0 - star (c 0)) • M₀ + (c 1 - star (c 1)) • M₁ +
      (c 2 - star (c 2)) • M₂ + (c 3 - star (c 3)) • M₃ = 0 := by
    have h1 : (c 0 • M₀ + c 1 • M₁ + c 2 • M₂ +
        c 3 • M₃)ᴴ =
        c 0 • M₀ + c 1 • M₁ + c 2 • M₂ + c 3 • M₃ := by
      rw [← hXeq, hXh]
    simp only [conjTranspose_add, conjTranspose_smul, h₀, h₁, h₂, h₃] at h1
    ext i j; have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linear_combination -hij
  have hzero := Fintype.linearIndependent_iff.mp hliA
    ![c 0 - star (c 0), c 1 - star (c 1), c 2 - star (c 2), c 3 - star (c 3)]
    (by simpa [Fin.sum_univ_four, add_assoc] using hdiff)
  have hreal : ∀ k : Fin 4, c k = ((c k).re : ℂ) := fun k ↦ by
    have hk : c k - star (c k) = 0 := by
      fin_cases k
      · exact hzero 0
      · exact hzero 1
      · exact hzero 2
      · exact hzero 3
    apply Complex.ext
    · simp
    · have := congrArg Complex.im hk
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im,
        Complex.ofReal_im] at this ⊢; linarith
  refine ⟨(c 0).re, (c 1).re, (c 2).re, (c 3).re, ?_⟩
  conv_lhs => rw [hXeq, hreal 0, hreal 1, hreal 2, hreal 3]

/-- Conjugating the first Gram expansion by \(P^{-1}\) gives identity (I). -/
private lemma conj_gram_one_dnf {P Pinv Dt Dtinv A : Mat4} {g₀ g₁ g₂ g₃ : ℝ}
    (hPinvP : Pinv * P = 1) (hPPinv : P * Pinv = 1) (hPP : P * P = Dt)
    (hPinvPinv : Pinv * Pinv = Dtinv)
    (hI_raw : Dt * Dt + P * (A * A) * P = (g₀ : ℂ) • (1 : Mat4) + (g₁ : ℂ) • Dt +
      (g₂ : ℂ) • (P * A * P) + (g₃ : ℂ) • (Pinv * A * Pinv)) :
    A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
      (g₃ : ℂ) • (Dtinv * A * Dtinv) := by
  have hconj := congrArg (fun X ↦ Pinv * X * Pinv) hI_raw
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one] at hconj
  have h1 : Pinv * (Dt * Dt) * Pinv = Dt := by
    rw [← hPP]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul,
      Matrix.mul_assoc P P Pinv, hPPinv, Matrix.mul_one]
  have h2 : Pinv * (P * (A * A) * P) * Pinv = A * A := by
    rw [← Matrix.mul_assoc Pinv (P * (A * A)), ← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul,
      Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  have h3 : Pinv * Dt * Pinv = 1 := by
    rw [← hPP, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul, hPPinv]
  have h4 : Pinv * (P * A * P) * Pinv = A := by
    rw [← Matrix.mul_assoc Pinv (P * A), ← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul,
      Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  have h5 : Pinv * (Pinv * A * Pinv) * Pinv = Dtinv * A * Dtinv := by
    simp only [← Matrix.mul_assoc, hPinvPinv, Matrix.mul_assoc _ Pinv Pinv]
  rw [h1, h2, hPinvPinv, h3, h4, h5] at hconj
  ext i j; have hij := congrFun (congrFun hconj i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination hij

/-- Conjugating the second Gram expansion by \(P\) gives identity (II). -/
private lemma conj_gram_two_dnf {P Pinv Dt Dtinv A : Mat4} {h₀ h₁ h₂ h₃ : ℝ}
    (hPinvP : Pinv * P = 1) (hPPinv : P * Pinv = 1) (hPP : P * P = Dt)
    (hPinvPinv : Pinv * Pinv = Dtinv)
    (hII_raw : Pinv * (A * Dtinv * A) * Pinv + Dtinv = (h₀ : ℂ) • (1 : Mat4) +
      (h₁ : ℂ) • Dt + (h₂ : ℂ) • (P * A * P) + (h₃ : ℂ) • (Pinv * A * Pinv)) :
    A * Dtinv * A = -(1 : Mat4) + (h₀ : ℂ) • Dt + (h₁ : ℂ) • (Dt * Dt) +
      (h₂ : ℂ) • (Dt * A * Dt) + (h₃ : ℂ) • A := by
  have hconj := congrArg (fun X ↦ P * X * P) hII_raw
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one] at hconj
  have h1 : P * (Pinv * (A * Dtinv * A) * Pinv) * P = A * Dtinv * A := by
    rw [← Matrix.mul_assoc P (Pinv * (A * Dtinv * A)), ← Matrix.mul_assoc P Pinv, hPPinv,
      Matrix.one_mul, Matrix.mul_assoc, hPinvP, Matrix.mul_one]
  have h2 : P * Dtinv * P = 1 := by
    rw [← hPinvPinv, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul, hPinvP]
  have h3 : P * Dt * P = Dt * Dt := by
    rw [← hPP]; simp only [Matrix.mul_assoc]
  have h4 : P * (P * A * P) * P = Dt * A * Dt := by
    simp only [← Matrix.mul_assoc, hPP, Matrix.mul_assoc _ P P]
  have h5 : P * (Pinv * A * Pinv) * P = A := by
    rw [← Matrix.mul_assoc P (Pinv * A), ← Matrix.mul_assoc P Pinv, hPPinv, Matrix.one_mul,
      Matrix.mul_assoc, hPinvP, Matrix.mul_one]
  rw [h1, h2, hPP, h3, h4, h5] at hconj
  ext i j; have hij := congrFun (congrFun hconj i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination hij

/-- The off-diagonal support graph of \(A\) is connected. -/
private lemma support_connected_dnf {Ksub : Submodule ℂ Mat84}
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} {P Pinv Dt A L N : Mat4} {ω β' u₀ u₁ v₀ v₁ c₂ e : ℂ}
    (hP : P = diagonal fun j ↦ (p j : ℂ))
    (hPinv : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ))
    (hDt : Dt = diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ))
    (hP_adj : Pᴴ = P) (hPP : P * P = Dt) (hPPinv : P * Pinv = 1)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 P ∈ Ksub)
    (hB₂ : stackMat4 Dt (Pinv * L) ∈ Ksub) (hB₃ : stackMat4 N Pinv ∈ Ksub)
    (hli : LinearIndependent ℂ ![(1 : Mat4), Dt, L, N])
    (hL_eq : Lᴴ = u₀ • (1 : Mat4) + u₁ • Dt + β' • L)
    (hN_eq : Nᴴ = v₀ • (1 : Mat4) + v₁ • Dt + star β' • N) (hωne : ω ≠ 0)
    (hPAP : P * A * P = ω • L + c₂ • Dt)
    (hPinvAPinv : -(Pinv * A * Pinv) = star ω • N - e • (1 : Mat4)) :
    ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, i ≠ j ∧ A i j ≠ 0 := by
  set T := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B} with hT
  have hT_eq_LN : T = Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4) := by
    have h1T : (1 : Mat4) ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 1 0, hA₀,
      by rw [stackMat4_conjTranspose_mul]; simp⟩
    have hDtT : Dt ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 0 P, hA₁,
      by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, hPP]⟩
    have hLT : L ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 Dt (Pinv * L), hB₂,
      by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, ← Matrix.mul_assoc, hPPinv]⟩
    have hNT : N ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 N Pinv, hB₃,
      by rw [stackMat4_conjTranspose_mul]; simp⟩
    have hle : Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4) ≤ T := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl); exacts [h1T, hDtT, hLT, hNT]
    have hdimS : Module.finrank ℂ (Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4)) = 4 := by
      rw [show ({(1 : Mat4), Dt, L, N} : Set Mat4) = Set.range ![(1 : Mat4), Dt, L, N] by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
          Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff,
          or_false]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp,
          fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩,
        finrank_span_eq_card hli, Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hT4.symm)).symm
  have hT_adj : ∀ X ∈ T, Xᴴ ∈ T := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨A', hA', B', hB', rfl⟩ := hx
        exact Submodule.subset_span ⟨B', hB', A', hA', by simp [conjTranspose_mul]⟩
    | zero => rw [conjTranspose_zero]; exact T.zero_mem
    | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
    | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
  rw [hDt] at hT_eq_LN
  obtain ⟨_, _, hconnLN⟩ := biquadratic_graph_connected_of_normalForm hT4 hT_adj hTno2 hT_eq_LN
    (μ₀ := u₀) (μ₁ := u₁) (β' := β') (γ' := 0) (ν₀ := v₀) (ν₁ := v₁) (β := 0) (γ := star β')
    (by simpa [hDt, Complex.ofReal_pow, add_assoc] using hL_eq)
    (by simpa [hDt, Complex.ofReal_pow, add_assoc] using hN_eq)
  intro S hSne hSnu
  obtain ⟨i, hiS, j, hjS, hij, hLN⟩ := hconnLN S hSne hSnu
  refine ⟨i, hiS, j, hjS, hij, fun hAij ↦ ?_⟩
  have hLij : L i j = 0 := by
    have h1 := congrFun (congrFun hPAP i) j
    simp only [hP, hDt, diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_mul, add_zero, hAij] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hωne
  have hNij : N i j = 0 := by
    have h1 := congrFun (congrFun hPinvAPinv i) j
    simp only [hPinv, Matrix.neg_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, one_apply_ne hij, smul_eq_mul, mul_zero, zero_mul, sub_zero, hAij] at h1
    exact (mul_eq_zero.mp (neg_zero.symm.trans h1).symm).resolve_left (star_ne_zero.mpr hωne)
  exact hLN.elim (fun h ↦ h hLij) (fun h ↦ h hNij)

/-! ### Hermitian degenerate normal form -/

/-- **Hermitian normal form for the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) branch.**
Given the degenerate output of `eq_degenerate_biquadratic_of_eq_eight_four`, produces a Hermitian
matrix \(A = A^\dagger \in M_4(\mathbb{C})\) with connected off-diagonal support graph, a
unit-modulus scalar \(\omega\), basis elements \([\omega D; A P], [-P^{-1} A P^{-1};
\overline{\omega} P^{-1}] \in K\) (\(D = P^2\)), a linearly independent Hermitian basis
\(\{I_4, D, P A P, P^{-1} A P^{-1}\}\) of \(T\), and real scalars
\(g_0, g_1, g_2, g_3, h_0, h_1, h_2, h_3 \in \mathbb{R}\) satisfying the conjugated Gram identities
(I) and (II). -/
theorem exists_hermitian_degenerate_normalForm {Ksub : Submodule ℂ Mat84}
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {L N : Mat4} {β' : ℂ}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hB₂ : stackMat4 (diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ))
      (diagonal (fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) * L) ∈ Ksub)
    (hB₃ : stackMat4 N (diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) ∈ Ksub)
    (hli : LinearIndependent ℂ ![(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N])
    (hβ'n : star β' * β' = 1)
    (hL_adj : Lᴴ - β' • L ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hN_adj : Nᴴ - star β' • N ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hG23 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) * N +
      Lᴴ * diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
    let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
    let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
    let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
    ∃ (A : Mat4) (ω : ℂ) (g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : ℝ),
      Aᴴ = A ∧ star ω * ω = 1 ∧
      stackMat4 (ω • Dt) (A * P) ∈ Ksub ∧
      stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) ∈ Ksub ∧
      LinearIndependent ℂ ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv] ∧
      A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
        (g₃ : ℂ) • (Dtinv * A * Dtinv) ∧
      A * Dtinv * A = -(1 : Mat4) + (h₀ : ℂ) • Dt + (h₁ : ℂ) • (Dt * Dt) +
        (h₂ : ℂ) • (Dt * A * Dt) + (h₃ : ℂ) • A ∧
      (∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
        ∃ i ∈ S, ∃ j ∉ S, i ≠ j ∧ A i j ≠ 0) := by
  intro P Pinv Dt Dtinv
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp_pos j)
  have ht_inj : Function.Injective t := fun i j h ↦ by
    have h1 : (p i - p j) * (p i + p j) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hp_inj (sub_eq_zero.mp h2)
    · linarith [hp_pos i, hp_pos j]
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hP_adj : Pᴴ = P := diagonal_conjTranspose_ofReal p
  have hPinv_adj : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal t
  have hDtinv_adj : Dtinvᴴ = Dtinv := diagonal_conjTranspose_ofReal fun j ↦ (t j)⁻¹
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvPinv : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  have hDtinvDt : Dtinv * Dt = 1 := diagonal_inv_mul_ofReal fun j ↦ (ht_pos j).ne'
  have hDtDtinv : Dt * Dtinv = 1 := mul_eq_one_comm.mp hDtinvDt
  obtain ⟨ω, _, hωn, hωsq⟩ := exists_unit_sqrt hβ'n
  have hωn' : ω * star ω = 1 := by rw [mul_comm, hωn]
  have hωne : ω ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hωn, h0, mul_zero])
  obtain ⟨u₀, u₁, hu⟩ := Submodule.mem_span_pair.mp hL_adj
  obtain ⟨v₀, v₁, hv⟩ := Submodule.mem_span_pair.mp hN_adj
  obtain ⟨a₀, a₁, ha⟩ := Submodule.mem_span_pair.mp hG23
  have hL_eq : Lᴴ = u₀ • (1 : Mat4) + u₁ • Dt + β' • L := eq_add_of_sub_eq hu.symm
  have hN_eq : Nᴴ = v₀ • (1 : Mat4) + v₁ • Dt + star β' • N := eq_add_of_sub_eq hv.symm
  have hG23_eq : Dt * N + Lᴴ * Dtinv = a₀ • (1 : Mat4) + a₁ • Dt := ha.symm
  -- Skew-Hermiticity of star ω • (u₀ • 1 + u₁ • Dt)
  have hα_skew := skew_coeffs_dnf (t := t) (Dt := Dt) ht_inj rfl hωn hωsq hL_eq
  let α₀ : ℂ := (2 : ℂ)⁻¹ * (star ω * u₀)
  let α₁ : ℂ := (2 : ℂ)⁻¹ * (star ω * u₁)
  have hα₀_sk : star α₀ = -α₀ := by
    simp only [α₀, star_mul', hα_skew.1, star_inv₀, star_ofNat]; ring
  have hα₁_sk : star α₁ = -α₁ := by
    simp only [α₁, star_mul', hα_skew.2, star_inv₀, star_ofNat]; ring
  let Ltilde : Mat4 := ω • L + α₀ • (1 : Mat4) + α₁ • Dt
  have hLt_adj : Ltildeᴴ = Ltilde := by
    simp only [Ltilde, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hDt_adj,
      hL_eq, hα₀_sk, hα₁_sk, ← hωsq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, α₀, α₁]
    linear_combination (L i j * ω) * hωn
  -- Deduce α₀ = 0, v₁ = 0, and star ω * a₀ - α₁ ∈ ℝ from the skew-Hermitian diagonal equation
  have hdiag_rel : star ω • N + Dtinv * Ltilde * Dtinv =
      (-α₀) • (Dtinv * Dtinv) + (star ω * a₀ - α₁) • Dtinv + (star ω * a₁) • (1 : Mat4) :=
    diag_rel_dnf (Lt := Ltilde) hDtinvDt hDtDtinv hωn hωsq rfl rfl rfl hL_eq hG23_eq
  obtain ⟨hα₀_zero, hr1_real⟩ := cubic_dnf (t := t) (Dt := Dt) (Dtinv := Dtinv) ht_pos ht_inj
    rfl rfl hωn' hωsq hα₀_sk hLt_adj hN_eq hdiag_rel
  let r₁ : ℝ := (star ω * a₀ - α₁).re
  have hr1_eq : (r₁ : ℂ) = star ω * a₀ - α₁ := by
    apply Complex.ext
    · simp [r₁]
    · have := congrArg Complex.im hr1_real
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at this ⊢; linarith
  let A : Mat4 := Pinv * Ltilde * Pinv - (r₁ : ℂ) • (1 : Mat4)
  have hA_adj : Aᴴ = A := by
    simp only [A, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, conjTranspose_one,
      hPinv_adj, hLt_adj, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have hPAP : P * A * P = ω • L + (α₁ - (r₁ : ℂ)) • Dt := by
    have h1 : P * (Pinv * Ltilde * Pinv) * P = Ltilde := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul, Matrix.mul_assoc,
        hPinvP, Matrix.mul_one]
    have h2 : P * ((r₁ : ℂ) • (1 : Mat4)) * P = (r₁ : ℂ) • Dt := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP]
    rw [show A = Pinv * Ltilde * Pinv - (r₁ : ℂ) • (1 : Mat4) from rfl,
      Matrix.mul_sub, Matrix.sub_mul, h1, h2,
      show Ltilde = ω • L + α₀ • (1 : Mat4) + α₁ • Dt from rfl, hα₀_zero, zero_smul, add_zero]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPinvAPinv : -(Pinv * A * Pinv) = star ω • N - (star ω * a₁) • (1 : Mat4) := by
    have h1 : Pinv * A * Pinv = Dtinv * Ltilde * Dtinv - (r₁ : ℂ) • Dtinv := by
      rw [show A = Pinv * Ltilde * Pinv - (r₁ : ℂ) • (1 : Mat4) from rfl,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvPinv, Matrix.mul_assoc _ Pinv Pinv, hPinvPinv]
    rw [h1, hr1_eq]
    rw [hα₀_zero, neg_zero, zero_smul, zero_add] at hdiag_rel
    ext i j; have hij := congrFun (congrFun hdiag_rel i) j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    linear_combination -hij
  have hB₂'_eq : stackMat4 (ω • Dt) (A * P) =
      ω • stackMat4 Dt (Pinv * L) + (α₁ - (r₁ : ℂ)) • stackMat4 0 P := by
    have hAP : A * P = ω • (Pinv * L) + (α₁ - (r₁ : ℂ)) • P := by
      calc A * P = Pinv * (P * A * P) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP,
            Matrix.one_mul]
        _ = Pinv * (ω • L + (α₁ - (r₁ : ℂ)) • Dt) := by rw [hPAP]
        _ = ω • (Pinv * L) + (α₁ - (r₁ : ℂ)) • P := by
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← hPP, ← Matrix.mul_assoc,
                hPinvP, Matrix.one_mul]
    ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi, hAP]
  have hB₃'_eq : stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) =
      star ω • stackMat4 N Pinv - (star ω * a₁) • stackMat4 1 0 := by
    ext i j; by_cases hi : i.val < 4
    · have hij := congrFun (congrFun hPinvAPinv ⟨i.val, hi⟩) j
      simpa [stackMat4, hi] using hij
    · simp [stackMat4, hi]
  have hB₂'_mem : stackMat4 (ω • Dt) (A * P) ∈ Ksub :=
    hB₂'_eq ▸ Ksub.add_mem (Ksub.smul_mem ω hB₂) (Ksub.smul_mem _ hA₁)
  have hB₃'_mem : stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) ∈ Ksub :=
    hB₃'_eq ▸ Ksub.sub_mem (Ksub.smul_mem (star ω) hB₃) (Ksub.smul_mem _ hA₀)
  have hliA : LinearIndependent ℂ ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv] :=
    linearIndependent_basis_dnf (Dt := Dt) hli hωne hPAP hPinvAPinv
  -- Expand Hermitian Gram matrices B₂'ᴴ B₂' and B₃'ᴴ B₃' in the Hermitian basis of T
  let T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hT_eq : T = Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv]) :=
    span_gram_eq_dnf (P := P) (Pinv := Pinv) (Dt := Dt) hT4 hA₀ hA₁ hB₂'_mem hB₃'_mem hP_adj
      hPP hliA
  have hPAP_adj : (P * A * P)ᴴ = P * A * P := by
    simp only [conjTranspose_mul, hP_adj, hA_adj, Matrix.mul_assoc]
  have hPinvA_adj : (Pinv * A * Pinv)ᴴ = Pinv * A * Pinv := by
    simp only [conjTranspose_mul, hPinv_adj, hA_adj, Matrix.mul_assoc]
  have hexp_real : ∀ X ∈ T, Xᴴ = X → ∃ r₀ r₁' r₂ r₃ : ℝ,
      X = (r₀ : ℂ) • (1 : Mat4) + (r₁' : ℂ) • Dt + (r₂ : ℂ) • (P * A * P) +
        (r₃ : ℂ) • (Pinv * A * Pinv) := fun X hXT hXh ↦
    exists_real_coeffs_dnf hliA conjTranspose_one hDt_adj hPAP_adj hPinvA_adj
      (by rw [← hT_eq]; exact hXT) hXh
  have hG22_T : Dt * Dt + P * (A * A) * P ∈ T := Submodule.subset_span
    ⟨stackMat4 (ω • Dt) (A * P), hB₂'_mem, stackMat4 (ω • Dt) (A * P), hB₂'_mem, by
      rw [stackMat4_conjTranspose_mul, conjTranspose_smul, hDt_adj, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hωn, one_smul, conjTranspose_mul, hP_adj, hA_adj]
      simp only [Matrix.mul_assoc]⟩
  have hG22_h : (Dt * Dt + P * (A * A) * P)ᴴ = Dt * Dt + P * (A * A) * P := by
    simp only [conjTranspose_add, conjTranspose_mul, hDt_adj, hP_adj, hA_adj, Matrix.mul_assoc]
  obtain ⟨g₀, g₁, g₂, g₃, hI_raw⟩ := hexp_real _ hG22_T hG22_h
  have hG33_T : Pinv * (A * Dtinv * A) * Pinv + Dtinv ∈ T := Submodule.subset_span
    ⟨stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv), hB₃'_mem,
      stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv), hB₃'_mem, by
      rw [stackMat4_conjTranspose_mul, conjTranspose_neg, neg_mul_neg, conjTranspose_smul,
        star_star, hPinv_adj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hωn', one_smul,
        hPinvPinv, conjTranspose_mul, conjTranspose_mul, hPinv_adj, hA_adj]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pinv Pinv, hPinvPinv]⟩
  have hG33_h : (Pinv * (A * Dtinv * A) * Pinv + Dtinv)ᴴ =
      Pinv * (A * Dtinv * A) * Pinv + Dtinv := by
    simp only [conjTranspose_add, conjTranspose_mul, hPinv_adj, hA_adj, hDtinv_adj,
      Matrix.mul_assoc]
  obtain ⟨h₀, h₁, h₂, h₃, hII_raw⟩ := hexp_real _ hG33_T hG33_h
  have hI := conj_gram_one_dnf hPinvP hPPinv hPP hPinvPinv hI_raw
  have hII := conj_gram_two_dnf hPinvP hPPinv hPP hPinvPinv hII_raw
  have hconnA := support_connected_dnf hT4 hTno2 (p := p) (P := P) (Pinv := Pinv) (Dt := Dt)
    rfl rfl rfl hP_adj hPP hPPinv hA₀ hA₁ hB₂ hB₃ hli hL_eq hN_eq hωne hPAP hPinvAPinv
  exact ⟨A, ω, g₀, g₁, g₂, g₃, h₀, h₁, h₂, h₃, hA_adj, hωn, hB₂'_mem, hB₃'_mem, hliA,
    hI, hII, hconnA⟩

/-! ### Nonvanishing of the coupling coefficient \(g_3\) -/

/-- **Nonvanishing of the degenerate coupling coefficient \(g_3\).** In the Hermitian degenerate
normal form, computing \([A, A^2] = 0\) from Equations (I) and (II) yields
\((1 + g_3 h_2) t_i t_j + (g_0 + g_3 h_3) = 0\) on every off-diagonal edge of \(A\); since the
connected \(4\)-vertex support graph of \(A\) has a vertex of degree at least \(2\) and the
\(t_j = p_j^2\) are pairwise distinct and positive, \(1 + g_3 h_2 = 0\) and hence \(g_3 \neq 0\). -/
theorem g3_ne_zero_of_hermitian_degenerate_normalForm {p : Fin 4 → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {A : Mat4} (hA_adj : Aᴴ = A) {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : ℝ}
    (hI : let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
      let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
      A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
        (g₃ : ℂ) • (Dtinv * A * Dtinv))
    (hII : let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
      let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
      A * Dtinv * A = -(1 : Mat4) + (h₀ : ℂ) • Dt + (h₁ : ℂ) • (Dt * Dt) +
        (h₂ : ℂ) • (Dt * A * Dt) + (h₃ : ℂ) • A)
    (hconn : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, i ≠ j ∧ A i j ≠ 0) :
    1 + g₃ * h₂ = 0 ∧ g₃ ≠ 0 := by
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  change A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
    (g₃ : ℂ) • (Dtinv * A * Dtinv) at hI
  change A * Dtinv * A = -(1 : Mat4) + (h₀ : ℂ) • Dt + (h₁ : ℂ) • (Dt * Dt) +
    (h₂ : ℂ) • (Dt * A * Dt) + (h₃ : ℂ) • A at hII
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp_pos j)
  have ht_inj : Function.Injective t := fun i j h ↦ by
    have h1 : (p i - p j) * (p i + p j) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hp_inj (sub_eq_zero.mp h2)
    · linarith [hp_pos i, hp_pos j]
  have hDtinvDt : Dtinv * Dt = 1 := diagonal_inv_mul_ofReal fun j ↦ (ht_pos j).ne'
  have hDtDtinv : Dt * Dtinv = 1 := mul_eq_one_comm.mp hDtinvDt
  have hcomm_A2 : A * (A * A) - (A * A) * A = 0 := by rw [Matrix.mul_assoc, sub_self]
  have hcomm_mid : A * (Dtinv * A * Dtinv) - (Dtinv * A * Dtinv) * A =
      (h₂ : ℂ) • (Dt * A - A * Dt) + (h₃ : ℂ) • (A * Dtinv - Dtinv * A) := by
    have hL : A * (Dtinv * A * Dtinv) = (A * Dtinv * A) * Dtinv := by simp only [Matrix.mul_assoc]
    have hR : (Dtinv * A * Dtinv) * A = Dtinv * (A * Dtinv * A) := by simp only [Matrix.mul_assoc]
    rw [hL, hR, hII]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, hDtDtinv, hDtinvDt, Matrix.mul_assoc,
      ← Matrix.mul_assoc Dtinv Dt]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hcomm_eq : -((1 + g₃ * h₂ : ℝ) : ℂ) • (A * Dt - Dt * A) +
      ((g₀ + g₃ * h₃ : ℝ) : ℂ) • (A * Dtinv - Dtinv * A) = 0 := by
    have h1 := hcomm_A2
    conv_lhs at h1 => rw [hI]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at h1
    have h2 : -(A * Dt - Dt * A) + (g₀ : ℂ) • (A * Dtinv - Dtinv * A) +
        (g₃ : ℂ) • (A * (Dtinv * A * Dtinv) - (Dtinv * A * Dtinv) * A) = 0 := by
      ext i j; have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply] at hij ⊢
      linear_combination hij
    rw [hcomm_mid] at h2
    ext i j; have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one] at hij ⊢
    linear_combination hij
  have hedge_eq : ∀ i j : Fin 4, i ≠ j → A i j ≠ 0 →
      (1 + g₃ * h₂) * (t i * t j) + (g₀ + g₃ * h₃) = 0 := fun i j hij hAij ↦ by
    have h := congrFun (congrFun hcomm_eq i) j
    simp only [Dt, Dtinv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      mul_diagonal, diagonal_mul, smul_eq_mul, Matrix.zero_apply] at h
    have hti_ne : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos i).ne'
    have htj_ne : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos j).ne'
    have hdt_ne : (t j : ℂ) - (t i : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun hEq ↦ hij (ht_inj (Complex.ofReal_injective hEq)).symm
    have hmul := congrArg (· * ((t i : ℂ) * (t j : ℂ))) h
    simp only [zero_mul, Complex.ofReal_inv] at hmul
    field_simp [hti_ne, htj_ne] at hmul
    have hfac : A i j * ((t j : ℂ) - (t i : ℂ)) *
        (((1 + g₃ * h₂ : ℝ) : ℂ) * ((t i : ℂ) * (t j : ℂ)) + ((g₀ + g₃ * h₃ : ℝ) : ℂ)) = 0 := by
      linear_combination -hmul
    have hC : ((1 + g₃ * h₂ : ℝ) : ℂ) * ((t i : ℂ) * (t j : ℂ)) + ((g₀ + g₃ * h₃ : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hAij hdt_ne)
    exact_mod_cast hC
  let adj : Fin 4 → Fin 4 → Prop := fun i j ↦ i ≠ j ∧ A i j ≠ 0
  have hsym : ∀ i j, adj i j → adj j i := fun i j ⟨hij, hAij⟩ ↦ ⟨hij.symm, by
    have h := congrFun (congrFun hA_adj i) j
    simp only [Matrix.conjTranspose_apply] at h
    exact fun h0 ↦ hAij (by rw [← h, h0, star_zero])⟩
  have hdeg2 : ∃ i j₁ j₂ : Fin 4, i ≠ j₁ ∧ i ≠ j₂ ∧ j₁ ≠ j₂ ∧ A i j₁ ≠ 0 ∧ A i j₂ ≠ 0 := by
    rcases fin4_connected_deg1_or_c4_or_diamond (fun _ h ↦ h.1 rfl) hsym hconn with
      ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _, _, e01, e12, _, _⟩ |
      ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _, _, e01, e12, _, _, _, _⟩ |
      ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _, _, e01, e12, _, _, _⟩
    · exact ⟨v₁, v₀, v₂, h01.symm, h12, h02, (hsym _ _ e01).2, e12.2⟩
    · exact ⟨v₁, v₀, v₂, h01.symm, h12, h02, (hsym _ _ e01).2, e12.2⟩
    · exact ⟨v₁, v₀, v₂, h01.symm, h12, h02, (hsym _ _ e01).2, e12.2⟩
  obtain ⟨i, j₁, j₂, hi1, hi2, h12, hAi1, hAi2⟩ := hdeg2
  have he1 := hedge_eq i j₁ hi1 hAi1
  have he2 := hedge_eq i j₂ hi2 hAi2
  have h1 : (1 + g₃ * h₂) * t i * (t j₁ - t j₂) = 0 := by linarith
  have h1gh : 1 + g₃ * h₂ = 0 := by
    have hti : t i ≠ 0 := (ht_pos i).ne'
    have htd : t j₁ - t j₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ h12 (ht_inj h)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right htd)).resolve_right hti
  exact ⟨h1gh, fun hg3 ↦ by rw [hg3, zero_mul, add_zero] at h1gh; linarith⟩

end Kraus

end
