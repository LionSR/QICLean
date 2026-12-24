/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadratic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticGraph
import QICLean.Kraus.Wielandt.ConfusabilityGramReflection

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

@[expose] public section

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
  have hn2 : ‖ω‖ ^ 2 = 1 := by nlinarith only [hsq1]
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

/-! ### Hermitian degenerate normal form -/

/-- **Hermitian shift.** If \(L^\dagger = u_0 I + u_1 \Theta + \omega^2 L\) with
\(|\omega| = 1\) and \(\Theta = \operatorname{diag}(t)\) with distinct real entries, then
\(\omega L + \alpha_0 I + \alpha_1 \Theta\) is Hermitian for some purely imaginary
\(\alpha_0, \alpha_1\). -/
private lemma exists_skew_shift_conjTranspose_eq {t : Fin 4 → ℝ} (ht_inj : Function.Injective t)
    {L : Mat4} {ω u₀ u₁ : ℂ} (hωn : star ω * ω = 1)
    (hL_eq : Lᴴ = u₀ • (1 : Mat4) + u₁ • diagonal (fun j ↦ (t j : ℂ)) + ω ^ 2 • L) :
    ∃ α₀ α₁ : ℂ, star α₀ = -α₀ ∧ star α₁ = -α₁ ∧
      (ω • L + α₀ • (1 : Mat4) + α₁ • diagonal (fun j ↦ (t j : ℂ)))ᴴ =
        ω • L + α₀ • (1 : Mat4) + α₁ • diagonal (fun j ↦ (t j : ℂ)) := by
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  change Lᴴ = u₀ • (1 : Mat4) + u₁ • Dt + ω ^ 2 • L at hL_eq
  change ∃ α₀ α₁ : ℂ, star α₀ = -α₀ ∧ star α₁ = -α₁ ∧
    (ω • L + α₀ • (1 : Mat4) + α₁ • Dt)ᴴ = ω • L + α₀ • (1 : Mat4) + α₁ • Dt
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal t
  have htC_inj : Function.Injective (fun j : Fin 4 ↦ (t j : ℂ)) :=
    fun i j h ↦ ht_inj (Complex.ofReal_injective h)
  have hdiff : (star ω • Lᴴ - ω • L) + (star ω • Lᴴ - ω • L)ᴴ = 0 := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_conjTranspose, star_star]
    abel
  have hval : star ω • Lᴴ - ω • L = (star ω * u₀) • (1 : Mat4) + (star ω * u₁) • Dt := by
    rw [hL_eq]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (L i j * ω) * hωn
  rw [hval, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    hDt_adj] at hdiff
  have hdiag : ∀ j : Fin 4,
      (star ω * u₀ + star (star ω * u₀)) + (star ω * u₁ + star (star ω * u₁)) * (t j : ℂ) = 0 :=
    fun j ↦ by
      have h := congrFun (congrFun hdiff j) j
      simp only [Dt, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
        smul_eq_mul, mul_one, Matrix.zero_apply] at h
      linear_combination h
  have h1 : star ω * u₁ + star (star ω * u₁) = 0 :=
    (mul_eq_zero.mp (by linear_combination hdiag 1 - hdiag 0 :
      (star ω * u₁ + star (star ω * u₁)) * ((t 1 : ℂ) - (t 0 : ℂ)) = 0)).resolve_right
      (sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (htC_inj h))
  have h0 : star ω * u₀ + star (star ω * u₀) = 0 := by
    have hd := hdiag 0; rw [h1, zero_mul, add_zero] at hd; exact hd
  have hsk₀ : star (star ω * u₀) = -(star ω * u₀) := eq_neg_of_add_eq_zero_right h0
  have hsk₁ : star (star ω * u₁) = -(star ω * u₁) := eq_neg_of_add_eq_zero_right h1
  refine ⟨(2 : ℂ)⁻¹ * (star ω * u₀), (2 : ℂ)⁻¹ * (star ω * u₁), ?_, ?_, ?_⟩
  · rw [star_mul', hsk₀, star_inv₀, star_ofNat]; ring
  · rw [star_mul', hsk₁, star_inv₀, star_ofNat]; ring
  · simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hDt_adj, hL_eq,
      star_mul', star_star, star_inv₀, star_ofNat]
    simp only [star_mul', star_star] at hsk₀ hsk₁
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (L i j * ω) * hωn + (2 : ℂ)⁻¹ * (1 : Mat4) i j * hsk₀ +
      (2 : ℂ)⁻¹ * Dt i j * hsk₁

/-- **Vanishing of the constant shift.** Let \(\Theta = \operatorname{diag}(t)\) with distinct
positive entries, \(\Lambda\) Hermitian, \(\alpha_0\) purely imaginary, and
\(N^\dagger = v_0 I + v_1 \Theta + \bar\omega^2 N\) with \(|\omega| = 1\). If
\(\bar\omega N + \Theta^{-1} \Lambda \Theta^{-1} = -\alpha_0 \Theta^{-2} + r \Theta^{-1} + b I\),
then \(\alpha_0 = 0\) and \(r\) is real. -/
private lemma shift_eq_zero_of_adjoint_relation {t : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_inj : Function.Injective t) {N Λ : Mat4} {ω v₀ v₁ α₀ r b : ℂ} (hωn : star ω * ω = 1)
    (hα₀_sk : star α₀ = -α₀) (hΛ : Λᴴ = Λ)
    (hN_eq : Nᴴ = v₀ • (1 : Mat4) + v₁ • diagonal (fun j ↦ (t j : ℂ)) + star (ω ^ 2) • N)
    (hrel : star ω • N + diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) * Λ *
        diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) =
      (-α₀) • (diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) *
        diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ))) +
        r • diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) + b • (1 : Mat4)) :
    α₀ = 0 ∧ star r = r := by
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  change Nᴴ = v₀ • (1 : Mat4) + v₁ • Dt + star (ω ^ 2) • N at hN_eq
  change star ω • N + Dtinv * Λ * Dtinv =
    (-α₀) • (Dtinv * Dtinv) + r • Dtinv + b • (1 : Mat4) at hrel
  have hωn' : ω * star ω = 1 := by rw [mul_comm, hωn]
  have htC_inj : Function.Injective (fun j : Fin 4 ↦ (t j : ℂ)) :=
    fun i j h ↦ ht_inj (Complex.ofReal_injective h)
  have hDtinv_adj : Dtinvᴴ = Dtinv := diagonal_conjTranspose_ofReal fun j ↦ (t j)⁻¹
  have hsk := congrArg (fun X : Mat4 ↦ X - Xᴴ) hrel
  have hΛ_conj : (Dtinv * Λ * Dtinv)ᴴ = Dtinv * Λ * Dtinv := by
    simp only [conjTranspose_mul, hDtinv_adj, hΛ, Matrix.mul_assoc]
  have hN_sk : star ω • N - (star ω • N)ᴴ = (-(ω * v₀)) • (1 : Mat4) + (-(ω * v₁)) • Dt := by
    rw [conjTranspose_smul, star_star, hN_eq, star_pow]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(N i j * star ω) * hωn'
  have h4 : ∀ j : Fin 4,
      (-2 * α₀) + (r - star r) * (t j : ℂ) +
      ((b - star b) + ω * v₀) * (t j : ℂ) ^ 2 +
      (ω * v₁) * (t j : ℂ) ^ 3 = 0 := fun j ↦ by
    have hj := congrFun (congrFun hsk j) j
    simp only [Matrix.sub_apply, Matrix.add_apply, conjTranspose_add, hΛ_conj,
      conjTranspose_smul, conjTranspose_mul, hDtinv_adj, conjTranspose_one, star_neg,
      hα₀_sk, neg_neg] at hj
    have hNjj := congrFun (congrFun hN_sk j) j
    simp only [Matrix.sub_apply, Matrix.add_apply, conjTranspose_smul, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, smul_eq_mul, mul_one, Dt] at hNjj
    have hDtj : Dtinv j j = ((t j : ℂ)⁻¹) := by simp [Dtinv]
    have hDt2j : (Dtinv * Dtinv) j j = ((t j : ℂ)⁻¹) ^ 2 := by
      rw [diagonal_mul_diagonal]; simp [sq]
    have htj_ne : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos j).ne'
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one, hDtj, hDt2j] at hj
    have hcomb : -(ω * v₀) + -(ω * v₁) * (t j : ℂ) =
        (-2 * α₀) * (t j : ℂ)⁻¹ ^ 2 +
        (r - star r) * (t j : ℂ)⁻¹ +
        (b - star b) := by linear_combination hj - hNjj
    have hmul := congrArg (· * (t j : ℂ) ^ 2) hcomb
    field_simp [htj_ne] at hmul
    linear_combination -hmul
  obtain ⟨hc0, hc1, _, _⟩ := cubic_coeffs_eq_zero_of_four_roots htC_inj h4
  exact ⟨by linear_combination -((2 : ℂ)⁻¹) * hc0, (sub_eq_zero.mp hc1).symm⟩

/-- **Hermitian generator of the degenerate branch.** If \(L^\dagger - \beta' L\),
\(N^\dagger - \overline{\beta'} N\) and \(P^2 N + L^\dagger P^{-2}\) lie in
\(\operatorname{span}\{I, P^2\}\) with \(|\beta'| = 1\), then there are a Hermitian \(A\), a
unit-modulus \(\omega\) and scalars \(c, d\) with \(P A P = \omega L + c P^2\) and
\(P^{-1} A P^{-1} = d I - \bar\omega N\). -/
private lemma exists_hermitian_generator_of_degenerate {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j)
    (hp_inj : Function.Injective p) {L N : Mat4} {β' : ℂ}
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
    ∃ (A : Mat4) (ω c d : ℂ), Aᴴ = A ∧ star ω * ω = 1 ∧ P * A * P = ω • L + c • Dt ∧
      Pinv * A * Pinv = d • (1 : Mat4) - star ω • N := by
  intro P Pinv Dt
  let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp_pos j)
  have ht_inj : Function.Injective t := fun i j h ↦ by
    have h1 : (p i - p j) * (p i + p j) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hp_inj (sub_eq_zero.mp h2)
    · linarith [hp_pos i, hp_pos j]
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hPinv_adj : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal t
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvPinv : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  have hDtinvDt : Dtinv * Dt = 1 := diagonal_inv_mul_ofReal fun j ↦ (ht_pos j).ne'
  have hDtDtinv : Dt * Dtinv = 1 := mul_eq_one_comm.mp hDtinvDt
  obtain ⟨ω, _, hωn, hωsq⟩ := exists_unit_sqrt hβ'n
  obtain ⟨u₀, u₁, hu⟩ := Submodule.mem_span_pair.mp hL_adj
  obtain ⟨v₀, v₁, hv⟩ := Submodule.mem_span_pair.mp hN_adj
  obtain ⟨a₀, a₁, ha⟩ := Submodule.mem_span_pair.mp hG23
  have hL_eq : Lᴴ = u₀ • (1 : Mat4) + u₁ • Dt + ω ^ 2 • L :=
    hωsq ▸ eq_add_of_sub_eq hu.symm
  have hN_eq : Nᴴ = v₀ • (1 : Mat4) + v₁ • Dt + star (ω ^ 2) • N :=
    hωsq ▸ eq_add_of_sub_eq hv.symm
  have hG23_eq : Dt * N + Lᴴ * Dtinv = a₀ • (1 : Mat4) + a₁ • Dt := ha.symm
  obtain ⟨α₀, α₁, hα₀_sk, hα₁_sk, hLt_adj⟩ := exists_skew_shift_conjTranspose_eq ht_inj hωn hL_eq
  let Ltilde : Mat4 := ω • L + α₀ • (1 : Mat4) + α₁ • Dt
  change Ltildeᴴ = Ltilde at hLt_adj
  have hdiag_rel : star ω • N + Dtinv * Ltilde * Dtinv =
      (-α₀) • (Dtinv * Dtinv) + (star ω * a₀ - α₁) • Dtinv + (star ω * a₁) • (1 : Mat4) := by
    have h1 : Dtinv * (Dt * N + Lᴴ * Dtinv) = Dtinv * (a₀ • (1 : Mat4) + a₁ • Dt) :=
      congrArg (Dtinv * ·) hG23_eq
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hDtinvDt, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hDtinvDt] at h1
    have hLtilde_rel : star ω • Lᴴ = Ltilde + α₀ • (1 : Mat4) + α₁ • Dt := by
      have hadj : star ω • Lᴴ + (-α₀) • (1 : Mat4) + (-α₁) • Dt = Ltilde := by
        rw [← hLt_adj]
        simp only [Ltilde, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hDt_adj,
          hα₀_sk, hα₁_sk]
      rw [← hadj]; module
    have h2 := congrArg (star ω • ·) h1
    rw [smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, hLtilde_rel,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hDtDtinv, Matrix.mul_one, ← Matrix.mul_assoc Dtinv Ltilde Dtinv,
      smul_add, smul_smul, smul_smul] at h2
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  obtain ⟨hα₀_zero, hr1_real⟩ :=
    shift_eq_zero_of_adjoint_relation ht_pos ht_inj hωn hα₀_sk hLt_adj hN_eq hdiag_rel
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
  have hPinvAPinv : Pinv * A * Pinv = (star ω * a₁) • (1 : Mat4) - star ω • N := by
    have h1 : Pinv * A * Pinv = Dtinv * Ltilde * Dtinv - (r₁ : ℂ) • Dtinv := by
      rw [show A = Pinv * Ltilde * Pinv - (r₁ : ℂ) • (1 : Mat4) from rfl,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvPinv, Matrix.mul_assoc _ Pinv Pinv, hPinvPinv]
    rw [h1, hr1_eq]
    rw [hα₀_zero, neg_zero, zero_smul, zero_add] at hdiag_rel
    ext i j; have hij := congrFun (congrFun hdiag_rel i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  exact ⟨A, ω, α₁ - (r₁ : ℂ), star ω * a₁, hA_adj, hωn, hPAP, hPinvAPinv⟩

/-- **Normalized basis of the \(4\)-dimensional space.** If \(P A P = \omega L + c P^2\) and
\(P^{-1} A P^{-1} = d I - \bar\omega N\), a subspace containing \(\binom{I}{0}\),
\(\binom{0}{P}\), \(\binom{P^2}{P^{-1} L}\) and \(\binom{N}{P^{-1}}\) also contains
\(\binom{\omega P^2}{A P}\) and \(\binom{-P^{-1} A P^{-1}}{\bar\omega P^{-1}}\). -/
private lemma stackMat4_mem_of_hermitian_generator {Ksub : Submodule ℂ Mat84}
    {P Pinv Dt L N A : Mat4} {ω c d : ℂ} (hPinvP : Pinv * P = 1) (hPP : P * P = Dt)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 P ∈ Ksub)
    (hB₂ : stackMat4 Dt (Pinv * L) ∈ Ksub) (hB₃ : stackMat4 N Pinv ∈ Ksub)
    (hPAP : P * A * P = ω • L + c • Dt)
    (hPinvAPinv : Pinv * A * Pinv = d • (1 : Mat4) - star ω • N) :
    stackMat4 (ω • Dt) (A * P) ∈ Ksub ∧
      stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) ∈ Ksub := by
  have hB₂'_eq : stackMat4 (ω • Dt) (A * P) =
      ω • stackMat4 Dt (Pinv * L) + c • stackMat4 0 P := by
    have hAP : A * P = ω • (Pinv * L) + c • P := by
      calc A * P = Pinv * (P * A * P) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP,
            Matrix.one_mul]
        _ = Pinv * (ω • L + c • Dt) := by rw [hPAP]
        _ = ω • (Pinv * L) + c • P := by
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← hPP, ← Matrix.mul_assoc,
                hPinvP, Matrix.one_mul]
    ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi, hAP]
  have hB₃'_eq : stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) =
      star ω • stackMat4 N Pinv - d • stackMat4 1 0 := by
    ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi, hPinvAPinv]
  exact ⟨hB₂'_eq ▸ Ksub.add_mem (Ksub.smul_mem ω hB₂) (Ksub.smul_mem _ hA₁),
    hB₃'_eq ▸ Ksub.sub_mem (Ksub.smul_mem (star ω) hB₃) (Ksub.smul_mem _ hA₀)⟩

/-- If \(I, \Theta, L, N\) are linearly independent, then so are \(I\), \(\Theta\),
\(\omega L + a \Theta\) and \(b I - \bar\omega N\) for \(\omega \neq 0\). -/
private lemma linearIndependent_of_generator_change {Dt L N X Y : Mat4} {ω a b : ℂ} (hωne : ω ≠ 0)
    (hli : LinearIndependent ℂ ![(1 : Mat4), Dt, L, N]) (hX : X = ω • L + a • Dt)
    (hY : Y = b • (1 : Mat4) - star ω • N) :
    LinearIndependent ℂ ![(1 : Mat4), Dt, X, Y] := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hsum : c 0 • (1 : Mat4) + c 1 • Dt + c 2 • X + c 3 • Y = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  rw [hX, hY] at hsum
  have h0 := Fintype.linearIndependent_iff.mp hli
    ![c 0 + c 3 * b, c 1 + c 2 * a, c 2 * ω, -(c 3 * star ω)] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext i j; have hij := congrFun (congrFun hsum i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hij ⊢
      linear_combination hij)
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (h0 2)).resolve_right hωne
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (h0 3))).resolve_right
    (star_ne_zero.mpr hωne)
  have hc1 : c 1 = 0 := by have h := h0 1; rw [hc2, zero_mul, add_zero] at h; exact h
  have hc0 : c 0 = 0 := by have h := h0 0; rw [hc3, zero_mul, add_zero] at h; exact h
  fin_cases k; exacts [hc0, hc1, hc2, hc3]

/-- **First conjugated Gram identity.** Conjugating
\(P^4 + P A^2 P = g_0 I + g_1 P^2 + g_2 P A P + g_3 P^{-1} A P^{-1}\) by \(P^{-1}\) gives
\(A^2 = -P^2 + g_0 P^{-2} + g_1 I + g_2 A + g_3 P^{-2} A P^{-2}\). -/
private lemma sq_eq_of_conj_gram_relation {P Pinv Dt Dtinv A : Mat4} {g₀ g₁ g₂ g₃ : ℂ}
    (hPinvP : Pinv * P = 1) (hPPinv : P * Pinv = 1) (hPP : P * P = Dt)
    (hPinvPinv : Pinv * Pinv = Dtinv)
    (h : Dt * Dt + P * (A * A) * P =
      g₀ • (1 : Mat4) + g₁ • Dt + g₂ • (P * A * P) + g₃ • (Pinv * A * Pinv)) :
    A * A = -Dt + g₀ • Dtinv + g₁ • (1 : Mat4) + g₂ • A + g₃ • (Dtinv * A * Dtinv) := by
  have hconj := congrArg (fun X ↦ Pinv * X * Pinv) h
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

/-- **Second conjugated Gram identity.** Conjugating
\(P^{-1} A P^{-2} A P^{-1} + P^{-2} = h_0 I + h_1 P^2 + h_2 P A P + h_3 P^{-1} A P^{-1}\) by
\(P\) gives \(A P^{-2} A = -I + h_0 P^2 + h_1 P^4 + h_2 P^2 A P^2 + h_3 A\). -/
private lemma mul_inv_mul_eq_of_conj_gram_relation {P Pinv Dt Dtinv A : Mat4} {h₀ h₁ h₂ h₃ : ℂ}
    (hPinvP : Pinv * P = 1) (hPPinv : P * Pinv = 1) (hPP : P * P = Dt)
    (hPinvPinv : Pinv * Pinv = Dtinv)
    (h : Pinv * (A * Dtinv * A) * Pinv + Dtinv =
      h₀ • (1 : Mat4) + h₁ • Dt + h₂ • (P * A * P) + h₃ • (Pinv * A * Pinv)) :
    A * Dtinv * A =
      -(1 : Mat4) + h₀ • Dt + h₁ • (Dt * Dt) + h₂ • (Dt * A * Dt) + h₃ • A := by
  have hconj := congrArg (fun X ↦ P * X * P) h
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

/-- **Support of the Hermitian generator.** If \(P A P = \omega L + c \Theta\) and
\(Q A Q = d I - \bar\omega N\) with \(P, Q, \Theta\) diagonal and \(\omega \neq 0\), then an
off-diagonal zero of \(A\) is a common zero of \(L\) and \(N\). -/
private lemma apply_eq_zero_of_generator_apply_eq_zero {A L N : Mat4} {x y z : Fin 4 → ℂ}
    {ω c d : ℂ} (hωne : ω ≠ 0) (hPAP : diagonal x * A * diagonal x = ω • L + c • diagonal z)
    (hPinvAPinv : diagonal y * A * diagonal y = d • (1 : Mat4) - star ω • N) {i j : Fin 4}
    (hij : i ≠ j) (hAij : A i j = 0) : L i j = 0 ∧ N i j = 0 := by
  have hLij : L i j = 0 := by
    have h1 := congrFun (congrFun hPAP i) j
    simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_mul, add_zero, hAij] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hωne
  have hNij : N i j = 0 := by
    have h1 := congrFun (congrFun hPinvAPinv i) j
    simp only [diagonal_mul, mul_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, one_apply_ne hij, smul_eq_mul, mul_zero, zero_mul, zero_sub, hAij] at h1
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1.symm)).resolve_left (star_ne_zero.mpr hωne)
  exact ⟨hLij, hNij⟩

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
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hP_adj : Pᴴ = P := diagonal_conjTranspose_ofReal p
  have hPinv_adj : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal fun j ↦ p j ^ 2
  have hDtinv_adj : Dtinvᴴ = Dtinv := diagonal_conjTranspose_ofReal fun j ↦ (p j ^ 2)⁻¹
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvPinv : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  obtain ⟨A, ω, c, d, hA_adj, hωn, hPAP, hPinvAPinv⟩ :=
    exists_hermitian_generator_of_degenerate hp_pos hp_inj hβ'n hL_adj hN_adj hG23
  have hωn' : ω * star ω = 1 := by rw [mul_comm, hωn]
  have hωne : ω ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hωn, h0, mul_zero])
  obtain ⟨hB₂'_mem, hB₃'_mem⟩ :=
    stackMat4_mem_of_hermitian_generator hPinvP hPP hA₀ hA₁ hB₂ hB₃ hPAP hPinvAPinv
  have hliA : LinearIndependent ℂ ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv] :=
    linearIndependent_of_generator_change hωne hli hPAP hPinvAPinv
  -- Expand Hermitian Gram matrices B₂'ᴴ B₂' and B₃'ᴴ B₃' in the Hermitian basis of T
  let T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hT_eq : T = Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv]) := by
    have h1T : (1 : Mat4) ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 1 0, hA₀,
      by rw [stackMat4_conjTranspose_mul]; simp⟩
    have hDtT : Dt ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 0 P, hA₁,
      by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, hPP]⟩
    have hPAPT : P * A * P ∈ T := Submodule.subset_span
      ⟨stackMat4 0 P, hA₁, stackMat4 (ω • Dt) (A * P), hB₂'_mem,
       by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, Matrix.mul_assoc]⟩
    have hPinvAT : Pinv * A * Pinv ∈ T := by
      have hneg : -(Pinv * A * Pinv) ∈ T := Submodule.subset_span
        ⟨stackMat4 1 0, hA₀, stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv), hB₃'_mem,
         by rw [stackMat4_conjTranspose_mul]; simp⟩
      simpa using T.neg_mem hneg
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv]) ≤ T := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exacts [h1T, hDtT, hPAPT, hPinvAT]
    have hdimS : Module.finrank ℂ
        (Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv])) = 4 := by
      rw [finrank_span_eq_card hliA, Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hT4.symm)).symm
  have hexp_real : ∀ X ∈ T, Xᴴ = X → ∃ r₀ r₁ r₂ r₃ : ℝ,
      X = (r₀ : ℂ) • (1 : Mat4) + (r₁ : ℂ) • Dt + (r₂ : ℂ) • (P * A * P) +
        (r₃ : ℂ) • (Pinv * A * Pinv) := fun X hXT hXh ↦ by
    obtain ⟨r, hr⟩ := exists_real_coeff_of_conjTranspose_eq (fun k ↦ by
      fin_cases k <;> simp [hDt_adj, hP_adj, hPinv_adj, hA_adj, Matrix.mul_assoc])
      hliA (hT_eq ▸ hXT) hXh
    exact ⟨r 0, r 1, r 2, r 3, by simpa [Fin.sum_univ_four, add_assoc] using hr⟩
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
  -- Support-graph connectivity of A from biquadratic_graph_connected_of_normalForm
  obtain ⟨u₀, u₁, hu⟩ := Submodule.mem_span_pair.mp hL_adj
  obtain ⟨v₀, v₁, hv⟩ := Submodule.mem_span_pair.mp hN_adj
  obtain ⟨_, _, hconnLN⟩ := biquadratic_graph_connected_of_normalForm hT4
    (fun _ ↦ conjTranspose_mem_gramSpan) hTno2
    (gramSpan_eq_span_of_normalForm hT4 hp_pos hA₀ hA₁ hB₂ hB₃ hli)
    (μ₀ := u₀) (μ₁ := u₁) (β' := β') (γ' := 0) (ν₀ := v₀) (ν₁ := v₁) (β := 0) (γ := star β')
    (by simpa [Dt, Complex.ofReal_pow, add_assoc] using eq_add_of_sub_eq hu.symm)
    (by simpa [Dt, Complex.ofReal_pow, add_assoc] using eq_add_of_sub_eq hv.symm)
  have hconnA : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, i ≠ j ∧ A i j ≠ 0 := fun S hSne hSnu ↦ by
    obtain ⟨i, hiS, j, hjS, hij, hLN⟩ := hconnLN S hSne hSnu
    refine ⟨i, hiS, j, hjS, hij, fun hAij ↦ ?_⟩
    obtain ⟨hLij, hNij⟩ := apply_eq_zero_of_generator_apply_eq_zero hωne hPAP hPinvAPinv hij hAij
    exact hLN.elim (fun h ↦ h hLij) (fun h ↦ h hNij)
  exact ⟨A, ω, g₀, g₁, g₂, g₃, h₀, h₁, h₂, h₃, hA_adj, hωn, hB₂'_mem, hB₃'_mem, hliA,
    sq_eq_of_conj_gram_relation hPinvP hPPinv hPP hPinvPinv hI_raw,
    mul_inv_mul_eq_of_conj_gram_relation hPinvP hPPinv hPP hPinvPinv hII_raw, hconnA⟩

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
