/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Linarith
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticGraph

/-!
# Case B2 closure and Case B1 pinning / ordering exclusion on \(C_4\)

Closes Case B2 (\(P_0 = P_1\)) and establishes the Case B1 (\(P_0 \neq P_1\)) pinning,
cosine bound, and interlacing/nested ordering exclusion for the non-degenerate
(\(M(x, y) \not\equiv 0\)) \(4\text{B-}0\text{a}\) branch of the
\((8, 4), \dim_{\mathbb{C}} T = 4\) Gram-span obstruction:

1. **Case B2 (\(P_0 = P_1\), \(\beta = 0\)):** the \(\dagger\)-involution forces
   \(|\beta'| = |\gamma| = 1\) and \((\det J - 1)(1 + P_0 |d_L|^2) = -d_L (S_0 + S_1)\), while
   the non-edge Gram equations \((A_2^\dagger A_2)_{v_0 v_2} = (A_3^\dagger A_3)_{v_0 v_2} = 0\)
   pin \(P_0 |d_L|^2 = 1\), contradicting AM--GM \((S_0 + S_1)^2 > 16 P_0\).
2. **Case B1 (\(P_0 \neq P_1\), \(\beta \neq 0\)) pinning:** the non-edge Gram equations pin
   \(R \Delta_4 |\beta|^2 = (P_1 - P_0)^2\), forcing
   \(\Delta_4 = \prod_{i \in \{v_0, v_2\}, j \in \{v_1, v_3\}} (t_i - t_j) > 0\) and
   \((P_1 S_0^2 - P_0 S_1^2)^2 \le 16 R \Delta_4\).
3. **Ordering exclusion:** \(\Delta_4 > 0\) rules out all interlacing orderings, and
   \(P_1 S_0^2 - P_0 S_1^2 = (t_1 t_2 - t_0 t_3)(t_2 t_3 - t_0 t_1)\) together with AM--GM rules
   out all nested orderings, forcing \(\{t_{v_0}, t_{v_2}\}\) and \(\{t_{v_1}, t_{v_3}\}\) to be
   separated.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the Case B2 closure and Case B1
pinning / ordering exclusion on \(C_4\) for the non-degenerate \(4\text{B-}0\text{a}\) \((8, 4)\)
Gram-span branch; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_c4_biquad_caseB2`
* `Kraus.c4_biquad_caseB1_pinned`
* `Kraus.c4_biquad_caseB1_separated_ordering`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

/-! ### Auxiliary scalar estimates -/

/-- Clearing the inverse weights \(t_1^{-1}, t_3^{-1}\) from a weighted off-diagonal Gram
equation. -/
private lemma inv_weighted_pair_cancel {t₁ t₃ : ℝ} (h₁ : 0 < t₁) (h₃ : 0 < t₃) {a b c e : ℂ}
    (h : star a * ((t₁⁻¹ : ℝ) : ℂ) * b + star c * ((t₃⁻¹ : ℝ) : ℂ) * e = 0) :
    (t₃ : ℂ) * (star a * b) + (t₁ : ℂ) * (star c * e) = 0 := by
  have ht1 : (t₁ : ℂ) * ((t₁⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ h₁.ne', Complex.ofReal_one]
  have ht3 : (t₃ : ℂ) * ((t₃⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ h₃.ne', Complex.ofReal_one]
  linear_combination (t₁ : ℂ) * (t₃ : ℂ) * h - (t₃ : ℂ) * star a * b * ht1 -
    (t₁ : ℂ) * star c * e * ht3

/-- Expanding \(|r - z|^2\) for real \(r\). -/
private lemma normSq_ofReal_sub (r : ℝ) (z : ℂ) :
    Complex.normSq ((r : ℂ) - z) = r ^ 2 - 2 * r * z.re + Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

/-- For unimodular \(b, g\), \(|(b g - 1) \cdot 2|^2 \le 16\). -/
private lemma normSq_mul_sub_one_two_le {b g : ℂ} (hb : star b * b = 1) (hg : star g * g = 1) :
    Complex.normSq ((b * g - 1) * (1 + 1)) ≤ 16 := by
  rw [Complex.normSq_mul, show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
  have hunit : Complex.normSq (b * g) = 1 := by
    have hb' : Complex.normSq b = 1 := by
      have h := congrArg Complex.re hb
      simpa [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using h
    have hg' : Complex.normSq g = 1 := by
      have h := congrArg Complex.re hg
      simpa [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using h
    rw [Complex.normSq_mul, hb', hg', mul_one]
  rw [Complex.normSq_apply] at hunit ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  have hid : (((b * g).re - 1) * ((b * g).re - 1) + (b * g).im * (b * g).im) * (2 * 2) =
      16 - 4 * ((b * g).re + 1) ^ 2 +
        8 * ((b * g).re * (b * g).re + (b * g).im * (b * g).im - 1) -
        4 * (b * g).im ^ 2 := by ring
  linarith [sq_nonneg ((b * g).re + 1), sq_nonneg (b * g).im]

/-- For positive \(a \neq c\), \(b \neq d\) with \(a c = b d\),
\(16 a c < (a + c + b + d)^2\). -/
private lemma sixteen_mul_lt_sq_add {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (hbd : b ≠ d) (hP : a * c = b * d) :
    16 * (a * c) < (a + c + (b + d)) ^ 2 := by
  have hS0 : 4 * (a * c) < (a + c) ^ 2 := by
    have : (a + c) ^ 2 - 4 * (a * c) = (a - c) ^ 2 := by ring
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hac)]
  have hS1 : 4 * (a * c) < (b + d) ^ 2 := by
    have : (b + d) ^ 2 - 4 * (a * c) = (b - d) ^ 2 := by rw [hP]; ring
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hbd)]
  have h4 : (4 * (a * c)) * (4 * (a * c)) < (a + c) ^ 2 * (b + d) ^ 2 :=
    mul_lt_mul'' hS0 hS1 (by positivity) (by positivity)
  have hprod_lt : 4 * (a * c) < (a + c) * (b + d) := by
    by_contra hle; push Not at hle
    have hpos : 0 ≤ (a + c) * (b + d) := by positivity
    linarith [mul_le_mul hle hle hpos (by positivity)]
  linarith [sq_nonneg (a + c - (b + d))]

/-- A coefficient \(\beta'\) with \(|\beta'|^2 = 1 + R |\beta|^2\), \(R > 0\), \(\beta \neq 0\), is
nonzero. -/
private lemma ne_zero_of_star_mul_self_eq {β β' : ℂ} {R : ℝ} (hR : 0 < R)
    (hβ : 0 < (star β * β).re) (h : star β' * β' = 1 + (R : ℂ) * (star β * β)) : β' ≠ 0 :=
  fun h0 ↦ by
    have hre := congrArg Complex.re h
    have hi : (star β * β).im = 0 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    rw [h0, mul_zero, Complex.zero_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hi, zero_mul, sub_zero] at hre
    linarith [mul_pos hR hβ]

/-- Positivity of \(\Delta\) from \(K \Delta x = D^2\) with \(K, x > 0\) and \(D \neq 0\). -/
private lemma pos_of_mul_mul_eq_sq {K Δ x D : ℝ} (hK : 0 < K) (hx : 0 < x) (hD : D ≠ 0)
    (h : K * Δ * x = D ^ 2) : 0 < Δ := by
  have hpos : 0 < (K * x) * Δ := by
    rw [show (K * x) * Δ = D ^ 2 by linarith]; exact sq_pos_of_ne_zero hD
  exact pos_of_mul_pos_right hpos (mul_pos hK hx).le

/-- The cosine bound: from \(4 D \operatorname{Re} \beta = |\beta|^2 Q\) and
\(K_1 K_2 |\beta|^2 = D^2\) with \(\beta \neq 0\), \(Q^2 \le 16 K_1 K_2\). -/
private lemma sq_le_of_cos_pin {β : ℂ} {D Q K₁ K₂ : ℝ} (hβ : 0 < (star β * β).re)
    (hcos : 4 * D * β.re = (star β * β).re * Q) (hpin : K₁ * K₂ * (star β * β).re = D ^ 2) :
    Q ^ 2 ≤ 16 * K₁ * K₂ := by
  have hre_le : β.re ^ 2 ≤ (star β * β).re := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, sq]
    exact Complex.re_sq_le_normSq β
  have h1 : (star β * β).re ^ 2 * Q ^ 2 = 16 * D ^ 2 * β.re ^ 2 := by
    linear_combination -(4 * D * β.re + (star β * β).re * Q) * hcos
  have hsq : (star β * β).re ^ 2 * Q ^ 2 ≤ (star β * β).re ^ 2 * (16 * K₁ * K₂) := by
    have h2 : 16 * D ^ 2 * β.re ^ 2 ≤ 16 * D ^ 2 * (star β * β).re :=
      mul_le_mul_of_nonneg_left hre_le (by positivity)
    rw [h1]; rw [← hpin] at h2 ⊢; linarith
  exact le_of_mul_le_mul_left hsq (sq_pos_of_ne_zero hβ.ne')

/-! ### Case B2 (\(P_0 = P_1\), \(\beta = 0\)) -/

/-- **Case B2 (\(P_0 = P_1\)) closure on \(C_4\).** No non-degenerate \(C_4\) biquadratic
solution can have equal opposite products \(t_{v_0} t_{v_2} = t_{v_1} t_{v_3}\). -/
theorem not_c4_biquad_caseB2 {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hP_eq : t v₀ * t v₂ = t v₁ * t v₃)
    {β β' γ γ' cL cN dL dN κ : ℂ}
    (hJ : star β' * β' + star γ' * β = 1 ∧ star β' * γ' + star γ' * γ = 0 ∧
      star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1)
    (hdL : dL = star cL * β' + star cN * β)
    (hc22 : -β = κ * ((t v₁ : ℂ) * (t v₃ : ℂ) - (t v₀ : ℂ) * (t v₂ : ℂ)))
    (hc21 : dL = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) -
      (t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ))))
    (hc12 : cN * β - cL * γ = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) -
      (t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ))))
    (hc11 : (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) =
      κ * ((t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ)) ^ 2 -
        (t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) ^ 2))
    (hc10 : γ' * dL - β' * dN = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) * (t v₃ : ℂ)) *
      (((t v₁ : ℂ) + (t v₃ : ℂ)) - ((t v₀ : ℂ) + (t v₂ : ℂ)))))
    (hc01 : cN = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) * (t v₃ : ℂ)) *
      (((t v₁ : ℂ) + (t v₃ : ℂ)) - ((t v₀ : ℂ) + (t v₂ : ℂ)))))
    (hc00 : -γ' = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) * (t v₃ : ℂ)) *
      ((t v₀ : ℂ) * (t v₂ : ℂ) - (t v₁ : ℂ) * (t v₃ : ℂ))))
    (hR1 : ∀ i j : Fin 4, i ≠ j →
      (β' - cL * (t j : ℂ)) * L i j + ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * N i j = 0)
    (he10 : L v₁ v₀ ≠ 0 ∨ N v₁ v₀ ≠ 0) (he12 : L v₁ v₂ ≠ 0 ∨ N v₁ v₂ ≠ 0)
    (hG22_02 : star (L v₁ v₀) * (((t v₁)⁻¹ : ℝ) : ℂ) * L v₁ v₂ +
      star (L v₃ v₀) * (((t v₃)⁻¹ : ℝ) : ℂ) * L v₃ v₂ = 0)
    (hG33_02 : star (N v₁ v₀) * N v₁ v₂ + star (N v₃ v₀) * N v₃ v₂ = 0) : False := by
  let P₀ : ℝ := t v₀ * t v₂; let S₀ : ℝ := t v₀ + t v₂; let S₁ : ℝ := t v₁ + t v₃
  have hP₀_pos : 0 < P₀ := mul_pos (ht_pos v₀) (ht_pos v₂)
  have hP₀C : ((t v₁ : ℂ) * (t v₃ : ℂ)) = (P₀ : ℂ) := by
    simp only [P₀, ← Complex.ofReal_mul, hP_eq]
  have hP₀C' : ((t v₀ : ℂ) * (t v₂ : ℂ)) = (P₀ : ℂ) := by simp only [P₀, Complex.ofReal_mul]
  have hβ0 : β = 0 := by rw [hP₀C, hP₀C'] at hc22; linear_combination -hc22
  have hγ'0 : γ' = 0 := by rw [hP₀C, hP₀C'] at hc00; linear_combination -hc00
  have hβ'n : star β' * β' = 1 := by simpa [hβ0, hγ'0] using hJ.1
  have hγn : star γ * γ = 1 := by simpa [hβ0, hγ'0] using hJ.2.2.2
  have hS_ne : S₁ ≠ S₀ := fun hS ↦ by
    have h1 : t v₁ + t v₃ = t v₀ + t v₂ := hS
    have hprod : (t v₀ - t v₁) * (t v₀ - t v₃) = 0 := by linear_combination -hP_eq - t v₀ * h1
    rcases mul_eq_zero.mp hprod with h | h
    · exact h01 (ht_inj (sub_eq_zero.mp h))
    · exact h03 (ht_inj (sub_eq_zero.mp h))
  have hdL_eq : dL = κ * (P₀ : ℂ) * ((S₁ - S₀ : ℝ) : ℂ) := by
    rw [hP₀C, hP₀C'] at hc21; simp only [S₀, S₁, Complex.ofReal_sub, Complex.ofReal_add]
    linear_combination hc21
  have hcN_eq : cN = (P₀ : ℂ) * dL := by
    rw [hP₀C, hP₀C'] at hc01; rw [hdL_eq]
    simp only [S₀, S₁, Complex.ofReal_sub, Complex.ofReal_add]; linear_combination hc01
  have hcL_eq : cL = -(star γ * dL) := by
    have h1 : -(cL * γ) = dL := by
      rw [hβ0, mul_zero, zero_sub] at hc12; exact hc12.trans hc21.symm
    linear_combination -star γ * h1 - cL * hγn
  have hdN_eq : dN = -(star β' * cN) := by
    have h1 : -(β' * dN) = cN := by
      rw [hγ'0, zero_mul, zero_sub] at hc10; exact hc10.trans hc01.symm
    linear_combination -star β' * h1 - dN * hβ'n
  have hdL_conj : dL = -((β' * γ) * star dL) := by
    rw [hβ0, mul_zero, add_zero, hcL_eq] at hdL
    simp only [star_neg, star_mul, star_star] at hdL; linear_combination hdL
  have hc11_eq : (β' * γ - 1) * (1 + (P₀ : ℂ) * (star dL * dL)) =
      -(dL * ((S₀ + S₁ : ℝ) : ℂ)) := by
    have hL1 : cL * dN = -((P₀ : ℂ) * (star dL * dL)) := by
      rw [hcL_eq, hdN_eq, hcN_eq]
      have hsq : star γ * star β' * dL = -star dL := by
        linear_combination star γ * star β' * hdL_conj - star dL * (star γ * γ) * hβ'n -
          star dL * hγn
      linear_combination (P₀ : ℂ) * dL * hsq
    have hL2 : cN * dL = -((P₀ : ℂ) * (star dL * dL) * (β' * γ)) := by
      rw [hcN_eq]; linear_combination (P₀ : ℂ) * dL * hdL_conj
    have hR : κ * ((t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ)) ^ 2 -
        (t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) ^ 2) =
        -(dL * ((S₀ + S₁ : ℝ) : ℂ)) := by
      rw [hP₀C, hP₀C', hdL_eq]; simp only [S₀, S₁, Complex.ofReal_sub, Complex.ofReal_add]; ring
    rw [hγ'0, zero_mul, sub_zero, hL1, hL2, hR] at hc11; linear_combination hc11
  have hcN_ne_t : ∀ i : Fin 4, (t i : ℂ) - cN ≠ 0 := by
    intro i hi
    have hcNi : cN = (t i : ℂ) := (sub_eq_zero.mp hi).symm
    have hdLi : dL = ((t i / P₀ : ℝ) : ℂ) := by
      rw [hcNi] at hcN_eq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hP₀_pos.ne') (by
        rw [← hcN_eq, ← Complex.ofReal_mul, mul_div_cancel₀ _ hP₀_pos.ne'])
    have hdetm1 : β' * γ = -1 := by
      have hst : star dL = ((t i / P₀ : ℝ) : ℂ) := by
        rw [hdLi, Complex.star_def, Complex.conj_ofReal]
      have h1 : ((t i / P₀ : ℝ) : ℂ) * (β' * γ + 1) = 0 := by
        linear_combination hdL_conj - hdLi - (β' * γ) * hst
      linear_combination (mul_eq_zero.mp h1).resolve_left
        (Complex.ofReal_ne_zero.mpr (div_pos (ht_pos i) hP₀_pos).ne')
    have hre_eq : ((-2 : ℝ) : ℂ) * ((1 + P₀ * (t i / P₀) ^ 2 : ℝ) : ℂ) =
        ((-(t i / P₀ * (S₀ + S₁)) : ℝ) : ℂ) := by
      have h := hc11_eq; rw [hdetm1, hdLi, Complex.star_def, Complex.conj_ofReal] at h
      push_cast at h ⊢; linear_combination h
    have h0 : -2 * (1 + P₀ * (t i / P₀) ^ 2) = -(t i / P₀ * (S₀ + S₁)) :=
      Complex.ofReal_injective (by push_cast at hre_eq ⊢; exact hre_eq)
    have hmul : 2 * (P₀ + t i ^ 2) = t i * (S₀ + S₁) := by
      field_simp [hP₀_pos.ne'] at h0; linarith
    have hkill : ∀ u : Fin 4, t u * S₀ = P₀ + t u ^ 2 ∨ t u * S₁ = P₀ + t u ^ 2 := fun u ↦ by
      rcases fin4_cases_four h01 h02 h03 h12 h13 h23 u with rfl | rfl | rfl | rfl
      · exact Or.inl (by simp only [P₀, S₀]; ring)
      · exact Or.inr (by simp only [P₀, S₁, hP_eq]; ring)
      · exact Or.inl (by simp only [P₀, S₀]; ring)
      · exact Or.inr (by simp only [P₀, S₁, hP_eq]; ring)
    rcases hkill i with h | h <;> exact hS_ne (mul_left_cancel₀ (ht_pos i).ne' (by linarith))
  have ha_ne : ∀ j : Fin 4, β' - cL * (t j : ℂ) ≠ 0 := by
    intro j hj
    have hst : star β' * cL = star dL := by
      rw [hcL_eq]
      linear_combination -(star γ * star β' * hdL_conj - star dL * (star γ * γ) * hβ'n -
        star dL * hγn)
    have h2 : 1 - (t j : ℂ) * star dL = 0 := by
      linear_combination star β' * hj - hβ'n + (t j : ℂ) * hst
    have h4 := congrArg star (show (P₀ : ℂ) - (t j : ℂ) * star cN = 0 by
      rw [hcN_eq, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      linear_combination (P₀ : ℂ) * h2)
    simp only [star_sub, star_mul, star_star, star_zero] at h4
    simp only [Complex.star_def, Complex.conj_ofReal] at h4
    have hpair : ∃ k : Fin 4, (t j : ℂ) * (t k : ℂ) = (P₀ : ℂ) := by
      rcases fin4_cases_four h01 h02 h03 h12 h13 h23 j with rfl | rfl | rfl | rfl
      · exact ⟨v₂, hP₀C'⟩
      · exact ⟨v₃, hP₀C⟩
      · exact ⟨v₀, by rw [mul_comm]; exact hP₀C'⟩
      · exact ⟨v₁, by rw [mul_comm]; exact hP₀C⟩
    rcases hpair with ⟨k, hk⟩
    exact hcN_ne_t k ((mul_eq_zero.mp (by rw [← hk] at h4; linear_combination h4 :
      (t j : ℂ) * ((t k : ℂ) - cN) = 0)).resolve_left (Complex.ofReal_ne_zero.mpr (ht_pos j).ne'))
  have hrel : ∀ i j : Fin 4, i ≠ j →
      (t j : ℂ) * ((t i : ℂ) - cN) * N i j = -(β' - cL * (t j : ℂ)) * L i j := fun i j hij ↦ by
    have h := hR1 i j hij; rw [hγ'0, add_zero] at h; linear_combination h
  have hL_ne : ∀ i j : Fin 4, i ≠ j → (L i j ≠ 0 ∨ N i j ≠ 0) → L i j ≠ 0 :=
    fun i j hij he h0 ↦ by
      have h1 := hrel i j hij; rw [h0, mul_zero] at h1
      exact he.resolve_left (not_not.mpr h0) ((mul_eq_zero.mp h1).resolve_left
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos j).ne') (hcN_ne_t i)))
  have hL10_ne : L v₁ v₀ ≠ 0 := hL_ne v₁ v₀ h01.symm he10
  have hL12_ne : L v₁ v₂ ≠ 0 := hL_ne v₁ v₂ h12 he12
  let A0 : ℂ := β' - cL * (t v₀ : ℂ); let A2 : ℂ := β' - cL * (t v₂ : ℂ)
  let C1 : ℂ := (t v₁ : ℂ) - cN; let C3 : ℂ := (t v₃ : ℂ) - cN
  have hprod0 : star A0 * A2 * (star C3 * C3 * (t v₁ : ℂ) - star C1 * C1 * (t v₃ : ℂ)) *
      (star (L v₁ v₀) * L v₁ v₂) = 0 := by
    have h10 := congrArg star (hrel v₁ v₀ h01.symm)
    have h12' := hrel v₁ v₂ h12
    have h30 := congrArg star (hrel v₃ v₀ h03.symm)
    have h32 := hrel v₃ v₂ h23.symm
    simp only [star_mul, star_neg] at h10 h30
    simp only [Complex.star_def, Complex.conj_ofReal] at h10 h30
    simp only [← Complex.star_def] at h10 h30
    have hG22' := inv_weighted_pair_cancel (ht_pos v₁) (ht_pos v₃) hG22_02
    have hG33' : star A0 * A2 * (star C3 * C3 * (star (L v₁ v₀) * L v₁ v₂) +
        star C1 * C1 * (star (L v₃ v₀) * L v₃ v₂)) = 0 := by
      have h1 : (t v₀ : ℂ) * star C1 * star (N v₁ v₀) = -star A0 * star (L v₁ v₀) := by
        linear_combination h10
      have h2 : (t v₂ : ℂ) * C1 * N v₁ v₂ = -A2 * L v₁ v₂ := h12'
      have h3 : (t v₀ : ℂ) * star C3 * star (N v₃ v₀) = -star A0 * star (L v₃ v₀) := by
        linear_combination h30
      have h4 : (t v₂ : ℂ) * C3 * N v₃ v₂ = -A2 * L v₃ v₂ := h32
      linear_combination (t v₀ : ℂ) * (t v₂ : ℂ) * (star C1 * C1) * (star C3 * C3) * hG33_02 -
        star C3 * C3 * ((t v₂ : ℂ) * C1 * N v₁ v₂) * h1 -
        star C3 * C3 * (-star A0 * star (L v₁ v₀)) * h2 -
        star C1 * C1 * ((t v₂ : ℂ) * C3 * N v₃ v₂) * h3 -
        star C1 * C1 * (-star A0 * star (L v₃ v₀)) * h4
    linear_combination (t v₁ : ℂ) * hG33' - star A0 * A2 * (star C1 * C1) * hG22'
  have hmid0 : star C3 * C3 * (t v₁ : ℂ) - star C1 * C1 * (t v₃ : ℂ) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right
      (mul_ne_zero (star_ne_zero.mpr hL10_ne) hL12_ne))).resolve_left
      (mul_ne_zero (star_ne_zero.mpr (ha_ne v₀)) (ha_ne v₂))
  have hcN_sq : Complex.normSq cN = P₀ := by
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at hmid0
    have hre := congrArg Complex.re hmid0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] at hre
    rw [show Complex.normSq C1 = _ from normSq_ofReal_sub _ _,
      show Complex.normSq C3 = _ from normSq_ofReal_sub _ _] at hre
    have hsq := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (t v₁ - t v₃) * (Complex.normSq cN - t v₁ * t v₃) = 0)).resolve_left
      (sub_ne_zero.mpr fun h ↦ h13 (ht_inj h)))
    exact hsq.trans hP_eq.symm
  have hdL_sq : P₀ * Complex.normSq dL = 1 := by
    have h1 := Complex.normSq_mul (P₀ : ℂ) dL
    rw [← hcN_eq, hcN_sq, Complex.normSq_ofReal] at h1
    exact mul_left_cancel₀ hP₀_pos.ne' (by linarith)
  have hdL_eqC : (P₀ : ℂ) * (star dL * dL) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, hdL_sq,
      Complex.ofReal_one]
  rw [hdL_eqC] at hc11_eq
  have hnorm_eq := congrArg Complex.normSq hc11_eq
  have hLHS_le := normSq_mul_sub_one_two_le hβ'n hγn
  have hRHS_eq : Complex.normSq (-(dL * ((S₀ + S₁ : ℝ) : ℂ))) =
      Complex.normSq dL * (S₀ + S₁) ^ 2 := by
    rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal, sq]
  rw [hRHS_eq] at hnorm_eq
  have hS_gt : 16 * P₀ < (S₀ + S₁) ^ 2 :=
    sixteen_mul_lt_sq_add (ht_pos v₀) (ht_pos v₁) (ht_pos v₂) (ht_pos v₃)
      (fun h ↦ h02 (ht_inj h)) (fun h ↦ h13 (ht_inj h)) hP_eq
  have h16 : 16 * P₀ < P₀ * (Complex.normSq dL * (S₀ + S₁) ^ 2) := by
    rw [show P₀ * (Complex.normSq dL * (S₀ + S₁) ^ 2) =
      (P₀ * Complex.normSq dL) * (S₀ + S₁) ^ 2 by ring, hdL_sq, one_mul]; exact hS_gt
  linarith [mul_le_mul_of_nonneg_left (hnorm_eq ▸ hLHS_le) hP₀_pos.le]

/-! ### Case B1 (\(P_0 \neq P_1\), \(\beta \neq 0\)): pinning and ordering exclusion -/

private lemma b1_cos_algebra_id {P₀ P₁ S₀ S₁ R Δ₄ : ℝ} {β β' γ γ' cL cN dL dN κ : ℂ}
    (hP10 : P₁ - P₀ ≠ 0) (hR : R = P₀ * P₁)
    (hΔ : Δ₄ = (P₁ - P₀) ^ 2 + (S₀ - S₁) * (P₁ * S₀ - P₀ * S₁))
    (hβ_ne : β ≠ 0) (hβ'_ne : β' ≠ 0) (hγ_ne : γ ≠ 0)
    (hβ'sq : star β' * β' = 1 + (R : ℂ) * (star β * β))
    (hγ : γ = -(star β' * (β / star β))) (hγ' : γ' = -((R : ℂ) * β))
    (hκ : -β = κ * ((P₁ - P₀ : ℝ) : ℂ))
    (hcN : cN = κ * ((R * (S₁ - S₀) : ℝ) : ℂ))
    (hdL : dL = κ * ((P₀ * S₁ - P₁ * S₀ : ℝ) : ℂ))
    (hcL : cL * γ = cN * β - dL) (hdN : β' * dN = γ' * dL - cN)
    (hc11 : (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) =
      κ * ((P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2 : ℝ) : ℂ)) :
    (β + star β) * (((P₁ - P₀ : ℝ) : ℂ) ^ 2 + (R : ℂ) * (Δ₄ : ℂ) * (star β * β)) =
      (star β * β) * ((P₁ - P₀ : ℝ) : ℂ) * ((P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2 : ℝ) : ℂ) := by
  have hsb : star β ≠ 0 := star_ne_zero.mpr hβ_ne
  have hsbp : star β' ≠ 0 := star_ne_zero.mpr hβ'_ne
  have hD_ne : ((P₁ - P₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP10
  have hcL_eq : cL = (cN * β - dL) / γ := by rw [← hcL, mul_div_cancel_right₀ _ hγ_ne]
  have hdN_eq : dN = (γ' * dL - cN) / β' := by rw [← hdN, mul_div_cancel_left₀ _ hβ'_ne]
  have hκ_eq : κ = -β / ((P₁ - P₀ : ℝ) : ℂ) := by
    rw [← div_eq_iff hD_ne] at hκ; exact hκ.symm
  have h1 := hc11
  rw [hcL_eq, hdN_eq, hγ, hγ', hcN, hdL, hκ_eq] at h1
  field_simp [hβ_ne, hsb, hβ'_ne, hsbp, hD_ne] at h1
  have hsub : β' * star β' = 1 + (P₀ : ℂ) * (P₁ : ℂ) * (star β * β) := by
    rw [mul_comm, hβ'sq, hR]; push_cast; rfl
  rw [hR] at h1 ⊢; rw [hΔ]; push_cast at h1 ⊢
  rw [hsub] at h1
  linear_combination -h1

/-- **Case B1 (\(P_0 \neq P_1\)) pinning and cosine bound on \(C_4\).** When
\(t_{v_0} t_{v_2} \neq t_{v_1} t_{v_3}\), the \(\dagger\)-involution, \(C_4\) biquadratic
coefficients, and non-edge Gram equations pin \(R \Delta_4 |\beta|^2 = (P_1 - P_0)^2\), forcing
\(\Delta_4 > 0\) and \((P_1 S_0^2 - P_0 S_1^2)^2 \le 16 R \Delta_4\). -/
theorem c4_biquad_caseB1_pinned {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hP_ne : t v₀ * t v₂ ≠ t v₁ * t v₃)
    {β β' γ γ' cL cN dL dN κ : ℂ} (hκ : κ ≠ 0)
    (hJ : star β' * β' + star γ' * β = 1 ∧ star β' * γ' + star γ' * γ = 0 ∧
      star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1)
    (hc22 : -β = κ * ((t v₁ : ℂ) * (t v₃ : ℂ) - (t v₀ : ℂ) * (t v₂ : ℂ)))
    (hc21 : dL = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) -
      (t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ))))
    (hc12 : cN * β - cL * γ = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) -
      (t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ))))
    (hc11 : (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) =
      κ * ((t v₁ : ℂ) * (t v₃ : ℂ) * ((t v₀ : ℂ) + (t v₂ : ℂ)) ^ 2 -
        (t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) + (t v₃ : ℂ)) ^ 2))
    (hc10 : γ' * dL - β' * dN = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) * (t v₃ : ℂ)) *
      (((t v₁ : ℂ) + (t v₃ : ℂ)) - ((t v₀ : ℂ) + (t v₂ : ℂ)))))
    (hc01 : cN = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) * (t v₃ : ℂ)) *
      (((t v₁ : ℂ) + (t v₃ : ℂ)) - ((t v₀ : ℂ) + (t v₂ : ℂ)))))
    (hc00 : -γ' = κ * ((t v₀ : ℂ) * (t v₂ : ℂ) * ((t v₁ : ℂ) * (t v₃ : ℂ)) *
      ((t v₀ : ℂ) * (t v₂ : ℂ) - (t v₁ : ℂ) * (t v₃ : ℂ))))
    (hR1 : ∀ i j : Fin 4, i ≠ j →
      (β' - cL * (t j : ℂ)) * L i j + ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * N i j = 0)
    (he01 : L v₀ v₁ ≠ 0 ∨ N v₀ v₁ ≠ 0) (he10 : L v₁ v₀ ≠ 0 ∨ N v₁ v₀ ≠ 0)
    (he12 : L v₁ v₂ ≠ 0 ∨ N v₁ v₂ ≠ 0) (he03 : L v₀ v₃ ≠ 0 ∨ N v₀ v₃ ≠ 0)
    (hG22_02 : star (L v₁ v₀) * (((t v₁)⁻¹ : ℝ) : ℂ) * L v₁ v₂ +
      star (L v₃ v₀) * (((t v₃)⁻¹ : ℝ) : ℂ) * L v₃ v₂ = 0)
    (hG33_02 : star (N v₁ v₀) * N v₁ v₂ + star (N v₃ v₀) * N v₃ v₂ = 0)
    (hG22_13 : star (L v₀ v₁) * (((t v₀)⁻¹ : ℝ) : ℂ) * L v₀ v₃ +
      star (L v₂ v₁) * (((t v₂)⁻¹ : ℝ) : ℂ) * L v₂ v₃ = 0)
    (hG33_13 : star (N v₀ v₁) * N v₀ v₃ + star (N v₂ v₁) * N v₂ v₃ = 0) :
    let P₀ : ℝ := t v₀ * t v₂; let P₁ : ℝ := t v₁ * t v₃
    let S₀ : ℝ := t v₀ + t v₂; let S₁ : ℝ := t v₁ + t v₃
    let R : ℝ := P₀ * P₁
    let Δ₄ : ℝ := (t v₀ - t v₁) * (t v₀ - t v₃) * (t v₂ - t v₁) * (t v₂ - t v₃)
    β ≠ 0 ∧ β' ≠ 0 ∧ γ ≠ 0 ∧ β' * γ - γ' * β ≠ 0 ∧ γ' = -((R : ℂ) * β) ∧
    R * Δ₄ * (star β * β).re = (P₁ - P₀) ^ 2 ∧ 0 < Δ₄ ∧
    4 * (P₁ - P₀) * β.re = (star β * β).re * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) ∧
    (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) ^ 2 ≤ 16 * R * Δ₄ := by
  intro P₀ P₁ S₀ S₁ R Δ₄
  have hP₀_pos : 0 < P₀ := mul_pos (ht_pos v₀) (ht_pos v₂)
  have hP₁_pos : 0 < P₁ := mul_pos (ht_pos v₁) (ht_pos v₃)
  have hR_pos : 0 < R := mul_pos hP₀_pos hP₁_pos
  have hP10_ne : P₁ - P₀ ≠ 0 := sub_ne_zero.mpr hP_ne.symm
  have hκP : -β = κ * ((P₁ - P₀ : ℝ) : ℂ) := by
    simp only [P₀, P₁, Complex.ofReal_sub, Complex.ofReal_mul]; exact hc22
  have hβ_ne : β ≠ 0 := fun h0 ↦
    mul_ne_zero hκ (Complex.ofReal_ne_zero.mpr hP10_ne) (by simpa [h0] using hκP.symm)
  have hβ_sq_pos : 0 < (star β * β).re := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hβ_ne
  have hγ'_eq : γ' = -((R : ℂ) * β) := by
    have h2 : -γ' = -(R : ℂ) * (κ * ((P₁ - P₀ : ℝ) : ℂ)) := by
      simp only [R, P₀, P₁, Complex.ofReal_sub, Complex.ofReal_mul]; linear_combination hc00
    linear_combination -h2 - (R : ℂ) * hκP
  have hβ'_sqC : star β' * β' = 1 + (R : ℂ) * (star β * β) := by
    have h := hJ.1
    rw [hγ'_eq, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at h
    linear_combination h
  have hβ'_ne : β' ≠ 0 := ne_zero_of_star_mul_self_eq hR_pos hβ_sq_pos hβ'_sqC
  have hsb : star β ≠ 0 := star_ne_zero.mpr hβ_ne
  have hγ_eq : γ = -(star β' * (β / star β)) := by
    have h := hJ.2.1
    rw [hγ'_eq, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at h
    have h0 : (R : ℂ) * (star β' * β + star β * γ) = 0 := by linear_combination -h
    have h1 : star β' * β + star β * γ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    field_simp [hsb]; linear_combination h1
  have hγ_ne : γ ≠ 0 := hγ_eq ▸ neg_ne_zero.mpr
    (mul_ne_zero (star_ne_zero.mpr hβ'_ne) (div_ne_zero hβ_ne hsb))
  have hdetJ_ne : β' * γ - γ' * β ≠ 0 := by
    have hdetJ_eq : β' * γ - γ' * β = -(β / star β) := by
      rw [hγ_eq, hγ'_eq]; field_simp [hsb]; linear_combination -hβ'_sqC
    rw [hdetJ_eq]; exact neg_ne_zero.mpr (div_ne_zero hβ_ne hsb)
  let αN : ℝ := R * (S₀ - S₁) / (P₁ - P₀)
  have hcN_eq : cN = (αN : ℂ) * β := by
    have h1 : β = -(κ * ((P₁ - P₀ : ℝ) : ℂ)) := by linear_combination -hκP
    have h2 : cN = κ * ((R * (S₁ - S₀) : ℝ) : ℂ) := by
      simp only [R, P₀, P₁, S₀, S₁]; push_cast; linear_combination hc01
    rw [h1, h2]
    have hαN : (αN : ℂ) * ((P₁ - P₀ : ℝ) : ℂ) = -((R * (S₁ - S₀) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]; congr 1
      simp only [αN]; field_simp [hP10_ne]; ring
    linear_combination κ * hαN
  have hpin_pair : ∀ w₀ w₁ w₂ w₃ : Fin 4,
      w₀ ≠ w₁ → w₀ ≠ w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      ((w₀ = v₀ ∧ w₂ = v₂ ∧ w₁ = v₁ ∧ w₃ = v₃) ∨ (w₀ = v₁ ∧ w₂ = v₃ ∧ w₁ = v₀ ∧ w₃ = v₂)) →
      β' - cL * (t w₀ : ℂ) ≠ 0 → β' - cL * (t w₂ : ℂ) ≠ 0 →
      (L w₁ w₀ ≠ 0 ∨ N w₁ w₀ ≠ 0) → (L w₁ w₂ ≠ 0 ∨ N w₁ w₂ ≠ 0) →
      star (L w₁ w₀) * (((t w₁)⁻¹ : ℝ) : ℂ) * L w₁ w₂ +
        star (L w₃ w₀) * (((t w₃)⁻¹ : ℝ) : ℂ) * L w₃ w₂ = 0 →
      star (N w₁ w₀) * N w₁ w₂ + star (N w₃ w₀) * N w₃ w₂ = 0 →
      R * Δ₄ * (star β * β).re = (P₁ - P₀) ^ 2 := by
    intro w₀ w₁ w₂ w₃ hw01 hw03 hw12 hw13 hw23 hpair ha0 ha2 ew10 ew12 hG22 hG33
    let a0 : ℂ := β' - cL * (t w₀ : ℂ); let a2 : ℂ := β' - cL * (t w₂ : ℂ)
    let D : Fin 4 → Fin 4 → ℂ := fun i j ↦ (t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ'
    have hN10_ne : N w₁ w₀ ≠ 0 := fun h0 ↦ by
      have h1 := hR1 w₁ w₀ hw01.symm; rw [h0, mul_zero, add_zero] at h1
      rcases ew10 with h | h; exacts [h ((mul_eq_zero.mp h1).resolve_left ha0), h h0]
    have hN12_ne : N w₁ w₂ ≠ 0 := fun h0 ↦ by
      have h1 := hR1 w₁ w₂ hw12; rw [h0, mul_zero, add_zero] at h1
      rcases ew12 with h | h; exacts [h ((mul_eq_zero.mp h1).resolve_left ha2), h h0]
    have hbr : (t w₃ : ℂ) * (star (D w₁ w₀) * D w₁ w₂) -
        (t w₁ : ℂ) * (star (D w₃ w₀) * D w₃ w₂) = 0 := by
      have h10 := congrArg star (show a0 * L w₁ w₀ + D w₁ w₀ * N w₁ w₀ = 0 from hR1 w₁ w₀ hw01.symm)
      have h12' : a2 * L w₁ w₂ + D w₁ w₂ * N w₁ w₂ = 0 := hR1 w₁ w₂ hw12
      have h30 := congrArg star (show a0 * L w₃ w₀ + D w₃ w₀ * N w₃ w₀ = 0 from hR1 w₃ w₀ hw03.symm)
      have h32 : a2 * L w₃ w₂ + D w₃ w₂ * N w₃ w₂ = 0 := hR1 w₃ w₂ hw23.symm
      simp only [star_add, star_mul, star_zero] at h10 h30
      have hG22' := inv_weighted_pair_cancel (ht_pos w₁) (ht_pos w₃) hG22
      have hcomb : (t w₃ : ℂ) * (star (D w₁ w₀) * D w₁ w₂) * (star (N w₁ w₀) * N w₁ w₂) +
          (t w₁ : ℂ) * (star (D w₃ w₀) * D w₃ w₂) * (star (N w₃ w₀) * N w₃ w₂) = 0 := by
        linear_combination star a0 * a2 * hG22' -
          (t w₃ : ℂ) * (a2 * L w₁ w₂) * h10 -
          (t w₃ : ℂ) * (-(star (D w₁ w₀) * star (N w₁ w₀))) * h12' -
          (t w₁ : ℂ) * (a2 * L w₃ w₂) * h30 -
          (t w₁ : ℂ) * (-(star (D w₃ w₀) * star (N w₃ w₀))) * h32
      exact (mul_eq_zero.mp (by
        linear_combination hcomb - (t w₁ : ℂ) * (star (D w₃ w₀) * D w₃ w₂) * hG33 :
          ((t w₃ : ℂ) * (star (D w₁ w₀) * D w₁ w₂) -
            (t w₁ : ℂ) * (star (D w₃ w₀) * D w₃ w₂)) *
              (star (N w₁ w₀) * N w₁ w₂) = 0)).resolve_right
        (mul_ne_zero (star_ne_zero.mpr hN10_ne) hN12_ne)
    have hprod_c : (αN * t w₀ + R) * (αN * t w₂ + R) = R ^ 2 * Δ₄ / (P₁ - P₀) ^ 2 := by
      rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        (simp only [αN]; field_simp [hP10_ne]; simp only [P₀, P₁, S₀, S₁, Δ₄]; ring)
    have hD_exp : ∀ i : Fin 4, star (D i w₀) * D i w₂ =
        ((t i ^ 2 * (t w₀ * t w₂) : ℝ) : ℂ) - ((t i * t w₀ * (αN * t w₂ + R) : ℝ) : ℂ) * β -
        ((t i * t w₂ * (αN * t w₀ + R) : ℝ) : ℂ) * star β +
        (((αN * t w₀ + R) * (αN * t w₂ + R) : ℝ) : ℂ) * (star β * β) := fun i ↦ by
      simp only [D, hcN_eq, hγ'_eq, star_add, star_sub, star_mul, star_neg,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
      simp only [Complex.star_def, Complex.conj_ofReal]; ring
    rw [hD_exp w₁, hD_exp w₃] at hbr
    have hfin := congrArg Complex.re ((mul_eq_zero.mp (by
      push_cast at hbr ⊢; linear_combination hbr :
        ((t w₁ - t w₃ : ℝ) : ℂ) * (((t w₀ * t w₂ * (t w₁ * t w₃) : ℝ) : ℂ) -
          (((αN * t w₀ + R) * (αN * t w₂ + R) : ℝ) : ℂ) * (star β * β)) = 0)).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hw13 (ht_inj h))))
    have hR_eq : t w₀ * t w₂ * (t w₁ * t w₃) = R := by
      rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rfl
      · simp only [R, P₀, P₁]; ring
    have hi : (star β * β).im = 0 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
      hi, mul_zero, sub_zero, Complex.zero_re, hR_eq, hprod_c] at hfin
    have h1 : R * (P₁ - P₀) ^ 2 = R ^ 2 * Δ₄ * (star β * β).re := by
      field_simp [hP10_ne] at hfin; linarith
    exact mul_left_cancel₀ hR_pos.ne' (by linarith)
  have hpin : R * Δ₄ * (star β * β).re = (P₁ - P₀) ^ 2 := by
    by_cases ha02 : β' - cL * (t v₀ : ℂ) ≠ 0 ∧ β' - cL * (t v₂ : ℂ) ≠ 0
    · exact hpin_pair v₀ v₁ v₂ v₃ h01 h03 h12 h13 h23 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        ha02.1 ha02.2 he10 he12 hG22_02 hG33_02
    · have huniq : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
          β' - cL * (t j₁ : ℂ) = 0 → β' - cL * (t j₂ : ℂ) = 0 → False := fun j₁ j₂ hne h1 h2 ↦ by
        have hcL0 : cL = 0 := (mul_eq_zero.mp (by linear_combination h2 - h1 :
          cL * ((t j₁ : ℂ) - (t j₂ : ℂ)) = 0)).resolve_right
          (sub_ne_zero.mpr fun h ↦ hne (ht_inj (Complex.ofReal_injective h)))
        rw [hcL0, zero_mul, sub_zero] at h1; exact hβ'_ne h1
      have ha13 : β' - cL * (t v₁ : ℂ) ≠ 0 ∧ β' - cL * (t v₃ : ℂ) ≠ 0 := by
        by_cases h0 : β' - cL * (t v₀ : ℂ) = 0
        · exact ⟨fun h1 ↦ huniq v₀ v₁ h01 h0 h1, fun h3 ↦ huniq v₀ v₃ h03 h0 h3⟩
        · have h2 : β' - cL * (t v₂ : ℂ) = 0 := not_not.mp fun h2 ↦ ha02 ⟨h0, h2⟩
          exact ⟨fun h1 ↦ huniq v₂ v₁ h12.symm h2 h1, fun h3 ↦ huniq v₂ v₃ h23 h2 h3⟩
      exact hpin_pair v₁ v₀ v₃ v₂ h01.symm h12 h03 h02 h23.symm
        (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ha13.1 ha13.2 he01 he03 hG22_13 hG33_13
  have hΔ₄_pos : 0 < Δ₄ := pos_of_mul_mul_eq_sq hR_pos hβ_sq_pos hP10_ne hpin
  have hcos_eq : 4 * (P₁ - P₀) * β.re = (star β * β).re * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) := by
    have hcN' : cN = κ * ((R * (S₁ - S₀) : ℝ) : ℂ) := by
      simp only [R, P₀, P₁, S₀, S₁]; push_cast; linear_combination hc01
    have hdL' : dL = κ * ((P₀ * S₁ - P₁ * S₀ : ℝ) : ℂ) := by
      simp only [P₀, P₁, S₀, S₁]; push_cast; linear_combination hc21
    have hcL' : cL * γ = cN * β - dL := by linear_combination -hc12 + hc21
    have hdN' : β' * dN = γ' * dL - cN := by linear_combination -hc10 + hc01
    have hc11' : (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) =
        κ * ((P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2 : ℝ) : ℂ) := by
      simp only [P₀, P₁, S₀, S₁]; push_cast; linear_combination hc11
    have h5 := b1_cos_algebra_id (P₀ := P₀) (P₁ := P₁) (S₀ := S₀) (S₁ := S₁) (R := R) (Δ₄ := Δ₄)
      hP10_ne rfl (by simp only [P₀, P₁, S₀, S₁, Δ₄]; ring)
      hβ_ne hβ'_ne hγ_ne hβ'_sqC hγ_eq hγ'_eq hκP hcN' hdL' hcL' hdN' hc11'
    have hre' : 2 * β.re * ((P₁ - P₀) ^ 2 + R * Δ₄ * (star β * β).re) =
        (star β * β).re * (P₁ - P₀) * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) := by
      have h5' : (((2 * β.re * ((P₁ - P₀) ^ 2 + R * Δ₄ * (star β * β).re) : ℝ) : ℂ)) =
          (((star β * β).re * (P₁ - P₀) * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) : ℝ) : ℂ) := by
        rw [show β + star β = ((2 * β.re : ℝ) : ℂ) from Complex.ext (by simp; ring) (by simp),
          show star β * β = (((star β * β).re : ℝ) : ℂ) from by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]]
          at h5
        push_cast at h5 ⊢; linear_combination h5
      exact Complex.ofReal_injective h5'
    rw [hpin] at hre'
    have hfac : (P₁ - P₀) * (4 * (P₁ - P₀) * β.re -
        (star β * β).re * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hP10_ne)
  have hbound : (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) ^ 2 ≤ 16 * R * Δ₄ :=
    sq_le_of_cos_pin hβ_sq_pos hcos_eq hpin
  exact ⟨hβ_ne, hβ'_ne, hγ_ne, hdetJ_ne, hγ'_eq, hpin, hΔ₄_pos, hcos_eq, hbound⟩

private lemma b1_nested_strict {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hne : a * d ≠ b * c) :
    16 * (a * d * (b * c)) * ((a - b) * (a - c) * (d - b) * (d - c)) <
      (b * c * (a + d) ^ 2 - a * d * (b + c) ^ 2) ^ 2 := by
  let A1 : ℝ := d * (b - a); let B1 : ℝ := a * (d - c)
  let A2 : ℝ := c * (d - b); let B2 : ℝ := b * (c - a)
  have hA1 : 0 < A1 := mul_pos (by linarith) (by linarith)
  have hB1 : 0 < B1 := mul_pos ha (by linarith)
  have hA2 : 0 < A2 := mul_pos (by linarith) (by linarith)
  have hB2 : 0 < B2 := mul_pos (by linarith) (by linarith)
  rw [show b * c * (a + d) ^ 2 - a * d * (b + c) ^ 2 = (A1 + B1) * (A2 + B2) by
      simp only [A1, B1, A2, B2]; ring,
    show 16 * (a * d * (b * c)) * ((a - b) * (a - c) * (d - b) * (d - c)) =
      (4 * A1 * B1) * (4 * A2 * B2) by simp only [A1, B1, A2, B2]; ring, mul_pow]
  have h1 : 4 * A1 * B1 ≤ (A1 + B1) ^ 2 := by linarith [sq_nonneg (A1 - B1)]
  have h2 : 4 * A2 * B2 ≤ (A2 + B2) ^ 2 := by linarith [sq_nonneg (A2 - B2)]
  have ham : ∀ u v p q : ℝ, 0 < p → u + v = 2 * p → u * v = p * q → q ≤ p :=
    fun u v p q hp hs hm ↦ le_of_mul_le_mul_left
      (by have : (u + v) ^ 2 - 4 * (u * v) = (u - v) ^ 2 := by ring
          rw [hs, hm] at this; linarith [sq_nonneg (u - v)]) (by positivity : (0 : ℝ) < 4 * p)
  have hne_both : ¬ (A1 = B1 ∧ A2 = B2) := fun ⟨e1, e2⟩ ↦ hne (le_antisymm
    (ham (c * d) (a * b) (b * c) (a * d) (mul_pos (by linarith) (by linarith))
      (by simp only [A2, B2] at e2; linarith) (by ring))
    (ham (b * d) (a * c) (a * d) (b * c) (mul_pos ha (by linarith))
      (by simp only [A1, B1] at e1; linarith) (by ring)))
  by_cases h1eq : A1 = B1
  · have hlt2 : 4 * A2 * B2 < (A2 + B2) ^ 2 := by
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne_both ⟨h1eq, h⟩)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt2 (by positivity))
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  · have hlt1 : 4 * A1 * B1 < (A1 + B1) ^ 2 := by
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1eq)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Ordering exclusion in Case B1.** For pairwise distinct positive reals
\(t_0, t_1, t_2, t_3\) with \(t_0 t_2 \neq t_1 t_3\), \(\Delta_4 > 0\) rules out all interlacing
orderings and \((P_1 S_0^2 - P_0 S_1^2)^2 \le 16 R \Delta_4\) rules out all nested orderings,
forcing \(\{t_0, t_2\}\) and \(\{t_1, t_3\}\) to be separated. -/
theorem c4_biquad_caseB1_separated_ordering {t₀ t₁ t₂ t₃ : ℝ}
    (ht0 : 0 < t₀) (ht1 : 0 < t₁) (ht2 : 0 < t₂) (ht3 : 0 < t₃)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h03 : t₀ ≠ t₃)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hP_ne : t₀ * t₂ ≠ t₁ * t₃)
    (hΔ₄ : 0 < (t₀ - t₁) * (t₀ - t₃) * (t₂ - t₁) * (t₂ - t₃))
    (hcos : (t₁ * t₃ * (t₀ + t₂) ^ 2 - t₀ * t₂ * (t₁ + t₃) ^ 2) ^ 2 ≤
      16 * (t₀ * t₂ * (t₁ * t₃)) * ((t₀ - t₁) * (t₀ - t₃) * (t₂ - t₁) * (t₂ - t₃))) :
    (t₀ < t₁ ∧ t₀ < t₃ ∧ t₂ < t₁ ∧ t₂ < t₃) ∨ (t₁ < t₀ ∧ t₁ < t₂ ∧ t₃ < t₀ ∧ t₃ < t₂) := by
  have hord : ∀ a b c d : ℝ, 0 < a → a < b → 0 < c → c < d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → a * b ≠ c * d →
      0 < (a - c) * (a - d) * (b - c) * (b - d) →
      (c * d * (a + b) ^ 2 - a * b * (c + d) ^ 2) ^ 2 ≤
        16 * (a * b * (c * d)) * ((a - c) * (a - d) * (b - c) * (b - d)) →
      b < c ∨ d < a := by
    intro a b c d ha hab hc hcd hac had hbc hbd hP hΔ hle
    by_contra hno; push Not at hno
    have hcb : c < b := lt_of_le_of_ne hno.1 hbc.symm
    have had' : a < d := lt_of_le_of_ne hno.2 had
    rcases lt_or_gt_of_ne hac with hac' | hca' <;> rcases lt_or_gt_of_ne hbd with hbd' | hdb'
    · have : (a - c) * (a - d) * (b - c) * (b - d) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (by linarith)) (by linarith)
      linarith
    · linarith [b1_nested_strict ha hac' hcd hdb' hP]
    · have hgt := b1_nested_strict hc hca' hab hbd' hP.symm
      rw [show 16 * (c * d * (a * b)) * ((c - a) * (c - b) * (d - a) * (d - b)) =
          16 * (a * b * (c * d)) * ((a - c) * (a - d) * (b - c) * (b - d)) by ring,
        show (a * b * (c + d) ^ 2 - c * d * (a + b) ^ 2) ^ 2 =
          (c * d * (a + b) ^ 2 - a * b * (c + d) ^ 2) ^ 2 by ring] at hgt
      linarith
    · have : (a - c) * (a - d) * (b - c) * (b - d) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)) (by linarith)
      linarith
  rcases lt_or_gt_of_ne h02 with h02' | h20' <;> rcases lt_or_gt_of_ne h13 with h13' | h31'
  · rcases hord t₀ t₂ t₁ t₃ ht0 h02' ht1 h13' h01 h03 h12.symm h23 hP_ne hΔ₄ hcos with h | h
    exacts [Or.inl ⟨by linarith, by linarith, h, by linarith⟩,
      Or.inr ⟨by linarith, by linarith, h, by linarith⟩]
  · rcases hord t₀ t₂ t₃ t₁ ht0 h02' ht3 h31' h03 h01 h23 h12.symm (by rwa [mul_comm t₃ t₁])
        (by convert hΔ₄ using 1; ring) (by convert hcos using 2 <;> ring) with h | h
    exacts [Or.inl ⟨by linarith, by linarith, by linarith, h⟩,
      Or.inr ⟨h, by linarith, by linarith, by linarith⟩]
  · rcases hord t₂ t₀ t₁ t₃ ht2 h20' ht1 h13' h12.symm h23 h01 h03 (by rwa [mul_comm t₂ t₀])
        (by convert hΔ₄ using 1; ring) (by convert hcos using 2 <;> ring) with h | h
    exacts [Or.inl ⟨h, by linarith, by linarith, by linarith⟩,
      Or.inr ⟨by linarith, by linarith, by linarith, h⟩]
  · rcases hord t₂ t₀ t₃ t₁ ht2 h20' ht3 h31' h23 h12.symm h03 h01
        (by rwa [mul_comm t₂ t₀, mul_comm t₃ t₁])
        (by convert hΔ₄ using 1; ring) (by convert hcos using 2 <;> ring) with h | h
    exacts [Or.inl ⟨by linarith, h, by linarith, by linarith⟩,
      Or.inr ⟨by linarith, h, by linarith, by linarith⟩]

end Kraus

end
