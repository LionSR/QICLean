/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticDiag

/-!
# Separated Case B1 and complete \(C_4\) closure for the \((8, 4)\) biquadratic branch

Completes the elementary algebraic closure of the \(C_4\) support case for the non-degenerate
(\(M(x, y) \not\equiv 0\)) \(4\text{B-}0\text{a}\) branch of the
\((8, 4), \dim_{\mathbb{C}} T = 4\) Gram-span obstruction:

1. **Cross-edge modulus identity (`Kraus.c4_biquad_caseB1_D_ratio`):** under Case B1 pinning
   \(R \Delta_4 |\beta|^2 = (P_1 - P_0)^2\), the off-diagonal \(D\)-coefficients satisfy
   \(t_2 t_3 Q_1(t_2) |D(t_1, t_0)|^2 = t_0 t_1 Q_1(t_0) |D(t_3, t_2)|^2\).
2. **Separated Case B1 closure (`Kraus.not_c4_biquad_caseB1_separated_ordered`):** for
   \(0 < t_{u_0} < t_{u_2} < t_{u_1} < t_{u_3}\), combining `Kraus.c4_biquad_caseB1_a_ratio`,
   `Kraus.c4_biquad_caseB1_diag_in_span`, and `Kraus.c4_biquad_caseB1_D_ratio` forces
   \(Q_1(t_{u_2}) d_0 = Q_1(t_{u_0}) d_2\), contradicting the vanishing of the divided
   difference \([t_{u_0}, t_{u_1}, t_{u_2}](t_i^2 + d_i)\).
3. **Full \(C_4\) closure (`Kraus.not_c4_biquadratic`):** combines Case B2, Case B1 pinning and
   ordering exclusion, and all separated vertex permutations to rule out \(C_4\) completely.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the separated Case B1 and complete
\(C_4\) closure for the non-degenerate \(4\text{B-}0\text{a}\) \((8, 4)\) Gram-span branch; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.c4_biquad_caseB1_D_ratio`
* `Kraus.not_c4_biquad_caseB1_separated_ordered`
* `Kraus.not_c4_biquadratic`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

private lemma cNormSq_eq_s (z : ℂ) : star z * z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]; ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]; ring

private lemma cNormSq_re_s (z : ℂ) : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
  rw [cNormSq_eq_s, Complex.ofReal_re]

private lemma cNormSq_nonneg_s (z : ℂ) : 0 ≤ (star z * z).re := by
  rw [cNormSq_re_s]; positivity

private lemma cNormSq_pos_s {z : ℂ} (hz : z ≠ 0) : 0 < (star z * z).re := by
  rw [cNormSq_re_s]; by_contra h; push Not at h
  exact hz (Complex.ext (by simp; nlinarith [sq_nonneg z.re, sq_nonneg z.im])
    (by simp; nlinarith [sq_nonneg z.re, sq_nonneg z.im]))

private lemma cNormSq_mul_s (z w : ℂ) :
    (star (z * w) * (z * w)).re = (star z * z).re * (star w * w).re := by
  rw [cNormSq_re_s, cNormSq_re_s, cNormSq_re_s]; simp only [Complex.mul_re, Complex.mul_im]; ring

private lemma cNormSq_ofReal_s (x : ℝ) : (star (x : ℂ) * (x : ℂ)).re = x ^ 2 := by
  rw [cNormSq_re_s]; simp [sq]

private lemma cNormSq_star_s (z : ℂ) : (star (star z) * star z).re = (star z * z).re := by
  rw [star_star, mul_comm]

private lemma fin4_sum_cyc_s {α : Type*} [AddCommMonoid α] {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (f : Fin 4 → α) :
    ∑ k : Fin 4, f k = f v₀ + f v₁ + f v₂ + f v₃ := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {v₀, v₁, v₂, v₃} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have : x.1 = v₀.1 ∨ x.1 = v₁.1 ∨ x.1 = v₂.1 ∨ x.1 = v₃.1 := by
      have := mt Fin.ext h01; have := mt Fin.ext h02; have := mt Fin.ext h03
      have := mt Fin.ext h12; have := mt Fin.ext h13; have := mt Fin.ext h23; omega
    rcases this with h | h | h | h
    exacts [Or.inl (Fin.ext h), Or.inr (Or.inl (Fin.ext h)), Or.inr (Or.inr (Or.inl (Fin.ext h))),
      Or.inr (Or.inr (Or.inr (Fin.ext h)))]
  rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  abel

/-- **Cross-edge modulus ratio identity in Case B1 on \(C_4\).** Whenever
\(R \Delta_4 b_2 = (P_1 - P_0)^2\), the quadratic modulus expression
\(D_{\mathrm{sq}}(t_i, t_j) = t_i^2 t_j^2 - 2 t_i t_j (\alpha_N t_j + R) r +
(\alpha_N t_j + R)^2 b_2\) satisfies
\(t_2 t_3 Q_1(t_2) D_{\mathrm{sq}}(t_1, t_0) = t_0 t_1 Q_1(t_0) D_{\mathrm{sq}}(t_3, t_2)\). -/
theorem c4_biquad_caseB1_D_ratio {t₀ t₁ t₂ t₃ b2 reb : ℝ}
    (hP10 : t₁ * t₃ - t₀ * t₂ ≠ 0)
    (hpin : (t₀ * t₂ * (t₁ * t₃)) * ((t₀ - t₁) * (t₀ - t₃) * (t₂ - t₁) * (t₂ - t₃)) * b2 =
      (t₁ * t₃ - t₀ * t₂) ^ 2) :
    let P₀ : ℝ := t₀ * t₂; let P₁ : ℝ := t₁ * t₃
    let R : ℝ := P₀ * P₁
    let αN : ℝ := R * ((t₀ + t₂) - (t₁ + t₃)) / (P₁ - P₀)
    let Q1 : ℝ → ℝ := fun x ↦ (x - t₁) * (x - t₃)
    let Dsq : ℝ → ℝ → ℝ := fun ti tj ↦
      ti ^ 2 * tj ^ 2 - 2 * ti * tj * (αN * tj + R) * reb + (αN * tj + R) ^ 2 * b2
    t₂ * t₃ * Q1 t₂ * Dsq t₁ t₀ = t₀ * t₁ * Q1 t₀ * Dsq t₃ t₂ := by
  intro P₀ P₁ R αN Q1 Dsq
  have hP10' : P₁ - P₀ ≠ 0 := hP10
  have hα0 : αN * t₀ + R = R * Q1 t₀ / (P₁ - P₀) := by
    simp only [αN, Q1, P₀, P₁, R]; field_simp [hP10]; ring
  have hα2 : αN * t₂ + R = R * Q1 t₂ / (P₁ - P₀) := by
    simp only [αN, Q1, P₀, P₁, R]; field_simp [hP10]; ring
  simp only [Dsq, hα0, hα2]
  field_simp [hP10']
  have hpin' : R * (Q1 t₀ * Q1 t₂) * b2 = (P₁ - P₀) ^ 2 := by
    convert hpin using 1; simp only [R, P₀, P₁, Q1]; ring
  have hR_eq : t₀ * t₂ * (t₁ * t₃) = R := rfl
  linear_combination (R * (t₂ * t₃ * Q1 t₀ - t₀ * t₁ * Q1 t₂)) * hpin' +
    ((t₀ * t₁ * Q1 t₂ - t₂ * t₃ * Q1 t₀) * (P₁ - P₀) ^ 2) * hR_eq

/-- **Separated Case B1 closure on \(C_4\).** No Case B1 \(C_4\) solution can satisfy the
separated eigenvalue ordering \(0 < t_{u_0} < t_{u_2} < t_{u_1} < t_{u_3}\). -/
theorem not_c4_biquad_caseB1_separated_ordered {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {u₀ u₁ u₂ u₃ : Fin 4}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hord : t u₀ < t u₂ ∧ t u₂ < t u₁ ∧ t u₁ < t u₃)
    {β β' γ γ' cL cN dL dN κ g₀ g₁ gL gN μ₀ μ₁ : ℂ} (hκ : κ ≠ 0)
    (hJ : star β' * β' + star γ' * β = 1 ∧ star β' * γ' + star γ' * γ = 0 ∧
      star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1)
    (hc22 : -β = κ * ((t u₁ : ℂ) * (t u₃ : ℂ) - (t u₀ : ℂ) * (t u₂ : ℂ)))
    (hc21 : dL = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) + (t u₃ : ℂ)) -
      (t u₁ : ℂ) * (t u₃ : ℂ) * ((t u₀ : ℂ) + (t u₂ : ℂ))))
    (hc12 : cN * β - cL * γ = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) + (t u₃ : ℂ)) -
      (t u₁ : ℂ) * (t u₃ : ℂ) * ((t u₀ : ℂ) + (t u₂ : ℂ))))
    (hc11 : (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) =
      κ * ((t u₁ : ℂ) * (t u₃ : ℂ) * ((t u₀ : ℂ) + (t u₂ : ℂ)) ^ 2 -
        (t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) + (t u₃ : ℂ)) ^ 2))
    (hc10 : γ' * dL - β' * dN = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) * (t u₃ : ℂ)) *
      (((t u₁ : ℂ) + (t u₃ : ℂ)) - ((t u₀ : ℂ) + (t u₂ : ℂ)))))
    (hc01 : cN = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) * (t u₃ : ℂ)) *
      (((t u₁ : ℂ) + (t u₃ : ℂ)) - ((t u₀ : ℂ) + (t u₂ : ℂ)))))
    (hc00 : -γ' = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) * (t u₃ : ℂ)) *
      ((t u₀ : ℂ) * (t u₂ : ℂ) - (t u₁ : ℂ) * (t u₃ : ℂ))))
    (hR1 : ∀ i j : Fin 4, i ≠ j →
      (β' - cL * (t j : ℂ)) * L i j + ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * N i j = 0)
    (hL_adj : ∀ i j : Fin 4,
      star (L j i) = (if i = j then μ₀ + μ₁ * (t i : ℂ) else 0) + β' * L i j + γ' * N i j)
    (hG22 : ∀ i j : Fin 4,
      (if i = j then (t i : ℂ) ^ 2 else 0) +
        ∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j =
      (if i = j then g₀ + g₁ * (t i : ℂ) else 0) + gL * L i j + gN * N i j)
    (hnonedge : (L u₀ u₂ = 0 ∧ N u₀ u₂ = 0) ∧ (L u₂ u₀ = 0 ∧ N u₂ u₀ = 0) ∧
      (L u₁ u₃ = 0 ∧ N u₁ u₃ = 0) ∧ (L u₃ u₁ = 0 ∧ N u₃ u₁ = 0))
    (he01 : L u₀ u₁ ≠ 0 ∨ N u₀ u₁ ≠ 0) (he10 : L u₁ u₀ ≠ 0 ∨ N u₁ u₀ ≠ 0)
    (he12 : L u₁ u₂ ≠ 0 ∨ N u₁ u₂ ≠ 0) (he21 : L u₂ u₁ ≠ 0 ∨ N u₂ u₁ ≠ 0)
    (he23 : L u₂ u₃ ≠ 0 ∨ N u₂ u₃ ≠ 0) (he32 : L u₃ u₂ ≠ 0 ∨ N u₃ u₂ ≠ 0)
    (he30 : L u₃ u₀ ≠ 0 ∨ N u₃ u₀ ≠ 0) (he03 : L u₀ u₃ ≠ 0 ∨ N u₀ u₃ ≠ 0)
    (hG33_02 : star (N u₁ u₀) * N u₁ u₂ + star (N u₃ u₀) * N u₃ u₂ = 0)
    (hG33_13 : star (N u₀ u₁) * N u₀ u₃ + star (N u₂ u₁) * N u₂ u₃ = 0) : False := by
  have hP_ne : t u₀ * t u₂ ≠ t u₁ * t u₃ := ne_of_lt
    (mul_lt_mul'' (lt_trans hord.1 hord.2.1) (lt_trans hord.2.1 hord.2.2)
      (ht_pos u₀).le (ht_pos u₂).le)
  have hG22_02 : star (L u₁ u₀) * (((t u₁)⁻¹ : ℝ) : ℂ) * L u₁ u₂ +
      star (L u₃ u₀) * (((t u₃)⁻¹ : ℝ) : ℂ) * L u₃ u₂ = 0 := by
    have h := hG22 u₀ u₂; rw [fin4_sum_cyc_s h01 h02 h03 h12 h13 h23] at h
    simp only [h02, ↓reduceIte, zero_add, hnonedge.1.1, hnonedge.1.2, hnonedge.2.1.1, mul_zero,
      star_zero, zero_mul, add_zero] at h; exact h
  have hG22_13 : star (L u₀ u₁) * (((t u₀)⁻¹ : ℝ) : ℂ) * L u₀ u₃ +
      star (L u₂ u₁) * (((t u₂)⁻¹ : ℝ) : ℂ) * L u₂ u₃ = 0 := by
    have h := hG22 u₁ u₃; rw [fin4_sum_cyc_s h01 h02 h03 h12 h13 h23] at h
    simp only [h13, ↓reduceIte, zero_add, hnonedge.2.2.1.1, hnonedge.2.2.1.2, hnonedge.2.2.2.1,
      mul_zero, star_zero, zero_mul, add_zero] at h; exact h
  obtain ⟨hβ_ne, hβ'_ne, _, _, hγ'_eq, hpin, hΔ₄_pos, hcos_eq, _⟩ :=
    c4_biquad_caseB1_pinned ht_pos ht_inj h01 h02 h03 h12 h13 h23 hP_ne hκ hJ
      hc22 hc21 hc12 hc11 hc10 hc01 hc00 hR1 he01 he10 he12 he03
      hG22_02 hG33_02 hG22_13 hG33_13
  obtain ⟨_, ha0, ha2⟩ := c4_biquad_caseB1_a_ratio ht_pos ht_inj h01 h02 h03 h12 h23 hP_ne
    hβ_ne hβ'_ne hJ.1 hJ.2.1 hγ'_eq hc22 hc21 hc12 hc01 hpin hΔ₄_pos hcos_eq
  let a : Fin 4 → ℂ := fun j ↦ β' - cL * (t j : ℂ)
  let Q1 : ℝ → ℝ := fun x ↦ (x - t u₁) * (x - t u₃)
  have hQ12_pos : 0 < Q1 (t u₂) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hγ'_ne : γ' ≠ 0 := by
    rw [hγ'_eq]; exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_pos (mul_pos (ht_pos u₀) (ht_pos u₂)) (mul_pos (ht_pos u₁) (ht_pos u₃))).ne') hβ_ne)
  obtain ⟨c₀, c₁, hdiag⟩ := c4_biquad_caseB1_diag_in_span ht_pos ht_inj h01 h02 h03 h12 h13 h23
    hγ'_ne ha0 ha2 hR1 hL_adj hG22
    ⟨hnonedge.1.1, hnonedge.2.1.1, hnonedge.2.2.1.1, hnonedge.2.2.2.1⟩
    he01 he10 he12 he21 he23 he32 he30 he03
  let d : Fin 4 → ℝ := fun i ↦
    ∑ k : Fin 4, (if k = i then 0 else (t k)⁻¹ * (star (L k i) * L k i).re)
  have hd_nonneg : ∀ i : Fin 4, 0 ≤ d i := fun i ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs; · exact le_refl 0
    · exact mul_nonneg (inv_nonneg.mpr (ht_pos k).le) (cNormSq_nonneg_s _)
  have hd0_eq : d u₀ = (t u₁)⁻¹ * (star (L u₁ u₀) * L u₁ u₀).re +
      (t u₃)⁻¹ * (star (L u₃ u₀) * L u₃ u₀).re := by
    simp only [d]; rw [fin4_sum_cyc_s h01 h02 h03 h12 h13 h23]
    simp [h01.symm, h02.symm, h03.symm, hnonedge.2.1.1]
  have hd2_eq : d u₂ = (t u₁)⁻¹ * (star (L u₁ u₂) * L u₁ u₂).re +
      (t u₃)⁻¹ * (star (L u₃ u₂) * L u₃ u₂).re := by
    simp only [d]; rw [fin4_sum_cyc_s h01 h02 h03 h12 h13 h23]
    simp [h02, h12, h23.symm, hnonedge.1.1]
  have hQ1_d : Q1 (t u₂) * d u₀ = Q1 (t u₀) * d u₂ := by
    let D : Fin 4 → Fin 4 → ℂ := fun i j ↦ (t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ'
    let num : Fin 4 → ℂ := fun i ↦ β' * (t i : ℂ) - β' * cN + cL * γ'
    have hL_adj_off : ∀ i j : Fin 4, i ≠ j → star (L j i) = β' * L i j + γ' * N i j :=
      fun i j hij ↦ by simpa [hij] using hL_adj i j
    have hnum1 : num u₁ ≠ 0 :=
      c4_biquad_num_ne_zero ht_pos ht_inj h02 h01.symm h12 ha0 ha2 hR1 hL_adj_off he01 he21
    have hnum3 : num u₃ ≠ 0 :=
      c4_biquad_num_ne_zero ht_pos ht_inj h02 h03.symm h23.symm ha0 ha2 hR1 hL_adj_off he03 he23
    have hN_ne : ∀ i j : Fin 4, i ≠ j → a j ≠ 0 → (L i j ≠ 0 ∨ N i j ≠ 0) → N i j ≠ 0 :=
      fun i j hij haj he h0 ↦ by
        have h := hR1 i j hij; rw [h0, mul_zero, add_zero] at h
        exact he.resolve_right (not_not.mpr h0) ((mul_eq_zero.mp h).resolve_left haj)
    have hN10 := hN_ne u₁ u₀ h01.symm ha0 he10; have hN12 := hN_ne u₁ u₂ h12 ha2 he12
    have hN30 := hN_ne u₃ u₀ h03.symm ha0 he30; have hN32 := hN_ne u₃ u₂ h23.symm ha2 he32
    have hL_sq : ∀ i j : Fin 4, i ≠ j →
        (star (a j) * a j).re * (star (L i j) * L i j).re =
          (star (D i j) * D i j).re * (star (N i j) * N i j).re := fun i j hij ↦ by
      have h : a j * L i j = -(D i j * N i j) := by linear_combination hR1 i j hij
      have h2 := congrArg (fun z : ℂ ↦ (star z * z).re) h
      rwa [cNormSq_mul_s, star_neg, neg_mul_neg, cNormSq_mul_s] at h2
    have hrev_sq : ∀ i j : Fin 4, i ≠ j →
        (star (a j) * a j).re * (star (L j i) * L j i).re =
          t j ^ 2 * (star (num i) * num i).re * (star (N i j) * N i j).re := fun i j hij ↦ by
      have h : a j * star (L j i) = -((t j : ℂ) * num i * N i j) := by
        have h1 := hR1 i j hij; have h2 := hL_adj_off i j hij
        have hid : γ' * a j - β' * D i j = -((t j : ℂ) * num i) := by simp only [a, D, num]; ring
        linear_combination a j * h2 + β' * h1 + N i j * hid
      have h2 := congrArg (fun z : ℂ ↦ (star z * z).re) h
      rwa [cNormSq_mul_s, cNormSq_star_s, star_neg, neg_mul_neg, cNormSq_mul_s, cNormSq_mul_s,
        cNormSq_ofReal_s] at h2
    have hG33_sq : (star (N u₁ u₀) * N u₁ u₀).re * (star (N u₁ u₂) * N u₁ u₂).re =
        (star (N u₃ u₀) * N u₃ u₀).re * (star (N u₃ u₂) * N u₃ u₂).re := by
      have h := congrArg (fun z : ℂ ↦ (star z * z).re)
        (show star (N u₁ u₀) * N u₁ u₂ = -(star (N u₃ u₀) * N u₃ u₂) by linear_combination hG33_02)
      rwa [cNormSq_mul_s, cNormSq_star_s, star_neg, neg_mul_neg, cNormSq_mul_s, cNormSq_star_s] at h
    have hG22_sq : t u₀ ^ 2 * (star (a u₂) * a u₂).re ^ 2 *
          ((star (N u₁ u₀) * N u₁ u₀).re * (star (N u₃ u₀) * N u₃ u₀).re) =
        t u₂ ^ 2 * (star (a u₀) * a u₀).re ^ 2 *
          ((star (N u₁ u₂) * N u₁ u₂).re * (star (N u₃ u₂) * N u₃ u₂).re) := by
      have h := congrArg (fun z : ℂ ↦ (star z * z).re)
        (show (t u₂ : ℂ) * (star (L u₀ u₁) * L u₀ u₃) =
            -((t u₀ : ℂ) * (star (L u₂ u₁) * L u₂ u₃)) by
          have ht0 : (t u₀ : ℂ) * (((t u₀)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ht_pos u₀).ne', Complex.ofReal_one]
          have ht2 : (t u₂ : ℂ) * (((t u₂)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ht_pos u₂).ne', Complex.ofReal_one]
          linear_combination (t u₀ : ℂ) * (t u₂ : ℂ) * hG22_13 -
            (t u₂ : ℂ) * star (L u₀ u₁) * L u₀ u₃ * ht0 -
            (t u₀ : ℂ) * star (L u₂ u₁) * L u₂ u₃ * ht2)
      rw [cNormSq_mul_s, cNormSq_ofReal_s, cNormSq_mul_s, cNormSq_star_s, star_neg, neg_mul_neg,
        cNormSq_mul_s, cNormSq_ofReal_s, cNormSq_mul_s, cNormSq_star_s] at h
      have h10 := hrev_sq u₁ u₀ h01.symm; have h30 := hrev_sq u₃ u₀ h03.symm
      have h12' := hrev_sq u₁ u₂ h12; have h32 := hrev_sq u₃ u₂ h23.symm
      have hmul : (star (a u₀) * a u₀).re ^ 2 * (star (a u₂) * a u₂).re ^ 2 *
            (t u₂ ^ 2 * ((star (L u₀ u₁) * L u₀ u₁).re * (star (L u₀ u₃) * L u₀ u₃).re) -
              t u₀ ^ 2 * ((star (L u₂ u₁) * L u₂ u₁).re * (star (L u₂ u₃) * L u₂ u₃).re)) = 0 := by
        rw [h, sub_self, mul_zero]
      have hsub : (t u₀ ^ 2 * t u₂ ^ 2 *
          ((star (num u₁) * num u₁).re * (star (num u₃) * num u₃).re)) *
          (t u₀ ^ 2 * (star (a u₂) * a u₂).re ^ 2 *
            ((star (N u₁ u₀) * N u₁ u₀).re * (star (N u₃ u₀) * N u₃ u₀).re) -
          t u₂ ^ 2 * (star (a u₀) * a u₀).re ^ 2 *
            ((star (N u₁ u₂) * N u₁ u₂).re * (star (N u₃ u₂) * N u₃ u₂).re)) = 0 := by
        linear_combination hmul -
          t u₂ ^ 2 * (star (a u₂) * a u₂).re ^ 2 *
            ((star (a u₀) * a u₀).re * (star (L u₀ u₃) * L u₀ u₃).re) * h10 -
          t u₂ ^ 2 * (star (a u₂) * a u₂).re ^ 2 *
            (t u₀ ^ 2 * (star (num u₁) * num u₁).re * (star (N u₁ u₀) * N u₁ u₀).re) * h30 +
          t u₀ ^ 2 * (star (a u₀) * a u₀).re ^ 2 *
            ((star (a u₂) * a u₂).re * (star (L u₂ u₃) * L u₂ u₃).re) * h12' +
          t u₀ ^ 2 * (star (a u₀) * a u₀).re ^ 2 *
            (t u₂ ^ 2 * (star (num u₁) * num u₁).re * (star (N u₁ u₂) * N u₁ u₂).re) * h32
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero
        (mul_ne_zero (sq_pos_of_ne_zero (ht_pos u₀).ne').ne'
          (sq_pos_of_ne_zero (ht_pos u₂).ne').ne')
        (mul_pos (cNormSq_pos_s hnum1) (cNormSq_pos_s hnum3)).ne'))
    have hsq_eq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 = y ^ 2 → x = y := fun x y hx hy h ↦ by
      rcases mul_eq_zero.mp (by linear_combination h : (x - y) * (x + y) = 0) with h1 | h1 <;>
        linarith
    have hN_swap1 : t u₀ * (star (a u₂) * a u₂).re * (star (N u₁ u₀) * N u₁ u₀).re =
        t u₂ * (star (a u₀) * a u₀).re * (star (N u₃ u₂) * N u₃ u₂).re := by
      refine hsq_eq _ _
        (mul_nonneg (mul_nonneg (ht_pos u₀).le (cNormSq_nonneg_s _)) (cNormSq_nonneg_s _))
        (mul_nonneg (mul_nonneg (ht_pos u₂).le (cNormSq_nonneg_s _)) (cNormSq_nonneg_s _)) ?_
      have hpos : 0 < (star (N u₃ u₀) * N u₃ u₀).re * (star (N u₁ u₂) * N u₁ u₂).re :=
        mul_pos (cNormSq_pos_s hN30) (cNormSq_pos_s hN12)
      exact mul_right_cancel₀ hpos.ne' (by
        linear_combination (star (N u₁ u₀) * N u₁ u₀).re * (star (N u₁ u₂) * N u₁ u₂).re * hG22_sq +
          t u₂ ^ 2 * (star (a u₀) * a u₀).re ^ 2 *
            (star (N u₃ u₂) * N u₃ u₂).re * (star (N u₁ u₂) * N u₁ u₂).re * hG33_sq)
    have hN_swap3 : t u₀ * (star (a u₂) * a u₂).re * (star (N u₃ u₀) * N u₃ u₀).re =
        t u₂ * (star (a u₀) * a u₀).re * (star (N u₁ u₂) * N u₁ u₂).re := by
      refine hsq_eq _ _
        (mul_nonneg (mul_nonneg (ht_pos u₀).le (cNormSq_nonneg_s _)) (cNormSq_nonneg_s _))
        (mul_nonneg (mul_nonneg (ht_pos u₂).le (cNormSq_nonneg_s _)) (cNormSq_nonneg_s _)) ?_
      have hpos : 0 < (star (N u₁ u₀) * N u₁ u₀).re * (star (N u₃ u₂) * N u₃ u₂).re :=
        mul_pos (cNormSq_pos_s hN10) (cNormSq_pos_s hN32)
      exact mul_right_cancel₀ hpos.ne' (by
        linear_combination (star (N u₃ u₀) * N u₃ u₀).re * (star (N u₃ u₂) * N u₃ u₂).re * hG22_sq -
          t u₂ ^ 2 * (star (a u₀) * a u₀).re ^ 2 *
            (star (N u₁ u₂) * N u₁ u₂).re * (star (N u₃ u₂) * N u₃ u₂).re * hG33_sq)
    let R : ℝ := t u₀ * t u₂ * (t u₁ * t u₃)
    let αN : ℝ := R * ((t u₀ + t u₂) - (t u₁ + t u₃)) / (t u₁ * t u₃ - t u₀ * t u₂)
    have hP10_ne : t u₁ * t u₃ - t u₀ * t u₂ ≠ 0 := sub_ne_zero.mpr hP_ne.symm
    have hD_sq : ∀ i j : Fin 4, (star (D i j) * D i j).re =
        t i ^ 2 * t j ^ 2 - 2 * t i * t j * (αN * t j + R) * β.re +
          (αN * t j + R) ^ 2 * (star β * β).re := fun i j ↦ by
      have hcN_eq : cN = (αN : ℂ) * β := by
        have hκP : β = -(κ * ((t u₁ * t u₃ - t u₀ * t u₂ : ℝ) : ℂ)) := by
          push_cast; linear_combination -hc22
        have hcN' : cN = κ * ((R * ((t u₁ + t u₃) - (t u₀ + t u₂)) : ℝ) : ℂ) := by
          simp only [R]; push_cast; linear_combination hc01
        have hαN : (αN : ℂ) * ((t u₁ * t u₃ - t u₀ * t u₂ : ℝ) : ℂ) =
            -((R * ((t u₁ + t u₃) - (t u₀ + t u₂)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]; congr 1
          simp only [αN]; field_simp [hP10_ne]; ring
        rw [hκP, hcN']; linear_combination κ * hαN
      have hD_eq : D i j = ((t i * t j : ℝ) : ℂ) - ((αN * t j + R : ℝ) : ℂ) * β := by
        simp only [D, hcN_eq, hγ'_eq, R]; push_cast; ring
      rw [hD_eq, cNormSq_re_s, cNormSq_re_s]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hDr1 : t u₂ * t u₃ * Q1 (t u₂) * (star (D u₁ u₀) * D u₁ u₀).re =
        t u₀ * t u₁ * Q1 (t u₀) * (star (D u₃ u₂) * D u₃ u₂).re := by
      rw [hD_sq u₁ u₀, hD_sq u₃ u₂]
      exact c4_biquad_caseB1_D_ratio hP10_ne hpin
    have hDr3 : t u₂ * t u₁ * Q1 (t u₂) * (star (D u₃ u₀) * D u₃ u₀).re =
        t u₀ * t u₃ * Q1 (t u₀) * (star (D u₁ u₂) * D u₁ u₂).re := by
      rw [hD_sq u₃ u₀, hD_sq u₁ u₂]
      have h := c4_biquad_caseB1_D_ratio (t₀ := t u₀) (t₁ := t u₃) (t₂ := t u₂) (t₃ := t u₁)
        (b2 := (star β * β).re) (reb := β.re) (by rwa [mul_comm (t u₃) (t u₁)])
        (by convert hpin using 2 <;> ring)
      convert h using 3 <;> simp only [Q1, R, αN] <;> ring
    have hfin : t u₀ * t u₁ * t u₃ * (star (a u₀) * a u₀).re * (star (a u₂) * a u₂).re *
        (Q1 (t u₂) * d u₀ - Q1 (t u₀) * d u₂) = 0 := by
      rw [hd0_eq, hd2_eq]
      have ht1 : t u₁ * (t u₁)⁻¹ = 1 := mul_inv_cancel₀ (ht_pos u₁).ne'
      have ht3 : t u₃ * (t u₃)⁻¹ = 1 := mul_inv_cancel₀ (ht_pos u₃).ne'
      have hL10 := hL_sq u₁ u₀ h01.symm; have hL30 := hL_sq u₃ u₀ h03.symm
      have hL12 := hL_sq u₁ u₂ h12; have hL32 := hL_sq u₃ u₂ h23.symm
      linear_combination
        t u₀ * t u₃ * (star (a u₀) * a u₀).re * (star (a u₂) * a u₂).re * Q1 (t u₂) *
          (star (L u₁ u₀) * L u₁ u₀).re * ht1 +
        t u₀ * t u₁ * (star (a u₀) * a u₀).re * (star (a u₂) * a u₂).re * Q1 (t u₂) *
          (star (L u₃ u₀) * L u₃ u₀).re * ht3 -
        t u₀ * t u₃ * (star (a u₀) * a u₀).re * (star (a u₂) * a u₂).re * Q1 (t u₀) *
          (star (L u₁ u₂) * L u₁ u₂).re * ht1 -
        t u₀ * t u₁ * (star (a u₀) * a u₀).re * (star (a u₂) * a u₂).re * Q1 (t u₀) *
          (star (L u₃ u₂) * L u₃ u₂).re * ht3 +
        t u₀ * t u₃ * (star (a u₂) * a u₂).re * Q1 (t u₂) * hL10 +
        t u₀ * t u₁ * (star (a u₂) * a u₂).re * Q1 (t u₂) * hL30 -
        t u₀ * t u₃ * (star (a u₀) * a u₀).re * Q1 (t u₀) * hL12 -
        t u₀ * t u₁ * (star (a u₀) * a u₀).re * Q1 (t u₀) * hL32 +
        t u₃ * Q1 (t u₂) * (star (D u₁ u₀) * D u₁ u₀).re * hN_swap1 +
        t u₁ * Q1 (t u₂) * (star (D u₃ u₀) * D u₃ u₀).re * hN_swap3 +
        (star (a u₀) * a u₀).re * (star (N u₃ u₂) * N u₃ u₂).re * hDr1 +
        (star (a u₀) * a u₀).re * (star (N u₁ u₂) * N u₁ u₂).re * hDr3
    have hcoeff_pos : 0 < t u₀ * t u₁ * t u₃ * (star (a u₀) * a u₀).re * (star (a u₂) * a u₂).re :=
      mul_pos (mul_pos (mul_pos (mul_pos (ht_pos u₀) (ht_pos u₁)) (ht_pos u₃)) (cNormSq_pos_s ha0))
        (cNormSq_pos_s ha2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left hcoeff_pos.ne')
  have hdd0 : Q1 (t u₂) * ((t u₁ - t u₂) * (t u₀ ^ 2 + d u₀) + (t u₂ - t u₀) * (t u₁ ^ 2 + d u₁) -
      (t u₁ - t u₀) * (t u₂ ^ 2 + d u₂)) = 0 := by
    rw [hdiag u₀, hdiag u₁, hdiag u₂]; ring
  have hdd_pos : 0 < (t u₁ - t u₀) * (t u₁ - t u₂) * (t u₂ - t u₀) * (Q1 (t u₂) + d u₂) +
      Q1 (t u₂) * (t u₂ - t u₀) * d u₁ :=
    add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
        (add_pos_of_pos_of_nonneg hQ12_pos (hd_nonneg u₂)))
      (mul_nonneg (mul_nonneg hQ12_pos.le (by linarith)) (hd_nonneg u₁))
  have hdd_eq : Q1 (t u₂) * ((t u₁ - t u₂) * (t u₀ ^ 2 + d u₀) +
        (t u₂ - t u₀) * (t u₁ ^ 2 + d u₁) - (t u₁ - t u₀) * (t u₂ ^ 2 + d u₂)) =
      (t u₁ - t u₀) * (t u₁ - t u₂) * (t u₂ - t u₀) * (Q1 (t u₂) + d u₂) +
        Q1 (t u₂) * (t u₂ - t u₀) * d u₁ := by
    linear_combination (t u₁ - t u₂) * hQ1_d +
      d u₂ * (by simp only [Q1]; ring :
        (t u₁ - t u₂) * Q1 (t u₀) - (t u₁ - t u₀) * Q1 (t u₂) =
          (t u₁ - t u₀) * (t u₁ - t u₂) * (t u₂ - t u₀))
  linarith

/-- **Complete \(C_4\) closure for the non-degenerate \(4\text{B-}0\text{a}\) biquadratic.**
Combines Case B2, Case B1 pinning and ordering exclusion, and the separated-ordering closure
across all vertex permutations of \(C_4\). -/
theorem not_c4_biquadratic {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {β β' γ γ' cL cN dL dN κ g₀ g₁ gL gN μ₀ μ₁ : ℂ} (hκ : κ ≠ 0)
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
    (hL_adj : ∀ i j : Fin 4,
      star (L j i) = (if i = j then μ₀ + μ₁ * (t i : ℂ) else 0) + β' * L i j + γ' * N i j)
    (hG22 : ∀ i j : Fin 4,
      (if i = j then (t i : ℂ) ^ 2 else 0) +
        ∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j =
      (if i = j then g₀ + g₁ * (t i : ℂ) else 0) + gL * L i j + gN * N i j)
    (hnonedge : (L v₀ v₂ = 0 ∧ N v₀ v₂ = 0) ∧ (L v₂ v₀ = 0 ∧ N v₂ v₀ = 0) ∧
      (L v₁ v₃ = 0 ∧ N v₁ v₃ = 0) ∧ (L v₃ v₁ = 0 ∧ N v₃ v₁ = 0))
    (he01 : L v₀ v₁ ≠ 0 ∨ N v₀ v₁ ≠ 0) (he10 : L v₁ v₀ ≠ 0 ∨ N v₁ v₀ ≠ 0)
    (he12 : L v₁ v₂ ≠ 0 ∨ N v₁ v₂ ≠ 0) (he21 : L v₂ v₁ ≠ 0 ∨ N v₂ v₁ ≠ 0)
    (he23 : L v₂ v₃ ≠ 0 ∨ N v₂ v₃ ≠ 0) (he32 : L v₃ v₂ ≠ 0 ∨ N v₃ v₂ ≠ 0)
    (he30 : L v₃ v₀ ≠ 0 ∨ N v₃ v₀ ≠ 0) (he03 : L v₀ v₃ ≠ 0 ∨ N v₀ v₃ ≠ 0)
    (hG33_02 : star (N v₁ v₀) * N v₁ v₂ + star (N v₃ v₀) * N v₃ v₂ = 0)
    (hG33_13 : star (N v₀ v₁) * N v₀ v₃ + star (N v₂ v₁) * N v₂ v₃ = 0) : False := by
  have hG22_02 : star (L v₁ v₀) * (((t v₁)⁻¹ : ℝ) : ℂ) * L v₁ v₂ +
      star (L v₃ v₀) * (((t v₃)⁻¹ : ℝ) : ℂ) * L v₃ v₂ = 0 := by
    have h := hG22 v₀ v₂; rw [fin4_sum_cyc_s h01 h02 h03 h12 h13 h23] at h
    simp only [h02, ↓reduceIte, zero_add, hnonedge.1.1, hnonedge.1.2, hnonedge.2.1.1, mul_zero,
      star_zero, zero_mul, add_zero] at h; exact h
  have hG22_13 : star (L v₀ v₁) * (((t v₀)⁻¹ : ℝ) : ℂ) * L v₀ v₃ +
      star (L v₂ v₁) * (((t v₂)⁻¹ : ℝ) : ℂ) * L v₂ v₃ = 0 := by
    have h := hG22 v₁ v₃; rw [fin4_sum_cyc_s h01 h02 h03 h12 h13 h23] at h
    simp only [h13, ↓reduceIte, zero_add, hnonedge.2.2.1.1, hnonedge.2.2.1.2, hnonedge.2.2.2.1,
      mul_zero, star_zero, zero_mul, add_zero] at h; exact h
  by_cases hP_eq : t v₀ * t v₂ = t v₁ * t v₃
  · exact not_c4_biquad_caseB2 ht_pos ht_inj h01 h02 h03 h12 h13 h23 hP_eq hJ hdL
      hc22 hc21 hc12 hc11 hc10 hc01 hc00 hR1 he10 he12 hG22_02 hG33_02
  · obtain ⟨_, _, _, _, _, _, hΔ₄, _, hcos⟩ := c4_biquad_caseB1_pinned ht_pos ht_inj
      h01 h02 h03 h12 h13 h23 hP_eq hκ hJ hc22 hc21 hc12 hc11 hc10 hc01 hc00 hR1
      he01 he10 he12 he03 hG22_02 hG33_02 hG22_13 hG33_13
    have hsep := c4_biquad_caseB1_separated_ordering (ht_pos v₀) (ht_pos v₁) (ht_pos v₂) (ht_pos v₃)
      (fun h ↦ h01 (ht_inj h)) (fun h ↦ h02 (ht_inj h)) (fun h ↦ h03 (ht_inj h))
      (fun h ↦ h12 (ht_inj h)) (fun h ↦ h13 (ht_inj h)) (fun h ↦ h23 (ht_inj h))
      hP_eq hΔ₄ hcos
    have hkill_four : ∀ a₀ a₁ a₂ a₃ : Fin 4, ∀ κ' : ℂ, κ' ≠ 0 →
        a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
        t a₀ < t a₁ → t a₀ < t a₃ → t a₂ < t a₁ → t a₂ < t a₃ →
        ((t a₀ : ℂ) * (t a₂ : ℂ) = (t v₀ : ℂ) * (t v₂ : ℂ) ∧
          (t a₀ : ℂ) + (t a₂ : ℂ) = (t v₀ : ℂ) + (t v₂ : ℂ) ∧
          (t a₁ : ℂ) * (t a₃ : ℂ) = (t v₁ : ℂ) * (t v₃ : ℂ) ∧
          (t a₁ : ℂ) + (t a₃ : ℂ) = (t v₁ : ℂ) + (t v₃ : ℂ) ∧ κ' = κ ∨
         (t a₀ : ℂ) * (t a₂ : ℂ) = (t v₁ : ℂ) * (t v₃ : ℂ) ∧
          (t a₀ : ℂ) + (t a₂ : ℂ) = (t v₁ : ℂ) + (t v₃ : ℂ) ∧
          (t a₁ : ℂ) * (t a₃ : ℂ) = (t v₀ : ℂ) * (t v₂ : ℂ) ∧
          (t a₁ : ℂ) + (t a₃ : ℂ) = (t v₀ : ℂ) + (t v₂ : ℂ) ∧ κ' = -κ) →
        ((L a₀ a₂ = 0 ∧ N a₀ a₂ = 0) ∧ (L a₂ a₀ = 0 ∧ N a₂ a₀ = 0) ∧
          (L a₁ a₃ = 0 ∧ N a₁ a₃ = 0) ∧ (L a₃ a₁ = 0 ∧ N a₃ a₁ = 0)) →
        (L a₀ a₁ ≠ 0 ∨ N a₀ a₁ ≠ 0) → (L a₁ a₀ ≠ 0 ∨ N a₁ a₀ ≠ 0) →
        (L a₁ a₂ ≠ 0 ∨ N a₁ a₂ ≠ 0) → (L a₂ a₁ ≠ 0 ∨ N a₂ a₁ ≠ 0) →
        (L a₂ a₃ ≠ 0 ∨ N a₂ a₃ ≠ 0) → (L a₃ a₂ ≠ 0 ∨ N a₃ a₂ ≠ 0) →
        (L a₃ a₀ ≠ 0 ∨ N a₃ a₀ ≠ 0) → (L a₀ a₃ ≠ 0 ∨ N a₀ a₃ ≠ 0) →
        star (N a₁ a₀) * N a₁ a₂ + star (N a₃ a₀) * N a₃ a₂ = 0 →
        star (N a₀ a₁) * N a₀ a₃ + star (N a₂ a₁) * N a₂ a₃ = 0 → False := by
      intro a₀ a₁ a₂ a₃ κ' hκ' ha01 ha02 ha03 ha12 ha13 ha23 hlt01 hlt03 hlt21 hlt23 hC
        hne ea01 ea10 ea12 ea21 ea23 ea32 ea30 ea03 h33a h33b
      have hrun : ∀ u₀ u₁ u₂ u₃ : Fin 4, u₀ ≠ u₁ → u₀ ≠ u₂ → u₀ ≠ u₃ → u₁ ≠ u₂ → u₁ ≠ u₃ →
          u₂ ≠ u₃ → t u₀ < t u₂ → t u₂ < t u₁ → t u₁ < t u₃ →
          (t u₀ : ℂ) * (t u₂ : ℂ) = (t a₀ : ℂ) * (t a₂ : ℂ) →
          (t u₀ : ℂ) + (t u₂ : ℂ) = (t a₀ : ℂ) + (t a₂ : ℂ) →
          (t u₁ : ℂ) * (t u₃ : ℂ) = (t a₁ : ℂ) * (t a₃ : ℂ) →
          (t u₁ : ℂ) + (t u₃ : ℂ) = (t a₁ : ℂ) + (t a₃ : ℂ) →
          ((L u₀ u₂ = 0 ∧ N u₀ u₂ = 0) ∧ (L u₂ u₀ = 0 ∧ N u₂ u₀ = 0) ∧
            (L u₁ u₃ = 0 ∧ N u₁ u₃ = 0) ∧ (L u₃ u₁ = 0 ∧ N u₃ u₁ = 0)) →
          (L u₀ u₁ ≠ 0 ∨ N u₀ u₁ ≠ 0) → (L u₁ u₀ ≠ 0 ∨ N u₁ u₀ ≠ 0) →
          (L u₁ u₂ ≠ 0 ∨ N u₁ u₂ ≠ 0) → (L u₂ u₁ ≠ 0 ∨ N u₂ u₁ ≠ 0) →
          (L u₂ u₃ ≠ 0 ∨ N u₂ u₃ ≠ 0) → (L u₃ u₂ ≠ 0 ∨ N u₃ u₂ ≠ 0) →
          (L u₃ u₀ ≠ 0 ∨ N u₃ u₀ ≠ 0) → (L u₀ u₃ ≠ 0 ∨ N u₀ u₃ ≠ 0) →
          star (N u₁ u₀) * N u₁ u₂ + star (N u₃ u₀) * N u₃ u₂ = 0 →
          star (N u₀ u₁) * N u₀ u₃ + star (N u₂ u₁) * N u₂ u₃ = 0 → False := by
        intro u₀ u₁ u₂ u₃ hu01 hu02 hu03 hu12 hu13 hu23 hlt02 hlt21' hlt13
          hp0 hs0 hp1 hs1 hneu eu01 eu10 eu12 eu21 eu23 eu32 eu30 eu03 hu33a hu33b
        refine not_c4_biquad_caseB1_separated_ordered (dL := dL) (dN := dN) ht_pos ht_inj
          hu01 hu02 hu03 hu12 hu13 hu23 ⟨hlt02, hlt21', hlt13⟩ hκ' hJ
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ hR1 hL_adj hG22 hneu
          eu01 eu10 eu12 eu21 eu23 eu32 eu30 eu03 hu33a hu33b
        · rw [hp0, hp1]; rcases hC with ⟨e1, _, e3, _, e5⟩ | ⟨e1, _, e3, _, e5⟩ <;>
            (rw [e1, e3, e5]; linear_combination hc22)
        · rw [hp0, hs0, hp1, hs1]; rcases hC with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩ <;>
            (rw [e1, e2, e3, e4, e5]; linear_combination hc21)
        · rw [hp0, hs0, hp1, hs1]; rcases hC with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩ <;>
            (rw [e1, e2, e3, e4, e5]; linear_combination hc12)
        · rw [hp0, hs0, hp1, hs1]; rcases hC with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩ <;>
            (rw [e1, e2, e3, e4, e5]; linear_combination hc11)
        · rw [hp0, hs0, hp1, hs1]; rcases hC with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩ <;>
            (rw [e1, e2, e3, e4, e5]; linear_combination hc10)
        · rw [hp0, hs0, hp1, hs1]; rcases hC with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩ <;>
            (rw [e1, e2, e3, e4, e5]; linear_combination hc01)
        · rw [hp0, hp1]; rcases hC with ⟨e1, _, e3, _, e5⟩ | ⟨e1, _, e3, _, e5⟩ <;>
            (rw [e1, e3, e5]; linear_combination hc00)
      have hG33_flip : ∀ x y z w : Fin 4,
          star (N y x) * N y z + star (N w x) * N w z = 0 →
          star (N y z) * N y x + star (N w z) * N w x = 0 := fun x y z w h ↦ by
        have h' := congrArg star h; simp only [star_add, star_mul, star_star, star_zero] at h'
        linear_combination h'
      rcases lt_or_gt_of_ne (fun h ↦ ha02 (ht_inj h)) with h02' | h20' <;>
        rcases lt_or_gt_of_ne (fun h ↦ ha13 (ht_inj h)) with h13' | h31'
      · exact hrun a₀ a₁ a₂ a₃ ha01 ha02 ha03 ha12 ha13 ha23 h02' hlt21 h13' rfl rfl rfl rfl
          hne ea01 ea10 ea12 ea21 ea23 ea32 ea30 ea03 h33a h33b
      · exact hrun a₀ a₃ a₂ a₁ ha03 ha02 ha01 ha23.symm ha13.symm ha12.symm h02' hlt23 h31'
          rfl rfl (by ring) (by ring) ⟨hne.1, hne.2.1, hne.2.2.2, hne.2.2.1⟩
          ea03 ea30 ea32 ea23 ea21 ea12 ea10 ea01
          (by linear_combination h33a) (hG33_flip _ _ _ _ h33b)
      · exact hrun a₂ a₁ a₀ a₃ ha12.symm ha02.symm ha23 ha01.symm ha13 ha03 h20' hlt01 h13'
          (by ring) (by ring) rfl rfl ⟨hne.2.1, hne.1, hne.2.2.1, hne.2.2.2⟩
          ea21 ea12 ea10 ea01 ea03 ea30 ea32 ea23
          (hG33_flip _ _ _ _ h33a) (by linear_combination h33b)
      · exact hrun a₂ a₃ a₀ a₁ ha23 ha02.symm ha12.symm ha03.symm ha13.symm ha01 h20' hlt03 h31'
          (by ring) (by ring) (by ring) (by ring) ⟨hne.2.1, hne.1, hne.2.2.2, hne.2.2.1⟩
          ea23 ea32 ea30 ea03 ea01 ea10 ea12 ea21
          (by linear_combination hG33_flip _ _ _ _ h33a)
          (by linear_combination hG33_flip _ _ _ _ h33b)
    rcases hsep with ⟨h01', h03', h21', h23'⟩ | ⟨h10', h12', h30', h32'⟩
    · exact hkill_four v₀ v₁ v₂ v₃ κ hκ h01 h02 h03 h12 h13 h23 h01' h03' h21' h23'
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hnonedge he01 he10 he12 he21 he23 he32 he30 he03
        hG33_02 hG33_13
    · exact hkill_four v₁ v₀ v₃ v₂ (-κ) (neg_ne_zero.mpr hκ) h01.symm h13 h12 h03 h02 h23.symm
        h10' h12' h30' h32' (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
        ⟨hnonedge.2.2.1, hnonedge.2.2.2, hnonedge.1, hnonedge.2.1⟩
        he10 he01 he03 he30 he32 he23 he21 he12 hG33_13 hG33_02

end Kraus

end
