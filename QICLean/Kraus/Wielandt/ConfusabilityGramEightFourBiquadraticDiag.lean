/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs

/-!
# Diagonal elimination and denominator-ratio identity on \(C_4\)

Supplies three structural results connecting Case B1 pinning on \(C_4\) to the separated-ordering
contradiction for the non-degenerate (\(M(x, y) \not\equiv 0\)) \(4\text{B-}0\text{a}\) branch
of the \((8, 4), \dim_{\mathbb{C}} T = 4\) Gram-span obstruction:

1. **Numerator non-vanishing (`Kraus.c4_biquad_num_ne_zero`):** whenever \(a(w_0), a(w_2) \neq 0\)
   for an opposite pair \(\{w_0, w_2\}\) of \(C_4\), the shared factor
   \(\beta' t_i - \beta' c_N + c_L \gamma'\) is nonzero for every vertex \(i\) adjacent to both
   \(w_0\) and \(w_2\).
2. **Diagonal elimination (`Kraus.c4_biquad_caseB1_diag_in_span`):** shifting \(L\) by a multiple
   of \(P^2\) to zero its \((w_0, w_0)\) entry, the off-diagonal \(C_4\) equations of
   \(G_{22} = P^4 + L^\dagger P^{-2} L\) force all four diagonal shifts and both \(L, N\)
   coefficients to vanish, placing \(t_i^2 + \sum_{k \neq i} |L_{ki}|^2 / t_k\) inside
   \(\operatorname{span}_{\mathbb{R}}\{1, t\}\).
3. **Denominator-ratio identity (`Kraus.c4_biquad_caseB1_a_ratio`):** under Case B1 pinning and
   cosine identity on \(C_4\), the squared modulus \(|a(t)|^2 = |\beta' - c_L t|^2\) satisfies
   \(Q_1(t_{u_2}) |a(u_0)|^2 = Q_1(t_{u_0}) |a(u_2)|^2\), automatically forcing
   \(a(u_0) \neq 0\) and \(a(u_2) \neq 0\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies diagonal elimination and the
denominator-ratio identity on \(C_4\) for the non-degenerate \(4\text{B-}0\text{a}\) \((8, 4)\)
Gram-span branch; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.c4_biquad_num_ne_zero`
* `Kraus.c4_biquad_caseB1_diag_in_span`
* `Kraus.c4_biquad_caseB1_a_ratio`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

/-- **Numerator non-vanishing on \(C_4\).** If \(a(w_0), a(w_2) \neq 0\) and vertex \(i\) is
adjacent to both \(w_0\) and \(w_2\) in the support graph of \((L, N)\), then
\(\beta' t_i - \beta' c_N + c_L \gamma' \neq 0\). -/
theorem c4_biquad_num_ne_zero {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {w₀ w₂ i : Fin 4} (h02 : w₀ ≠ w₂) (hi0 : i ≠ w₀) (hi2 : i ≠ w₂)
    {β' γ' cL cN : ℂ}
    (ha0 : β' - cL * (t w₀ : ℂ) ≠ 0) (ha2 : β' - cL * (t w₂ : ℂ) ≠ 0)
    (hR1 : ∀ a b : Fin 4, a ≠ b →
      (β' - cL * (t b : ℂ)) * L a b + ((t a : ℂ) * (t b : ℂ) - cN * (t b : ℂ) + γ') * N a b = 0)
    (hL_adj : ∀ a b : Fin 4, a ≠ b → star (L b a) = β' * L a b + γ' * N a b)
    (he0i : L w₀ i ≠ 0 ∨ N w₀ i ≠ 0) (he2i : L w₂ i ≠ 0 ∨ N w₂ i ≠ 0) :
    β' * (t i : ℂ) - β' * cN + cL * γ' ≠ 0 := by
  intro hnum
  have hkill : ∀ j : Fin 4, i ≠ j → β' - cL * (t j : ℂ) ≠ 0 → (L j i ≠ 0 ∨ N j i ≠ 0) →
      (t j : ℂ) * (t i : ℂ) - cN * (t i : ℂ) + γ' = 0 := fun j hij haj heji ↦ by
    have h1 := hR1 i j hij
    have h2 := hL_adj i j hij
    have h3 : (β' - cL * (t j : ℂ)) * star (L j i) =
        -((t j : ℂ) * (β' * (t i : ℂ) - β' * cN + cL * γ') * N i j) := by
      linear_combination (β' - cL * (t j : ℂ)) * h2 + β' * h1
    rw [hnum, mul_zero, zero_mul, neg_zero] at h3
    have hLji : L j i = 0 := star_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left haj)
    have hNji : N j i ≠ 0 := heji.resolve_left (not_not.mpr hLji)
    have h4 := hR1 j i hij.symm; rw [hLji, mul_zero, zero_add] at h4
    exact (mul_eq_zero.mp h4).resolve_right hNji
  have hd0 := hkill w₀ hi0 ha0 he0i
  have hd2 := hkill w₂ hi2 ha2 he2i
  have hdiff : ((t w₂ : ℂ) - (t w₀ : ℂ)) * (t i : ℂ) = 0 := by linear_combination hd2 - hd0
  rcases mul_eq_zero.mp hdiff with h | h
  · exact h02 (ht_inj (Complex.ofReal_injective (sub_eq_zero.mp h)).symm)
  · exact (ht_pos i).ne' (Complex.ofReal_eq_zero.mp h)

/-- **Diagonal shift of a weighted Gram matrix.** Subtracting \(\lambda P^2\) from \(L\), with
\(P^2 = \operatorname{diag}(t)\), changes \(L^\dagger P^{-2} L\) by
\(-\bar\lambda L - \lambda L^\dagger + |\lambda|^2 P^2\). -/
private theorem sum_star_mul_inv_mul_sub_smul_diagonal (L : Mat4) {t : Fin 4 → ℝ}
    (ht_ne : ∀ j, t j ≠ 0) (lam : ℂ) (i j : Fin 4) :
    let Ls : Mat4 := fun a b ↦ L a b - if a = b then lam * (t a : ℂ) else 0
    ∑ k : Fin 4, star (Ls k i) * (((t k)⁻¹ : ℝ) : ℂ) * Ls k j =
      (∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j) -
        star lam * L i j - lam * star (L j i) +
        if i = j then star lam * lam * (t i : ℂ) else 0 := by
  intro Ls
  have ht_mul_inv : ∀ j : Fin 4, (t j : ℂ) * (((t j)⁻¹ : ℝ) : ℂ) = 1 := fun j ↦ by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ht_ne j), Complex.ofReal_one]
  have hterm : ∀ k : Fin 4, star (Ls k i) * (((t k)⁻¹ : ℝ) : ℂ) * Ls k j =
      star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j -
      (if k = i then star lam * L i j else 0) -
      (if k = j then lam * star (L j i) else 0) +
      (if k = i ∧ k = j then star lam * lam * (t i : ℂ) else 0) := fun k ↦ by
    simp only [Ls]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj
      simp only [↓reduceIte, and_self, star_sub, star_mul]
      simp only [Complex.star_def, Complex.conj_ofReal]
      simp only [← Complex.star_def]
      linear_combination -(star lam * L k k + lam * star (L k k) -
        star lam * lam * (t k : ℂ)) * ht_mul_inv k
    · subst hki; simp only [↓reduceIte, hkj, and_false, sub_zero, star_sub, star_mul]
      simp only [Complex.star_def, Complex.conj_ofReal]
      simp only [← Complex.star_def]
      linear_combination -(star lam * L k j) * ht_mul_inv k
    · subst hkj; simp only [hki, ↓reduceIte, false_and, sub_zero]
      linear_combination -(lam * star (L k i)) * ht_mul_inv k
    · simp [hki, hkj]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hboth : ∑ k : Fin 4, (if k = i ∧ k = j then star lam * lam * (t i : ℂ) else 0) =
      if i = j then star lam * lam * (t i : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finset.sum_eq_zero, show ∀ k : Fin 4, ¬(k = i ∧ k = j) from
        fun k ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
  rw [hboth]

/-- **Vanishing of the diagonal shifts in Case B1 on \(C_4\).** Suppose \(a(w_0), a(w_2) \neq 0\),
\(\gamma' \neq 0\) and \(z_{w_0} = 0\). If
\(\bar z_i L_{ij} + z_j \overline{L_{ji}} = g_L L_{ij} + g_N N_{ij}\) on every ordered edge
\((i, j)\) of \(C_4\), then \(z = 0\) and \(g_L = g_N = 0\). -/
private theorem c4_biquad_caseB1_shift_eq_zero {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {w₀ w₁ w₂ w₃ : Fin 4}
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    {β' γ' cL cN gL gN : ℂ} (hγ'_ne : γ' ≠ 0)
    (ha0 : β' - cL * (t w₀ : ℂ) ≠ 0) (ha2 : β' - cL * (t w₂ : ℂ) ≠ 0)
    (hR1 : ∀ i j : Fin 4, i ≠ j →
      (β' - cL * (t j : ℂ)) * L i j + ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * N i j = 0)
    (hL_adj : ∀ i j : Fin 4, i ≠ j → star (L j i) = β' * L i j + γ' * N i j)
    (he01 : L w₀ w₁ ≠ 0 ∨ N w₀ w₁ ≠ 0) (he10 : L w₁ w₀ ≠ 0 ∨ N w₁ w₀ ≠ 0)
    (he12 : L w₁ w₂ ≠ 0 ∨ N w₁ w₂ ≠ 0) (he21 : L w₂ w₁ ≠ 0 ∨ N w₂ w₁ ≠ 0)
    (he23 : L w₂ w₃ ≠ 0 ∨ N w₂ w₃ ≠ 0) (he32 : L w₃ w₂ ≠ 0 ∨ N w₃ w₂ ≠ 0)
    (he30 : L w₃ w₀ ≠ 0 ∨ N w₃ w₀ ≠ 0) (he03 : L w₀ w₃ ≠ 0 ∨ N w₀ w₃ ≠ 0)
    {z : Fin 4 → ℂ} (hz0 : z w₀ = 0)
    (hedge : ∀ i j : Fin 4, ((i = w₁ ∨ i = w₃) ∧ (j = w₀ ∨ j = w₂)) ∨
      ((i = w₀ ∨ i = w₂) ∧ (j = w₁ ∨ j = w₃)) →
      star (z i) * L i j + z j * star (L j i) = gL * L i j + gN * N i j) :
    (∀ i, z i = 0) ∧ gL = 0 ∧ gN = 0 := by
  have htC_ne : ∀ j : Fin 4, (t j : ℂ) ≠ 0 := fun j ↦ Complex.ofReal_ne_zero.mpr (ht_pos j).ne'
  let a0 : ℂ := β' - cL * (t w₀ : ℂ); let a2 : ℂ := β' - cL * (t w₂ : ℂ)
  let D : Fin 4 → Fin 4 → ℂ := fun i j ↦ (t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ'
  let num : Fin 4 → ℂ := fun i ↦ β' * (t i : ℂ) - β' * cN + cL * γ'
  have hnum1 : num w₁ ≠ 0 :=
    c4_biquad_num_ne_zero ht_pos ht_inj h02 h01.symm h12 ha0 ha2 hR1 hL_adj he01 he21
  have hnum3 : num w₃ ≠ 0 :=
    c4_biquad_num_ne_zero ht_pos ht_inj h02 h03.symm h23.symm ha0 ha2 hR1 hL_adj he03 he23
  have hN_ne : ∀ i j : Fin 4, i ≠ j → β' - cL * (t j : ℂ) ≠ 0 → (L i j ≠ 0 ∨ N i j ≠ 0) →
      N i j ≠ 0 := fun i j hij haj he h0 ↦ by
    have h := hR1 i j hij; rw [h0, mul_zero, add_zero] at h
    exact he.resolve_right (not_not.mpr h0) ((mul_eq_zero.mp h).resolve_left haj)
  have hlin : ∀ i : Fin 4, i = w₁ ∨ i = w₃ →
      -((t w₂ : ℂ) * D i w₀) * z w₂ + ((t w₂ : ℂ) - (t w₀ : ℂ)) * gN = 0 := by
    intro i hi
    have hi0 : i ≠ w₀ := by rcases hi with rfl | rfl <;> [exact h01.symm; exact h03.symm]
    have hi2 : i ≠ w₂ := by rcases hi with rfl | rfl <;> [exact h12; exact h23.symm]
    have hNi0 : N i w₀ ≠ 0 :=
      hN_ne i w₀ hi0 ha0 (by rcases hi with rfl | rfl <;> [exact he10; exact he30])
    have hNi2 : N i w₂ ≠ 0 :=
      hN_ne i w₂ hi2 ha2 (by rcases hi with rfl | rfl <;> [exact he12; exact he32])
    have hnumi : num i ≠ 0 := by rcases hi with rfl | rfl <;> [exact hnum1; exact hnum3]
    have heq0 : (star (z i) - gL) * D i w₀ + gN * a0 = 0 := by
      have he0 := hedge i w₀ (Or.inl ⟨hi, Or.inl rfl⟩); rw [hz0, zero_mul, add_zero] at he0
      have hr0 : a0 * L i w₀ + D i w₀ * N i w₀ = 0 := hR1 i w₀ hi0
      exact (mul_eq_zero.mp (by
        linear_combination (star (z i) - gL) * hr0 - a0 * he0 :
          ((star (z i) - gL) * D i w₀ + gN * a0) * N i w₀ = 0)).resolve_right hNi0
    have heq2 : -(star (z i) - gL) * D i w₂ + z w₂ * (γ' * a2 - β' * D i w₂) - gN * a2 = 0 := by
      have he2 := hedge i w₂ (Or.inl ⟨hi, Or.inr rfl⟩); rw [hL_adj i w₂ hi2] at he2
      have hr2 : a2 * L i w₂ + D i w₂ * N i w₂ = 0 := hR1 i w₂ hi2
      exact (mul_eq_zero.mp (by
        linear_combination a2 * he2 - (star (z i) - gL + z w₂ * β') * hr2 :
          (-(star (z i) - gL) * D i w₂ + z w₂ * (γ' * a2 - β' * D i w₂) - gN * a2) * N i w₂ =
            0)).resolve_right hNi2
    have hcomb : num i * (-((t w₂ : ℂ) * D i w₀) * z w₂ + ((t w₂ : ℂ) - (t w₀ : ℂ)) * gN) = 0 := by
      have hid1 : γ' * a2 - β' * D i w₂ = -((t w₂ : ℂ) * num i) := by simp only [a2, D, num]; ring
      have hid2 : a0 * D i w₂ - a2 * D i w₀ = ((t w₂ : ℂ) - (t w₀ : ℂ)) * num i := by
        simp only [a0, a2, D, num]; ring
      linear_combination D i w₂ * heq0 + D i w₀ * heq2 - z w₂ * D i w₀ * hid1 - gN * hid2
    exact (mul_eq_zero.mp hcomb).resolve_left hnumi
  have hz2 : z w₂ = 0 := by
    have hdiff : (t w₂ : ℂ) * (t w₀ : ℂ) * ((t w₃ : ℂ) - (t w₁ : ℂ)) * z w₂ = 0 := by
      have h1 := hlin w₁ (Or.inl rfl); have h3 := hlin w₃ (Or.inr rfl)
      have hD : D w₃ w₀ - D w₁ w₀ = ((t w₃ : ℂ) - (t w₁ : ℂ)) * (t w₀ : ℂ) := by simp only [D]; ring
      linear_combination h1 - h3 + (t w₂ : ℂ) * z w₂ * hD
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero (htC_ne w₂) (htC_ne w₀))
      (sub_ne_zero.mpr fun h ↦ h13 (ht_inj (Complex.ofReal_injective h)).symm))
  have hgN : gN = 0 := by
    have h1 := hlin w₁ (Or.inl rfl); rw [hz2, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left
      (sub_ne_zero.mpr fun h ↦ h02 (ht_inj (Complex.ofReal_injective h)).symm)
  have hrev : ∀ i j : Fin 4, (i = w₁ ∨ i = w₃) → (j = w₀ ∨ j = w₂) →
      z i * star (D i j) = gL * (t j : ℂ) * star (num i) := by
    intro i j hi hj
    have hij : i ≠ j := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        first | exact h01.symm | exact h12 | exact h03.symm | exact h23.symm
    have hzj : z j = 0 := by rcases hj with rfl | rfl <;> [exact hz0; exact hz2]
    have hNij : N i j ≠ 0 := hN_ne i j hij
      (by rcases hj with rfl | rfl <;> [exact ha0; exact ha2])
      (by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        first | exact he10 | exact he12 | exact he30 | exact he32)
    have hge := hedge j i (Or.inr ⟨hj, hi⟩)
    rw [hzj, star_zero, zero_mul, zero_add, hgN, zero_mul, add_zero] at hge
    have hR := congrArg star (show (β' - cL * (t j : ℂ)) * L i j + D i j * N i j = 0 from
      hR1 i j hij)
    have hA := congrArg star (show (β' - cL * (t j : ℂ)) * star (L j i) =
        -((t j : ℂ) * num i * N i j) by
      have h1 := hR1 i j hij; have h2 := hL_adj i j hij
      have hid : γ' * (β' - cL * (t j : ℂ)) - β' * D i j = -((t j : ℂ) * num i) := by
        simp only [D, num]; ring
      linear_combination (β' - cL * (t j : ℂ)) * h2 + β' * h1 + N i j * hid)
    simp only [star_add, star_mul, star_neg, star_star, star_zero] at hR hA
    simp only [Complex.star_def, Complex.conj_ofReal] at hR hA
    simp only [← Complex.star_def] at hR hA
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination -(star (β' - cL * (t j : ℂ)) * hge) + z i * hR - gL * hA :
        (z i * star (D i j) - gL * (t j : ℂ) * star (num i)) * star (N i j) = 0)).resolve_right
      (star_ne_zero.mpr hNij))
  have hz13 : ∀ i : Fin 4, i = w₁ ∨ i = w₃ → z i = 0 := fun i hi ↦ by
    have h0 := hrev i w₀ hi (Or.inl rfl); have h2 := hrev i w₂ hi (Or.inr rfl)
    have hmul : z i * (((t w₂ : ℂ) - (t w₀ : ℂ)) * star γ') = 0 := by
      have hid : (t w₂ : ℂ) * star (D i w₀) - (t w₀ : ℂ) * star (D i w₂) =
          ((t w₂ : ℂ) - (t w₀ : ℂ)) * star γ' := by
        simp only [D, star_add, star_sub, star_mul]
        simp only [Complex.star_def, Complex.conj_ofReal]; ring
      linear_combination (t w₂ : ℂ) * h0 - (t w₀ : ℂ) * h2 - z i * hid
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero
      (sub_ne_zero.mpr fun h ↦ h02 (ht_inj (Complex.ofReal_injective h)).symm)
      (star_ne_zero.mpr hγ'_ne))
  have hgL : gL = 0 := by
    have h0 := hrev w₁ w₀ (Or.inl rfl) (Or.inl rfl)
    rw [hz13 w₁ (Or.inl rfl), zero_mul] at h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_right
      (star_ne_zero.mpr hnum1))).resolve_right (htC_ne w₀)
  refine ⟨fun i ↦ ?_, hgL, hgN⟩
  rcases fin4_cases_four h01 h02 h03 h12 h13 h23 i with h | h | h | h
  · rw [h]; exact hz0
  · rw [h]; exact hz13 w₁ (Or.inl rfl)
  · rw [h]; exact hz2
  · rw [h]; exact hz13 w₃ (Or.inr rfl)

/-- **Diagonal elimination in Case B1 on \(C_4\).** When \(a(w_0), a(w_2) \neq 0\) and
\(\gamma' \neq 0\), shifting \(L\) to zero its \((w_0, w_0)\) entry forces all four diagonal
shifts and both \(L, N\) coefficients in \(G_{22} = P^4 + L^\dagger P^{-2} L\) to vanish, so
\(t_i^2 + \sum_{k \neq i} t_k^{-1} |L_{ki}|^2\) lies in
\(\operatorname{span}_{\mathbb{R}}\{1, t\}\). -/
theorem c4_biquad_caseB1_diag_in_span {L N : Mat4} {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {w₀ w₁ w₂ w₃ : Fin 4}
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    {β' γ' cL cN g₀ g₁ gL gN μ₀ μ₁ : ℂ} (hγ'_ne : γ' ≠ 0)
    (ha0 : β' - cL * (t w₀ : ℂ) ≠ 0) (ha2 : β' - cL * (t w₂ : ℂ) ≠ 0)
    (hR1 : ∀ i j : Fin 4, i ≠ j →
      (β' - cL * (t j : ℂ)) * L i j + ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * N i j = 0)
    (hL_adj : ∀ i j : Fin 4,
      star (L j i) = (if i = j then μ₀ + μ₁ * (t i : ℂ) else 0) + β' * L i j + γ' * N i j)
    (hG22 : ∀ i j : Fin 4,
      (if i = j then (t i : ℂ) ^ 2 else 0) +
        ∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j =
      (if i = j then g₀ + g₁ * (t i : ℂ) else 0) + gL * L i j + gN * N i j)
    (hL_nonedge : L w₀ w₂ = 0 ∧ L w₂ w₀ = 0 ∧ L w₁ w₃ = 0 ∧ L w₃ w₁ = 0)
    (he01 : L w₀ w₁ ≠ 0 ∨ N w₀ w₁ ≠ 0) (he10 : L w₁ w₀ ≠ 0 ∨ N w₁ w₀ ≠ 0)
    (he12 : L w₁ w₂ ≠ 0 ∨ N w₁ w₂ ≠ 0) (he21 : L w₂ w₁ ≠ 0 ∨ N w₂ w₁ ≠ 0)
    (he23 : L w₂ w₃ ≠ 0 ∨ N w₂ w₃ ≠ 0) (he32 : L w₃ w₂ ≠ 0 ∨ N w₃ w₂ ≠ 0)
    (he30 : L w₃ w₀ ≠ 0 ∨ N w₃ w₀ ≠ 0) (he03 : L w₀ w₃ ≠ 0 ∨ N w₀ w₃ ≠ 0) :
    ∃ c₀ c₁ : ℝ, ∀ i : Fin 4,
      t i ^ 2 + ∑ k : Fin 4, (if k = i then 0 else (t k)⁻¹ * (star (L k i) * L k i).re) =
        c₀ + c₁ * t i := by
  let lam : ℂ := L w₀ w₀ / (t w₀ : ℂ)
  let Ls : Mat4 := fun i j ↦ L i j - if i = j then lam * (t i : ℂ) else 0
  let z : Fin 4 → ℂ := fun i ↦ Ls i i / (t i : ℂ)
  let g₀' : ℂ := g₀ - lam * μ₀
  let g₁' : ℂ := g₁ - lam * μ₁ + star lam * lam
  let gL' : ℂ := gL - star lam - lam * β'
  let gN' : ℂ := gN - lam * γ'
  have htC_ne : ∀ j : Fin 4, (t j : ℂ) ≠ 0 := fun j ↦ Complex.ofReal_ne_zero.mpr (ht_pos j).ne'
  have ht_mul_inv : ∀ j : Fin 4, (t j : ℂ) * (((t j)⁻¹ : ℝ) : ℂ) = 1 := fun j ↦ by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ht_pos j).ne', Complex.ofReal_one]
  have hLs_off : ∀ i j : Fin 4, i ≠ j → Ls i j = L i j := fun i j hij ↦ by simp [Ls, hij]
  have hz0 : z w₀ = 0 := by
    simp only [z, Ls, ↓reduceIte, lam]; rw [div_mul_cancel₀ _ (htC_ne w₀), sub_self, zero_div]
  have hLs_diag : ∀ i : Fin 4, Ls i i = z i * (t i : ℂ) := fun i ↦ by
    simp only [z]; rw [div_mul_cancel₀ _ (htC_ne i)]
  have hG22s : ∀ i j : Fin 4,
      (if i = j then (t i : ℂ) ^ 2 else 0) +
        ∑ k : Fin 4, star (Ls k i) * (((t k)⁻¹ : ℝ) : ℂ) * Ls k j =
      (if i = j then g₀' + g₁' * (t i : ℂ) else 0) + gL' * L i j + gN' * N i j := by
    intro i j
    have hsum : ∑ k : Fin 4, star (Ls k i) * (((t k)⁻¹ : ℝ) : ℂ) * Ls k j =
        (∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j) -
        star lam * L i j - lam * star (L j i) +
        if i = j then star lam * lam * (t i : ℂ) else 0 :=
      sum_star_mul_inv_mul_sub_smul_diagonal L (fun j ↦ (ht_pos j).ne') lam i j
    rw [hsum]
    have hG := hG22 i j; have hA := hL_adj i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, g₀', g₁', gL', gN'] at hG hA ⊢
      linear_combination hG - lam * hA
    · simp only [hij, ↓reduceIte, zero_add, add_zero, gL', gN'] at hG hA ⊢
      linear_combination hG - lam * hA
  have hLs_nonedge : Ls w₀ w₂ = 0 ∧ Ls w₂ w₀ = 0 ∧ Ls w₁ w₃ = 0 ∧ Ls w₃ w₁ = 0 :=
    ⟨by rw [hLs_off _ _ h02]; exact hL_nonedge.1,
     by rw [hLs_off _ _ h02.symm]; exact hL_nonedge.2.1,
     by rw [hLs_off _ _ h13]; exact hL_nonedge.2.2.1,
     by rw [hLs_off _ _ h13.symm]; exact hL_nonedge.2.2.2⟩
  have hedge : ∀ i j : Fin 4, ((i = w₁ ∨ i = w₃) ∧ (j = w₀ ∨ j = w₂)) ∨
      ((i = w₀ ∨ i = w₂) ∧ (j = w₁ ∨ j = w₃)) →
      star (z i) * L i j + z j * star (L j i) = gL' * L i j + gN' * N i j := by
    intro i j hcase
    have hij : i ≠ j := by
      rcases hcase with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
        first | exact h01 | exact h01.symm | exact h03 | exact h03.symm | exact h12 |
          exact h12.symm | exact h23 | exact h23.symm
    have hG := hG22s i j
    simp only [hij, ↓reduceIte, zero_add] at hG
    rw [fin4_sum_cyc h01 h02 h03 h12 h13 h23] at hG
    have hdiag_t : ∀ a b : Fin 4, a ≠ b →
        star (Ls a a) * (((t a)⁻¹ : ℝ) : ℂ) * Ls a b = star (z a) * L a b := fun a b hab ↦ by
      rw [hLs_diag a, hLs_off a b hab, star_mul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def]
      linear_combination star (z a) * L a b * ht_mul_inv a
    have hdiag_r : ∀ a b : Fin 4, a ≠ b →
        star (Ls b a) * (((t b)⁻¹ : ℝ) : ℂ) * Ls b b = z b * star (L b a) := fun a b hab ↦ by
      rw [hLs_diag b, hLs_off b a hab.symm]
      linear_combination z b * star (L b a) * ht_mul_inv b
    rcases hcase with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
      simp only [hdiag_r _ _ hij, hdiag_t _ _ hij, hLs_nonedge.1, hLs_nonedge.2.1,
        hLs_nonedge.2.2.1, hLs_nonedge.2.2.2, mul_zero, zero_mul, star_zero, add_zero, zero_add]
        at hG <;> linear_combination hG
  obtain ⟨hz, hgL', hgN'⟩ := c4_biquad_caseB1_shift_eq_zero ht_pos ht_inj h01 h02 h03 h12 h13 h23
    hγ'_ne ha0 ha2 hR1 (fun a b hab ↦ by simpa [hab] using hL_adj a b)
    he01 he10 he12 he21 he23 he32 he30 he03 hz0 hedge
  refine ⟨g₀'.re, g₁'.re, fun i ↦ ?_⟩
  have hG := hG22s i i
  simp only [↓reduceIte, hgL', hgN', zero_mul, add_zero] at hG
  have hre := congrArg Complex.re hG
  have hsum_re : (∑ k : Fin 4, star (Ls k i) * (((t k)⁻¹ : ℝ) : ℂ) * Ls k i).re =
      ∑ k : Fin 4, (if k = i then 0 else (t k)⁻¹ * (star (L k i) * L k i).re) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; rw [hLs_diag k, hz k, zero_mul]; simp
    · simp only [hki, ↓reduceIte, hLs_off k i hki]
      rw [show star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k i =
        (((t k)⁻¹ : ℝ) : ℂ) * (star (L k i) * L k i) by ring,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re]
  rw [Complex.add_re, Complex.add_re, hsum_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact hre

private lemma b1_a_ratio_alg {P₀ P₁ S₀ S₁ R Δ₄ t₀ t₂ b2 reb : ℝ}
    (hP10 : P₁ - P₀ ≠ 0) (hR : R = P₀ * P₁) (hΔ : Δ₄ ≠ 0)
    (hΔ_eq : Δ₄ = (P₁ - P₀) ^ 2 + (S₀ - S₁) * (P₁ * S₀ - P₀ * S₁))
    (hpin : R * Δ₄ * b2 = (P₁ - P₀) ^ 2)
    (hcos : 4 * (P₁ - P₀) * reb = b2 * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2))
    (hP0 : t₀ * t₂ = P₀) (hS0 : t₀ + t₂ = S₀) :
    (t₂ ^ 2 - S₁ * t₂ + P₁) *
        ((1 + R * b2) ^ 2 + 2 * (1 + R * b2) *
          (-(R * (S₁ - S₀) * b2 / (P₁ - P₀)) + reb * ((P₀ * S₁ - P₁ * S₀) / (P₁ - P₀))) * t₀ +
          ((-(R * (S₁ - S₀) * b2 / (P₁ - P₀))) ^ 2 +
            2 * (-(R * (S₁ - S₀) * b2 / (P₁ - P₀))) * ((P₀ * S₁ - P₁ * S₀) / (P₁ - P₀)) * reb +
            b2 * ((P₀ * S₁ - P₁ * S₀) / (P₁ - P₀)) ^ 2) * t₀ ^ 2) =
      (t₀ ^ 2 - S₁ * t₀ + P₁) *
        ((1 + R * b2) ^ 2 + 2 * (1 + R * b2) *
          (-(R * (S₁ - S₀) * b2 / (P₁ - P₀)) + reb * ((P₀ * S₁ - P₁ * S₀) / (P₁ - P₀))) * t₂ +
          ((-(R * (S₁ - S₀) * b2 / (P₁ - P₀))) ^ 2 +
            2 * (-(R * (S₁ - S₀) * b2 / (P₁ - P₀))) * ((P₀ * S₁ - P₁ * S₀) / (P₁ - P₀)) * reb +
            b2 * ((P₀ * S₁ - P₁ * S₀) / (P₁ - P₀)) ^ 2) * t₂ ^ 2) := by
  set bp2 : ℝ := 1 + R * b2
  set X : ℝ := -(R * (S₁ - S₀) * b2 / (P₁ - P₀))
  set Y : ℝ := (P₀ * S₁ - P₁ * S₀) / (P₁ - P₀)
  have hlin : (t₂ ^ 2 - S₁ * t₂ + P₁) *
        (bp2 ^ 2 + 2 * bp2 * (X + reb * Y) * t₀ + (X ^ 2 + 2 * X * Y * reb + b2 * Y ^ 2) * t₀ ^ 2) -
      (t₀ ^ 2 - S₁ * t₀ + P₁) *
        (bp2 ^ 2 + 2 * bp2 * (X + reb * Y) * t₂ + (X ^ 2 + 2 * X * Y * reb + b2 * Y ^ 2) * t₂ ^ 2) =
      (t₂ - t₀) * (bp2 ^ 2 * (S₀ - S₁) + 2 * bp2 * (X + reb * Y) * (P₀ - P₁) +
        (X ^ 2 + 2 * X * Y * reb + b2 * Y ^ 2) * (P₀ * S₁ - P₁ * S₀)) := by
    rw [← hP0, ← hS0]; ring
  suffices hmid : bp2 ^ 2 * (S₀ - S₁) + 2 * bp2 * (X + reb * Y) * (P₀ - P₁) +
      (X ^ 2 + 2 * X * Y * reb + b2 * Y ^ 2) * (P₀ * S₁ - P₁ * S₀) = 0 from
    sub_eq_zero.mp (by rw [hlin, hmid, mul_zero])
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, zero_mul] at hpin; exact hP10 (sq_eq_zero_iff.mp hpin.symm)
  have hb2 : b2 = (P₁ - P₀) ^ 2 / (R * Δ₄) := eq_div_of_mul_eq (mul_ne_zero hR_ne hΔ) (by linarith)
  have hreb : reb = b2 * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) / (4 * (P₁ - P₀)) :=
    eq_div_of_mul_eq (mul_ne_zero (by norm_num) hP10) (by linarith)
  simp only [bp2, X, Y]; rw [hreb, hb2]
  field_simp [hP10, hR_ne, hΔ]
  rw [hR, hΔ_eq]; ring

/-- **Denominator-ratio identity and non-vanishing in Case B1 on \(C_4\).** Under Case B1
pinning and cosine identity, \(Q_1(t_{u_2}) |a(u_0)|^2 = Q_1(t_{u_0}) |a(u_2)|^2\), which forces
both \(a(u_0) \neq 0\) and \(a(u_2) \neq 0\). -/
theorem c4_biquad_caseB1_a_ratio {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {u₀ u₁ u₂ u₃ : Fin 4}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃)
    (hP_ne : t u₀ * t u₂ ≠ t u₁ * t u₃)
    {β β' γ γ' cL cN dL κ : ℂ}
    (hβ_ne : β ≠ 0) (hβ'_ne : β' ≠ 0)
    (hJ1 : star β' * β' + star γ' * β = 1) (hJ2 : star β' * γ' + star γ' * γ = 0)
    (hγ'_eq : γ' = -(((t u₀ * t u₂ * (t u₁ * t u₃) : ℝ) : ℂ) * β))
    (hc22 : -β = κ * ((t u₁ : ℂ) * (t u₃ : ℂ) - (t u₀ : ℂ) * (t u₂ : ℂ)))
    (hc21 : dL = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) + (t u₃ : ℂ)) -
      (t u₁ : ℂ) * (t u₃ : ℂ) * ((t u₀ : ℂ) + (t u₂ : ℂ))))
    (hc12 : cN * β - cL * γ = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) + (t u₃ : ℂ)) -
      (t u₁ : ℂ) * (t u₃ : ℂ) * ((t u₀ : ℂ) + (t u₂ : ℂ))))
    (hc01 : cN = κ * ((t u₀ : ℂ) * (t u₂ : ℂ) * ((t u₁ : ℂ) * (t u₃ : ℂ)) *
      (((t u₁ : ℂ) + (t u₃ : ℂ)) - ((t u₀ : ℂ) + (t u₂ : ℂ)))))
    (hpin : t u₀ * t u₂ * (t u₁ * t u₃) *
        ((t u₀ - t u₁) * (t u₀ - t u₃) * (t u₂ - t u₁) * (t u₂ - t u₃)) * (star β * β).re =
      (t u₁ * t u₃ - t u₀ * t u₂) ^ 2)
    (hΔ₄_pos : 0 < (t u₀ - t u₁) * (t u₀ - t u₃) * (t u₂ - t u₁) * (t u₂ - t u₃))
    (hcos : 4 * (t u₁ * t u₃ - t u₀ * t u₂) * β.re =
      (star β * β).re *
        (t u₁ * t u₃ * (t u₀ + t u₂) ^ 2 - t u₀ * t u₂ * (t u₁ + t u₃) ^ 2)) :
    let a : Fin 4 → ℂ := fun j ↦ β' - cL * (t j : ℂ)
    ((t u₂ - t u₁) * (t u₂ - t u₃)) * (star (a u₀) * a u₀).re =
      ((t u₀ - t u₁) * (t u₀ - t u₃)) * (star (a u₂) * a u₂).re ∧
      a u₀ ≠ 0 ∧ a u₂ ≠ 0 := by
  intro a
  let P₀ : ℝ := t u₀ * t u₂; let P₁ : ℝ := t u₁ * t u₃
  let S₀ : ℝ := t u₀ + t u₂; let S₁ : ℝ := t u₁ + t u₃
  let R : ℝ := P₀ * P₁
  let Δ₄ : ℝ := (t u₀ - t u₁) * (t u₀ - t u₃) * (t u₂ - t u₁) * (t u₂ - t u₃)
  have hR_pos : 0 < R := mul_pos (mul_pos (ht_pos u₀) (ht_pos u₂)) (mul_pos (ht_pos u₁) (ht_pos u₃))
  have hP10_ne : P₁ - P₀ ≠ 0 := sub_ne_zero.mpr hP_ne.symm
  have hβ'_sqC : star β' * β' = 1 + (R : ℂ) * (star β * β) := by
    have h := hJ1
    rw [hγ'_eq, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at h
    linear_combination h
  have hsb : star β ≠ 0 := star_ne_zero.mpr hβ_ne
  have hγ_eq : γ = -(star β' * (β / star β)) := by
    have h := hJ2
    rw [hγ'_eq, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at h
    have h0 : (R : ℂ) * (star β' * β + star β * γ) = 0 := by linear_combination -h
    have h1 := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    field_simp [hsb]; linear_combination h1
  let bp2 : ℝ := 1 + R * (star β * β).re
  let X : ℝ := -(R * (S₁ - S₀) * (star β * β).re / (P₁ - P₀))
  let Y : ℝ := (P₀ * S₁ - P₁ * S₀) / (P₁ - P₀)
  have hA_eq : ∀ j : Fin 4,
      -(a j * γ * (star β / β)) = (bp2 : ℂ) + ((X : ℂ) + star β * (Y : ℂ)) * (t j : ℂ) := by
    intro j
    have hcL_eq : cL * γ = cN * β - dL := by linear_combination -hc12 + hc21
    have hκ_eq : κ = -β / ((P₁ - P₀ : ℝ) : ℂ) := by
      have hκP : -β = κ * ((P₁ - P₀ : ℝ) : ℂ) := by
        simp only [P₀, P₁, Complex.ofReal_sub, Complex.ofReal_mul]; exact hc22
      rw [← div_eq_iff (Complex.ofReal_ne_zero.mpr hP10_ne)] at hκP; exact hκP.symm
    have hcN_eq : cN = κ * ((R * (S₁ - S₀) : ℝ) : ℂ) := by
      simp only [R, P₀, P₁, S₀, S₁]; push_cast; linear_combination hc01
    have hdL_eq : dL = κ * ((P₀ * S₁ - P₁ * S₀ : ℝ) : ℂ) := by
      simp only [P₀, P₁, S₀, S₁]; push_cast; linear_combination hc21
    have hb2C : (((star β * β).re : ℝ) : ℂ) = star β * β := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have hbp2 : (bp2 : ℂ) = star β' * β' := by
      rw [hβ'_sqC]; simp only [bp2]; push_cast; rw [hb2C]
    rw [show -(a j * γ * (star β / β)) =
        -(β' * γ * (star β / β)) + (cL * γ) * (t j : ℂ) * (star β / β) by simp only [a]; ring,
      hcL_eq, hγ_eq, hcN_eq, hdL_eq, hκ_eq, hbp2]
    simp only [X, Y]; push_cast; rw [hb2C]
    have hDne : ((P₁ - P₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP10_ne
    have hDne' : (P₁ : ℂ) - (P₀ : ℂ) ≠ 0 := by simpa using hDne
    field_simp [hβ_ne, hsb, hDne']; ring
  have ha_norm : ∀ j : Fin 4, (star (a j) * a j).re * bp2 =
      bp2 ^ 2 + 2 * bp2 * (X + β.re * Y) * t j +
        (X ^ 2 + 2 * X * Y * β.re + (star β * β).re * Y ^ 2) * t j ^ 2 := fun j ↦ by
    have h1 := congrArg Complex.normSq (hA_eq j)
    have hγsq : Complex.normSq γ = bp2 := by
      have hbp : Complex.normSq β' = bp2 := by
        have h := congrArg Complex.re hβ'_sqC
        simpa [bp2, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using h
      rw [hγ_eq, Complex.normSq_neg, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
        Complex.normSq_div, Complex.normSq_conj, div_self (Complex.normSq_pos.mpr hβ_ne).ne',
        mul_one, hbp]
    have hrat : Complex.normSq (star β / β) = 1 := by
      rw [Complex.normSq_div, Complex.star_def, Complex.normSq_conj,
        div_self (Complex.normSq_pos.mpr hβ_ne).ne']
    rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul, hγsq, hrat, mul_one] at h1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.ofReal_re, h1, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hbp2_pos : 0 < bp2 := by
    have hb_pos : 0 < (star β * β).re := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact Complex.normSq_pos.mpr hβ_ne
    linarith [mul_pos hR_pos hb_pos]
  have hratio : ((t u₂ - t u₁) * (t u₂ - t u₃)) * (star (a u₀) * a u₀).re =
      ((t u₀ - t u₁) * (t u₀ - t u₃)) * (star (a u₂) * a u₂).re := by
    have hid := b1_a_ratio_alg hP10_ne rfl hΔ₄_pos.ne' (by simp only [P₀, P₁]; ring)
      hpin hcos rfl rfl
    have hQ : ∀ x : ℝ, x ^ 2 - S₁ * x + P₁ = (x - t u₁) * (x - t u₃) := fun x ↦ by
      simp only [S₁, P₁]; ring
    rw [hQ (t u₂), hQ (t u₀), ← ha_norm u₀, ← ha_norm u₂] at hid
    exact mul_right_cancel₀ hbp2_pos.ne' (by linarith)
  have hQ10_ne : (t u₀ - t u₁) * (t u₀ - t u₃) ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr fun h ↦ h01 (ht_inj h)) (sub_ne_zero.mpr fun h ↦ h03 (ht_inj h))
  have hQ12_ne : (t u₂ - t u₁) * (t u₂ - t u₃) ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr fun h ↦ h12.symm (ht_inj h)) (sub_ne_zero.mpr fun h ↦ h23 (ht_inj h))
  have ha0 : a u₀ ≠ 0 := fun h0 ↦ by
    have h0sq : (star (a u₀) * a u₀).re = 0 := by rw [h0, mul_zero, Complex.zero_re]
    rw [h0sq, mul_zero] at hratio
    have h2 : a u₂ = 0 := by
      by_contra h2ne
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at hratio
      exact mul_ne_zero hQ10_ne (Complex.normSq_pos.mpr h2ne).ne' hratio.symm
    have hcL0 : cL = 0 := (mul_eq_zero.mp (by linear_combination h2 - h0 :
      cL * ((t u₀ : ℂ) - (t u₂ : ℂ)) = 0)).resolve_right
      (sub_ne_zero.mpr fun h ↦ h02 (ht_inj (Complex.ofReal_injective h)))
    rw [show a u₀ = β' - cL * (t u₀ : ℂ) from rfl, hcL0, zero_mul, sub_zero] at h0
    exact hβ'_ne h0
  have ha2 : a u₂ ≠ 0 := fun h2 ↦ by
    have h2sq : (star (a u₂) * a u₂).re = 0 := by rw [h2, mul_zero, Complex.zero_re]
    rw [h2sq, mul_zero, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re] at hratio
    exact mul_ne_zero hQ12_ne (Complex.normSq_pos.mpr ha0).ne' hratio
  exact ⟨hratio, ha0, ha2⟩

end Kraus

end
