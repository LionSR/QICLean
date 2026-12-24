/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Analysis.Complex.Basic

/-!
# Biquadratic graph trichotomy, diamond vanishing, and \(C_4\) classification

Supplies the pure \(4\)-vertex graph theory and \((2, 2)\)-biquadratic polynomial algebra used to
close the non-degenerate (\(M(x, y) \not\equiv 0\)) \(4\text{B-}0\text{a}\) branch of the
\((8, 4), \dim_{\mathbb{C}} T = 4\) Gram-span obstruction:

1. **Connected \(4\)-vertex graph trichotomy:** every irreflexive, symmetric, connected graph on
   \(\operatorname{Fin} 4\) either has a degree-\(1\) vertex (with its unique neighbor connected to
   a third vertex), or is isomorphic to the \(4\)-cycle \(C_4\), or contains a diamond
   (\(K_4 - e\), two vertices each adjacent to all three other vertices).
2. **Diamond vanishing:** every \((2, 2)\)-biquadratic polynomial
   \(M(x, y) = \sum_{a, b \le 2} c_{ab} x^a y^b\) with \(c_{20} = c_{02} = 0\) vanishing on the
   directed edges of a diamond at pairwise distinct nonzero real coordinates \(t_0, t_1, t_2, t_3\)
   vanishes identically.
3. **\(C_4\) biquadratic classification:** every \((2, 2)\)-biquadratic polynomial with
   \(c_{20} = c_{02} = 0\) vanishing on all \(8\) directed edges of \(C_4\) at pairwise distinct
   positive real coordinates has the unique canonical form
   \(M(x, y) = \kappa (P_1 Q_0(x) Q_0(y) - P_0 Q_1(x) Q_1(y))\), where
   \(Q_0(z) = (z - t_{v_0})(z - t_{v_2})\) and \(Q_1(z) = (z - t_{v_1})(z - t_{v_3})\).

These graph-theoretic and polynomial results support the non-degenerate \(4\text{B-}0\text{a}\)
closure of the \((8, 4)\) Gram-span obstruction; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.biquadEval`
* `Kraus.biquad_coeff_eq_zero_of_eval_eq_zero`
* `Kraus.fin4_cases_four`
* `Kraus.fin4_sum_cyc`
* `Kraus.fin4_connected_deg1_or_c4_or_diamond`
* `Kraus.biquad_eq_zero_of_diamond`
* `Kraus.biquad_eq_c4_canonical`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

namespace Kraus

/-! ### \((2, 2)\)-biquadratic evaluation and coefficient extraction -/

/-- Evaluation of a \((2, 2)\)-biquadratic polynomial
\(\sum_{a=0}^2 \sum_{b=0}^2 c_{a,b} x^a y^b\) at \((x, y) \in \mathbb{C}^2\). -/
def biquadEval (c : Fin 3 → Fin 3 → ℂ) (x y : ℂ) : ℂ :=
  (c 2 2 * y ^ 2 + c 2 1 * y + c 2 0) * x ^ 2 +
  (c 1 2 * y ^ 2 + c 1 1 * y + c 1 0) * x +
  (c 0 2 * y ^ 2 + c 0 1 * y + c 0 0)

private lemma quad_eq_zero_of_three_roots {a b d z₀ z₁ z₂ : ℂ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    (r0 : a * z₀ ^ 2 + b * z₀ + d = 0)
    (r1 : a * z₁ ^ 2 + b * z₁ + d = 0)
    (r2 : a * z₂ ^ 2 + b * z₂ + d = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have h01' : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr h01
  have h02' : z₀ - z₂ ≠ 0 := sub_ne_zero.mpr h02
  have h12' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
  have l01 : a * (z₀ + z₁) + b = 0 :=
    (mul_eq_zero.mp (by linear_combination r0 - r1 :
      (z₀ - z₁) * (a * (z₀ + z₁) + b) = 0)).resolve_left h01'
  have l02 : a * (z₀ + z₂) + b = 0 :=
    (mul_eq_zero.mp (by linear_combination r0 - r2 :
      (z₀ - z₂) * (a * (z₀ + z₂) + b) = 0)).resolve_left h02'
  have ha : a = 0 :=
    (mul_eq_zero.mp (by linear_combination l01 - l02 : a * (z₁ - z₂) = 0)).resolve_right h12'
  have hb : b = 0 := by linear_combination l01 - (z₀ + z₁) * ha
  have hd : d = 0 := by linear_combination r0 - z₀ ^ 2 * ha - z₀ * hb
  exact ⟨ha, hb, hd⟩

private lemma quad_two_roots {a b d z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂)
    (r1 : a * z₁ ^ 2 + b * z₁ + d = 0) (r2 : a * z₂ ^ 2 + b * z₂ + d = 0) :
    b = -(a * (z₁ + z₂)) ∧ d = a * (z₁ * z₂) := by
  have h12' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
  have hb : b = -(a * (z₁ + z₂)) := by
    have h := (mul_eq_zero.mp (by linear_combination r1 - r2 :
      (z₁ - z₂) * (a * (z₁ + z₂) + b) = 0)).resolve_left h12'
    linear_combination h
  exact ⟨hb, by linear_combination r1 - z₁ * hb⟩

/-- A \((2, 2)\)-biquadratic polynomial that vanishes identically on \(\mathbb{C}^2\) has all
nine coefficients equal to zero. -/
theorem biquad_coeff_eq_zero_of_eval_eq_zero {c : Fin 3 → Fin 3 → ℂ}
    (h : ∀ x y : ℂ, biquadEval c x y = 0) : ∀ a b : Fin 3, c a b = 0 := by
  have hx : ∀ y : ℂ,
      (c 2 2 * y ^ 2 + c 2 1 * y + c 2 0 = 0) ∧
      (c 1 2 * y ^ 2 + c 1 1 * y + c 1 0 = 0) ∧
      (c 0 2 * y ^ 2 + c 0 1 * y + c 0 0 = 0) := fun y ↦
    quad_eq_zero_of_three_roots (z₀ := 0) (z₁ := 1) (z₂ := -1)
      (by norm_num) (by norm_num) (by norm_num) (h 0 y) (h 1 y) (h (-1) y)
  have h2 := quad_eq_zero_of_three_roots (z₀ := 0) (z₁ := 1) (z₂ := -1)
    (by norm_num) (by norm_num) (by norm_num) (hx 0).1 (hx 1).1 (hx (-1)).1
  have h1 := quad_eq_zero_of_three_roots (z₀ := 0) (z₁ := 1) (z₂ := -1)
    (by norm_num) (by norm_num) (by norm_num) (hx 0).2.1 (hx 1).2.1 (hx (-1)).2.1
  have h0 := quad_eq_zero_of_three_roots (z₀ := 0) (z₁ := 1) (z₂ := -1)
    (by norm_num) (by norm_num) (by norm_num) (hx 0).2.2 (hx 1).2.2 (hx (-1)).2.2
  intro a b; fin_cases a <;> fin_cases b
  exacts [h0.2.2, h0.2.1, h0.1, h1.2.2, h1.2.1, h1.1, h2.2.2, h2.2.1, h2.1]

/-! ### Connected \(4\)-vertex graph trichotomy -/

private lemma exists_fourth_fin4 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have hcard : ({a, b, c} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hne : ({a, b, c} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, d ∉ ({a, b, c} : Finset (Fin 4)) := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_of_forall hall)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  exact ⟨d, hd.1, hd.2.1, hd.2.2⟩

/-- Four pairwise distinct elements of \(\operatorname{Fin} 4\) exhaust \(\operatorname{Fin} 4\). -/
lemma fin4_cases_four {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (x : Fin 4) :
    x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ := by
  have h1 : v₀.val ≠ v₁.val := fun h ↦ h01 (Fin.ext h)
  have h2 : v₀.val ≠ v₂.val := fun h ↦ h02 (Fin.ext h)
  have h3 : v₀.val ≠ v₃.val := fun h ↦ h03 (Fin.ext h)
  have h4 : v₁.val ≠ v₂.val := fun h ↦ h12 (Fin.ext h)
  have h5 : v₁.val ≠ v₃.val := fun h ↦ h13 (Fin.ext h)
  have h6 : v₂.val ≠ v₃.val := fun h ↦ h23 (Fin.ext h)
  rcases show x.val = v₀.val ∨ x.val = v₁.val ∨
      x.val = v₂.val ∨ x.val = v₃.val by omega with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- Reindexing a sum over \(\operatorname{Fin} 4\) along four pairwise distinct elements. -/
lemma fin4_sum_cyc {α : Type*} [AddCommMonoid α] {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (f : Fin 4 → α) :
    ∑ k : Fin 4, f k = f v₀ + f v₁ + f v₂ + f v₃ := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {v₀, v₁, v₂, v₃} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin4_cases_four h01 h02 h03 h12 h13 h23 x
  rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  abel

/-- **Connected \(4\)-vertex graph trichotomy.** Every irreflexive, symmetric, connected graph on
\(\operatorname{Fin} 4\) admits pairwise distinct vertices \((v_0, v_1, v_2, v_3)\) realizing one
of three exhaustive cases:
1. \(v_0\) has degree \(1\) with unique neighbor \(v_1\), and \(v_1 \sim v_2\);
2. the graph is the \(4\)-cycle \(C_4\) (\(v_0 - v_1 - v_2 - v_3 - v_0\) with non-edges
   \(v_0 \not\sim v_2\) and \(v_1 \not\sim v_3\));
3. the graph contains a diamond \(K_4 - e\) in which both \(v_1\) and \(v_3\) are adjacent to all
   three other vertices. -/
theorem fin4_connected_deg1_or_c4_or_diamond {adj : Fin 4 → Fin 4 → Prop}
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (hconn : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, adj i j) :
    (∃ v₀ v₁ v₂ v₃ : Fin 4,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      adj v₀ v₁ ∧ adj v₁ v₂ ∧ ¬ adj v₀ v₂ ∧ ¬ adj v₀ v₃) ∨
    (∃ v₀ v₁ v₂ v₃ : Fin 4,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      adj v₀ v₁ ∧ adj v₁ v₂ ∧ adj v₂ v₃ ∧ adj v₃ v₀ ∧ ¬ adj v₀ v₂ ∧ ¬ adj v₁ v₃) ∨
    (∃ v₀ v₁ v₂ v₃ : Fin 4,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      adj v₀ v₁ ∧ adj v₁ v₂ ∧ adj v₂ v₃ ∧ adj v₃ v₀ ∧ adj v₁ v₃) := by
  by_cases hdeg1 : ∃ v₀ v₁ : Fin 4, adj v₀ v₁ ∧ ∀ w : Fin 4, adj v₀ w → w = v₁
  · obtain ⟨v₀, v₁, e01, huniq⟩ := hdeg1
    have h01 : v₀ ≠ v₁ := fun h ↦ hirr v₀ (h ▸ e01)
    have hS01_ne : ({v₀, v₁} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin] at hc; omega
    obtain ⟨x, hx, v₂, hv₂not, ex2⟩ := hconn {v₀, v₁} ⟨v₀, by simp⟩ hS01_ne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hv₂not
    have e12 : adj v₁ v₂ := by
      rcases hx with rfl | rfl
      · exact absurd (huniq v₂ ex2) hv₂not.2
      · exact ex2
    obtain ⟨v₃, h30, h31, h32⟩ := exists_fourth_fin4 h01 (Ne.symm hv₂not.1) (Ne.symm hv₂not.2)
    exact Or.inl ⟨v₀, v₁, v₂, v₃, h01, Ne.symm hv₂not.1, h30.symm, Ne.symm hv₂not.2, h31.symm,
      h32.symm, e01, e12, fun h ↦ hv₂not.2 (huniq v₂ h), fun h ↦ h31 (huniq v₃ h)⟩
  · push Not at hdeg1
    have htwo : ∀ u : Fin 4, ∃ w₁ w₂ : Fin 4, w₁ ≠ w₂ ∧ adj u w₁ ∧ adj u w₂ := by
      intro u
      have hne : ({u} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
        have hc := congrArg Finset.card h
        rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega
      obtain ⟨x, hx, w₁, _, exw₁⟩ := hconn {u} ⟨u, by simp⟩ hne
      rw [Finset.mem_singleton] at hx; subst x
      obtain ⟨w₂, euw₂, hne12⟩ := hdeg1 u w₁ exw₁
      exact ⟨w₁, w₂, Ne.symm hne12, exw₁, euw₂⟩
    by_cases hdeg3 : ∃ v₁ a b c : Fin 4,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj v₁ a ∧ adj v₁ b ∧ adj v₁ c
    · obtain ⟨v₁, a, b, c, hab, hac, hbc, e1a, e1b, e1c⟩ := hdeg3
      have h1a : v₁ ≠ a := fun h ↦ hirr v₁ (h ▸ e1a)
      have h1b : v₁ ≠ b := fun h ↦ hirr v₁ (h ▸ e1b)
      have h1c : v₁ ≠ c := fun h ↦ hirr v₁ (h ▸ e1c)
      have hother : ∀ u : Fin 4, u ≠ v₁ → ∃ w : Fin 4, w ≠ v₁ ∧ adj u w := by
        intro u huv₁
        obtain ⟨w₁, w₂, hw12, eu1, eu2⟩ := htwo u
        by_cases h1 : w₁ = v₁
        · exact ⟨w₂, fun h2 ↦ hw12 (h1.trans h2.symm), eu2⟩
        · exact ⟨w₁, h1, eu1⟩
      have hcases : ∀ x : Fin 4, x ≠ v₁ → x = a ∨ x = b ∨ x = c := fun x hxv₁ ↦ by
        rcases fin4_cases_four h1a h1b h1c hab hac hbc x with rfl | h | h | h
        · exact absurd rfl hxv₁
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      obtain ⟨wa, hwa1, eawa⟩ := hother a h1a.symm
      obtain ⟨wb, hwb1, ebwb⟩ := hother b h1b.symm
      obtain ⟨wc, hwc1, ecwc⟩ := hother c h1c.symm
      rcases hcases wa hwa1 with hwa | hwa | hwa
      · exact absurd (hwa ▸ eawa) (hirr a)
      · rw [hwa] at eawa
        rcases hcases wc hwc1 with hwc | hwc | hwc
        · rw [hwc] at ecwc
          exact Or.inr (Or.inr ⟨b, v₁, c, a, h1b.symm, hbc, hab.symm, h1c, h1a, hac.symm,
            hsym _ _ e1b, e1c, ecwc, eawa, e1a⟩)
        · rw [hwc] at ecwc
          exact Or.inr (Or.inr ⟨a, v₁, c, b, h1a.symm, hac, hab, h1c, h1b, hbc.symm,
            hsym _ _ e1a, e1c, ecwc, hsym _ _ eawa, e1b⟩)
        · exact absurd (hwc ▸ ecwc) (hirr c)
      · rw [hwa] at eawa
        rcases hcases wb hwb1 with hwb | hwb | hwb
        · rw [hwb] at ebwb
          exact Or.inr (Or.inr ⟨b, v₁, c, a, h1b.symm, hbc, hab.symm, h1c, h1a, hac.symm,
            hsym _ _ e1b, e1c, hsym _ _ eawa, hsym _ _ ebwb, e1a⟩)
        · exact absurd (hwb ▸ ebwb) (hirr b)
        · rw [hwb] at ebwb
          exact Or.inr (Or.inr ⟨a, v₁, b, c, h1a.symm, hab, hac, h1b, h1c, hbc,
            hsym _ _ e1a, e1b, ebwb, hsym _ _ eawa, e1c⟩)
    · push Not at hdeg3
      obtain ⟨v₁, v₃, hv13, e01, e03⟩ := htwo 0
      have h01 : (0 : Fin 4) ≠ v₁ := fun h ↦ hirr 0 (h ▸ e01)
      have h03 : (0 : Fin 4) ≠ v₃ := fun h ↦ hirr 0 (h ▸ e03)
      obtain ⟨v₂, h20, h21, h23⟩ := exists_fourth_fin4 h01 h03 hv13
      have hnot02 : ¬ adj 0 v₂ := fun e02 ↦ hdeg3 0 v₁ v₃ v₂ hv13 h21.symm h23.symm e01 e03 e02
      obtain ⟨w₁, w₂, hw12, e2w1, e2w2⟩ := htwo v₂
      have hw_in : ∀ w : Fin 4, adj v₂ w → w = v₁ ∨ w = v₃ := fun w e2w ↦ by
        rcases fin4_cases_four h01 h20.symm h03 h21.symm hv13 h23 w with hw | hw | hw | hw
        · exact absurd (hsym _ _ (hw ▸ e2w)) hnot02
        · exact Or.inl hw
        · exact absurd (hw ▸ e2w) (hirr v₂)
        · exact Or.inr hw
      have h12_23 : adj v₁ v₂ ∧ adj v₂ v₃ := by
        rcases hw_in w₁ e2w1 with rfl | rfl <;> rcases hw_in w₂ e2w2 with rfl | rfl
        · exact absurd rfl hw12
        · exact ⟨hsym _ _ e2w1, e2w2⟩
        · exact ⟨hsym _ _ e2w2, e2w1⟩
        · exact absurd rfl hw12
      have hnot13 : ¬ adj v₁ v₃ := fun e13 ↦
        hdeg3 v₁ 0 v₂ v₃ h20.symm h03 h23 (hsym _ _ e01) h12_23.1 e13
      exact Or.inr (Or.inl ⟨0, v₁, v₂, v₃, h01, h20.symm, h03, h21.symm, hv13, h23,
        e01, h12_23.1, h12_23.2, hsym _ _ e03, hnot02, hnot13⟩)

/-! ### Diamond vanishing and \(C_4\) biquadratic classification -/

/-- **Diamond vanishing for \((2, 2)\)-biquadratics.** If \(M(x, y) = \sum_{a,b \le 2} c_{ab}
x^a y^b\) has \(c_{20} = c_{02} = 0\) and vanishes at \((t_i, t_j)\) along the directed edges of
a diamond with hubs \(v_1, v_3\) (for pairwise distinct nonzero real \(t_0, t_1, t_2, t_3\)), then
every coefficient \(c_{ab}\) vanishes. -/
theorem biquad_eq_zero_of_diamond {c : Fin 3 → Fin 3 → ℂ} (hc20 : c 2 0 = 0) (hc02 : c 0 2 = 0)
    {t : Fin 4 → ℝ} (ht_inj : Function.Injective t) (ht_ne : ∀ j, t j ≠ 0)
    {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e01 : biquadEval c (t v₀) (t v₁) = 0) (e21 : biquadEval c (t v₂) (t v₁) = 0)
    (e31 : biquadEval c (t v₃) (t v₁) = 0) (e03 : biquadEval c (t v₀) (t v₃) = 0)
    (e13 : biquadEval c (t v₁) (t v₃) = 0) (e23 : biquadEval c (t v₂) (t v₃) = 0)
    (e10 : biquadEval c (t v₁) (t v₀) = 0) :
    ∀ a b : Fin 3, c a b = 0 := by
  have hne : ∀ u w : Fin 4, u ≠ w → (t u : ℂ) ≠ (t w : ℂ) := fun u w huw h ↦
    huw (ht_inj (Complex.ofReal_injective h))
  have hy1 := quad_eq_zero_of_three_roots (hne v₀ v₂ h02) (hne v₀ v₃ h03) (hne v₂ v₃ h23)
    e01 e21 e31
  have hy3 := quad_eq_zero_of_three_roots (hne v₀ v₁ h01) (hne v₀ v₂ h02) (hne v₁ v₂ h12)
    e03 e13 e23
  obtain ⟨hc21_eq, hc20_eq⟩ := quad_two_roots (hne v₁ v₃ h13) hy1.1 hy3.1
  obtain ⟨hc11_eq, hc10_eq⟩ := quad_two_roots (hne v₁ v₃ h13) hy1.2.1 hy3.2.1
  obtain ⟨hc01_eq, hc00_eq⟩ := quad_two_roots (hne v₁ v₃ h13) hy1.2.2 hy3.2.2
  have hc01 : c 0 1 = 0 := by rw [hc01_eq, hc02]; ring
  have hc00 : c 0 0 = 0 := by rw [hc00_eq, hc02]; ring
  have ht1_ne : (t v₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_ne v₁)
  have ht3_ne : (t v₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_ne v₃)
  have hc22 : c 2 2 = 0 := by
    rw [hc20] at hc20_eq
    exact (mul_eq_zero.mp hc20_eq.symm).resolve_right (mul_ne_zero ht1_ne ht3_ne)
  have hc21 : c 2 1 = 0 := by rw [hc21_eq, hc22]; ring
  have hc12 : c 1 2 = 0 := by
    have hfac : biquadEval c (t v₁) (t v₀) =
        c 1 2 * (t v₁ : ℂ) * ((t v₀ : ℂ) - (t v₁ : ℂ)) * ((t v₀ : ℂ) - (t v₃ : ℂ)) := by
      simp only [biquadEval, hc22, hc21, hc20, hc02, hc01, hc00, hc11_eq, hc10_eq]; ring
    rw [hfac] at e10
    have hnz : (t v₁ : ℂ) * ((t v₀ : ℂ) - (t v₁ : ℂ)) * ((t v₀ : ℂ) - (t v₃ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ht1_ne (sub_ne_zero.mpr (hne v₀ v₁ h01)))
        (sub_ne_zero.mpr (hne v₀ v₃ h03))
    exact (mul_eq_zero.mp (by
      linear_combination e10 : c 1 2 *
        ((t v₁ : ℂ) * ((t v₀ : ℂ) - (t v₁ : ℂ)) * ((t v₀ : ℂ) - (t v₃ : ℂ))) = 0)).resolve_right
      hnz
  have hc11 : c 1 1 = 0 := by rw [hc11_eq, hc12]; ring
  have hc10 : c 1 0 = 0 := by rw [hc10_eq, hc12]; ring
  intro a b; fin_cases a <;> fin_cases b
  exacts [hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22]

/-- **\(C_4\) biquadratic classification.** Every \((2, 2)\)-biquadratic polynomial
\(M(x, y) = \sum_{a, b \le 2} c_{ab} x^a y^b\) with \(c_{20} = 0\) vanishing on the directed
edges of the \(4\)-cycle \(v_0 - v_1 - v_2 - v_3 - v_0\) (at pairwise distinct positive real
\(t_0, t_1, t_2, t_3\)) equals \(\kappa (P_1 Q_0(x) Q_0(y) - P_0 Q_1(x) Q_1(y))\) for some
scalar \(\kappa \in \mathbb{C}\), and explicitly determines the seven remaining coefficients
\(c_{22}, c_{21}, c_{12}, c_{11}, c_{10}, c_{01}, c_{00}\). -/
theorem biquad_eq_c4_canonical {c : Fin 3 → Fin 3 → ℂ} (hc20 : c 2 0 = 0)
    {t : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (e01 : biquadEval c (t v₀) (t v₁) = 0) (e10 : biquadEval c (t v₁) (t v₀) = 0)
    (e12 : biquadEval c (t v₁) (t v₂) = 0) (e21 : biquadEval c (t v₂) (t v₁) = 0)
    (e23 : biquadEval c (t v₂) (t v₃) = 0)
    (e30 : biquadEval c (t v₃) (t v₀) = 0) (e03 : biquadEval c (t v₀) (t v₃) = 0) :
    let S₀ : ℂ := (t v₀ : ℂ) + (t v₂ : ℂ)
    let P₀ : ℂ := (t v₀ : ℂ) * (t v₂ : ℂ)
    let S₁ : ℂ := (t v₁ : ℂ) + (t v₃ : ℂ)
    let P₁ : ℂ := (t v₁ : ℂ) * (t v₃ : ℂ)
    ∃ κ : ℂ,
      (∀ x y : ℂ, biquadEval c x y =
        κ * (P₁ * ((x - (t v₀ : ℂ)) * (x - (t v₂ : ℂ))) * ((y - (t v₀ : ℂ)) * (y - (t v₂ : ℂ))) -
             P₀ * ((x - (t v₁ : ℂ)) * (x - (t v₃ : ℂ))) * ((y - (t v₁ : ℂ)) * (y - (t v₃ : ℂ))))) ∧
      c 2 2 = κ * (P₁ - P₀) ∧
      c 2 1 = κ * (P₀ * S₁ - P₁ * S₀) ∧
      c 1 2 = κ * (P₀ * S₁ - P₁ * S₀) ∧
      c 1 1 = κ * (P₁ * S₀ ^ 2 - P₀ * S₁ ^ 2) ∧
      c 1 0 = κ * (P₀ * P₁ * (S₁ - S₀)) ∧
      c 0 1 = κ * (P₀ * P₁ * (S₁ - S₀)) ∧
      c 0 0 = κ * (P₀ * P₁ * (P₀ - P₁)) := by
  intro S₀ P₀ S₁ P₁
  have hne : ∀ u w : Fin 4, u ≠ w → (t u : ℂ) ≠ (t w : ℂ) := fun u w huw h ↦
    huw (ht_inj (Complex.ofReal_injective h))
  let Q₀ : ℂ → ℂ := fun z ↦ (z - (t v₀ : ℂ)) * (z - (t v₂ : ℂ))
  let Q₁ : ℂ → ℂ := fun z ↦ (z - (t v₁ : ℂ)) * (z - (t v₃ : ℂ))
  have hQ₀1 : Q₀ (t v₁) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hne v₁ v₀ h01.symm)) (sub_ne_zero.mpr (hne v₁ v₂ h12))
  have hQ₁0 : Q₁ (t v₀) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hne v₀ v₁ h01)) (sub_ne_zero.mpr (hne v₀ v₃ h03))
  let lam₀ : ℂ := biquadEval c (t v₁) (t v₁) / (Q₀ (t v₁)) ^ 2
  let lam₁ : ℂ := biquadEval c (t v₀) (t v₀) / (Q₁ (t v₀)) ^ 2
  let d : Fin 3 → Fin 3 → ℂ := fun a b ↦
    c a b -
      (lam₀ * (if a = 2 then 1 else if a = 1 then -S₀ else P₀) *
              (if b = 2 then 1 else if b = 1 then -S₀ else P₀) +
       lam₁ * (if a = 2 then 1 else if a = 1 then -S₁ else P₁) *
              (if b = 2 then 1 else if b = 1 then -S₁ else P₁))
  have hd_eval : ∀ x y : ℂ, biquadEval d x y =
      biquadEval c x y - lam₀ * Q₀ x * Q₀ y - lam₁ * Q₁ x * Q₁ y := fun x y ↦ by
    simp only [biquadEval, d, Q₀, Q₁, S₀, P₀, S₁, P₁]
    norm_num
    ring
  have hd_edge : ∀ x y : ℂ, biquadEval c x y = 0 → Q₀ x * Q₀ y = 0 → Q₁ x * Q₁ y = 0 →
      biquadEval d x y = 0 := fun x y h1 h2 h3 ↦ by
    rw [hd_eval, h1]; linear_combination -lam₀ * h2 - lam₁ * h3
  have hd01 : biquadEval d (t v₀) (t v₁) = 0 :=
    hd_edge _ _ e01 (by simp [Q₀]) (by simp [Q₁])
  have hd10 : biquadEval d (t v₁) (t v₀) = 0 :=
    hd_edge _ _ e10 (by simp [Q₀]) (by simp [Q₁])
  have hd12 : biquadEval d (t v₁) (t v₂) = 0 :=
    hd_edge _ _ e12 (by simp [Q₀]) (by simp [Q₁])
  have hd21 : biquadEval d (t v₂) (t v₁) = 0 :=
    hd_edge _ _ e21 (by simp [Q₀]) (by simp [Q₁])
  have hd23 : biquadEval d (t v₂) (t v₃) = 0 :=
    hd_edge _ _ e23 (by simp [Q₀]) (by simp [Q₁])
  have hd30 : biquadEval d (t v₃) (t v₀) = 0 :=
    hd_edge _ _ e30 (by simp [Q₀]) (by simp [Q₁])
  have hd03 : biquadEval d (t v₀) (t v₃) = 0 :=
    hd_edge _ _ e03 (by simp [Q₀]) (by simp [Q₁])
  have hd00 : biquadEval d (t v₀) (t v₀) = 0 := by
    rw [hd_eval]; simp only [Q₀, sub_self, zero_mul, mul_zero, sub_zero, lam₁]
    have hsq : Q₁ (t v₀) ^ 2 ≠ 0 := pow_ne_zero 2 hQ₁0
    field_simp [hsq]; ring
  have hd11 : biquadEval d (t v₁) (t v₁) = 0 := by
    rw [hd_eval]; simp only [Q₁, sub_self, zero_mul, mul_zero, sub_zero, lam₀]
    have hsq : Q₀ (t v₁) ^ 2 ≠ 0 := pow_ne_zero 2 hQ₀1
    field_simp [hsq]; ring
  have hbiquad_y : ∀ x y : ℂ, biquadEval d x y =
      (d 2 2 * x ^ 2 + d 1 2 * x + d 0 2) * y ^ 2 +
      (d 2 1 * x ^ 2 + d 1 1 * x + d 0 1) * y +
      (d 2 0 * x ^ 2 + d 1 0 * x + d 0 0) := fun x y ↦ by simp only [biquadEval]; ring
  have hdx0 : ∀ y : ℂ, biquadEval d (t v₀) y = 0 := by
    have hq := quad_eq_zero_of_three_roots (hne v₀ v₁ h01) (hne v₀ v₃ h03) (hne v₁ v₃ h13)
      (by rw [← hbiquad_y]; exact hd00) (by rw [← hbiquad_y]; exact hd01)
      (by rw [← hbiquad_y]; exact hd03)
    intro y; rw [hbiquad_y, hq.1, hq.2.1, hq.2.2]; ring
  have hdy0 : ∀ x : ℂ, biquadEval d x (t v₀) = 0 := by
    have hq := quad_eq_zero_of_three_roots (hne v₀ v₁ h01) (hne v₀ v₃ h03) (hne v₁ v₃ h13)
      hd00 hd10 hd30
    intro x; simp only [biquadEval, hq.1, hq.2.1, hq.2.2]; ring
  have hdx1 : ∀ y : ℂ, biquadEval d (t v₁) y = 0 := by
    have hq := quad_eq_zero_of_three_roots (hne v₀ v₁ h01) (hne v₀ v₂ h02) (hne v₁ v₂ h12)
      (by rw [← hbiquad_y]; exact hd10) (by rw [← hbiquad_y]; exact hd11)
      (by rw [← hbiquad_y]; exact hd12)
    intro y; rw [hbiquad_y, hq.1, hq.2.1, hq.2.2]; ring
  have hdx2 : ∀ y : ℂ, biquadEval d (t v₂) y = 0 := by
    have hq := quad_eq_zero_of_three_roots (hne v₀ v₁ h01) (hne v₀ v₃ h03) (hne v₁ v₃ h13)
      (by rw [← hbiquad_y]; exact hdy0 (t v₂)) (by rw [← hbiquad_y]; exact hd21)
      (by rw [← hbiquad_y]; exact hd23)
    intro y; rw [hbiquad_y, hq.1, hq.2.1, hq.2.2]; ring
  have hd_zero : ∀ x y : ℂ, biquadEval d x y = 0 := fun x y ↦ by
    have hq := quad_eq_zero_of_three_roots (hne v₀ v₁ h01) (hne v₀ v₂ h02) (hne v₁ v₂ h12)
      (hdx0 y) (hdx1 y) (hdx2 y)
    simp only [biquadEval, hq.1, hq.2.1, hq.2.2]; ring
  have hd_coeff : ∀ a b : Fin 3, d a b = 0 := biquad_coeff_eq_zero_of_eval_eq_zero hd_zero
  have hd20 : lam₀ * P₀ + lam₁ * P₁ = 0 := by
    have h := hd_coeff 2 0
    simp only [d, hc20] at h
    norm_num at h
    linear_combination -h
  have hP₁_ne : P₁ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ht_pos v₁).ne')
      (Complex.ofReal_ne_zero.mpr (ht_pos v₃).ne')
  let κ : ℂ := lam₀ / P₁
  have hlam₀ : lam₀ = κ * P₁ := by simp only [κ, div_mul_cancel₀ _ hP₁_ne]
  have hlam₁ : lam₁ = -(κ * P₀) := by
    have h1 : lam₁ * P₁ = -(κ * P₀) * P₁ := by linear_combination hd20 - P₀ * hlam₀
    exact mul_right_cancel₀ hP₁_ne h1
  have hceval : ∀ x y : ℂ, biquadEval c x y = κ * (P₁ * Q₀ x * Q₀ y - P₀ * Q₁ x * Q₁ y) := by
    intro x y
    have h0 := hd_zero x y
    rw [hd_eval, hlam₀, hlam₁] at h0
    linear_combination h0
  have hceq : ∀ a b : Fin 3, c a b =
      κ * (P₁ * (if a = 2 then 1 else if a = 1 then -S₀ else P₀) *
                (if b = 2 then 1 else if b = 1 then -S₀ else P₀) -
           P₀ * (if a = 2 then 1 else if a = 1 then -S₁ else P₁) *
                (if b = 2 then 1 else if b = 1 then -S₁ else P₁)) := fun a b ↦ by
    have h0 := hd_coeff a b
    simp only [d, hlam₀, hlam₁] at h0
    linear_combination h0
  refine ⟨κ, hceval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hceq 2 2
  · have h := hceq 2 1; norm_num at h; linear_combination h
  · have h := hceq 1 2; norm_num at h; linear_combination h
  · have h := hceq 1 1; norm_num at h; linear_combination h
  · have h := hceq 1 0; norm_num at h; linear_combination h
  · have h := hceq 0 1; norm_num at h; linear_combination h
  · have h := hceq 0 0; norm_num at h; linear_combination h

end Kraus

end
