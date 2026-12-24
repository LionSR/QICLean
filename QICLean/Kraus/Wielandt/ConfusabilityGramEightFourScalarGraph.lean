/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Analysis.Complex.Basic

/-!
# Graph classification and \(P_4 / C_4\) eliminations for the Hermitian-middle scalar branch

Supplies the \(4\)-vertex connected max-degree-\(2\) graph classification and the elementary
eliminations of both resulting support graphs (\(P_4\) and \(C_4\)) in the Hermitian-middle
scalar \((8, 4)\) branch:

1. **Graph classification on \(\operatorname{Fin} 4\):** every irreflexive symmetric connected
   graph on \(4\) vertices with maximum degree at most \(2\) is isomorphic to \(P_4\) or \(C_4\).
2. **\(P_4\) elimination:** along a path \(v_0 - v_1 - v_2 - v_3\), the off-diagonal Gram
   identities \((L_1^\dagger L_1)_{v_0 v_2} = (N_1^\dagger N_1)_{v_0 v_2} = 0\) force a common
   coordinate eigenvector of \((L_1, M_1)\) or \((M_1, N_1)\), contradicting constant rank \(4\).
3. **\(C_4\) elimination:** along a \(4\)-cycle \(v_0 - v_1 - v_2 - v_3 - v_0\), Vieta
   relations on the quadratic resultant force \(\gamma' = -\beta\), \(m_{v_2} = -m_{v_0}\),
   \(m_{v_3} = -m_{v_1}\), \(\beta \in \mathbb{R}\), \(\beta' = -\bar{\gamma}\),
   \(|\gamma|^2 = 1 + \beta^2\), and \(\operatorname{Re}(c_L) \neq 0\); substituting the
   off-diagonal relation into \((L_1^\dagger L_1)_{w_0 w_2} = (N_1^\dagger N_1)_{w_0 w_2} = 0\)
   forces an edge weight to vanish, contradiction.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the \(P_4\) and \(C_4\)
support-graph eliminations for the complete scalar \((8, 4)\) Gram-span closure; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.fin4_connected_maxDeg_two`
* `Kraus.not_p4_hermitian_middle_of_eq_eight_four`
* `Kraus.not_c4_hermitian_middle_of_eq_eight_four`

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

/-! ### Sum permutation and \(4\)-vertex graph classification -/

private lemma fin4_sum_perm {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (f : Fin 4 → ℂ) :
    ∑ k : Fin 4, f k = f v₀ + f v₁ + f v₂ + f v₃ := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {v₀, v₁, v₂, v₃} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h1 : v₀.val ≠ v₁.val := fun h ↦ h01 (Fin.ext h)
    have h2 : v₀.val ≠ v₂.val := fun h ↦ h02 (Fin.ext h)
    have h3 : v₀.val ≠ v₃.val := fun h ↦ h03 (Fin.ext h)
    have h4 : v₁.val ≠ v₂.val := fun h ↦ h12 (Fin.ext h)
    have h5 : v₁.val ≠ v₃.val := fun h ↦ h13 (Fin.ext h)
    have h6 : v₂.val ≠ v₃.val := fun h ↦ h23 (Fin.ext h)
    rcases show x.val = v₀.val ∨ x.val = v₁.val ∨ x.val = v₂.val ∨ x.val = v₃.val by omega with
      h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]; ring

/-- **Classification of connected max-degree-\(2\) graphs on \(4\) vertices.** Every irreflexive,
symmetric, connected graph on \(\operatorname{Fin} 4\) in which every vertex has degree at most
\(2\) admits an ordering \((v_0, v_1, v_2, v_3)\) forming either the path \(P_4\) or the cycle
\(C_4\). -/
theorem fin4_connected_maxDeg_two {adj : Fin 4 → Fin 4 → Prop}
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (hconn : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, adj i j)
    (hdeg2 : ∀ i j₁ j₂ j₃ : Fin 4, j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      adj i j₁ → adj i j₂ → adj i j₃ → False) :
    ∃ v₀ v₁ v₂ v₃ : Fin 4,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      adj v₀ v₁ ∧ adj v₁ v₂ ∧ adj v₂ v₃ ∧ ¬ adj v₀ v₂ ∧ ¬ adj v₁ v₃ ∧
      (¬ adj v₀ v₃ ∨ adj v₀ v₃) := by
  have hex4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := fun a b c hab hac hbc ↦ by
    have hcard : ({a, b, c} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hne : ({a, b, c} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
      rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
    obtain ⟨d, hd⟩ : ∃ d : Fin 4, d ∉ ({a, b, c} : Finset (Fin 4)) := by
      by_contra hall; push Not at hall; exact hne (Finset.eq_univ_of_forall hall)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
  by_cases hdeg1 : ∃ v₀ v₁ : Fin 4, adj v₀ v₁ ∧ ∀ w : Fin 4, adj v₀ w → w = v₁
  · obtain ⟨v₀, v₁, h01, huniq⟩ := hdeg1
    have hv01 : v₀ ≠ v₁ := fun h ↦ hirr v₀ (h ▸ h01)
    have hS01_ne : ({v₀, v₁} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem (by simp [hv01]), Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin] at hc; omega
    obtain ⟨x, hx, v₂, hv₂not, hxv₂⟩ := hconn {v₀, v₁} ⟨v₀, by simp⟩ hS01_ne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hv₂not
    have h12 : adj v₁ v₂ := by
      rcases hx with rfl | rfl
      · exact absurd (huniq v₂ hxv₂) hv₂not.2
      · exact hxv₂
    obtain ⟨v₃, hv₃0, hv₃1, hv₃2⟩ :=
      hex4 v₀ v₁ v₂ hv01 (Ne.symm hv₂not.1) (Ne.symm hv₂not.2)
    have hnot02 : ¬ adj v₀ v₂ := fun h ↦ hv₂not.2 (huniq v₂ h)
    have hnot03 : ¬ adj v₀ v₃ := fun h ↦ hv₃1 (huniq v₃ h)
    have hnot13 : ¬ adj v₁ v₃ := fun h ↦
      hdeg2 v₁ v₀ v₂ v₃ (Ne.symm hv₂not.1) hv₃0.symm hv₃2.symm (hsym _ _ h01) h12 h
    have hS012_ne : ({v₀, v₁, v₂} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
      have := Finset.mem_univ v₃; rw [← h] at this; simp [hv₃0, hv₃1, hv₃2] at this
    obtain ⟨y, hy, z, hznot, hyz⟩ := hconn {v₀, v₁, v₂} ⟨v₀, by simp⟩ hS012_ne
    have hzv₃ : z = v₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
      have h1 : v₀.val ≠ v₁.val := fun h ↦ hv01 (Fin.ext h)
      have h2 : v₀.val ≠ v₂.val := fun h ↦ hv₂not.1 (Fin.ext h.symm)
      have h3 : v₁.val ≠ v₂.val := fun h ↦ hv₂not.2 (Fin.ext h.symm)
      have h4 : v₃.val ≠ v₀.val := fun h ↦ hv₃0 (Fin.ext h)
      have h5 : v₃.val ≠ v₁.val := fun h ↦ hv₃1 (Fin.ext h)
      have h6 : v₃.val ≠ v₂.val := fun h ↦ hv₃2 (Fin.ext h)
      have h7 : z.val ≠ v₀.val := fun h ↦ hznot.1 (Fin.ext h)
      have h8 : z.val ≠ v₁.val := fun h ↦ hznot.2.1 (Fin.ext h)
      have h9 : z.val ≠ v₂.val := fun h ↦ hznot.2.2 (Fin.ext h)
      exact Fin.ext (by omega)
    subst hzv₃
    have h23 : adj v₂ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact absurd hyz hnot03
      · exact absurd hyz hnot13
      · exact hyz
    exact ⟨v₀, v₁, v₂, z, hv01, Ne.symm hv₂not.1, hv₃0.symm, Ne.symm hv₂not.2,
      hv₃1.symm, hv₃2.symm, h01, h12, h23, hnot02, hnot13, Or.inl hnot03⟩
  · push Not at hdeg1
    have htwo : ∀ u : Fin 4, ∃ w₁ w₂ : Fin 4, w₁ ≠ w₂ ∧ adj u w₁ ∧ adj u w₂ := by
      intro u
      have hne : ({u} : Finset (Fin 4)) ≠ Finset.univ := fun h ↦ by
        have hc := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_univ,
          Fintype.card_fin] at hc; omega
      obtain ⟨x, hx, w₁, _, hxw₁⟩ := hconn {u} ⟨u, by simp⟩ hne
      rw [Finset.mem_singleton] at hx; subst x
      obtain ⟨w₂, huw₂, hne12⟩ := hdeg1 u w₁ hxw₁
      exact ⟨w₁, w₂, Ne.symm hne12, hxw₁, huw₂⟩
    obtain ⟨v₁, v₃, hv13, h01, h03⟩ := htwo 0
    have hv01 : (0 : Fin 4) ≠ v₁ := fun h ↦ hirr 0 (h ▸ h01)
    have hv03 : (0 : Fin 4) ≠ v₃ := fun h ↦ hirr 0 (h ▸ h03)
    obtain ⟨v₂, hv20, hv21, hv23⟩ := hex4 0 v₁ v₃ hv01 hv03 hv13
    have hnot02 : ¬ adj 0 v₂ :=
      fun h ↦ hdeg2 0 v₁ v₃ v₂ hv13 hv21.symm hv23.symm h01 h03 h
    obtain ⟨w₁, w₂, hw12, h2w1, h2w2⟩ := htwo v₂
    have hw_in : ∀ w : Fin 4, adj v₂ w → w = v₁ ∨ w = v₃ := fun w h2w ↦ by
      have hw2 : w ≠ v₂ := fun h ↦ hirr v₂ (h ▸ h2w)
      have hw0 : w ≠ 0 := fun h ↦ hnot02 (hsym _ _ (h ▸ h2w))
      have h1 : (0 : ℕ) ≠ v₁.val := fun h ↦ hv01 (Fin.ext h)
      have h2 : (0 : ℕ) ≠ v₃.val := fun h ↦ hv03 (Fin.ext h)
      have h3 : v₁.val ≠ v₃.val := fun h ↦ hv13 (Fin.ext h)
      have h4 : v₂.val ≠ 0 := fun h ↦ hv20 (Fin.ext h)
      have h5 : v₂.val ≠ v₁.val := fun h ↦ hv21 (Fin.ext h)
      have h6 : v₂.val ≠ v₃.val := fun h ↦ hv23 (Fin.ext h)
      have h7 : w.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      have h8 : w.val ≠ v₂.val := fun h ↦ hw2 (Fin.ext h)
      rcases show w.val = v₁.val ∨ w.val = v₃.val by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have h12_23 : adj v₁ v₂ ∧ adj v₂ v₃ := by
      rcases hw_in w₁ h2w1 with rfl | rfl <;> rcases hw_in w₂ h2w2 with rfl | rfl
      · exact absurd rfl hw12
      · exact ⟨hsym _ _ h2w1, h2w2⟩
      · exact ⟨hsym _ _ h2w2, h2w1⟩
      · exact absurd rfl hw12
    have hnot13 : ¬ adj v₁ v₃ := fun h ↦
      hdeg2 v₁ 0 v₂ v₃ hv20.symm hv03 hv23 (hsym _ _ h01) h12_23.1 h
    exact ⟨0, v₁, v₂, v₃, hv01, hv20.symm, hv03, hv21.symm, hv13, hv23,
      h01, h12_23.1, h12_23.2, hnot02, hnot13, Or.inr h03⟩

/-! ### \(P_4\) and \(C_4\) eliminations -/

/-- **\(P_4\) elimination in the Hermitian-middle scalar \((8, 4)\) branch.** Along a path
\(v_0 - v_1 - v_2 - v_3\) in the support graph of \((L_1, N_1)\) with diagonal \(M_1\), the
off-diagonal Gram equations \((L_1^\dagger L_1)_{v_0 v_2} = (N_1^\dagger N_1)_{v_0 v_2} = 0\)
contradict the absence of common eigenvectors of \((\alpha M_1 + \beta L_1,
\alpha N_1 + \beta M_1)\). -/
theorem not_p4_hermitian_middle_of_eq_eight_four {L₁ M₁ N₁ : Mat4} {m : Fin 4 → ℝ}
    {v₀ v₁ v₂ v₃ : Fin 4}
    (hM₁_eq : M₁ = diagonal fun j ↦ (m j : ℂ))
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e12 : L₁ v₁ v₂ ≠ 0 ∨ N₁ v₁ v₂ ≠ 0)
    (hL02 : L₁ v₀ v₂ = 0) (hN02 : N₁ v₀ v₂ = 0)
    (hL20 : L₁ v₂ v₀ = 0) (hN20 : N₁ v₂ v₀ = 0)
    (hL30 : L₁ v₃ v₀ = 0) (hN30 : N₁ v₃ v₀ = 0)
    (hLL02 : (L₁ᴴ * L₁) v₀ v₂ = 0) (hNN02 : (N₁ᴴ * N₁) v₀ v₂ = 0)
    (hno_diag : ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (α • M₁ + β • L₁) *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (α • N₁ + β • M₁) *ᵥ v = ν • v))) : False := by
  rw [Matrix.mul_apply, fin4_sum_perm h01 h02 h03 h12 h13 h23] at hLL02 hNN02
  simp only [conjTranspose_apply, hL02, hL20, hL30, hN02, hN20, hN30, star_zero, mul_zero,
    zero_mul, zero_add, add_zero] at hLL02 hNN02
  have hcol_v3 : ∀ k : Fin 4, k ≠ v₀ → k ≠ v₁ → k ≠ v₂ → k = v₃ := by
    intro k hk0 hk1 hk2
    have h1 : v₀.val ≠ v₁.val := fun h ↦ h01 (Fin.ext h)
    have h2 : v₀.val ≠ v₂.val := fun h ↦ h02 (Fin.ext h)
    have h3 : v₀.val ≠ v₃.val := fun h ↦ h03 (Fin.ext h)
    have h4 : v₁.val ≠ v₂.val := fun h ↦ h12 (Fin.ext h)
    have h5 : v₁.val ≠ v₃.val := fun h ↦ h13 (Fin.ext h)
    have h6 : v₂.val ≠ v₃.val := fun h ↦ h23 (Fin.ext h)
    have h7 : k.val ≠ v₀.val := fun h ↦ hk0 (Fin.ext h)
    have h8 : k.val ≠ v₁.val := fun h ↦ hk1 (Fin.ext h)
    have h9 : k.val ≠ v₂.val := fun h ↦ hk2 (Fin.ext h)
    exact Fin.ext (by omega)
  let ev : Fin 4 → ℂ := Pi.single v₀ (1 : ℂ)
  have hev : ev ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [ev] using congrFun h0 v₀)
  have hMev : M₁ *ᵥ ev = (m v₀ : ℂ) • ev := by
    ext k; by_cases hk0 : k = v₀ <;> simp [ev, hM₁_eq, hk0]
  have hL10_ne : L₁ v₁ v₀ ≠ 0 := fun hL10 ↦ by
    refine hno_diag 0 1 (Or.inr one_ne_zero) ev hev
      ⟨⟨L₁ v₀ v₀, ?_⟩, ⟨(m v₀ : ℂ), ?_⟩⟩
    · simp only [zero_smul, zero_add, one_smul]; ext k
      simp only [ev, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk0 : k = v₀
      · subst hk0; simp
      · by_cases hk1 : k = v₁
        · subst hk1; simp [hL10, hk0]
        · by_cases hk2 : k = v₂
          · subst hk2; simp [hL20, hk0]
          · rw [hcol_v3 k hk0 hk1 hk2]; simp [hL30, h03.symm]
    · simpa using hMev
  have hN10_ne : N₁ v₁ v₀ ≠ 0 := fun hN10 ↦ by
    refine hno_diag 1 0 (Or.inl one_ne_zero) ev hev
      ⟨⟨(m v₀ : ℂ), ?_⟩, ⟨N₁ v₀ v₀, ?_⟩⟩
    · simpa using hMev
    · simp only [zero_smul, add_zero, one_smul]; ext k
      simp only [ev, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk0 : k = v₀
      · subst hk0; simp
      · by_cases hk1 : k = v₁
        · subst hk1; simp [hN10, hk0]
        · by_cases hk2 : k = v₂
          · subst hk2; simp [hN20, hk0]
          · rw [hcol_v3 k hk0 hk1 hk2]; simp [hN30, h03.symm]
  have hL12 : L₁ v₁ v₂ = 0 := (mul_eq_zero.mp hLL02).resolve_left (star_ne_zero.mpr hL10_ne)
  have hN12 : N₁ v₁ v₂ = 0 := (mul_eq_zero.mp hNN02).resolve_left (star_ne_zero.mpr hN10_ne)
  rcases e12 with h | h; exacts [h hL12, h hN12]

private theorem c4_hermitian_middle_opposite_pair_contradiction
    {L₁ N₁ : Mat4} {m : Fin 4 → ℝ} {β γ cL cN : ℂ}
    {adj : Fin 4 → Fin 4 → Prop}
    (hadj_def : ∀ i j, adj i j ↔ i ≠ j ∧ (L₁ i j ≠ 0 ∨ N₁ i j ≠ 0))
    (hadj_sym : ∀ i j, adj i j → adj j i)
    (hG23_off : ∀ i j : Fin 4, i ≠ j →
      ((m i : ℂ) + β * (m j : ℂ) - cL) * L₁ i j + (γ * (m j : ℂ) - cN) * N₁ i j = 0)
    (hnonedge_gram : ∀ a b : Fin 4, a ≠ b → ¬ adj a b →
      (L₁ᴴ * L₁) a b = 0 ∧ (N₁ᴴ * N₁) a b = 0)
    (hβ_real : star β = β) (hre_cL_ne : cL.re ≠ 0) :
    ∀ w₀ w₁ w₂ w₃ : Fin 4,
      w₀ ≠ w₁ → w₀ ≠ w₂ → w₀ ≠ w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      adj w₁ w₀ → adj w₁ w₂ → ¬ adj w₀ w₂ →
      (m w₂ : ℂ) = -(m w₀ : ℂ) → (m w₃ : ℂ) = -(m w₁ : ℂ) →
      (m w₁ : ℂ) ≠ 0 →
      (γ * (m w₀ : ℂ) - cN) ≠ 0 → (-(γ * (m w₀ : ℂ)) - cN) ≠ 0 → False := by
  intro w₀ w₁ w₂ w₃ hw01 hw02 hw03 hw12 hw13 hw23 ew10 ew12 hnw02 hmw2 hmw3 hmw1
    hden0 hden2
  obtain ⟨hLL02, hNN02⟩ := hnonedge_gram w₀ w₂ hw02 hnw02
  have hLN02 : L₁ w₀ w₂ = 0 ∧ N₁ w₀ w₂ = 0 :=
    ⟨by_contra fun hL ↦ hnw02 ((hadj_def _ _).mpr ⟨hw02, Or.inl hL⟩),
     by_contra fun hN ↦ hnw02 ((hadj_def _ _).mpr ⟨hw02, Or.inr hN⟩)⟩
  have hLN20 : L₁ w₂ w₀ = 0 ∧ N₁ w₂ w₀ = 0 :=
    ⟨by_contra fun hL ↦ hnw02 (hadj_sym _ _ ((hadj_def _ _).mpr ⟨hw02.symm, Or.inl hL⟩)),
     by_contra fun hN ↦ hnw02 (hadj_sym _ _ ((hadj_def _ _).mpr ⟨hw02.symm, Or.inr hN⟩))⟩
  rw [Matrix.mul_apply, fin4_sum_perm hw01 hw02 hw03 hw12 hw13 hw23] at hLL02 hNN02
  simp only [conjTranspose_apply, hLN02.1, hLN02.2, hLN20.1, hLN20.2, star_zero, mul_zero,
    zero_mul, zero_add, add_zero] at hLL02 hNN02
  have heq10 := hG23_off w₁ w₀ hw01.symm; have heq12 := hG23_off w₁ w₂ hw12
  have heq30 := hG23_off w₃ w₀ hw03.symm; have heq32 := hG23_off w₃ w₂ hw23.symm
  rw [hmw2] at heq12 heq32; rw [hmw3] at heq30 heq32
  have heq10' := congrArg star heq10; have heq30' := congrArg star heq30
  simp only [star_add, star_mul, star_sub, star_zero, star_neg, Complex.star_def,
    Complex.conj_ofReal, hβ_real] at heq10' heq30'
  let mw0 : ℂ := (m w₀ : ℂ); let mw1 : ℂ := (m w₁ : ℂ)
  have hprodN : (-(2 * mw1 * (cL + star cL))) * (star (L₁ w₁ w₀) * L₁ w₁ w₂) = 0 := by
    have hsc := congrArg (star (γ * mw0 - cN) * (-(γ * mw0) - cN) * ·) hNN02
    simp only [mul_zero] at hsc
    have hre1 : (star (γ * mw0 - cN) * star (N₁ w₁ w₀)) *
        ((-(γ * mw0) - cN) * N₁ w₁ w₂) =
        (mw1 + β * mw0 - star cL) * (mw1 - β * mw0 - cL) *
          (star (L₁ w₁ w₀) * L₁ w₁ w₂) := by
      have hs1 : star (γ * mw0 - cN) * star (N₁ w₁ w₀) =
          -(mw1 + β * mw0 - star cL) * star (L₁ w₁ w₀) := by
        simp only [mw0, mw1, star_sub, star_mul, Complex.star_def,
          Complex.conj_ofReal] at heq10' ⊢
        linear_combination heq10'
      have hs2 : (-(γ * mw0) - cN) * N₁ w₁ w₂ = -(mw1 - β * mw0 - cL) * L₁ w₁ w₂ := by
        linear_combination heq12
      rw [hs1, hs2]; ring
    have hre3 : (star (γ * mw0 - cN) * star (N₁ w₃ w₀)) *
        ((-(γ * mw0) - cN) * N₁ w₃ w₂) =
        (-mw1 + β * mw0 - star cL) * (-mw1 - β * mw0 - cL) *
          (star (L₁ w₃ w₀) * L₁ w₃ w₂) := by
      have hs1 : star (γ * mw0 - cN) * star (N₁ w₃ w₀) =
          -(-mw1 + β * mw0 - star cL) * star (L₁ w₃ w₀) := by
        simp only [mw0, mw1, star_sub, star_mul, Complex.star_def,
          Complex.conj_ofReal] at heq30' ⊢
        linear_combination heq30'
      have hs2 : (-(γ * mw0) - cN) * N₁ w₃ w₂ = -(-mw1 - β * mw0 - cL) * L₁ w₃ w₂ := by
        linear_combination heq32
      rw [hs1, hs2]; ring
    have hcomb :
        (mw1 + β * mw0 - star cL) * (mw1 - β * mw0 - cL) * (star (L₁ w₁ w₀) * L₁ w₁ w₂) +
        (-mw1 + β * mw0 - star cL) * (-mw1 - β * mw0 - cL) * (star (L₁ w₃ w₀) * L₁ w₃ w₂) = 0 :=
      by linear_combination hsc - hre1 - hre3
    linear_combination hcomb - (-mw1 + β * mw0 - star cL) * (-mw1 - β * mw0 - cL) * hLL02
  have hfac_ne : -(2 * mw1 * (cL + star cL)) ≠ 0 := by
    have hre2 : cL + star cL = ((2 * cL.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hre2]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hmw1)
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hre_cL_ne)))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprodN).resolve_left hfac_ne) with h1 | h2
  · have hL0 : L₁ w₁ w₀ = 0 := star_eq_zero.mp h1
    rw [hL0, mul_zero, zero_add] at heq10
    have hN0 : N₁ w₁ w₀ = 0 := (mul_eq_zero.mp heq10).resolve_left hden0
    rcases ((hadj_def _ _).mp ew10).2 with h | h; exacts [h hL0, h hN0]
  · rw [h2, mul_zero, zero_add] at heq12
    have hN0 : N₁ w₁ w₂ = 0 := (mul_eq_zero.mp (by linear_combination heq12 :
      (-(γ * (m w₀ : ℂ)) - cN) * N₁ w₁ w₂ = 0)).resolve_left hden2
    rcases ((hadj_def _ _).mp ew12).2 with h | h; exacts [h h2, h hN0]

/-- **\(C_4\) elimination in the Hermitian-middle scalar \((8, 4)\) branch.** Along a \(4\)-cycle
\(v_0 - v_1 - v_2 - v_3 - v_0\), the involution identities \(J \bar{J} = I_2\), the quadratic
resultant Vieta relations, and the off-diagonal Gram equations
\((L_1^\dagger L_1)_{w_0 w_2} = (N_1^\dagger N_1)_{w_0 w_2} = 0\) yield a contradiction. -/
theorem not_c4_hermitian_middle_of_eq_eight_four {L₁ N₁ : Mat4} {m : Fin 4 → ℝ}
    {β β' γ γ' cL cN : ℂ} {v₀ v₁ v₂ v₃ : Fin 4}
    (hm_inj : Function.Injective m) (hsum_m : ∑ k : Fin 4, (m k : ℂ) = 0)
    (hJ_inv : star β' * β' + star γ' * β = 1 ∧ star β' * γ' + star γ' * γ = 0 ∧
      star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1)
    (hG23_off : ∀ i j : Fin 4, i ≠ j →
      ((m i : ℂ) + β * (m j : ℂ) - cL) * L₁ i j + (γ * (m j : ℂ) - cN) * N₁ i j = 0)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (adj : Fin 4 → Fin 4 → Prop)
    (hadj_def : ∀ i j, adj i j ↔ i ≠ j ∧ (L₁ i j ≠ 0 ∨ N₁ i j ≠ 0))
    (hadj_sym : ∀ i j, adj i j → adj j i)
    (e01 : adj v₀ v₁) (e12 : adj v₁ v₂) (e23 : adj v₂ v₃) (e03 : adj v₀ v₃)
    (hna02 : ¬ adj v₀ v₂) (hna13 : ¬ adj v₁ v₃)
    (hdetR_zero : ∀ i j : Fin 4, adj i j →
      (m i : ℂ) ^ 2 +
        ((β + γ') * (m j : ℂ) - (cL + (star cL * γ' + star cN * γ))) * (m i : ℂ) +
      ((β * γ' - γ * β') * (m j : ℂ) ^ 2 +
        (-(β * (star cL * γ' + star cN * γ)) - γ' * cL +
          γ * (star cL * β' + star cN * β) + β' * cN) * (m j : ℂ) +
        (cL * (star cL * γ' + star cN * γ) - cN * (star cL * β' + star cN * β))) = 0)
    (hnonedge_gram : ∀ a b : Fin 4, a ≠ b → ¬ adj a b →
      (L₁ᴴ * L₁) a b = 0 ∧ (N₁ᴴ * N₁) a b = 0) : False := by
  let dL : ℂ := star cL * β' + star cN * β
  let dN : ℂ := star cL * γ' + star cN * γ
  let pC : ℂ := β + γ'
  let qC : ℂ := -(cL + dN)
  let rC : ℂ := β * γ' - γ * β'
  let sC : ℂ := -(β * dN) - γ' * cL + γ * dL + β' * cN
  let uC : ℂ := cL * dN - cN * dL
  have hdetR : ∀ i j : Fin 4, adj i j →
      (m i : ℂ) ^ 2 + (pC * (m j : ℂ) + qC) * (m i : ℂ) +
        (rC * (m j : ℂ) ^ 2 + sC * (m j : ℂ) + uC) = 0 := fun i j hij ↦ by
    have h := hdetR_zero i j hij
    simpa only [pC, qC, rC, sC, uC, dL, dN, sub_eq_add_neg] using h
  have hvieta : ∀ a b c : Fin 4, a ≠ b → adj a c → adj b c →
      (m a : ℂ) + (m b : ℂ) = -(pC * (m c : ℂ) + qC) ∧
      (m a : ℂ) * (m b : ℂ) = rC * (m c : ℂ) ^ 2 + sC * (m c : ℂ) + uC := by
    intro a b c hab eac ebc
    have ha := hdetR a c eac; have hb := hdetR b c ebc
    have hmab : (m a : ℂ) - (m b : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hab (hm_inj h))
    have hsum : (m a : ℂ) + (m b : ℂ) = -(pC * (m c : ℂ) + qC) := by
      have h := (mul_eq_zero.mp (by linear_combination ha - hb :
        ((m a : ℂ) - (m b : ℂ)) *
          ((m a : ℂ) + (m b : ℂ) + (pC * (m c : ℂ) + qC)) = 0)).resolve_left hmab
      linear_combination h
    exact ⟨hsum, by linear_combination -ha + (m a : ℂ) * hsum⟩
  obtain ⟨hs0, hp0⟩ := hvieta v₁ v₃ v₀ h13 (hadj_sym _ _ e01) (hadj_sym _ _ e03)
  obtain ⟨hs2, hp2⟩ := hvieta v₁ v₃ v₂ h13 e12 (hadj_sym _ _ e23)
  obtain ⟨hs1, hp1⟩ := hvieta v₀ v₂ v₁ h02 e01 (hadj_sym _ _ e12)
  have hm02_ne : (m v₀ : ℂ) - (m v₂ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h ↦ h02 (hm_inj h))
  have hpC0 : pC = 0 := (mul_eq_zero.mp (by
    linear_combination hs0 - hs2 :
      pC * ((m v₀ : ℂ) - (m v₂ : ℂ)) = 0)).resolve_right hm02_ne
  have htr_m : (m v₀ : ℂ) + (m v₁ : ℂ) + (m v₂ : ℂ) + (m v₃ : ℂ) = 0 := by
    rw [← fin4_sum_perm h01 h02 h03 h12 h13 h23 (fun k ↦ (m k : ℂ))]; exact hsum_m
  have hqC0 : qC = 0 := by
    linear_combination (hs0 + hs1 - htr_m - ((m v₀ : ℂ) + (m v₁ : ℂ)) * hpC0) / 2
  have hm2_eq : (m v₂ : ℂ) = -(m v₀ : ℂ) := by
    linear_combination hs1 - (m v₁ : ℂ) * hpC0 - hqC0
  have hm3_eq : (m v₃ : ℂ) = -(m v₁ : ℂ) := by
    linear_combination hs0 - (m v₀ : ℂ) * hpC0 - hqC0
  have hm0_ne : (m v₀ : ℂ) ≠ 0 := fun h0 ↦ hm02_ne (by rw [hm2_eq, h0]; ring)
  have hm1_ne : (m v₁ : ℂ) ≠ 0 := fun h0 ↦ by
    have hm13 : (m v₁ : ℂ) - (m v₃ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast fun h ↦ h13 (hm_inj h))
    exact hm13 (by rw [hm3_eq, h0]; ring)
  have hm01_sq_ne : (m v₀ : ℂ) ^ 2 - (m v₁ : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (by linear_combination h0 :
      ((m v₀ : ℂ) - (m v₁ : ℂ)) * ((m v₀ : ℂ) + (m v₁ : ℂ)) = 0) with h | h
    · exact h01 (hm_inj (by exact_mod_cast sub_eq_zero.mp h))
    · exact h03 (hm_inj (by
        exact_mod_cast (by linear_combination h - hm3_eq : (m v₀ : ℂ) = (m v₃ : ℂ))))
  have hsC0 : sC = 0 := by
    rw [hm2_eq] at hp2
    exact (mul_eq_zero.mp (by
      linear_combination (hp2 - hp0) / 2 : sC * (m v₀ : ℂ) = 0)).resolve_right hm0_ne
  have hp0' : -((m v₁ : ℂ) ^ 2) = rC * (m v₀ : ℂ) ^ 2 + uC := by
    rw [hm3_eq] at hp0; linear_combination hp0 + (m v₀ : ℂ) * hsC0
  have hp1' : -((m v₀ : ℂ) ^ 2) = rC * (m v₁ : ℂ) ^ 2 + uC := by
    rw [hm2_eq] at hp1; linear_combination hp1 + (m v₁ : ℂ) * hsC0
  have hrC1 : rC = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination hp1' - hp0' :
      (rC - 1) * ((m v₀ : ℂ) ^ 2 - (m v₁ : ℂ) ^ 2) = 0)).resolve_right hm01_sq_ne
  have huC_eq : uC = -((m v₀ : ℂ) ^ 2 + (m v₁ : ℂ) ^ 2) := by
    linear_combination -hp0' - (m v₀ : ℂ) ^ 2 * hrC1
  have hγ'_eq : γ' = -β := by linear_combination hpC0
  have hγβ'_eq : γ * β' = -(1 + β ^ 2) := by linear_combination -hrC1 + β * hγ'_eq
  have hγ_norm : star γ * γ = 1 + star β * β := by
    linear_combination hJ_inv.2.2.2 - star β * hγ'_eq
  have hβ_real : star β = β := by
    have h := congrArg (γ * ·) hJ_inv.2.2.1
    linear_combination -h + star β * hγβ'_eq + β * hγ_norm
  have hβim : β.im = 0 := by
    have := congrArg Complex.im hβ_real; simp at this; linarith
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hγ_norm
    have hre := congrArg Complex.re hγ_norm
    simp only [Complex.zero_re, Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, hβim, neg_zero, mul_zero, sub_zero] at hre
    linarith [sq_nonneg β.re]
  have hβ'_eq : β' = -star γ := mul_left_cancel₀ hγ_ne (by
    linear_combination hγβ'_eq + hγ_norm + β * hβ_real)
  have hre_cL_ne : cL.re ≠ 0 := by
    have hdN_eq : dN = -cL := by linear_combination -hqC0
    have hγcNs : γ * star cN = β * star cL - cL := by
      have h : star cL * γ' + star cN * γ = -cL := hdN_eq
      linear_combination h - star cL * hγ'_eq
    have hsγcN : star γ * cN = β * cL - star cL := by
      have := congrArg star hγcNs
      simp only [star_mul, star_sub, star_star, hβ_real] at this
      linear_combination this
    have hγdL : γ * dL = -(star cL + β * cL) := by
      have h : γ * dL = γ * (star cL * (-star γ) + star cN * β) := by simp only [dL, hβ'_eq]
      linear_combination h - star cL * hγ_norm + β * hγcNs - star cL * β * hβ_real
    have hprod_u : (star γ * γ) * uC = -(cL ^ 2 + star cL ^ 2) := by
      have h1 : (star γ * γ) * uC =
          (star γ * γ) * (cL * (-cL)) - (star γ * cN) * (γ * dL) := by
        simp only [uC, hdN_eq]; ring
      rw [h1, hsγcN, hγdL, hγ_norm, hβ_real]; ring
    have hre_eq := congrArg Complex.re hprod_u
    have hγnormR : (star γ * γ).re = 1 + β.re ^ 2 := by
      rw [hγ_norm, hβ_real]; simp [sq, hβim]
    have hγnormI : (star γ * γ).im = 0 := by rw [hγ_norm, hβ_real]; simp [hβim]
    have huR : uC.re = -(m v₀ ^ 2 + m v₁ ^ 2) := by rw [huC_eq]; simp [sq]
    have hLHS : ((star γ * γ) * uC).re = -(1 + β.re ^ 2) * (m v₀ ^ 2 + m v₁ ^ 2) := by
      rw [Complex.mul_re, hγnormR, hγnormI, huR]; ring
    have hRHS : (-(cL ^ 2 + star cL ^ 2)).re = -(2 * (cL.re ^ 2 - cL.im ^ 2)) := by
      simp [sq]; ring
    rw [hLHS, hRHS] at hre_eq
    have hm0R : m v₀ ≠ 0 := by exact_mod_cast hm0_ne
    intro hre0; rw [hre0] at hre_eq
    nlinarith only [hre_eq, sq_pos_of_ne_zero hm0R]
  have hkill_pair := c4_hermitian_middle_opposite_pair_contradiction
    hadj_def hadj_sym hG23_off hnonedge_gram hβ_real hre_cL_ne
  by_cases hden0 : γ * (m v₀ : ℂ) - cN ≠ 0 ∧ -(γ * (m v₀ : ℂ)) - cN ≠ 0
  · exact hkill_pair v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23
      (hadj_sym _ _ e01) e12 hna02 hm2_eq hm3_eq hm1_ne hden0.1 hden0.2
  · have hsq0 : (γ * (m v₀ : ℂ)) ^ 2 = cN ^ 2 := by
      by_contra hne; apply hden0; constructor <;> intro h <;> apply hne
      · linear_combination (γ * (m v₀ : ℂ) + cN) * h
      · linear_combination (-(γ * (m v₀ : ℂ)) + cN) * h
    have hden1 : γ * (m v₁ : ℂ) - cN ≠ 0 ∧ -(γ * (m v₁ : ℂ)) - cN ≠ 0 := by
      constructor <;> intro h
      · have hsq1 : (γ * (m v₁ : ℂ)) ^ 2 = cN ^ 2 := by
          linear_combination (γ * (m v₁ : ℂ) + cN) * h
        exact mul_ne_zero (pow_ne_zero 2 hγ_ne) hm01_sq_ne (by linear_combination hsq0 - hsq1)
      · have hsq1 : (γ * (m v₁ : ℂ)) ^ 2 = cN ^ 2 := by
          linear_combination (-(γ * (m v₁ : ℂ)) + cN) * h
        exact mul_ne_zero (pow_ne_zero 2 hγ_ne) hm01_sq_ne (by linear_combination hsq0 - hsq1)
    exact hkill_pair v₁ v₂ v₃ v₀ h12 h13 h01.symm h23 h02.symm h03.symm
      (hadj_sym _ _ e12) e23 hna13 hm3_eq (by linear_combination hm2_eq)
      (by rw [hm2_eq]; exact neg_ne_zero.mpr hm0_ne) hden1.1 hden1.2

end Kraus

end
