/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticSetup
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticGraph
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadraticSeparated

/-!
# Complete elementary closure of the non-degenerate \(4\text{B-}0\text{a}\) biquadratic branch

Combines the normal-form reduction (`ConfusabilityGramEightFourBiquadraticSetup`), the \(4\)-vertex
biquadratic graph classification (`ConfusabilityGramEightFourBiquadraticGraph`), and the \(C_4\)
biquadratic impossibility theorems (`ConfusabilityGramEightFourBiquadraticSeparated`) into the
complete closure of the non-degenerate \(4\text{B-}0\text{a}\) branch (\(M(x, y) \not\equiv 0\))
for the \((8, 4)\) Gram-span problem at \(D = 8, r \ge 16\):

1. **Support-graph symmetry and connectivity (`biquadratic_graph_connected_of_normalForm`):**
   in the normalized \(4\text{B-}0\text{a}\) configuration with \(4\)-dimensional rank-\(\ge 3\)
   Gram span \(T = \operatorname{span}_{\mathbb{C}}\{I_4, P^2, L, N\}\), the off-diagonal support
   graph \(i \sim j \iff i \neq j \wedge (L_{ij} \neq 0 \vee N_{ij} \neq 0)\) is symmetric and
   connected on \(\operatorname{Fin} 4\).
2. **Non-degenerate biquadratic impossibility (`not_nondegenerate_biquadratic_of_eq_eight_four`):**
   the \((2, 2)\)-biquadratic determinant \(M(x, y) = \det R(x, y)\) of the off-diagonal
   \(2 \times 2\) homogeneous system \(R(t_i, t_j)(L_{ij}, N_{ij})^T = 0\) cannot be nonzero.
3. **Degenerate \(4\text{B-}0\text{a}\) reduction (`eq_degenerate_biquadratic_of_eq_eight_four`):**
   every \(4\text{B-}0\text{a}\) configuration with both \(S_U\) and \(S_V\) at most
   \(1\)-dimensional modulo \(\operatorname{span}\{I_4, P^2\}\) reduces to the degenerate branch
   \(M \equiv 0\), admitting a unit-modulus scalar \(\beta' \in \mathbb{C}\) with
   \(L^\dagger - \beta' L, N^\dagger - \overline{\beta'} N, P^2 N + L^\dagger P^{-2} \in
   \operatorname{span}_{\mathbb{C}}\{I_4, P^2\}\).

**Scope restriction (general dimension \(D \ge 6\)):** completes the
non-degenerate \(M(x, y) \not\equiv 0\) sub-branch of the \(4\text{B-}0\text{a}\) two-shot
obstruction at \(D = 8, r \ge 16\), reducing \(4\text{B-}0\text{a}\) to the degenerate branch
\(M \equiv 0\); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.biquadratic_graph_connected_of_normalForm`
* `Kraus.not_nondegenerate_biquadratic_of_eq_eight_four`
* `Kraus.eq_degenerate_biquadratic_of_eq_eight_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2;
  R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547.
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Algebraic preliminaries -/

private lemma inv_conj_ids_of_four_li {Dt L N : Mat4} (hDt_adj : Dtᴴ = Dt)
    (hli : LinearIndependent ℂ ![(1 : Mat4), Dt, L, N])
    {μ₀ μ₁ β' γ' ν₀ ν₁ β γ : ℂ}
    (hL_adj : Lᴴ = μ₀ • (1 : Mat4) + μ₁ • Dt + β' • L + γ' • N)
    (hN_adj : Nᴴ = ν₀ • (1 : Mat4) + ν₁ • Dt + β • L + γ • N) :
    star β' * β' + star γ' * β = 1 ∧ star β' * γ' + star γ' * γ = 0 ∧
    star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1 := by
  have hL2 : (star μ₀ + star β' * μ₀ + star γ' * ν₀) • (1 : Mat4) +
      (star μ₁ + star β' * μ₁ + star γ' * ν₁) • Dt +
      (star β' * β' + star γ' * β - 1) • L + (star β' * γ' + star γ' * γ) • N = 0 := by
    have h := congrArg Matrix.conjTranspose hL_adj
    rw [conjTranspose_conjTranspose] at h
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hDt_adj,
      hL_adj, hN_adj] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linear_combination -hij
  have hN2 : (star ν₀ + star β * μ₀ + star γ * ν₀) • (1 : Mat4) +
      (star ν₁ + star β * μ₁ + star γ * ν₁) • Dt +
      (star β * β' + star γ * β) • L + (star β * γ' + star γ * γ - 1) • N = 0 := by
    have h := congrArg Matrix.conjTranspose hN_adj
    rw [conjTranspose_conjTranspose] at h
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hDt_adj,
      hL_adj, hN_adj] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linear_combination -hij
  have hcL := Fintype.linearIndependent_iff.mp hli
    ![star μ₀ + star β' * μ₀ + star γ' * ν₀, star μ₁ + star β' * μ₁ + star γ' * ν₁,
      star β' * β' + star γ' * β - 1, star β' * γ' + star γ' * γ]
    (by simpa [Fin.sum_univ_four, add_assoc] using hL2)
  have hcN := Fintype.linearIndependent_iff.mp hli
    ![star ν₀ + star β * μ₀ + star γ * ν₀, star ν₁ + star β * μ₁ + star γ * ν₁,
      star β * β' + star γ * β, star β * γ' + star γ * γ - 1]
    (by simpa [Fin.sum_univ_four, add_assoc] using hN2)
  exact ⟨sub_eq_zero.mp (hcL 2), hcL 3, hcN 2, sub_eq_zero.mp (hcN 3)⟩

private def mkBiquadCoeff (c22 c21 c12 c11 c10 c01 c00 : ℂ) : Fin 3 → Fin 3 → ℂ
  | 2, 2 => c22
  | 2, 1 => c21
  | 1, 2 => c12
  | 1, 1 => c11
  | 1, 0 => c10
  | 0, 1 => c01
  | 0, 0 => c00
  | _, _ => 0

/-! ### Off-diagonal support-graph symmetry and connectivity -/

/-- **Off-diagonal support-graph symmetry and connectivity.** In the normalized
\(4\text{B-}0\text{a}\) configuration with \(4\)-dimensional, adjoint-closed, rank-\(\ge 3\)
Gram span \(T = \operatorname{span}_{\mathbb{C}}\{I_4, P^2, L, N\}\), the off-diagonal support
relation \(i \sim j \iff i \neq j \wedge (L_{ij} \neq 0 \vee N_{ij} \neq 0)\) is irreflexive,
symmetric, and connected on \(\operatorname{Fin} 4\). -/
theorem biquadratic_graph_connected_of_normalForm {T : Submodule ℂ Mat4}
    (hT4 : Module.finrank ℂ T = 4) (hT_adj : ∀ X ∈ T, Xᴴ ∈ T)
    (hTno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank) {t : Fin 4 → ℝ} {L N : Mat4}
    (hT_eq : T = Submodule.span ℂ
      ({(1 : Mat4), diagonal fun j ↦ (t j : ℂ), L, N} : Set Mat4))
    {μ₀ μ₁ β' γ' ν₀ ν₁ β γ : ℂ}
    (hL_adj : Lᴴ = μ₀ • (1 : Mat4) + μ₁ • diagonal (fun j ↦ (t j : ℂ)) + β' • L + γ' • N)
    (hN_adj : Nᴴ = ν₀ • (1 : Mat4) + ν₁ • diagonal (fun j ↦ (t j : ℂ)) + β • L + γ • N) :
    let adj : Fin 4 → Fin 4 → Prop := fun i j ↦ i ≠ j ∧ (L i j ≠ 0 ∨ N i j ≠ 0)
    (∀ i, ¬ adj i i) ∧ (∀ i j, adj i j → adj j i) ∧
    (∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, adj i j) := by
  intro adj
  have hsym : ∀ i j, adj i j → adj j i := fun i j ⟨hij, he⟩ ↦ ⟨hij.symm, by
    by_contra h0; push Not at h0
    have h1 := congrFun (congrFun hL_adj j) i
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_ne hij.symm, diagonal_apply_ne _ hij.symm, h0.1, h0.2, smul_eq_mul, mul_zero,
      add_zero, star_eq_zero] at h1
    have h2 := congrFun (congrFun hN_adj j) i
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_ne hij.symm, diagonal_apply_ne _ hij.symm, h0.1, h0.2, smul_eq_mul, mul_zero,
      add_zero, star_eq_zero] at h2
    exact he.elim (fun h ↦ h h1) (fun h ↦ h h2)⟩
  refine ⟨fun _ h ↦ h.1 rfl, hsym, fun S hSne hSnu ↦ ?_⟩
  by_contra hno; push Not at hno
  let V : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {v | ∃ i ∈ S, v = Pi.single i (1 : ℂ)}
  have hVinv : ∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V := by
    intro X hX v hv
    have hVbasis : ∀ i ∈ S, X *ᵥ Pi.single i (1 : ℂ) ∈ V := fun i hiS ↦ by
      have hcol : ∀ j ∉ S, X j i = 0 := fun j hjS ↦ by
        have hji : j ≠ i := fun h ↦ hjS (h ▸ hiS)
        have hzero : L j i = 0 ∧ N j i = 0 :=
          ⟨by_contra fun h ↦ hno i hiS j hjS (hsym j i ⟨hji, Or.inl h⟩),
           by_contra fun h ↦ hno i hiS j hjS (hsym j i ⟨hji, Or.inr h⟩)⟩
        rw [hT_eq] at hX
        induction hX using Submodule.span_induction with
        | mem _ hx =>
            rcases hx with rfl | rfl | rfl | rfl
            · exact one_apply_ne hji
            · exact diagonal_apply_ne _ hji
            · exact hzero.1
            · exact hzero.2
        | zero => simp
        | add _ _ _ _ h1 h2 => simp [h1, h2]
        | smul _ _ _ h1 => simp [h1]
      have hvec : X *ᵥ Pi.single i (1 : ℂ) = ∑ j ∈ S, X j i • Pi.single j (1 : ℂ) := by
        ext k
        simp only [mulVec_single_one, col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        by_cases hk : k ∈ S
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact absurd hk h
        · rw [hcol k hk, Finset.sum_eq_zero fun j hj ↦ by
            have : j ≠ k := fun h ↦ hk (h ▸ hj); simp [this.symm]]
      rw [hvec]
      exact Submodule.sum_mem _ fun j hj ↦
        V.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    induction hv using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, hiS, rfl⟩ := hx; exact hVbasis i hiS
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [mulVec_add]; exact V.add_mem h1 h2
    | smul _ _ _ h1 => rw [mulVec_smul]; exact V.smul_mem _ h1
  rcases irreducible_of_four_dim_rank_ge_three_of_eq_four (le_of_eq hT4.symm) hT_adj hTno2 hVinv
    with hbot | htop
  · obtain ⟨i, hiS⟩ := hSne
    have h0 : (Pi.single i (1 : ℂ) : Fin 4 → ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span ⟨i, hiS, rfl⟩)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 i)
  · obtain ⟨j, hjnot⟩ : ∃ j : Fin 4, j ∉ S := by
      by_contra hall; push Not at hall; exact hSnu (Finset.eq_univ_of_forall hall)
    have hmem : (Pi.single j (1 : ℂ) : Fin 4 → ℂ) ∈ V := htop.symm ▸ Submodule.mem_top
    have hvj : ∀ v ∈ V, v j = 0 := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem _ hx =>
          obtain ⟨i, hiS, rfl⟩ := hx
          exact Pi.single_eq_of_ne (fun (h : j = i) ↦ hjnot (h ▸ hiS)) _
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [h1, h2]
      | smul _ _ _ h1 => simp [h1]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hvj _ hmem)

/-! ### Non-degenerate closure and degenerate \(4\text{B-}0\text{a}\) reduction -/

/-- The Gram span of the normal form is spanned by \(\{I_4, P^2, L, N\}\). -/
private lemma gramSpan_eq_span_bq {Ksub : Submodule ℂ Mat84}
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) {L N : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hB₂ : stackMat4 (diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ))
      (diagonal (fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) * L) ∈ Ksub)
    (hB₃ : stackMat4 N (diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) ∈ Ksub)
    (hli : LinearIndependent ℂ ![(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N]) :
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B} =
      Submodule.span ℂ
        ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N} : Set Mat4) := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hP_adj : Pᴴ = P := diagonal_conjTranspose_ofReal p
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  change LinearIndependent ℂ ![(1 : Mat4), Dt, L, N] at hli
  change T = Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4)
  have h1T : (1 : Mat4) ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 1 0, hA₀,
    by rw [stackMat4_conjTranspose_mul]; simp⟩
  have hDtT : Dt ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 0 P, hA₁,
    by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, hPP]⟩
  have hLT : L ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 Dt (Pinv * L), hB₂,
    by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, ← Matrix.mul_assoc,
      show P * Pinv = 1 by rw [show P * Pinv = Pinv * P by ext i j; by_cases h : i = j <;>
        simp [P, Pinv, h, mul_comm]]; exact hPinvP]⟩
  have hNT : N ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 N Pinv, hB₃,
    by rw [stackMat4_conjTranspose_mul]; simp⟩
  have hle : Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4) ≤ T := by
    rw [Submodule.span_le]; rintro X (rfl | rfl | rfl | rfl); exacts [h1T, hDtT, hLT, hNT]
  have hdimS : Module.finrank ℂ (Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4)) = 4 := by
    rw [show ({(1 : Mat4), Dt, L, N} : Set Mat4) = Set.range ![(1 : Mat4), Dt, L, N] by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff,
        or_false]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩,
      finrank_span_eq_card hli, Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hT4.symm)).symm

/-- Entrywise form of an adjoint relation in the basis \(\{I_4, P^2, L, N\}\). -/
private lemma adj_entry_bq {t : Fin 4 → ℝ} {L N X : Mat4} {m₀ m₁ b g : ℂ}
    (hX : Xᴴ = m₀ • (1 : Mat4) + m₁ • diagonal (fun j ↦ (t j : ℂ)) + b • L + g • N)
    (i j : Fin 4) :
    star (X j i) = (if i = j then m₀ + m₁ * (t i : ℂ) else 0) + b * L i j + g * N i j := by
  have h := congrFun (congrFun hX i) j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, smul_eq_mul, mul_one, ↓reduceIte] at h ⊢
    linear_combination h
  · simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_ne hij, diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_add, hij,
      ↓reduceIte] at h ⊢
    exact h

/-- Entrywise form of the \((2, 2)\) Gram relation in the normal form. -/
private lemma exists_G22_entries_bq {t : Fin 4 → ℝ} {L N : Mat4}
    (hG22_mem : diagonal (fun j ↦ (t j : ℂ)) * diagonal (fun j ↦ (t j : ℂ)) +
        Lᴴ * (diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) * L) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal (fun j ↦ (t j : ℂ)), L, N} : Set Mat4)) :
    ∃ g₀ g₁ gL gN : ℂ, ∀ i j : Fin 4,
      (if i = j then (t i : ℂ) ^ 2 else 0) +
          ∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j =
        (if i = j then g₀ + g₁ * (t i : ℂ) else 0) + gL * L i j + gN * N i j := by
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  obtain ⟨g₀, g₁, gL, gN, hG22_eq⟩ : ∃ g₀ g₁ gL gN : ℂ,
      Dt * Dt + Lᴴ * (Dtinv * L) = g₀ • (1 : Mat4) + g₁ • Dt + gL • L + gN • N := by
    have h : Dt * Dt + Lᴴ * (Dtinv * L) ∈
        Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, L, N]) := by
      simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
        using hG22_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨cf, hcf⟩ := h
    exact ⟨cf 0, cf 1, cf 2, cf 3, by simpa [Fin.sum_univ_four, add_assoc] using hcf.symm⟩
  refine ⟨g₀, g₁, gL, gN, fun i j ↦ ?_⟩
  have h := congrFun (congrFun hG22_eq i) j
  rw [Matrix.add_apply, diagonal_mul_diagonal, Matrix.mul_apply] at h
  simp only [Dt, Dtinv, Matrix.add_apply, Matrix.conjTranspose_apply, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul] at h
  have hsum : ∑ k : Fin 4, star (L k i) * ((((t k)⁻¹ : ℝ) : ℂ) * L k j) =
      ∑ k : Fin 4, star (L k i) * (((t k)⁻¹ : ℝ) : ℂ) * L k j :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum] at h
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, one_apply_eq, mul_one, ↓reduceIte, sq] at h ⊢
    linear_combination h
  · simp only [diagonal_apply_ne _ hij, one_apply_ne hij, mul_zero, zero_add, hij, ↓reduceIte]
      at h ⊢
    exact h

/-- Vanishing of an off-support entry of \(N^\dagger N + P^{-2}\) in the normal form. -/
private lemma nonedge_sum_bq {t : Fin 4 → ℝ} {L N : Mat4}
    (hG33_mem : Nᴴ * N + diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal (fun j ↦ (t j : ℂ)), L, N} : Set Mat4)) :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      L a c = 0 ∧ N a c = 0 → N c a = 0 →
      star (N b a) * N b c + star (N d a) * N d c = 0 := by
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  intro a b c d hab hac had hbc hbd hcd ⟨hLac, hNac⟩ hNca
  have h0 : (Nᴴ * N + Dtinv) a c = 0 := by
    have hvan : ∀ X ∈ Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4), X a c = 0 := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem _ hx =>
          rcases hx with rfl | rfl | rfl | rfl
          · exact one_apply_ne hac
          · exact diagonal_apply_ne _ hac
          · exact hLac
          · exact hNac
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [h1, h2]
      | smul _ _ _ h1 => simp [h1]
    exact hvan _ hG33_mem
  simp only [Dtinv, Matrix.add_apply, diagonal_apply_ne _ hac, add_zero, Matrix.mul_apply,
    Matrix.conjTranspose_apply] at h0
  rw [fin4_sum_cyc hab hac had hbc hbd hcd, hNac, hNca, mul_zero, star_zero, zero_mul,
    zero_add, add_zero] at h0
  linear_combination h0

/-- **Non-degenerate \(4\text{B-}0\text{a}\) biquadratic closure.** In the normalized
\(4\text{B-}0\text{a}\) configuration with basis \(\{I_4, P^2, L, N\}\) of the \(4\)-dimensional
rank-\(\ge 3\) Gram span \(T\), the \((2, 2)\)-biquadratic determinant
\(M(x, y) = \det R(x, y)\) cannot be nonzero. -/
theorem not_nondegenerate_biquadratic_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {L N : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hB₂ : stackMat4 (diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ))
      (diagonal (fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) * L) ∈ Ksub)
    (hB₃ : stackMat4 N (diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) ∈ Ksub)
    (hli : LinearIndependent ℂ ![(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N])
    {μ₀ μ₁ β' γ' ν₀ ν₁ β γ a₀ a₁ cL cN : ℂ}
    (hL_adj : Lᴴ = μ₀ • (1 : Mat4) + μ₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) +
      β' • L + γ' • N)
    (hN_adj : Nᴴ = ν₀ • (1 : Mat4) + ν₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) +
      β • L + γ • N)
    (hG23 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) * N +
      Lᴴ * diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) =
      a₀ • (1 : Mat4) + a₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + cL • L + cN • N)
    (hM_ne : let dL : ℂ := star cL * β' + star cN * β;
      let dN : ℂ := star cL * γ' + star cN * γ;
      -β ≠ 0 ∨ dL ≠ 0 ∨ cN * β - cL * γ ≠ 0 ∨
        (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) ≠ 0 ∨
        γ' * dL - β' * dN ≠ 0 ∨ cN ≠ 0 ∨ -γ' ≠ 0) : False := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  change LinearIndependent ℂ ![(1 : Mat4), Dt, L, N] at hli
  change Lᴴ = μ₀ • (1 : Mat4) + μ₁ • Dt + β' • L + γ' • N at hL_adj
  change Nᴴ = ν₀ • (1 : Mat4) + ν₁ • Dt + β • L + γ • N at hN_adj
  change Dt * N + Lᴴ * Dtinv = a₀ • (1 : Mat4) + a₁ • Dt + cL • L + cN • N at hG23
  let T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp_pos j)
  have ht_inj : Function.Injective t := fun i j h ↦ by
    have h1 : (p i - p j) * (p i + p j) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hp_inj (sub_eq_zero.mp h2)
    · linarith [hp_pos i, hp_pos j]
  have hPinv_adj : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal t
  have hDtinv_adj : Dtinvᴴ = Dtinv := diagonal_conjTranspose_ofReal fun j ↦ (t j)⁻¹
  have hPinvPinv : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, t, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  have hT_eq : T = Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4) :=
    gramSpan_eq_span_bq hT4 hp_pos hA₀ hA₁ hB₂ hB₃ hli
  have hT_adj : ∀ X ∈ T, Xᴴ ∈ T := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨A, hA, B, hB, rfl⟩ := hx
        exact Submodule.subset_span ⟨B, hB, A, hA, by
          rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose]⟩
    | zero => rw [conjTranspose_zero]; exact T.zero_mem
    | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
    | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
  have hG22_mem : Dt * Dt + Lᴴ * (Dtinv * L) ∈
      Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4) := by
    rw [← hT_eq]
    exact Submodule.subset_span ⟨stackMat4 Dt (Pinv * L), hB₂, stackMat4 Dt (Pinv * L), hB₂, by
      rw [stackMat4_conjTranspose_mul, hDt_adj, Matrix.conjTranspose_mul, hPinv_adj,
        Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Pinv Pinv, hPinvPinv]⟩
  have hG33_mem : Nᴴ * N + Dtinv ∈ Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4) := by
    rw [← hT_eq]
    exact Submodule.subset_span ⟨stackMat4 N Pinv, hB₃, stackMat4 N Pinv, hB₃, by
      rw [stackMat4_conjTranspose_mul, hPinv_adj, hPinvPinv]⟩
  have hJ := inv_conj_ids_of_four_li hDt_adj hli hL_adj hN_adj
  have hL_adj_e := adj_entry_bq (t := t) hL_adj
  have hN_adj_e := adj_entry_bq (t := t) hN_adj
  obtain ⟨hirr, hsym, hconn⟩ :=
    biquadratic_graph_connected_of_normalForm hT4 hT_adj hTno2 hT_eq hL_adj hN_adj
  let adj : Fin 4 → Fin 4 → Prop := fun i j ↦ i ≠ j ∧ (L i j ≠ 0 ∨ N i j ≠ 0)
  let dL : ℂ := star cL * β' + star cN * β
  let dN : ℂ := star cL * γ' + star cN * γ
  have hG32 : Nᴴ * Dt + Dtinv * L =
      (star a₀ + star cL * μ₀ + star cN * ν₀) • (1 : Mat4) +
      (star a₁ + star cL * μ₁ + star cN * ν₁) • Dt + dL • L + dN • N := by
    have h := congrArg Matrix.conjTranspose hG23
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_one,
      hDt_adj, hDtinv_adj, conjTranspose_conjTranspose] at h
    rw [h, hL_adj, hN_adj]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dL, dN]; ring
  have hR1 : ∀ i j : Fin 4, i ≠ j →
      (β' - cL * (t j : ℂ)) * L i j + ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * N i j = 0 :=
    fun i j hij ↦ by
      have h := congrFun (congrFun hG23 i) j
      simp only [Dt, Dtinv, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
        one_apply_ne hij, diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_add,
        Matrix.conjTranspose_apply] at h
      have hA := hL_adj_e i j; simp only [hij, ↓reduceIte, zero_add] at hA
      rw [hA] at h
      have ht : (t j : ℂ) * (((t j)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ht_pos j).ne', Complex.ofReal_one]
      linear_combination (t j : ℂ) * h - (β' * L i j + γ' * N i j) * ht
  have hR2 : ∀ i j : Fin 4, i ≠ j →
      (1 + β * (t i : ℂ) * (t j : ℂ) - dL * (t i : ℂ)) * L i j +
        (γ * (t i : ℂ) * (t j : ℂ) - dN * (t i : ℂ)) * N i j = 0 := fun i j hij ↦ by
    have h := congrFun (congrFun hG32 i) j
    simp only [Dt, Dtinv, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      one_apply_ne hij, diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_add,
      Matrix.conjTranspose_apply] at h
    have hA := hN_adj_e i j; simp only [hij, ↓reduceIte, zero_add] at hA
    rw [hA] at h
    have ht : (t i : ℂ) * (((t i)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ht_pos i).ne', Complex.ofReal_one]
    linear_combination (t i : ℂ) * h - L i j * ht
  let c : Fin 3 → Fin 3 → ℂ := mkBiquadCoeff (-β) dL (cN * β - cL * γ)
    ((β' * γ - γ' * β) - 1 + (cL * dN - cN * dL)) (γ' * dL - β' * dN) cN (-γ')
  have hbiquad : ∀ i j : Fin 4, adj i j →
      biquadEval c (t i : ℂ) (t j : ℂ) = 0 := fun i j ⟨hij, he⟩ ↦ by
    have h1 := hR1 i j hij; have h2 := hR2 i j hij
    have hdet : biquadEval c (t i : ℂ) (t j : ℂ) =
        (β' - cL * (t j : ℂ)) * (γ * (t i : ℂ) * (t j : ℂ) - dN * (t i : ℂ)) -
        ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') *
          (1 + β * (t i : ℂ) * (t j : ℂ) - dL * (t i : ℂ)) := by
      simp only [biquadEval, c, mkBiquadCoeff]; ring
    rw [hdet]
    rcases he with hL | hN
    · exact (mul_eq_zero.mp (by
        linear_combination (γ * (t i : ℂ) * (t j : ℂ) - dN * (t i : ℂ)) * h1 -
          ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') * h2 :
          ((β' - cL * (t j : ℂ)) * (γ * (t i : ℂ) * (t j : ℂ) - dN * (t i : ℂ)) -
            ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') *
              (1 + β * (t i : ℂ) * (t j : ℂ) - dL * (t i : ℂ))) * L i j = 0)).resolve_right hL
    · exact (mul_eq_zero.mp (by
        linear_combination (β' - cL * (t j : ℂ)) * h2 -
          (1 + β * (t i : ℂ) * (t j : ℂ) - dL * (t i : ℂ)) * h1 :
          ((β' - cL * (t j : ℂ)) * (γ * (t i : ℂ) * (t j : ℂ) - dN * (t i : ℂ)) -
            ((t i : ℂ) * (t j : ℂ) - cN * (t j : ℂ) + γ') *
              (1 + β * (t i : ℂ) * (t j : ℂ) - dL * (t i : ℂ))) * N i j = 0)).resolve_right hN
  rcases fin4_connected_deg1_or_c4_or_diamond hirr hsym hconn with
    ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, _, e12, n02, n03⟩ |
    ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, e01, e12, e23, e30, n02, n13⟩ |
    ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, e01, e12, e23, e30, e13⟩
  · have huniq : ∀ w : Fin 4, v₀ ≠ w → L v₀ w ≠ 0 ∨ N v₀ w ≠ 0 → w = v₁ := fun w hw he ↦ by
      rcases fin4_cases_four h01 h02 h03 h12 h13 h23 w with rfl | rfl | rfl | rfl
      · exact absurd rfl hw
      · rfl
      · exact absurd ⟨h02, he⟩ n02
      · exact absurd ⟨h03, he⟩ n03
    exact not_deg1_of_biquadratic_normalForm hrank hp_pos hp_inj hA₀ hA₁ hB₂ hB₃ hG22_mem hG33_mem
      (fun i j hij h ↦ (hsym i j ⟨hij, h⟩).2) h01 h02 h12 huniq e12.2
  · obtain ⟨κ, _, hk22, hk21, hk12, hk11, hk10, hk01, hk00⟩ := biquad_eq_c4_canonical
      (c := c) rfl ht_pos ht_inj h01 h02 h03 h12 h13
      (hbiquad _ _ e01) (hbiquad _ _ (hsym _ _ e01))
      (hbiquad _ _ e12) (hbiquad _ _ (hsym _ _ e12))
      (hbiquad _ _ e23) (hbiquad _ _ e30) (hbiquad _ _ (hsym _ _ e30))
    dsimp only [c, mkBiquadCoeff] at hk22 hk21 hk12 hk11 hk10 hk01 hk00
    have hκ_ne : κ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hk22 hk21 hk12 hk11 hk10 hk01 hk00
      dsimp only at hM_ne
      rcases hM_ne with h | h | h | h | h | h | h
      exacts [h hk22, h hk21, h hk12, h hk11, h hk10, h hk01, h hk00]
    have hne_pair : ∀ a b : Fin 4, a ≠ b → ¬ adj a b → L a b = 0 ∧ N a b = 0 :=
      fun a b hab hna ↦
        ⟨by_contra fun h ↦ hna ⟨hab, Or.inl h⟩, by_contra fun h ↦ hna ⟨hab, Or.inr h⟩⟩
    have hnonedge : (L v₀ v₂ = 0 ∧ N v₀ v₂ = 0) ∧ (L v₂ v₀ = 0 ∧ N v₂ v₀ = 0) ∧
        (L v₁ v₃ = 0 ∧ N v₁ v₃ = 0) ∧ (L v₃ v₁ = 0 ∧ N v₃ v₁ = 0) :=
      ⟨hne_pair _ _ h02 n02, hne_pair _ _ h02.symm (fun h ↦ n02 (hsym _ _ h)),
       hne_pair _ _ h13 n13, hne_pair _ _ h13.symm (fun h ↦ n13 (hsym _ _ h))⟩
    obtain ⟨g₀, g₁, gL, gN, hG22_e⟩ := exists_G22_entries_bq hG22_mem
    have hG33_nonedge := nonedge_sum_bq hG33_mem
    exact not_c4_biquadratic ht_pos ht_inj h01 h02 h03 h12 h13 h23 hκ_ne hJ rfl
      hk22 hk21 hk12 hk11 hk10 hk01 hk00 hR1 hL_adj_e hG22_e hnonedge
      e01.2 (hsym _ _ e01).2 e12.2 (hsym _ _ e12).2 e23.2 (hsym _ _ e23).2
      e30.2 (hsym _ _ e30).2
      (hG33_nonedge v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hnonedge.1 hnonedge.2.1.2)
      (hG33_nonedge v₁ v₀ v₃ v₂ h01.symm h13 h12 h03 h02 h23.symm hnonedge.2.2.1 hnonedge.2.2.2.2)
  · have hzero := biquad_eq_zero_of_diamond (c := c) rfl rfl ht_inj
      (fun j ↦ (ht_pos j).ne') h01 h02 h03 h12 h13 h23
      (hbiquad _ _ e01) (hbiquad _ _ (hsym _ _ e12)) (hbiquad _ _ (hsym _ _ e13))
      (hbiquad _ _ (hsym _ _ e30)) (hbiquad _ _ e13) (hbiquad _ _ e23)
      (hbiquad _ _ (hsym _ _ e01))
    dsimp only at hM_ne
    rcases hM_ne with h | h | h | h | h | h | h
    exacts [h (hzero 2 2), h (hzero 2 1), h (hzero 1 2), h (hzero 1 1),
      h (hzero 1 0), h (hzero 0 1), h (hzero 0 0)]

/-- **Reduction of every surviving \(4\text{B-}0\text{a}\) configuration to the degenerate
(\(M \equiv 0\)) branch.** Combines `exists_biquadratic_normalForm_of_oneDim_quotient` and
`not_nondegenerate_biquadratic_of_eq_eight_four` to force \(M(x, y) \equiv 0\), yielding a
unit-modulus scalar \(\beta' \in \mathbb{C}\) with \(L^\dagger - \beta' L\),
\(N^\dagger - \overline{\beta'} N\), and \(P^2 N + L^\dagger P^{-2}\) all lying in
\(\operatorname{span}_{\mathbb{C}}\{I_4, P^2\}\). -/
theorem eq_degenerate_biquadratic_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {U₂ V₂ U₃ V₃ : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hA₂ : stackMat4 U₂ V₂ ∈ Ksub) (hA₃ : stackMat4 U₃ V₃ ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
        stackMat4 U₂ V₂, stackMat4 U₃ V₃])
    (hU_dep : ∃ a₂ a₃ : ℂ, (a₂ ≠ 0 ∨ a₃ ≠ 0) ∧ a₂ • U₂ + a₃ • U₃ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hV_dep : ∃ b₂ b₃ : ℂ, (b₂ ≠ 0 ∨ b₃ ≠ 0) ∧
      b₂ • (diagonal (fun j ↦ (p j : ℂ)) * V₂) + b₃ • (diagonal (fun j ↦ (p j : ℂ)) * V₃) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
    let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
    let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
    let D0 : Submodule ℂ Mat4 := Submodule.span ℂ ({(1 : Mat4), Dt} : Set Mat4)
    ∃ L N : Mat4, ∃ β' : ℂ,
      stackMat4 Dt (Pinv * L) ∈ Ksub ∧ stackMat4 N Pinv ∈ Ksub ∧
      LinearIndependent ℂ ![(1 : Mat4), Dt, L, N] ∧
      star β' * β' = 1 ∧ Lᴴ - β' • L ∈ D0 ∧ Nᴴ - star β' • N ∈ D0 ∧
      Dt * N + Lᴴ * Dtinv ∈ D0 := by
  intro Pinv Dt Dtinv D0
  obtain ⟨L, N, hB₂, hB₃, hliT⟩ := exists_biquadratic_normalForm_of_oneDim_quotient
    hrank hp_pos hp_inj hA₀ hA₁ hA₂ hA₃ hli hU_dep hV_dep
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let T : Submodule ℂ Mat4 := Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hP_adj : Pᴴ = P := diagonal_conjTranspose_ofReal p
  have hPinv_adj : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal fun j ↦ p j ^ 2
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvPinv : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  have hT_eq : T = Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, L, N]) := by
    have h1T : (1 : Mat4) ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 1 0, hA₀,
      by rw [stackMat4_conjTranspose_mul]; simp⟩
    have hDtT : Dt ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 0 P, hA₁,
      by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, hPP]⟩
    have hLT : L ∈ T := Submodule.subset_span ⟨stackMat4 0 P, hA₁, stackMat4 Dt (Pinv * L), hB₂,
      by rw [stackMat4_conjTranspose_mul]; simp [hP_adj, ← Matrix.mul_assoc,
        show P * Pinv = 1 by rw [show P * Pinv = Pinv * P by ext i j; by_cases h : i = j <;>
          simp [P, Pinv, h, mul_comm]]; exact hPinvP]⟩
    have hNT : N ∈ T := Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 N Pinv, hB₃,
      by rw [stackMat4_conjTranspose_mul]; simp⟩
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, L, N]) ≤ T := by
      rw [Submodule.span_le]; rintro X ⟨i, rfl⟩; fin_cases i; exacts [h1T, hDtT, hLT, hNT]
    have hdimS : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), Dt, L, N])) = 4 := by
      rw [finrank_span_eq_card hliT, Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hT4.symm)).symm
  have hexp : ∀ X ∈ T, ∃ c₀ c₁ c₂ c₃ : ℂ, X = c₀ • (1 : Mat4) + c₁ • Dt + c₂ • L + c₃ • N := by
    intro X hX; rw [hT_eq, Submodule.mem_span_range_iff_exists_fun] at hX
    obtain ⟨cf, hcf⟩ := hX
    exact ⟨cf 0, cf 1, cf 2, cf 3, by simpa [Fin.sum_univ_four, add_assoc] using hcf.symm⟩
  obtain ⟨μ₀, μ₁, β', γ', hL_adj⟩ := hexp Lᴴ (Submodule.subset_span
    ⟨stackMat4 Dt (Pinv * L), hB₂, stackMat4 0 P, hA₁, by
      rw [stackMat4_conjTranspose_mul, Matrix.conjTranspose_mul, hPinv_adj, Matrix.mul_assoc,
        hPinvP, Matrix.mul_one]; simp⟩)
  obtain ⟨ν₀, ν₁, β, γ, hN_adj⟩ := hexp Nᴴ (Submodule.subset_span
    ⟨stackMat4 N Pinv, hB₃, stackMat4 1 0, hA₀, by rw [stackMat4_conjTranspose_mul]; simp⟩)
  obtain ⟨a₀, a₁, cL, cN, hG23⟩ := hexp (Dt * N + Lᴴ * Dtinv) (Submodule.subset_span
    ⟨stackMat4 Dt (Pinv * L), hB₂, stackMat4 N Pinv, hB₃, by
      rw [stackMat4_conjTranspose_mul, hDt_adj, Matrix.conjTranspose_mul, hPinv_adj,
        Matrix.mul_assoc Lᴴ, hPinvPinv]⟩)
  have hM0 : ¬ (let dL : ℂ := star cL * β' + star cN * β;
      let dN : ℂ := star cL * γ' + star cN * γ;
      -β ≠ 0 ∨ dL ≠ 0 ∨ cN * β - cL * γ ≠ 0 ∨
        (β' * γ - γ' * β) - 1 + (cL * dN - cN * dL) ≠ 0 ∨
        γ' * dL - β' * dN ≠ 0 ∨ cN ≠ 0 ∨ -γ' ≠ 0) := fun hM_ne ↦
    not_nondegenerate_biquadratic_of_eq_eight_four hrank hT4 hTno2 hp_pos hp_inj
      hA₀ hA₁ hB₂ hB₃ hliT hL_adj hN_adj hG23 hM_ne
  dsimp only at hM0; push Not at hM0
  obtain ⟨hβ0, hdL0, _, hc11, _, hcN0, hγ'0⟩ := hM0
  replace hβ0 : β = 0 := neg_eq_zero.mp hβ0
  replace hγ'0 : γ' = 0 := neg_eq_zero.mp hγ'0
  have hJ := inv_conj_ids_of_four_li hDt_adj hliT hL_adj hN_adj
  have hβ'n : star β' * β' = 1 := by simpa [hβ0, hγ'0] using hJ.1
  have hcL0 : cL = 0 := by
    have h1 : star β' * cL = 0 := by
      have : star (star cL * β' + star cN * β) = 0 := by rw [hdL0, star_zero]
      simpa [hβ0, star_mul] using this
    have h2 := congrArg (β' * ·) h1; rw [mul_zero] at h2
    have h3 : (star β' * β') * cL = 0 := by linear_combination h2
    rwa [hβ'n, one_mul] at h3
  have hγ_eq : γ = star β' := by
    rw [hγ'0, hβ0, hcL0, hcN0] at hc11
    have hbg : β' * γ = 1 := by linear_combination hc11
    linear_combination star β' * hbg - γ * hβ'n
  have hmemD0 : ∀ r₀ r₁ : ℂ, r₀ • (1 : Mat4) + r₁ • Dt ∈ D0 := fun r₀ r₁ ↦
    Submodule.mem_span_pair.mpr ⟨r₀, r₁, rfl⟩
  refine ⟨L, N, β', hB₂, hB₃, hliT, hβ'n, ?_, ?_, ?_⟩
  · rw [hL_adj, hγ'0, zero_smul, add_zero, show μ₀ • (1 : Mat4) + μ₁ • Dt + β' • L - β' • L =
      μ₀ • (1 : Mat4) + μ₁ • Dt by abel]
    exact hmemD0 μ₀ μ₁
  · rw [hN_adj, hβ0, hγ_eq, zero_smul, add_zero, show ν₀ • (1 : Mat4) + ν₁ • Dt + star β' • N -
      star β' • N = ν₀ • (1 : Mat4) + ν₁ • Dt by abel]
    exact hmemD0 ν₀ ν₁
  · rw [hG23, hcL0, hcN0, zero_smul, zero_smul, add_zero, add_zero]
    exact hmemD0 a₀ a₁

end Kraus

end
