/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalarGraph
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalarHermitian

/-!
# Complete elementary closure of the scalar \((8, 4)\) Gram-span branch

Retires the entire scalar \(P = \lambda I_4, \dim_{\mathbb{C}} T \le 4\) branch of the \((8, 4)\)
constant-rank-\(4\) Gram-span obstruction for arbitrary complex Pauli coefficients (removing the
Hermitian-\(X_a\) restriction of `ConfusabilityGramEightFourPauli`):

1. **Hermitian-middle scalar closure:** diagonalizing Hermitian \(M\) to
   \(\operatorname{diag}(m_0, m_1, m_2, m_3)\) with pairwise distinct traceless
   \(m_j \in \mathbb{R}\), \(\dagger\)-closure (\(J \bar{J} = I_2\)) and the cross-Gram equations
   \(A_2^\dagger A_3, A_3^\dagger A_2 \in T\) force the off-diagonal support graph of \((L, N)\)
   to be connected with maximum degree at most \(2\), hence isomorphic to \(P_4\) or \(C_4\), both
   ruled out by `ConfusabilityGramEightFourScalarGraph`.
2. **Unconditional scalar branch closure:** combining traceless Pauli normalization, Hermitian
   middle-block reduction, and the Hermitian-middle closure proves that no \(4\)-dimensional
   constant-rank-\(4\) subspace containing \([I_4; 0]\) and \([0; I_4]\) can have
   \(\dim_{\mathbb{C}} T \le 4\) avoiding ranks \(1\) and \(2\).
3. **Orthogonal-pair closure:** no \(4\)-dimensional constant-rank-\(4\) subspace with
   \(\dim_{\mathbb{C}} T \le 4\) avoiding ranks \(1\) and \(2\) can contain nonzero orthogonal
   matrices \(A_0, A_1\) (\(A_0^\dagger A_1 = 0\)) with proportional Gram matrices
   \(A_1^\dagger A_1 = c \, A_0^\dagger A_0\).

**Scope restriction (general dimension \(D \ge 6\)):** completely closes the scalar
\(P = \lambda I_4\) branch of the \((8, 4), \dim_{\mathbb{C}} T \le 4\) Gram-span obstruction
(corresponding to the \(D = 8, r \ge 16\) two-shot boundary); see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_scalar_pauli_hermitian_middle_of_eq_eight_four`
* `Kraus.not_scalar_gramSpan_eq_four_of_eq_eight_four`
* `Kraus.exists_simulDiag_transport_of_orthogonal_pair`
* `Kraus.not_scalar_orthPair_gramSpan_le_four_of_eq_eight_four`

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

/-! ### Closure of the Hermitian-middle scalar branch -/

/-- Conjugation by a unitary preserves the rank bound \(\ge 3\) on nonzero elements. -/
private lemma map_conj_no2_sc {T : Submodule ℂ Mat4} {U : Mat4} (hUUh : U * Uᴴ = 1)
    (hTno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank) :
    ∀ X ∈ T.map (rectTwoSidedMul Uᴴ U), X ≠ 0 → 3 ≤ X.rank := by
  rintro _ ⟨X, hXT, rfl⟩ hne
  have hXne : X ≠ 0 := fun h0 ↦ hne (by change Uᴴ * X * U = 0; rw [h0, mul_zero, zero_mul])
  have hrk : (Uᴴ * X * U).rank = X.rank := le_antisymm
    ((rank_mul_le_left (Uᴴ * X) U).trans (rank_mul_le_right Uᴴ X))
    (by conv_lhs => rw [show X = U * (Uᴴ * X * U) * Uᴴ from
          calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hUUh, one_mul, mul_one]
            _ = U * (Uᴴ * X * U) * Uᴴ := by simp only [mul_assoc]]
        exact (rank_mul_le_left _ Uᴴ).trans (rank_mul_le_right U _))
  change 3 ≤ (Uᴴ * X * U).rank; rw [hrk]; exact hTno2 X hXT hXne

/-- The conjugated Gram span is closed under adjoints. -/
private lemma map_conj_adj_sc {Ksub : Submodule ℂ Mat84} {U : Mat4} :
    let T : Submodule ℂ Mat4 :=
      Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
    ∀ X ∈ T.map (rectTwoSidedMul Uᴴ U), Xᴴ ∈ T.map (rectTwoSidedMul Uᴴ U) := by
  intro T
  rintro _ ⟨X, hXT, rfl⟩
  have hXadj : Xᴴ ∈ T := by
    induction hXT using Submodule.span_induction with
    | mem _ hx => obtain ⟨A, hA, B, hB, rfl⟩ := hx
                  exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
    | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
  exact ⟨Xᴴ, hXadj, by
    change Uᴴ * Xᴴ * U = (Uᴴ * X * U)ᴴ; simp [conjTranspose_mul, mul_assoc]⟩

/-- Unitary conjugation preserves the absence of a common eigenvector of the two pencils. -/
private lemma no_common_eig_conj_sc {U L M N : Mat4} (hUhU : Uᴴ * U = 1) (hUUh : U * Uᴴ = 1)
    (hno : ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (α • M + β • L) *ᵥ v = μ • v) ∧ (∃ ν : ℂ, (α • N + β • M) *ᵥ v = ν • v))) :
    ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (α • (Uᴴ * M * U) + β • (Uᴴ * L * U)) *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (α • (Uᴴ * N * U) + β • (Uᴴ * M * U)) *ᵥ v = ν • v)) := by
  rintro α β hab v hvne ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩
  have hUv : U *ᵥ v ≠ 0 := fun h0 ↦ hvne <| by
    have := congrArg (Uᴴ *ᵥ ·) h0; rwa [mulVec_mulVec, hUhU, one_mulVec, mulVec_zero] at this
  refine hno α β hab (U *ᵥ v) hUv ⟨⟨μ, ?_⟩, ⟨ν, ?_⟩⟩
  · calc (α • M + β • L) *ᵥ (U *ᵥ v)
        = (U * (Uᴴ * (α • M + β • L) * U)) *ᵥ v := by
          rw [mulVec_mulVec]; refine congrArg (· *ᵥ v) ?_
          calc (α • M + β • L) * U = (U * Uᴴ) * (α • M + β • L) * U := by rw [hUUh, one_mul]
            _ = U * (Uᴴ * (α • M + β • L) * U) := by simp only [mul_assoc]
      _ = U *ᵥ ((α • (Uᴴ * M * U) + β • (Uᴴ * L * U)) *ᵥ v) := by
          rw [← mulVec_mulVec]; refine congrArg (fun X ↦ U *ᵥ (X *ᵥ v)) ?_
          simp [Matrix.mul_add, Matrix.add_mul]
      _ = U *ᵥ (μ • v) := by rw [hμ]
      _ = μ • (U *ᵥ v) := mulVec_smul U μ v
  · calc (α • N + β • M) *ᵥ (U *ᵥ v)
        = (U * (Uᴴ * (α • N + β • M) * U)) *ᵥ v := by
          rw [mulVec_mulVec]; refine congrArg (· *ᵥ v) ?_
          calc (α • N + β • M) * U = (U * Uᴴ) * (α • N + β • M) * U := by rw [hUUh, one_mul]
            _ = U * (Uᴴ * (α • N + β • M) * U) := by simp only [mul_assoc]
      _ = U *ᵥ ((α • (Uᴴ * N * U) + β • (Uᴴ * M * U)) *ᵥ v) := by
          rw [← mulVec_mulVec]; refine congrArg (fun X ↦ U *ᵥ (X *ᵥ v)) ?_
          simp [Matrix.mul_add, Matrix.add_mul]
      _ = U *ᵥ (ν • v) := by rw [hν]
      _ = ν • (U *ᵥ v) := mulVec_smul U ν v

/-- Three distinct neighbours of one vertex contradict the quadratic edge relation. -/
private lemma not_three_adj_sc {adj : Fin 4 → Fin 4 → Prop} {m : Fin 4 → ℝ}
    (hm_inj : Function.Injective m) (hadj_sym : ∀ i j, adj i j → adj j i) (p q : ℂ) (r : ℂ → ℂ)
    (hdet : ∀ i j, adj i j →
      (m i : ℂ) ^ 2 + (p * (m j : ℂ) - q) * (m i : ℂ) + r (m j : ℂ) = 0) :
    ∀ j i₁ i₂ i₃ : Fin 4, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      adj j i₁ → adj j i₂ → adj j i₃ → False := fun j i₁ i₂ i₃ h12 h13 h23 e1 e2 e3 ↦ by
  have q1 := hdet i₁ j (hadj_sym _ _ e1)
  have q2 := hdet i₂ j (hadj_sym _ _ e2)
  have q3 := hdet i₃ j (hadj_sym _ _ e3)
  have hm12 : (m i₁ : ℂ) - (m i₂ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h ↦ h12 (hm_inj h))
  have hm13 : (m i₁ : ℂ) - (m i₃ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h ↦ h13 (hm_inj h))
  have hm23 : (m i₂ : ℂ) - (m i₃ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h ↦ h23 (hm_inj h))
  have hlin12 : (m i₁ : ℂ) + (m i₂ : ℂ) + (p * (m j : ℂ) - q) = 0 :=
    (mul_eq_zero.mp (by linear_combination q1 - q2 : ((m i₁ : ℂ) - (m i₂ : ℂ)) *
      ((m i₁ : ℂ) + (m i₂ : ℂ) + (p * (m j : ℂ) - q)) = 0)).resolve_left hm12
  have hlin13 : (m i₁ : ℂ) + (m i₃ : ℂ) + (p * (m j : ℂ) - q) = 0 :=
    (mul_eq_zero.mp (by linear_combination q1 - q3 : ((m i₁ : ℂ) - (m i₃ : ℂ)) *
      ((m i₁ : ℂ) + (m i₃ : ℂ) + (p * (m j : ℂ) - q)) = 0)).resolve_left hm13
  exact hm23 (by linear_combination hlin12 - hlin13)

/-- The off-diagonal support graph of \(L_1, N_1\) is connected. -/
private lemma adj_connected_sc {T₁ : Submodule ℂ Mat4} {M₁ L₁ N₁ : Mat4} {m : Fin 4 → ℝ}
    (hT₁_ge4 : 4 ≤ Module.finrank ℂ T₁) (hT₁_adj : ∀ X ∈ T₁, Xᴴ ∈ T₁)
    (hT₁_no2 : ∀ X ∈ T₁, X ≠ 0 → 3 ≤ X.rank)
    (hT₁_expand : ∀ X ∈ T₁, ∃ a₀ a₁ a₂ a₃ : ℂ,
      X = a₀ • (1 : Mat4) + a₁ • M₁ + a₂ • L₁ + a₃ • N₁)
    (hM₁_eq : M₁ = diagonal fun j ↦ (m j : ℂ))
    (hadj_sym : ∀ i j : Fin 4, i ≠ j ∧ (L₁ i j ≠ 0 ∨ N₁ i j ≠ 0) →
      j ≠ i ∧ (L₁ j i ≠ 0 ∨ N₁ j i ≠ 0)) :
    ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, i ≠ j ∧ (L₁ i j ≠ 0 ∨ N₁ i j ≠ 0) := by
  let adj : Fin 4 → Fin 4 → Prop := fun i j ↦ i ≠ j ∧ (L₁ i j ≠ 0 ∨ N₁ i j ≠ 0)
  change ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, adj i j
  replace hadj_sym : ∀ i j, adj i j → adj j i := hadj_sym
  intro S hSne hSnu; by_contra hno; push Not at hno
  let V : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {v | ∃ i ∈ S, v = Pi.single i (1 : ℂ)}
  have hVinv : ∀ X ∈ T₁, ∀ v ∈ V, X *ᵥ v ∈ V := by
    intro X hXT₁ v hv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨i, hiS, rfl⟩ := hx
        obtain ⟨a₀', a₁', a₂', a₃', rfl⟩ := hT₁_expand X hXT₁
        have hcol : (a₀' • (1 : Mat4) + a₁' • M₁ + a₂' • L₁ + a₃' • N₁) *ᵥ
            Pi.single i (1 : ℂ) = ∑ k ∈ S,
            (a₀' • (1 : Mat4) + a₁' • M₁ + a₂' • L₁ + a₃' • N₁) k i • Pi.single k (1 : ℂ) := by
          ext k
          simp only [mulVec_single_one, col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hkS : k ∈ S
          · rw [Finset.sum_eq_single k
              (fun x _ hxk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hxk)])
              (fun h ↦ absurd hkS h)]; simp
          · rw [Finset.sum_eq_zero (fun x hxS ↦ by
              simp [Pi.single_eq_of_ne (show k ≠ x from fun h ↦ hkS (h ▸ hxS))])]
            have hki : k ≠ i := fun h ↦ hkS (h ▸ hiS)
            have hnot' : ¬ adj k i := fun h ↦ hno i hiS k hkS (hadj_sym k i h)
            have hL0 : L₁ k i = 0 := by_contra fun hL ↦ hnot' ⟨hki, Or.inl hL⟩
            have hN0 : N₁ k i = 0 := by_contra fun hN ↦ hnot' ⟨hki, Or.inr hN⟩
            simp [hM₁_eq, one_apply_ne hki, diagonal_apply_ne _ hki, hL0, hN0]
        rw [hcol]
        exact V.sum_mem fun k hkS ↦ V.smul_mem _ (Submodule.subset_span ⟨k, hkS, rfl⟩)
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [mulVec_add]; exact V.add_mem h1 h2
    | smul _ _ _ h1 => rw [mulVec_smul]; exact V.smul_mem _ h1
  rcases irreducible_of_four_dim_rank_ge_three_of_eq_four hT₁_ge4 hT₁_adj hT₁_no2 hVinv with
    hbot | htop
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
          simp [Pi.single_eq_of_ne (show j ≠ i from fun h ↦ hjnot (h ▸ hiS))]
      | zero => rfl
      | add _ _ _ _ h1 h2 => simp [h1, h2]
      | smul _ _ _ h1 => simp [h1]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hvj _ hmem)

/-- Involutivity of the adjoint in the basis \(\{I, M_1, L_1, N_1\}\). -/
private lemma inv_conj_ids_sc {M₁ L₁ N₁ : Mat4} {μL μN β' γ' β γ : ℂ}
    (hli4 : LinearIndependent ℂ ![(1 : Mat4), M₁, L₁, N₁]) (hM₁h : M₁ᴴ = M₁)
    (hL₁h_eq : L₁ᴴ = μL • M₁ + β' • L₁ + γ' • N₁)
    (hN₁h_eq : N₁ᴴ = μN • M₁ + β • L₁ + γ • N₁) :
    star β' * β' + star γ' * β = 1 ∧ star β' * γ' + star γ' * γ = 0 ∧
      star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1 := by
  have hLL : (L₁ᴴ)ᴴ = L₁ := conjTranspose_conjTranspose L₁
  have hNN : (N₁ᴴ)ᴴ = N₁ := conjTranspose_conjTranspose N₁
  conv_lhs at hLL => rw [hL₁h_eq]
  conv_lhs at hNN => rw [hN₁h_eq]
  simp only [conjTranspose_add, conjTranspose_smul, hM₁h, hL₁h_eq, hN₁h_eq] at hLL hNN
  have h1 : (0 : ℂ) • (1 : Mat4) + (star μL + star β' * μL + star γ' * μN) • M₁ +
      (star β' * β' + star γ' * β - 1) • L₁ + (star β' * γ' + star γ' * γ) • N₁ = 0 := by
    have hsub := sub_eq_zero.mpr hLL
    rw [← hsub]; module
  have h2 : (0 : ℂ) • (1 : Mat4) + (star μN + star β * μL + star γ * μN) • M₁ +
      (star β * β' + star γ * β) • L₁ + (star β * γ' + star γ * γ - 1) • N₁ = 0 := by
    have hsub := sub_eq_zero.mpr hNN
    rw [← hsub]; module
  have hl1 := Fintype.linearIndependent_iff.mp hli4
    ![0, star μL + star β' * μL + star γ' * μN, star β' * β' + star γ' * β - 1,
      star β' * γ' + star γ' * γ] (by simpa [Fin.sum_univ_four, add_assoc] using h1)
  have hl2 := Fintype.linearIndependent_iff.mp hli4
    ![0, star μN + star β * μL + star γ * μN, star β * β' + star γ * β,
      star β * γ' + star γ * γ - 1] (by simpa [Fin.sum_univ_four, add_assoc] using h2)
  exact ⟨sub_eq_zero.mp (hl1 2), hl1 3, hl2 2, sub_eq_zero.mp (hl2 3)⟩

/-- Rank at least \(3\) on \(T_1\) forces distinct diagonal entries of \(M_1\). -/
private lemma injective_of_diag_mem_sc {T₁ : Submodule ℂ Mat4} {M₁ L₁ N₁ : Mat4}
    {m : Fin 4 → ℝ} (hT₁_no2 : ∀ X ∈ T₁, X ≠ 0 → 3 ≤ X.rank)
    (hli4 : LinearIndependent ℂ ![(1 : Mat4), M₁, L₁, N₁])
    (hM₁_eq : M₁ = diagonal fun j ↦ (m j : ℂ)) (hI_T₁ : (1 : Mat4) ∈ T₁) (hM₁_T₁ : M₁ ∈ T₁) :
    Function.Injective m := fun a b hab ↦ by
  by_contra hne
  let X : Mat4 := M₁ - (m a : ℂ) • (1 : Mat4)
  have hXT₁ : X ∈ T₁ := T₁.sub_mem hM₁_T₁ (T₁.smul_mem _ hI_T₁)
  have hXne : X ≠ 0 := fun h0 ↦ one_ne_zero <| Fintype.linearIndependent_iff.mp hli4
    ![-(m a : ℂ), 1, 0, 0]
    (by simpa [Fin.sum_univ_four, X, sub_eq_add_neg, add_comm] using h0) 1
  have hker_e : ∀ c : Fin 4, m c = m a →
      (Pi.single c (1 : ℂ) : Fin 4 → ℂ) ∈ LinearMap.ker X.mulVecLin := fun c hc ↦ by
    change X *ᵥ Pi.single c (1 : ℂ) = 0; ext k
    simp only [X, hM₁_eq, sub_mulVec, mulVec_diagonal, smul_mulVec, one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hkc : k = c
    · subst hkc; simp [hc]
    · simp [hkc]
  have hli_ab : LinearIndependent ℂ
      ![(Pi.single a (1 : ℂ) : Fin 4 → ℂ), (Pi.single b (1 : ℂ) : Fin 4 → ℂ)] := by
    rw [Fintype.linearIndependent_iff]; intro c hc t; fin_cases t
    · simpa [Fin.sum_univ_two, hne] using congrFun hc a
    · simpa [Fin.sum_univ_two, Ne.symm hne] using congrFun hc b
  have hker2 : 2 ≤ Module.finrank ℂ (LinearMap.ker X.mulVecLin) := by
    have hle : Submodule.span ℂ (Set.range
        ![(Pi.single a (1 : ℂ) : Fin 4 → ℂ), (Pi.single b (1 : ℂ) : Fin 4 → ℂ)]) ≤
        LinearMap.ker X.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      exacts [hker_e a rfl, hker_e b hab.symm]
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range
        ![(Pi.single a (1 : ℂ) : Fin 4 → ℂ), (Pi.single b (1 : ℂ) : Fin 4 → ℂ)])) = 2 := by
      rw [finrank_span_eq_card hli_ab, Fintype.card_fin]
    exact h2.symm.trans_le (Submodule.finrank_mono hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hge3 := hT₁_no2 X hXT₁ hXne
  rw [Matrix.finrank_range_mulVecLin] at hrn; omega

/-- Unitary conjugation preserves linear independence. -/
private lemma linearIndependent_conj_sc {U L M N : Mat4} (hUUh : U * Uᴴ = 1)
    (hli_LMN : LinearIndependent ℂ ![L, M, N]) :
    LinearIndependent ℂ ![Uᴴ * L * U, Uᴴ * M * U, Uᴴ * N * U] := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 : Uᴴ * (c 0 • L + c 1 • M + c 2 • N) * U = 0 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have h1 : c 0 • L + c 1 • M + c 2 • N = 0 :=
    calc c 0 • L + c 1 • M + c 2 • N
        = (U * Uᴴ) * (c 0 • L + c 1 • M + c 2 • N) * (U * Uᴴ) := by rw [hUUh, one_mul, mul_one]
      _ = U * (Uᴴ * (c 0 • L + c 1 • M + c 2 • N) * U) * Uᴴ := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  exact Fintype.linearIndependent_iff.mp hli_LMN c
    (by simpa [Fin.sum_univ_three, add_assoc] using h1) j

/-- **Closure of the Hermitian-middle scalar \((8, 4)\) branch.** No constant-rank-\(4\) subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) with Gram span \(T\) of dimension at most \(4\)
avoiding ranks \(1\) and \(2\) can contain linearly independent
\([I_4; 0], [0; I_4], [M; N], [L; M]\) with traceless linearly independent \(L, M, N \in T\) and
Hermitian \(M^\dagger = M\). -/
theorem not_scalar_pauli_hermitian_middle_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    {L M N : Mat4} (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 M N ∈ Ksub) (hA₃ : stackMat4 L M ∈ Ksub)
    (hli : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M])
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    (hLtr : L.trace = 0) (hMtr : M.trace = 0) (hNtr : N.trace = 0)
    (hli_LMN : LinearIndependent ℂ ![L, M, N]) (hMh : Mᴴ = M) : False := by
  set T : Submodule ℂ Mat4 :=
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hMh' : M.IsHermitian := hMh
  let U : Mat4 := hMh'.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hMh'.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hUhU
  let m : Fin 4 → ℝ := hMh'.eigenvalues
  have hMdiag : Uᴴ * M * U = diagonal fun j ↦ (m j : ℂ) := by
    have hspec : M = U * diagonal (RCLike.ofReal ∘ m) * Uᴴ := by
      simpa only [U, m, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
        using hMh'.spectral_theorem
    calc Uᴴ * M * U = Uᴴ * (U * diagonal (RCLike.ofReal ∘ m) * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ m) * (Uᴴ * U) := by simp only [mul_assoc]
      _ = diagonal fun j ↦ (m j : ℂ) := by rw [hUhU, one_mul, mul_one]; rfl
  let L₁ : Mat4 := Uᴴ * L * U; let M₁ : Mat4 := Uᴴ * M * U; let N₁ : Mat4 := Uᴴ * N * U
  let T₁ : Submodule ℂ Mat4 := T.map (rectTwoSidedMul Uᴴ U)
  have hM₁_eq : M₁ = diagonal fun j ↦ (m j : ℂ) := hMdiag
  have hM₁h : M₁ᴴ = M₁ := by rw [hM₁_eq]; exact diagonal_conjTranspose_ofReal m
  have hT₁_le4 : Module.finrank ℂ T₁ ≤ 4 := (Submodule.finrank_map_le _ _).trans hT4
  have hT₁_no2 : ∀ X ∈ T₁, X ≠ 0 → 3 ≤ X.rank := map_conj_no2_sc hUUh hTno2
  have hT₁_adj : ∀ X ∈ T₁, Xᴴ ∈ T₁ := map_conj_adj_sc
  have hgram : ∀ U₁ V₁ U₂ V₂ : Mat4, stackMat4 U₁ V₁ ∈ Ksub →
      stackMat4 U₂ V₂ ∈ Ksub → U₁ᴴ * U₂ + V₁ᴴ * V₂ ∈ T := by
    intro U₁ V₁ U₂ V₂ h1 h2
    exact Submodule.subset_span ⟨stackMat4 U₁ V₁, h1, stackMat4 U₂ V₂, h2,
      (stackMat4_conjTranspose_mul U₁ V₁ U₂ V₂).symm⟩
  have hI_T₁ : (1 : Mat4) ∈ T₁ := ⟨1, by simpa using hgram 1 0 1 0 hA₀ hA₀,
    by change Uᴴ * 1 * U = 1; rw [mul_one, hUhU]⟩
  have hL₁_T₁ : L₁ ∈ T₁ := ⟨L, by simpa using hgram 1 0 L M hA₀ hA₃, rfl⟩
  have hM₁_T₁ : M₁ ∈ T₁ := ⟨M, by simpa using hgram 1 0 M N hA₀ hA₂, rfl⟩
  have hN₁_T₁ : N₁ ∈ T₁ := ⟨N, by simpa using hgram 0 1 M N hA₁ hA₂, rfl⟩
  have hconj_mul : ∀ A B : Mat4, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := fun A B ↦
    calc Uᴴ * (A * B) * U = Uᴴ * A * (1 * B) * U := by rw [one_mul]; simp only [mul_assoc]
      _ = Uᴴ * A * ((U * Uᴴ) * B) * U := by rw [hUUh]
      _ = (Uᴴ * A * U) * (Uᴴ * B * U) := by simp only [mul_assoc]
  have hconj_h : ∀ A : Mat4, Uᴴ * Aᴴ * U = (Uᴴ * A * U)ᴴ := fun A ↦ by
    simp [conjTranspose_mul, mul_assoc]
  have hG22_T₁ : M₁ᴴ * M₁ + N₁ᴴ * N₁ ∈ T₁ := ⟨Mᴴ * M + Nᴴ * N, hgram M N M N hA₂ hA₂, by
    change Uᴴ * (Mᴴ * M + Nᴴ * N) * U = _
    rw [Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul, hconj_h, hconj_h]⟩
  have hG33_T₁ : L₁ᴴ * L₁ + M₁ᴴ * M₁ ∈ T₁ := ⟨Lᴴ * L + Mᴴ * M, hgram L M L M hA₃ hA₃, by
    change Uᴴ * (Lᴴ * L + Mᴴ * M) * U = _
    rw [Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul, hconj_h, hconj_h]⟩
  have hG23_T₁ : M₁ * L₁ + N₁ᴴ * M₁ ∈ T₁ := ⟨Mᴴ * L + Nᴴ * M, hgram M N L M hA₂ hA₃, by
    change Uᴴ * (Mᴴ * L + Nᴴ * M) * U = _
    rw [hMh, Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul, hconj_h]⟩
  have htr_conj : ∀ A : Mat4, (Uᴴ * A * U).trace = A.trace := fun A ↦ by
    rw [trace_mul_comm (Uᴴ * A) U, ← mul_assoc, hUUh, one_mul]
  have hL₁tr : L₁.trace = 0 := (htr_conj L).trans hLtr
  have hM₁tr : M₁.trace = 0 := (htr_conj M).trans hMtr
  have hN₁tr : N₁.trace = 0 := (htr_conj N).trans hNtr
  have hli_LMN₁ : LinearIndependent ℂ ![L₁, M₁, N₁] := linearIndependent_conj_sc hUUh hli_LMN
  have hli4 : LinearIndependent ℂ ![(1 : Mat4), M₁, L₁, N₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 : c 0 • (1 : Mat4) + c 1 • M₁ + c 2 • L₁ + c 3 • N₁ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have htr := congrArg Matrix.trace h0
    simp only [trace_add, trace_smul, trace_one, Fintype.card_fin, hL₁tr, hM₁tr, hN₁tr,
      smul_eq_mul, mul_zero, add_zero, trace_zero] at htr
    have hc0 : c 0 = 0 := by linear_combination htr / 4
    rw [hc0, zero_smul, zero_add] at h0
    have h123 := Fintype.linearIndependent_iff.mp hli_LMN₁ ![c 2, c 1, c 3]
      (by simpa [Fin.sum_univ_three, add_assoc, add_comm, add_left_comm] using h0)
    fin_cases j; exacts [hc0, h123 1, h123 0, h123 2]
  have hT₁_span : Submodule.span ℂ (Set.range ![(1 : Mat4), M₁, L₁, N₁]) = T₁ := by
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), M₁, L₁, N₁]) ≤ T₁ := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      exacts [hI_T₁, hM₁_T₁, hL₁_T₁, hN₁_T₁]
    have h4 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), M₁, L₁, N₁])) = 4 := by
      rw [finrank_span_eq_card hli4, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
  have hT₁_ge4 : 4 ≤ Module.finrank ℂ T₁ := by
    rw [← hT₁_span, finrank_span_eq_card hli4, Fintype.card_fin]
  have hT₁_expand : ∀ X ∈ T₁, ∃ a₀ a₁ a₂ a₃ : ℂ,
      X = a₀ • (1 : Mat4) + a₁ • M₁ + a₂ • L₁ + a₃ • N₁ := fun X hX ↦ by
    have hX' : X ∈ Submodule.span ℂ (Set.range ![(1 : Mat4), M₁, L₁, N₁]) := hT₁_span.symm ▸ hX
    rw [Submodule.mem_span_range_iff_exists_fun] at hX'
    obtain ⟨c, hc⟩ := hX'; refine ⟨c 0, c 1, c 2, c 3, ?_⟩
    rw [← hc, Fin.sum_univ_four]; simp [add_assoc]
  have hm_inj : Function.Injective m :=
    injective_of_diag_mem_sc hT₁_no2 hli4 hM₁_eq hI_T₁ hM₁_T₁
  obtain ⟨μL₀, μL, β', γ', hL₁h_eq⟩ := hT₁_expand L₁ᴴ (hT₁_adj L₁ hL₁_T₁)
  obtain ⟨μN₀, μN, β, γ, hN₁h_eq⟩ := hT₁_expand N₁ᴴ (hT₁_adj N₁ hN₁_T₁)
  have hμ0 : μL₀ = 0 ∧ μN₀ = 0 := by
    have h1 := congrArg Matrix.trace hL₁h_eq; have h2 := congrArg Matrix.trace hN₁h_eq
    simp only [trace_conjTranspose, hL₁tr, hN₁tr, star_zero, trace_add, trace_smul, trace_one,
      Fintype.card_fin, hM₁tr, smul_eq_mul, mul_zero, add_zero] at h1 h2
    exact ⟨by linear_combination -h1 / 4, by linear_combination -h2 / 4⟩
  rw [hμ0.1, zero_smul, zero_add] at hL₁h_eq; rw [hμ0.2, zero_smul, zero_add] at hN₁h_eq
  have hJ_inv := inv_conj_ids_sc hli4 hM₁h hL₁h_eq hN₁h_eq
  obtain ⟨a₀, a₁, cL, cN, hG23_eq⟩ := hT₁_expand (M₁ * L₁ + N₁ᴴ * M₁) hG23_T₁
  let dL : ℂ := star cL * β' + star cN * β; let dN : ℂ := star cL * γ' + star cN * γ
  have hG32_off : ∀ i j : Fin 4, i ≠ j →
      (β' * (m j : ℂ) - dL) * L₁ i j + ((m i : ℂ) + γ' * (m j : ℂ) - dN) * N₁ i j = 0 := by
    have hG32_eq : L₁ᴴ * M₁ + M₁ * N₁ = star a₀ • (1 : Mat4) +
        (star a₁ + star cL * μL + star cN * μN) • M₁ + dL • L₁ + dN • N₁ := by
      have h := congrArg conjTranspose hG23_eq
      simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_one,
        conjTranspose_conjTranspose, hM₁h] at h
      rw [h, hL₁h_eq, hN₁h_eq]; simp only [dL, dN]; module
    intro i j hij
    have h1 := congrFun (congrFun hG32_eq i) j
    have hLij : L₁ᴴ i j = β' * L₁ i j + γ' * N₁ i j := by
      simpa [hM₁_eq, diagonal_apply_ne _ hij] using congrFun (congrFun hL₁h_eq i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, hM₁_eq, mul_diagonal,
      diagonal_mul, diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_add] at h1
    rw [hLij] at h1; linear_combination h1
  have hG23_off : ∀ i j : Fin 4, i ≠ j →
      ((m i : ℂ) + β * (m j : ℂ) - cL) * L₁ i j + (γ * (m j : ℂ) - cN) * N₁ i j = 0 := by
    intro i j hij
    have h1 := congrFun (congrFun hG23_eq i) j
    have hNij : N₁ᴴ i j = β * L₁ i j + γ * N₁ i j := by
      simpa [hM₁_eq, diagonal_apply_ne _ hij] using congrFun (congrFun hN₁h_eq i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, hM₁_eq, mul_diagonal,
      diagonal_mul, diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, zero_add] at h1
    rw [hNij] at h1; linear_combination h1
  let adj : Fin 4 → Fin 4 → Prop := fun i j ↦ i ≠ j ∧ (L₁ i j ≠ 0 ∨ N₁ i j ≠ 0)
  have hadj_sym : ∀ i j : Fin 4, adj i j → adj j i := by
    rintro i j ⟨hij, hne⟩; refine ⟨hij.symm, ?_⟩
    by_contra h0; push Not at h0
    have hLh : L₁ᴴ i j = 0 := by change star (L₁ j i) = 0; rw [h0.1, star_zero]
    have hNh : N₁ᴴ i j = 0 := by change star (N₁ j i) = 0; rw [h0.2, star_zero]
    have h1 : β' * L₁ i j + γ' * N₁ i j = 0 := by
      have h := (congrFun (congrFun hL₁h_eq i) j).symm
      rw [hLh] at h; simpa [hM₁_eq, diagonal_apply_ne _ hij] using h
    have h2 : β * L₁ i j + γ * N₁ i j = 0 := by
      have h := (congrFun (congrFun hN₁h_eq i) j).symm
      rw [hNh] at h; simpa [hM₁_eq, diagonal_apply_ne _ hij] using h
    rcases hne with hL | hN
    · exact hL (by
        linear_combination star β' * h1 + star γ' * h2 -
          L₁ i j * hJ_inv.1 - N₁ i j * hJ_inv.2.1)
    · exact hN (by
        linear_combination star β * h1 + star γ * h2 -
          L₁ i j * hJ_inv.2.2.1 - N₁ i j * hJ_inv.2.2.2)
  have hadj_conn := adj_connected_sc hT₁_ge4 hT₁_adj hT₁_no2 hT₁_expand hM₁_eq hadj_sym
  have hdetR_zero : ∀ i j : Fin 4, adj i j →
      (m i : ℂ) ^ 2 + ((β + γ') * (m j : ℂ) - (cL + dN)) * (m i : ℂ) +
      ((β * γ' - γ * β') * (m j : ℂ) ^ 2 +
        (-(β * dN) - γ' * cL + γ * dL + β' * cN) * (m j : ℂ) +
        (cL * dN - cN * dL)) = 0 := by
    rintro i j ⟨hij, hne⟩
    have h1 := hG23_off i j hij; have h2 := hG32_off i j hij
    have hdetL : ((m i : ℂ) ^ 2 + ((β + γ') * (m j : ℂ) - (cL + dN)) * (m i : ℂ) +
        ((β * γ' - γ * β') * (m j : ℂ) ^ 2 +
          (-(β * dN) - γ' * cL + γ * dL + β' * cN) * (m j : ℂ) +
          (cL * dN - cN * dL))) * L₁ i j = 0 := by
      linear_combination ((m i : ℂ) + γ' * (m j : ℂ) - dN) * h1 - (γ * (m j : ℂ) - cN) * h2
    have hdetN : ((m i : ℂ) ^ 2 + ((β + γ') * (m j : ℂ) - (cL + dN)) * (m i : ℂ) +
        ((β * γ' - γ * β') * (m j : ℂ) ^ 2 +
          (-(β * dN) - γ' * cL + γ * dL + β' * cN) * (m j : ℂ) +
          (cL * dN - cN * dL))) * N₁ i j = 0 := by
      linear_combination -(β' * (m j : ℂ) - dL) * h1 + ((m i : ℂ) + β * (m j : ℂ) - cL) * h2
    rcases hne with hL | hN
    · exact (mul_eq_zero.mp hdetL).resolve_right hL
    · exact (mul_eq_zero.mp hdetN).resolve_right hN
  have hdeg2 := not_three_adj_sc hm_inj hadj_sym (β + γ') (cL + dN)
    (fun x ↦ (β * γ' - γ * β') * x ^ 2 + (-(β * dN) - γ' * cL + γ * dL + β' * cN) * x +
      (cL * dN - cN * dL)) hdetR_zero
  have hnonedge_gram : ∀ a b : Fin 4, a ≠ b → ¬ adj a b →
      (L₁ᴴ * L₁) a b = 0 ∧ (N₁ᴴ * N₁) a b = 0 := fun a b hab hna ↦ by
    have hzeroT : ∀ X ∈ T₁, X a b = 0 := fun X hX ↦ by
      obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := hT₁_expand X hX
      have hL0 : L₁ a b = 0 := by_contra fun hL ↦ hna ⟨hab, Or.inl hL⟩
      have hN0 : N₁ a b = 0 := by_contra fun hN ↦ hna ⟨hab, Or.inr hN⟩
      simp [one_apply_ne hab, hM₁_eq, diagonal_apply_ne _ hab, hL0, hN0]
    have h1 := hzeroT _ hG33_T₁; have h2 := hzeroT _ hG22_T₁
    have hM2ab : (M₁ᴴ * M₁) a b = 0 := by
      rw [hM₁h, hM₁_eq, diagonal_mul_diagonal, diagonal_apply_ne _ hab]
    simp only [Matrix.add_apply, hM2ab, add_zero, zero_add] at h1 h2; exact ⟨h1, h2⟩
  have hno_diag := no_common_eig_conj_sc hUhU hUUh
    (no_common_eig_of_pauli_li hrank hA₀ hA₁ hA₂ hA₃ hli)
  obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, e01, e12, e23, hna02, hna13,
    hP4_or_C4⟩ := fin4_connected_maxDeg_two (fun i h ↦ h.1 rfl) hadj_sym hadj_conn hdeg2
  rcases hP4_or_C4 with hna03 | e03
  · obtain ⟨hLL02, hNN02⟩ := hnonedge_gram v₀ v₂ h02 hna02
    exact not_p4_hermitian_middle_of_eq_eight_four hM₁_eq h01 h02 h03 h12 h13 h23 e12.2
      (by_contra fun hL ↦ hna02 ⟨h02, Or.inl hL⟩)
      (by_contra fun hN ↦ hna02 ⟨h02, Or.inr hN⟩)
      (by_contra fun hL ↦ hna02 (hadj_sym _ _ ⟨h02.symm, Or.inl hL⟩))
      (by_contra fun hN ↦ hna02 (hadj_sym _ _ ⟨h02.symm, Or.inr hN⟩))
      (by_contra fun hL ↦ hna03 (hadj_sym _ _ ⟨h03.symm, Or.inl hL⟩))
      (by_contra fun hN ↦ hna03 (hadj_sym _ _ ⟨h03.symm, Or.inr hN⟩))
      hLL02 hNN02 hno_diag
  · have htrC : ∑ k : Fin 4, (m k : ℂ) = 0 := by
      simpa [hM₁_eq, trace, diag_apply] using hM₁tr
    exact not_c4_hermitian_middle_of_eq_eight_four hm_inj htrC hJ_inv hG23_off
      h01 h02 h03 h12 h13 h23 adj (fun _ _ ↦ Iff.rfl) hadj_sym
      e01 e12 e23 e03 hna02 hna13 hdetR_zero hnonedge_gram

/-! ### Unconditional scalar and orthogonal-pair \((8, 4)\) closures -/

/-- **Complete elementary closure of the scalar \((8, 4)\) Gram-span branch.** No subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) of dimension at least \(4\) with constant rank \(4\)
on \(K \setminus \{0\}\), containing \([I_4; 0]\) and \([0; I_4]\), can have Gram span \(T\) of
dimension at most \(4\) avoiding ranks \(1\) and \(2\). -/
theorem not_scalar_gramSpan_eq_four_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    (hdim : 4 ≤ Module.finrank ℂ Ksub) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) : False := by
  obtain ⟨L, M, N, _, _, _, hLtr, hMtr, hNtr, hli_LMN, hA₂, hA₃, hli⟩ :=
    exists_pauli_normalized_of_scalar_gramSpan_eq_four hdim hrank hA₀ hA₁ hT4 hTno2
  obtain ⟨K', L', M', N', hK'rk, hK'gram, hA₀', hA₁', hA₂', hA₃', hli',
    _, _, _, hL'tr, hM'tr, hN'tr, hli_LMN', hM'h⟩ :=
    exists_hermitian_middle_of_pauli_normalized hrank hA₀ hA₁ hA₂ hA₃ hli hT4
      hLtr hMtr hNtr hli_LMN
  exact not_scalar_pauli_hermitian_middle_of_eq_eight_four hK'rk hA₀' hA₁' hA₂' hA₃' hli'
    (hK'gram.symm ▸ hT4) (fun X hX hne ↦ hTno2 X (hK'gram ▸ hX) hne)
    hL'tr hM'tr hN'tr hli_LMN' hM'h

/-- **Simultaneous-diagonalization transport of an orthogonal pair in
\(M_{8 \times 4}(\mathbb{C})\).** Given a constant-rank-\(4\) subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span has dimension at most \(4\) and avoids
ranks \(1\) and \(2\), and nonzero orthogonal matrices \(A_0, A_1 \in K\) (\(A_0^\dagger A_1 = 0\)),
left-unitary and right-invertible transport produces a subspace
\(K' \subseteq M_{8 \times 4}(\mathbb{C})\) of the same dimension and constant rank \(4\), whose
Gram span has dimension at most \(4\) and avoids ranks \(1\) and \(2\), containing \([I_4; 0]\)
and \([0; \operatorname{diag}(p)]\) for positive \(p_j > 0\), with \(M \in M_4(\mathbb{C})\)
satisfying \(M^\dagger (A_0^\dagger A_0) M = I_4\) and
\(M^\dagger (A_1^\dagger A_1) M = \operatorname{diag}(p_j^2)\). -/
theorem exists_simulDiag_transport_of_orthogonal_pair {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {A₀ A₁ : Mat84} (hA₀ : A₀ ∈ Ksub) (hA₁ : A₁ ∈ Ksub) (hA₀ne : A₀ ≠ 0) (hA₁ne : A₁ ≠ 0)
    (hA₀₁ : A₀ᴴ * A₁ = 0) :
    ∃ K' : Submodule ℂ Mat84, ∃ p : Fin 4 → ℝ, ∃ M : Mat4,
      Module.finrank ℂ K' = Module.finrank ℂ Ksub ∧
      (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Module.finrank ℂ
        (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) ≤ 4 ∧
      (∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
        X ≠ 0 → 3 ≤ X.rank) ∧
      (∀ j, 0 < p j) ∧
      stackMat4 1 0 ∈ K' ∧
      stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' ∧
      Mᴴ * (A₀ᴴ * A₀) * M = 1 ∧
      Mᴴ * (A₁ᴴ * A₁) * M = diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ) := by
  have hinj_A : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    simp only [Matrix.finrank_range_mulVecLin] at hrn; change A.rank + _ = 4 at hrn; rw [hrank A
        hA hAne] at hrn; omega
  obtain ⟨M, Minv, p, Ublk, hMinvM, hMMinv, hp_pos, hC₀₀, hC₀₁, hC₁₁, _,
    hUblk_Ublkh, _, hUblk_eq⟩ := exists_simulDiag_of_orthogonal_fullRank_pair (n := 4)
      (hinj_A A₀ hA₀ hA₀ne) (hinj_A A₁ hA₁ hA₁ne) hA₀₁
  let C₀ := A₀ * M; let C₁ := A₁ * M
  change C₀ᴴ * C₀ = 1 at hC₀₀; change C₀ᴴ * C₁ = 0 at hC₀₁
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hUblk_C : ∀ X : Mat84, Ublkᴴ * X = stackMat4 (C₀ᴴ * X) ((C₁ * Pinv)ᴴ * X) := fun X ↦ by
    ext i j; by_cases hi : i.val < 4
    · simp only [stackMat4, of_apply, hi, ↓reduceDIte]; rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [conjTranspose_apply, hUblk_eq, hi, ↓reduceDIte]; rfl
    · simp only [stackMat4, of_apply, hi, ↓reduceDIte]; rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [conjTranspose_apply, hUblk_eq, hi, ↓reduceDIte]; rfl
  let φ : Mat84 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ Ublkᴴ * (A * M)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun A hA ↦ by
    have h1 := congrArg (fun X ↦ Ublk * X * Minv) hA
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul] at h1
    rwa [← Matrix.mul_assoc Ublk Ublkᴴ, hUblk_Ublkh, Matrix.one_mul, Matrix.mul_assoc, hMMinv,
      Matrix.mul_one] at h1
  let K' : Submodule ℂ Mat84 := Ksub.map φ
  have hK'dim : Module.finrank ℂ K' = Module.finrank ℂ Ksub := by
    rw [show K' = LinearMap.range (φ.domRestrict Ksub) by ext X; simp [K'],
      LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hφ_inj h)]
  have hK'rank : ∀ A ∈ K', A ≠ 0 → A.rank = 4 := by
    rintro _ ⟨A, hAK, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [φ, h0])
    have hrk : (Ublkᴴ * (A * M)).rank = A.rank := le_antisymm
      ((rank_mul_le_right Ublkᴴ (A * M)).trans (rank_mul_le_left A M))
      (by conv_lhs => rw [show A = Ublk * (Ublkᴴ * (A * M)) * Minv by
            rw [← Matrix.mul_assoc Ublk Ublkᴴ, hUblk_Ublkh, Matrix.one_mul,
              Matrix.mul_assoc, hMMinv, Matrix.mul_one]]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Ublk _))
    change (Ublkᴴ * (A * M)).rank = 4; rw [hrk]; exact hrank A hAK hAne
  have hA₀' : stackMat4 1 0 ∈ K' := ⟨A₀, hA₀, by
    change Ublkᴴ * C₀ = stackMat4 1 0
    rw [hUblk_C, hC₀₀]; refine congrArg (stackMat4 _) ?_
    rw [conjTranspose_mul, Matrix.mul_assoc,
      show C₁ᴴ * C₀ = 0 by simpa [conjTranspose_mul] using congrArg conjTranspose hC₀₁,
      Matrix.mul_zero]⟩
  have hA₁' : stackMat4 0 P ∈ K' := ⟨A₁, hA₁, by
    change Ublkᴴ * C₁ = stackMat4 0 P
    rw [hUblk_C, hC₀₁]; refine congrArg (stackMat4 _) ?_
    rw [conjTranspose_mul, hPinv_h, Matrix.mul_assoc, hC₁₁,
      show (diagonal fun k : Fin 4 ↦ ((p k ^ 2 : ℝ) : ℂ)) = P * P by
        rw [diagonal_mul_diagonal_ofReal]
        exact congrArg diagonal (funext fun j ↦ by simp [sq]),
      ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]⟩
  have hT'_eq : Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B} =
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}).map
        (rectTwoSidedMul Mᴴ M) := by
    have hmul : ∀ A B : Mat84, (Ublkᴴ * (A * M))ᴴ * (Ublkᴴ * (B * M)) = Mᴴ * (Aᴴ * B) * M := by
      intro A B
      calc (Ublkᴴ * (A * M))ᴴ * (Ublkᴴ * (B * M))
          = Mᴴ * Aᴴ * (Ublk * Ublkᴴ) * B * M := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Mᴴ * (Aᴴ * B) * M := by
            rw [hUblk_Ublkh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Submodule.map_span]; refine congrArg (Submodule.span ℂ) ?_; ext X; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨Aᴴ * B, ⟨A, hA, B, hB, rfl⟩, (hmul A B).symm⟩
    · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨φ A, ⟨A, hA, rfl⟩, φ B, ⟨B, hB, rfl⟩, (hmul A B).symm⟩
  have hT'4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) ≤ 4 := by
    rw [hT'_eq]; exact (Submodule.finrank_map_le _ _).trans hT4
  have hT'no2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank := by
    rw [hT'_eq]; rintro _ ⟨X, hXT, rfl⟩ hne
    have hXne : X ≠ 0 := fun h0 ↦ hne (by change Mᴴ * X * M = 0; rw [h0, mul_zero, zero_mul])
    have hMinvh' : Minvᴴ * Mᴴ = 1 :=
      mul_eq_one_comm.mp (by simpa [conjTranspose_mul] using congrArg conjTranspose hMinvM)
    have hrk : (Mᴴ * X * M).rank = X.rank := le_antisymm
      ((rank_mul_le_left (Mᴴ * X) M).trans (rank_mul_le_right Mᴴ X))
      (by conv_lhs => rw [show X = Minvᴴ * (Mᴴ * X * M) * Minv from
            calc X = (Minvᴴ * Mᴴ) * X * (M * Minv) := by rw [hMinvh', hMMinv, one_mul, mul_one]
              _ = Minvᴴ * (Mᴴ * X * M) * Minv := by simp only [mul_assoc]]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Minvᴴ _))
    change 3 ≤ (Mᴴ * X * M).rank; rw [hrk]; exact hTno2 X hXT hXne
  have hM0 : Mᴴ * (A₀ᴴ * A₀) * M = 1 := by
    simpa only [C₀, conjTranspose_mul, Matrix.mul_assoc] using hC₀₀
  have hM1 : Mᴴ * (A₁ᴴ * A₁) * M = diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ) := by
    simpa only [C₁, conjTranspose_mul, Matrix.mul_assoc] using hC₁₁
  exact ⟨K', p, M, hK'dim, hK'rank, hT'4, hT'no2, hp_pos, hA₀', hA₁', hM0, hM1⟩

/-- **Orthogonal-pair closure of the scalar \((8, 4)\) Gram-span branch.** No subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) of dimension at least \(4\) with constant rank \(4\)
on \(K \setminus \{0\}\), whose Gram span \(T\) has dimension at most \(4\) and avoids ranks \(1\)
and \(2\), can contain nonzero orthogonal matrices \(A_0, A_1 \in K\) (\(A_0^\dagger A_1 = 0\))
with proportional Gram matrices \(A_1^\dagger A_1 = c \, A_0^\dagger A_0\). -/
theorem not_scalar_orthPair_gramSpan_le_four_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    (hdim : 4 ≤ Module.finrank ℂ Ksub) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {A₀ A₁ : Mat84} (hA₀ : A₀ ∈ Ksub) (hA₁ : A₁ ∈ Ksub) (hA₀ne : A₀ ≠ 0) (hA₁ne : A₁ ≠ 0)
    (hA₀₁ : A₀ᴴ * A₁ = 0) {c : ℂ} (hprop : A₁ᴴ * A₁ = c • (A₀ᴴ * A₀)) : False := by
  obtain ⟨K', p, M, hK'dim, hK'rank, hT'4, hT'no2, hp_pos, hA₀', hA₁', hM0, hM1⟩ :=
    exists_simulDiag_transport_of_orthogonal_pair hrank hT4 hTno2 hA₀ hA₁ hA₀ne hA₁ne hA₀₁
  have hp_eq : ∀ j : Fin 4, p j = p 0 := fun j ↦ by
    have hdiag : (diagonal fun k : Fin 4 ↦ ((p k ^ 2 : ℝ) : ℂ)) = c • (1 : Mat4) := by
      calc (diagonal fun k : Fin 4 ↦ ((p k ^ 2 : ℝ) : ℂ)) = Mᴴ * (A₁ᴴ * A₁) * M := hM1.symm
        _ = c • (Mᴴ * (A₀ᴴ * A₀) * M) := by rw [hprop, Matrix.mul_smul, Matrix.smul_mul]
        _ = c • (1 : Mat4) := by rw [hM0]
    have hj := congrFun (congrFun hdiag j) j; have h0 := congrFun (congrFun hdiag 0) 0
    simp only [diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hj h0
    have hsq : p j ^ 2 = p 0 ^ 2 := by exact_mod_cast hj.trans h0.symm
    nlinarith [hp_pos j, hp_pos 0]
  have hA₁'' : stackMat4 0 1 ∈ K' := by
    have hEq : ((p 0 : ℂ)⁻¹) • stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) = stackMat4 0 1 := by
      have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
      ext i j; by_cases hi : i.val < 4
      · simp [stackMat4, hi]
      · by_cases hij : (⟨i.val - 4, by omega⟩ : Fin 4) = j
        · subst hij; simp [stackMat4, hi, hp_eq, inv_mul_cancel₀ hp0]
        · simp [stackMat4, hi, diagonal_apply_ne _ hij, one_apply_ne hij]
    exact hEq ▸ K'.smul_mem ((p 0 : ℂ)⁻¹) hA₁'
  exact not_scalar_gramSpan_eq_four_of_eq_eight_four (hK'dim.symm ▸ hdim) hK'rank hA₀' hA₁''
    hT'4 hT'no2

end Kraus

end
