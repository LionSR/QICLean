/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
public import QICLean.Kraus.Wielandt.ConfusabilityGramThreeDim
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalar
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The non-scalar branch at \((8, 4)\)

Let \(K \subseteq M_{8 \times 4}(\mathbb{C})\) be a subspace of dimension \(4\) whose nonzero
elements have rank \(4\), and whose Gram span \(T\) has dimension at most \(4\) and contains no
matrix of rank \(1\) or \(2\).

1. **Scalar-pencil closure:** in coordinates \([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) with a
   positive diagonal \(P\), there is no \(\lambda\) with
   \(P V_k \equiv \lambda U_k \pmod{I_4, P^2}\) for \(k = 2, 3\).
2. **Normal form:** \(\dim T = 4\), and \(K\) can be brought to such coordinates with pairwise
   distinct entries of \(P\) and a non-scalar quotient pencil.

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_scalar_pencil_of_nonscalar_gramSpan_eq_four`
* `Kraus.exists_nonscalar_distinct_nonscalarPencil_of_gramSpan_le_four_of_eq_eight_four`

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
local notation "Mat84" => Matrix (Fin 4 ⊕ Fin 4) (Fin 4) ℂ

/-- **Scalar-pencil closure in the non-scalar \((8, 4)\) branch.** No constant-rank-\(4\) subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing linearly independent
\([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) (with positive diagonal \(P = \operatorname{diag}(p)\))
can admit \(\lambda \in \mathbb{C}\) such that both \(P V_2 - \lambda U_2\) and
\(P V_3 - \lambda U_3\) lie in \(\operatorname{span}\{I_4, P^2\}\). -/
theorem not_scalar_pencil_of_nonscalar_gramSpan_eq_four {K : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j)
    {U₂ V₂ U₃ V₃ : Mat4}
    (hA₀ : fromRows 1 0 ∈ K)
    (hA₁ : fromRows 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K)
    (hA₂ : fromRows U₂ V₂ ∈ K) (hA₃ : fromRows U₃ V₃ ∈ K)
    (hli : LinearIndependent ℂ
      ![fromRows 1 0, fromRows 0 (diagonal fun j ↦ (p j : ℂ)), fromRows U₂ V₂, fromRows U₃ V₃])
    (lam : ℂ)
    (hpen2 : diagonal (fun j ↦ (p j : ℂ)) * V₂ - lam • U₂ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hpen3 : diagonal (fun j ↦ (p j : ℂ)) * V₃ - lam • U₃ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    False := by
  set P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (p j : ℂ)⁻¹
  have hpC : ∀ j, (p j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hp j).ne'
  have hPinvP : Pinv * P = 1 := by simp [Pinv, P, hpC]
  have hP2 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) = P * P := by simp [P, sq]
  obtain ⟨c₂, d₂, hEq2⟩ := Submodule.mem_span_pair.mp hpen2
  obtain ⟨c₃, d₃, hEq3⟩ := Submodule.mem_span_pair.mp hpen3
  rw [hP2] at hEq2 hEq3
  -- A common eigenvector of a combination contradicts the independence.
  have hkill : ∀ α β μ ν : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      (α • U₂ + β • U₃) *ᵥ v = μ • v → (α • V₂ + β • V₃) *ᵥ v = ν • P *ᵥ v → False := by
    intro α β μ ν hab v hv hU hV
    have hmem : fromRows (α • U₂ + β • U₃) (α • V₂ + β • V₃) ∈ K := by
      simpa [smul_fromRows, fromRows_add] using K.add_mem (K.smul_mem α hA₂) (K.smul_mem β hA₃)
    obtain ⟨hU', hV'⟩ := eq_smul_of_common_eigenvector hrank hA₀ hA₁ hmem hv hU hV
    have hlin := Fintype.linearIndependent_iff.mp hli ![-μ, -ν, α, β] (by
      simp only [Fin.sum_univ_four, cons_val, smul_fromRows, fromRows_add]
      refine fromRows_eq_zero_iff.mpr ⟨?_, ?_⟩
      · rw [add_assoc, hU']; module
      · rw [add_assoc, hV']; module)
    exact hab.elim (· (hlin 2)) (· (hlin 3))
  have hW : ∀ α β : ℂ, ∀ v : Fin 4 → ℂ,
      (lam • (α • U₂ + β • U₃) + (α * c₂ + β * c₃) • (1 : Mat4)) *ᵥ v = 0 →
        (α • V₂ + β • V₃) *ᵥ v = (α * d₂ + β * d₃) • P *ᵥ v := fun α β v h ↦ by
    have hPV : P * (α • V₂ + β • V₃ - (α * d₂ + β * d₃) • P) =
        lam • (α • U₂ + β • U₃) + (α * c₂ + β * c₃) • (1 : Mat4) := by
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        ← sub_eq_zero]
      linear_combination (norm := module) (-α) • hEq2 - β • hEq3
    have h1 := congrArg (Pinv *ᵥ ·) (show (P * (α • V₂ + β • V₃ - (α * d₂ + β * d₃) • P)) *ᵥ v
      = 0 by rw [hPV, h])
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul, mulVec_zero,
      sub_mulVec, smul_mulVec] at h1
    exact sub_eq_zero.mp h1
  by_cases hlam : lam = 0
  · obtain ⟨α, β, hab, hαβ⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * c₂ + β * c₃ = 0 := by
      by_cases hc₂ : c₂ = 0
      · exact ⟨1, 0, .inl one_ne_zero, by simp [hc₂]⟩
      · exact ⟨-c₃, c₂, .inr hc₂, by ring⟩
    obtain ⟨v, hv, μ, hμ⟩ := (α • U₂ + β • U₃).exists_mulVec_eq_smul
    exact hkill α β μ _ hab v hv hμ (hW α β v (by simp [hlam, hαβ]))
  · obtain ⟨α, β, hab, v, hv, hαβ⟩ := LinearMap.exists_pencil_kernel le_rfl
      (lam • U₂ + c₂ • (1 : Mat4)).mulVecLin (lam • U₃ + c₃ • (1 : Mat4)).mulVecLin
    have h0 : (lam • (α • U₂ + β • U₃) + (α * c₂ + β * c₃) • (1 : Mat4)) *ᵥ v = 0 := by
      simp only [mulVecLin_apply, add_mulVec, smul_mulVec, one_mulVec] at hαβ ⊢
      linear_combination (norm := module) hαβ
    refine hkill α β (-((α * c₂ + β * c₃) * lam⁻¹)) _ hab v hv ?_ (hW α β v h0)
    rw [← inv_smul_smul₀ hlam ((α • U₂ + β • U₃) *ᵥ v)]
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h0 ⊢
    linear_combination (norm := module) lam⁻¹ • h0

/-- **Surviving \((8, 4), \dim T \le 4\) Gram-span frontier.** Any \(4\)-dimensional
constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span \(T\) has
\(\dim_{\mathbb{C}} T \le 4\) and avoids ranks \(1\) and \(2\) must satisfy
\(\dim_{\mathbb{C}} T = 4\), transform via a left-unitary and right-invertible equivalence to a
subspace \(K'\) with basis \([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) where
\(P = \operatorname{diag}(p)\) has four **strictly positive pairwise distinct** eigenvalues, and
have a **non-scalar quotient pencil** (for every \(\lambda \in \mathbb{C}\), not both
\(P V_2 - \lambda U_2\) and \(P V_3 - \lambda U_3\) lie in \(\operatorname{span}\{I_4, P^2\}\)). -/
theorem exists_nonscalar_distinct_nonscalarPencil_of_gramSpan_le_four_of_eq_eight_four
    {m : Type*} [Fintype m] (hm : Fintype.card m = 8) {K : Submodule ℂ (Matrix m (Fin 4) ℂ)}
    (hdim : Module.finrank ℂ K = 4) (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ (gramSpan K) ≤ 4)
    (hTno2 : ∀ X ∈ gramSpan K, X ≠ 0 → 3 ≤ X.rank) :
    Module.finrank ℂ (gramSpan K) = 4 ∧
    ∃ K' : Submodule ℂ Mat84, ∃ p : Fin 4 → ℝ, ∃ U₂ V₂ U₃ V₃ : Mat4,
      Module.finrank ℂ K' = 4 ∧ (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Module.finrank ℂ (gramSpan K') = 4 ∧ (∀ X ∈ gramSpan K', X ≠ 0 → 3 ≤ X.rank) ∧
      (∀ j, 0 < p j) ∧ Function.Injective p ∧
      fromRows 1 0 ∈ K' ∧ fromRows 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' ∧
      fromRows U₂ V₂ ∈ K' ∧ fromRows U₃ V₃ ∈ K' ∧
      LinearIndependent ℂ
        ![fromRows 1 0, fromRows 0 (diagonal fun j ↦ (p j : ℂ)), fromRows U₂ V₂,
          fromRows U₃ V₃] ∧
      ∀ lam : ℂ,
        ¬ (diagonal (fun j ↦ (p j : ℂ)) * V₂ - lam • U₂ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4) ∧
           diagonal (fun j ↦ (p j : ℂ)) * V₃ - lam • U₃ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) := by
  have hTeq4 : Module.finrank ℂ (gramSpan K) = 4 := le_antisymm hT4
    (four_le_finrank_gramSpan_of_three_le_finrank hm (.inr ⟨rfl, hTno2⟩) (by omega) hrank)
  obtain ⟨A₀, hA₀, A₁, hA₁, hA₀ne, hA₁ne, h₀₁⟩ :=
    exists_orthogonal_pair_of_gramSpan_le_finrank (K := K) (by omega) (by omega)
  obtain ⟨K', p, hdim', hrank', hT', hTno2', hp, h₀, h₁⟩ :=
    exists_block_coordinates_of_orthogonal_pair hm hrank hA₀ hA₁ hA₀ne hA₁ne h₀₁ hTno2
  have hT'eq4 : Module.finrank ℂ (gramSpan K') = 4 := le_antisymm (hT'.trans hT4)
    (four_le_finrank_gramSpan_of_three_le_finrank (by simp) (.inr ⟨rfl, hTno2'⟩) (by omega)
      hrank')
  set P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  have hpC : ∀ j, (p j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hp j).ne'
  have hPh : Pᴴ = P := by simp [P]
  have hnon : ∃ i j : Fin 4, p i ≠ p j := by
    by_contra! hall
    refine not_scalar_gramSpan_eq_four_of_eq_eight_four (by omega) hrank' h₀ ?_ (by omega) hTno2'
    have hP : P = (p 0 : ℂ) • 1 := by simp only [P, hall _ 0, ← smul_one_eq_diagonal]
    have h := K'.smul_mem (p 0 : ℂ)⁻¹ h₁
    rwa [hP, smul_fromRows, smul_zero, smul_smul, inv_mul_cancel₀ (hpC 0), one_smul] at h
  have hp_inj := distinct_diag_of_nonscalar_gramSpan_rank_ge_three hTno2' hp hnon
    (by simpa using fromRows_gram_mem h₀ h₀)
    (by simpa [hPh, P, sq] using fromRows_gram_mem h₁ h₁)
  have hli01 : LinearIndependent ℂ ![fromRows (1 : Mat4) 0, fromRows 0 P] := by
    refine LinearIndependent.pair_iff.mpr fun x y hxy ↦ ?_
    rw [smul_fromRows, smul_fromRows, fromRows_add, fromRows_eq_zero_iff] at hxy
    exact ⟨by simpa using congrFun₂ hxy.1 0 0, by simpa [P, hpC] using congrFun₂ hxy.2 0 0⟩
  obtain ⟨B₂, hB₂, hli3⟩ := hli01.exists_snoc_mem (T := K') (by omega)
  obtain ⟨B₃, hB₃, hli4⟩ := hli3.exists_snoc_mem (T := K') (by omega)
  have hs : (Fin.snoc (Fin.snoc ![fromRows 1 0, fromRows 0 P] B₂) B₃ : Fin 4 → Mat84) =
      ![fromRows 1 0, fromRows 0 P, fromRows B₂.toRows₁ B₂.toRows₂,
        fromRows B₃.toRows₁ B₃.toRows₂] := by
    ext i : 1; fin_cases i <;> simp [fromRows_toRows, Fin.snoc]
  rw [hs] at hli4
  have hB₂' : fromRows B₂.toRows₁ B₂.toRows₂ ∈ K' := by rwa [fromRows_toRows]
  have hB₃' : fromRows B₃.toRows₁ B₃.toRows₂ ∈ K' := by rwa [fromRows_toRows]
  exact ⟨hTeq4, K', p, _, _, _, _, hdim'.trans hdim, hrank', hT'eq4, hTno2', hp, hp_inj, h₀, h₁,
    hB₂', hB₃', hli4, fun lam ⟨h2, h3⟩ ↦
      not_scalar_pencil_of_nonscalar_gramSpan_eq_four hrank' hp h₀ h₁ hB₂' hB₃' hli4 lam h2 h3⟩

end Kraus

end
