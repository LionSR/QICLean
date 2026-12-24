/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Module.PencilKernel
public import QICLean.Kraus.Wielandt.ConfusabilityGramBlocks
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Traceless normal form in the scalar branch at \((8, 4)\)

Let \(K \subseteq M_{8 \times 4}(\mathbb{C})\) have dimension at least \(4\) and constant rank
\(4\), and let its Gram span \(T\) have dimension at most \(4\) and contain no matrix of rank
\(1\) or \(2\). If \([I_4; 0], [0; I_4] \in K\), then \(K\) contains \([M; N]\) and
\([L; M]\) with traceless \(L, M, N\), and these are linearly independent. The common block
\(M\) comes from a dimension count: the traceless elements of \(K\) have their two blocks in the
at most three-dimensional space of traceless elements of \(T\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `Kraus.ScalarNormalForm`: the traceless normal form.

## Main results

* `Kraus.exists_scalarNormalForm`: existence of the normal form.
* `Kraus.ScalarNormalForm.linearIndependent_blocks`: \(L, M, N\) are linearly independent.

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

/-! ### Traceless normalization -/

/-- The upper block of an \(8 \times 4\) matrix. -/
private def topBlock : Mat84 →ₗ[ℂ] Mat4 where
  toFun := toRows₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The lower block of an \(8 \times 4\) matrix. -/
private def bottomBlock : Mat84 →ₗ[ℂ] Mat4 where
  toFun := toRows₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fromRows_topBlock_bottomBlock (A : Mat84) :
    fromRows (topBlock A) (bottomBlock A) = A := fromRows_toRows A

/-- Let the nonzero elements of \(K\) have rank \(4\) and let \([I_4; 0], [0; I_4] \in K\). If
\([U; V] \in K\) has traceless blocks with a common eigenvector, then it is zero. -/
theorem eq_zero_of_traceless_of_common_eigenvector {K : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = 4) {U V : Mat4}
    (h₀ : fromRows 1 0 ∈ K) (h₁ : fromRows 0 1 ∈ K) (hUV : fromRows U V ∈ K)
    (hUtr : U.trace = 0) (hVtr : V.trace = 0)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) {μ ν : ℂ} (hU : U *ᵥ v = μ • v) (hV : V *ᵥ v = ν • v) :
    U = 0 ∧ V = 0 := by
  obtain ⟨rfl, rfl⟩ := eq_smul_of_common_eigenvector hrank h₀ h₁ hUV hv hU (by simpa using hV)
  simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero, Nat.cast_ofNat,
    OfNat.ofNat_ne_zero, or_false] at hUtr hVtr
  simp [hUtr, hVtr]

/-- The traceless normal form of the scalar branch:
\([I_4; 0], [0; I_4], [M; N], [L; M] \in K\) with traceless \(L, M, N\) and linearly independent
\([M; N], [L; M]\), where the nonzero elements of \(K\) have rank \(4\) and the Gram span of
\(K\) has dimension at most \(4\) and contains no matrix of rank \(1\) or \(2\). -/
structure ScalarNormalForm (K : Submodule ℂ Mat84) (L M N : Mat4) : Prop where
  rank_eq : ∀ A ∈ K, A ≠ 0 → A.rank = 4
  finrank_le : Module.finrank ℂ (gramSpan K) ≤ 4
  le_rank : ∀ X ∈ gramSpan K, X ≠ 0 → 3 ≤ X.rank
  mem₀ : fromRows 1 0 ∈ K
  mem₁ : fromRows 0 1 ∈ K
  mem₂ : fromRows M N ∈ K
  mem₃ : fromRows L M ∈ K
  trace_L : L.trace = 0
  trace_M : M.trace = 0
  trace_N : N.trace = 0
  linearIndependent : LinearIndependent ℂ ![fromRows M N, fromRows L M]

/-- If \([I_4; 0] \in K\) and the Gram span \(T\) of \(K\) has dimension at most \(4\), then its
traceless elements form a space of dimension at most \(3\). -/
lemma finrank_gramSpan_inf_ker_trace_le {K : Submodule ℂ Mat84} (h₀ : fromRows 1 0 ∈ K)
    (hT4 : Module.finrank ℂ (gramSpan K) ≤ 4) :
    Module.finrank ℂ ↥(gramSpan K ⊓ LinearMap.ker (traceLinearMap (Fin 4) ℂ ℂ)) ≤ 3 := by
  have hlt : gramSpan K ⊓ LinearMap.ker (traceLinearMap (Fin 4) ℂ ℂ) < gramSpan K :=
    lt_of_le_of_ne inf_le_left fun h ↦ by
      have hI : (1 : Mat4) ∈ gramSpan K := by simpa using fromRows_gram_mem h₀ h₀
      have := (h.symm ▸ hI : (1 : Mat4) ∈ gramSpan K ⊓ _).2
      simp at this
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- **Traceless normalization in the scalar \((8, 4)\) branch.** Let \(K\) have dimension at least
\(4\), let its nonzero elements have rank \(4\), and let \([I_4; 0], [0; I_4] \in K\). If the Gram
span of \(K\) has dimension at most \(4\) and contains no matrix of rank \(1\) or \(2\), then \(K\)
has a traceless normal form. -/
theorem exists_scalarNormalForm {K : Submodule ℂ Mat84}
    (hdim : 4 ≤ Module.finrank ℂ K) (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = 4)
    (h₀ : fromRows 1 0 ∈ K) (h₁ : fromRows 0 1 ∈ K)
    (hT4 : Module.finrank ℂ (gramSpan K) ≤ 4)
    (hno2 : ∀ X ∈ gramSpan K, X ≠ 0 → 3 ≤ X.rank) :
    ∃ L M N : Mat4, ScalarNormalForm K L M N := by
  let τ : Mat84 →ₗ[ℂ] ℂ × ℂ :=
    (traceLinearMap (Fin 4) ℂ ℂ ∘ₗ topBlock).prod (traceLinearMap (Fin 4) ℂ ℂ ∘ₗ bottomBlock)
  let K₀ : Submodule ℂ Mat84 := K ⊓ LinearMap.ker τ
  have hK₀ : ∀ A ∈ K₀, fromRows (topBlock A) (bottomBlock A) ∈ K ∧
      (topBlock A).trace = 0 ∧ (bottomBlock A).trace = 0 := fun A hA ↦
    ⟨(fromRows_topBlock_bottomBlock A).symm ▸ hA.1, by simpa [τ] using hA.2⟩
  have hK₀dim : 2 ≤ Module.finrank ℂ K₀ := by
    have h1 := finrank_map_add_inf_ker K τ
    have h2 := Submodule.finrank_le (K.map τ)
    rw [Module.finrank_prod, Module.finrank_self] at h2
    change Module.finrank ℂ (K.map τ) + Module.finrank ℂ K₀ = _ at h1
    omega
  let T₀ : Submodule ℂ Mat4 := gramSpan K ⊓ LinearMap.ker (traceLinearMap (Fin 4) ℂ ℂ)
  have hT₀ : Module.finrank ℂ T₀ ≤ 3 := finrank_gramSpan_inf_ker_trace_le h₀ hT4
  have hmem : ∀ A ∈ K₀, topBlock A ∈ T₀ ∧ bottomBlock A ∈ T₀ := fun A hA ↦ by
    obtain ⟨hAK, htop, hbot⟩ := hK₀ A hA
    exact ⟨⟨by simpa using fromRows_gram_mem h₀ hAK, htop⟩,
      ⟨by simpa using fromRows_gram_mem h₁ hAK, hbot⟩⟩
  have hzero : ∀ A ∈ K₀, topBlock A = 0 ∨ bottomBlock A = 0 → A = 0 := fun A hA h ↦ by
    obtain ⟨hAK, htop, hbot⟩ := hK₀ A hA
    have h2 : topBlock A = 0 ∧ bottomBlock A = 0 := by
      rcases h with h | h
      · obtain ⟨v, hv, ν, hν⟩ := (bottomBlock A).exists_mulVec_eq_smul
        exact eq_zero_of_traceless_of_common_eigenvector hrank h₀ h₁ hAK htop hbot hv
          (μ := 0) (by simp [h]) hν
      · obtain ⟨v, hv, μ, hμ⟩ := (topBlock A).exists_mulVec_eq_smul
        exact eq_zero_of_traceless_of_common_eigenvector hrank h₀ h₁ hAK htop hbot hv
          (ν := 0) hμ (by simp [h])
    rw [← fromRows_topBlock_bottomBlock A, fromRows_eq_zero_iff]
    exact h2
  have hinf : K₀.map topBlock ⊓ K₀.map bottomBlock ≠ ⊥ := fun h ↦ by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K₀.map topBlock) (K₀.map bottomBlock)
    rw [h, finrank_bot, finrank_map_of_forall_eq_zero _ _ fun A hA h ↦ hzero A hA (.inl h),
      finrank_map_of_forall_eq_zero _ _ fun A hA h ↦ hzero A hA (.inr h)] at h1
    have h2 : K₀.map topBlock ⊔ K₀.map bottomBlock ≤ T₀ := sup_le
      (Submodule.map_le_iff_le_comap.mpr fun A hA ↦ (hmem A hA).1)
      (Submodule.map_le_iff_le_comap.mpr fun A hA ↦ (hmem A hA).2)
    have h3 := Submodule.finrank_mono h2
    omega
  obtain ⟨M, ⟨⟨A, hA, hAM⟩, ⟨B, hB, hBM⟩⟩, hM⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hAK, hAtop, hAbot⟩ := hK₀ A hA
  obtain ⟨hBK, hBtop, hBbot⟩ := hK₀ B hB
  rw [hAM] at hAK hAtop
  rw [hBM] at hBK
  refine ⟨topBlock B, M, bottomBlock A,
    hrank, hT4, hno2, h₀, h₁, hAK, hBK, hBtop, hAtop, hAbot, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [smul_fromRows, smul_fromRows, fromRows_add, fromRows_eq_zero_iff] at hst
  have hs : s = 0 := by
    by_contra hs
    obtain ⟨v, hv, μ, hμ⟩ := M.exists_mulVec_eq_smul
    have hN : bottomBlock A = (-(s⁻¹ * t)) • M := by
      rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hst.2,
        inv_smul_smul₀ hs]
    exact hM (eq_zero_of_traceless_of_common_eigenvector hrank h₀ h₁ hAK hAtop hAbot hv hμ
      (ν := -(s⁻¹ * t) * μ) (by rw [hN, smul_mulVec, hμ, smul_smul])).1
  refine ⟨hs, ?_⟩
  simpa [hs, hM] using hst.2

/-- In a traceless normal form the blocks \(L, M, N\) are linearly independent. -/
theorem ScalarNormalForm.linearIndependent_blocks {K : Submodule ℂ Mat84} {L M N : Mat4}
    (h : ScalarNormalForm K L M N) : LinearIndependent ℂ ![L, M, N] := by
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
  by_contra hlt
  let S : Submodule ℂ Mat4 := Submodule.span ℂ (Set.range ![L, M, N])
  have hL : L ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hM : M ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hN : N ∈ S := Submodule.subset_span ⟨2, rfl⟩
  let f : (Fin 2 → ℂ) →ₗ[ℂ] S := Fintype.linearCombination ℂ ![⟨M, hM⟩, ⟨L, hL⟩]
  let g : (Fin 2 → ℂ) →ₗ[ℂ] S := Fintype.linearCombination ℂ ![⟨N, hN⟩, ⟨M, hM⟩]
  obtain ⟨α, β, hαβ, c, hc, hfg⟩ := LinearMap.exists_pencil_kernel (V := Fin 2 → ℂ) (W := S)
    (by rw [Module.finrank_fin_fun]; change ¬ 3 ≤ Module.finrank ℂ S at hlt; omega) f g
  have hfg' : α • (c 0 • M + c 1 • L) + β • (c 0 • N + c 1 • M) = 0 := by
    simpa [f, g, Fintype.linearCombination_apply, Fin.sum_univ_two] using
      congrArg Subtype.val hfg
  have hmem : fromRows (c 0 • M + c 1 • L) (c 0 • N + c 1 • M) ∈ K := by
    simpa [smul_fromRows, fromRows_add] using
      K.add_mem (K.smul_mem (c 0) h.mem₂) (K.smul_mem (c 1) h.mem₃)
  obtain ⟨v, hv, μ, ν, hμ, hν⟩ : ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ ∃ μ ν : ℂ,
      (c 0 • M + c 1 • L) *ᵥ v = μ • v ∧ (c 0 • N + c 1 • M) *ᵥ v = ν • v := by
    generalize c 0 • M + c 1 • L = X at hfg'
    generalize c 0 • N + c 1 • M = Y at hfg'
    by_cases hβ : β = 0
    · obtain ⟨v, hv, ν, hν⟩ := Y.exists_mulVec_eq_smul
      have hX : X = 0 := by simpa [hβ, hαβ.resolve_right (not_not.mpr hβ)] using hfg'
      exact ⟨v, hv, 0, ν, by simp [hX], hν⟩
    · obtain ⟨v, hv, μ, hμ⟩ := X.exists_mulVec_eq_smul
      have hY : Y = -(β⁻¹ * α) • X := by
        rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hfg', inv_smul_smul₀ hβ]
      exact ⟨v, hv, μ, -(β⁻¹ * α) * μ, hμ, by rw [hY, smul_mulVec, hμ, smul_smul]⟩
  obtain ⟨hX, hY⟩ := eq_zero_of_traceless_of_common_eigenvector h.rank_eq h.mem₀ h.mem₁ hmem
    (by simp [h.trace_L, h.trace_M]) (by simp [h.trace_M, h.trace_N]) hv hμ hν
  have h01 := LinearIndependent.pair_iff.mp h.linearIndependent (c 0) (c 1) (by
    rw [smul_fromRows, smul_fromRows, fromRows_add, hX, hY, fromRows_eq_zero_iff]
    exact ⟨rfl, rfl⟩)
  exact hc (funext fun j ↦ by fin_cases j; exacts [h01.1, h01.2])

end Kraus

end
