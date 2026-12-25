/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Distance.DiamondNorm
public import QICLean.Channel.Distance.PositiveInducedTraceNorm

/-!
# Tensor products of super-operators and the diamond norm

The tensor product `S₁ ⊗ S₂` of super-operators acts on the matrices indexed by `m₁ × m₂`,
with $(S_1\otimes S_2)(A\otimes B)=S_1(A)\otimes S_2(B)$. Unlike the induced trace norm, the
diamond norm is multiplicative under it.

## Main definitions

* `Matrix.superopKronecker` — the tensor product $S_1\otimes S_2$ of super-operators.

## Main results

* `Matrix.superopTraceNorm_eq_of_reindex` — the induced trace norm does not depend on the
  labelling of the bases.
* `Matrix.diamondNorm_superopKronecker` — tensorization, Property 4:
  $\lVert S_1\otimes S_2\rVert_\diamond=\lVert S_1\rVert_\diamond\lVert S_2\rVert_\diamond$.
* `Matrix.superopTraceNorm_transposeLinearMapComplex`,
  `Matrix.two_le_superopTraceNorm_tensorMapIdLM_transpose` — the induced trace norm does not
  tensorize: the qubit transpose has $\lVert T\rVert_{1\to1}=1$ but
  $\lVert T\otimes\mathrm{id}\rVert_{1\to1}\ge2$.

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 2.2, the Remark before Definition 2.4, the
  Remark on tensorization after it, and Properties of the diamond norm, item 4.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace Matrix

variable {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- **Relabelling invariance**: if `T'` is `T` read through relabellings `e` of the input basis
and `f` of the output basis, the two maps have the same induced trace norm. -/
theorem superopTraceNorm_eq_of_reindex (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (T' : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ) (e : m ≃ m') (f : n ≃ n')
    (h : ∀ X, T' (reindex e e X) = reindex f f (T X)) :
    superopTraceNorm T' = superopTraceNorm T := by
  apply le_antisymm
  · refine superopTraceNorm_le _ (superopTraceNorm_nonneg T) fun X' ↦ ?_
    have hX : X' = reindex e e (reindex e.symm e.symm X') := by simp
    rw [hX, h, rectangularTraceNorm_reindex, rectangularTraceNorm_reindex]
    exact rectangularTraceNorm_map_le_superopTraceNorm T _
  · refine superopTraceNorm_le _ (superopTraceNorm_nonneg T') fun X ↦ ?_
    have h' := rectangularTraceNorm_map_le_superopTraceNorm T' (reindex e e X)
    rwa [h, rectangularTraceNorm_reindex, rectangularTraceNorm_reindex] at h'

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
  [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]

/-- The **tensor product of super-operators** $S_1\otimes S_2$, acting on the matrices indexed
by `m₁ × m₂`: first `S₁` on the first factor, then `S₂` on the second.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Remark after Definition 2.4
($S_1\otimes S_2$). -/
def superopKronecker (S₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    (S₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    Matrix (m₁ × m₂) (m₁ × m₂) ℂ →ₗ[ℂ] Matrix (n₁ × n₂) (n₁ × n₂) ℂ :=
  idTensorMapLM (δ := n₁) S₂ ∘ₗ tensorMapIdLM (δ := m₂) S₁

omit [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype n₂] [DecidableEq n₂] in
/-- $(S_1\otimes S_2)(A\otimes B)=S_1(A)\otimes S_2(B)$. -/
theorem superopKronecker_kronecker (S₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    (S₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (A : Matrix m₁ m₁ ℂ) (B : Matrix m₂ m₂ ℂ) :
    superopKronecker S₁ S₂ (A ⊗ₖ B) = S₁ A ⊗ₖ S₂ B := by
  simp only [superopKronecker, LinearMap.comp_apply, tensorMapIdLM_apply, idTensorMapLM_apply]
  rw [tensorMapId_kronecker, idTensorMap_kronecker]

/-- **Tensorization of the diamond norm** (Property 4):
$\lVert S_1\otimes S_2\rVert_\diamond=\lVert S_1\rVert_\diamond\lVert S_2\rVert_\diamond$.
The upper bound writes $S_1\otimes S_2\otimes\mathrm{id}$ as a composition of $S_1$ and $S_2$
each tensored with an identity on a larger ancilla; the lower bound tests on products
$X_1\otimes X_2$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Remark after Definition 2.4
("the diamond norm tensorizes") and Properties of the diamond norm, item 4. -/
theorem diamondNorm_superopKronecker (S₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    (S₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    diamondNorm (superopKronecker S₁ S₂) = diamondNorm S₁ * diamondNorm S₂ := by
  apply le_antisymm
  · -- Upper bound: submultiplicativity and larger ancillas.
    have h1 : superopTraceNorm (tensorMapIdLM (δ := m₁ × m₂) (tensorMapIdLM (δ := m₂) S₁)) =
        superopTraceNorm (tensorMapIdLM (δ := m₂ × (m₁ × m₂)) S₁) := by
      refine (superopTraceNorm_eq_of_reindex _ _ (Equiv.prodAssoc m₁ m₂ (m₁ × m₂)).symm
        (Equiv.prodAssoc n₁ m₂ (m₁ × m₂)).symm fun X ↦ ?_)
      ext ⟨x, b, c⟩ ⟨x', b', c'⟩
      rfl
    have h2 : superopTraceNorm (tensorMapIdLM (δ := m₁ × m₂) (idTensorMapLM (δ := n₁) S₂)) =
        superopTraceNorm (tensorMapIdLM (δ := n₁ × (m₁ × m₂)) S₂) := by
      let e₁ : m₂ × (n₁ × (m₁ × m₂)) ≃ (n₁ × m₂) × (m₁ × m₂) :=
        { toFun := fun p ↦ ((p.2.1, p.1), p.2.2)
          invFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let e₂ : n₂ × (n₁ × (m₁ × m₂)) ≃ (n₁ × n₂) × (m₁ × m₂) :=
        { toFun := fun p ↦ ((p.2.1, p.1), p.2.2)
          invFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine (superopTraceNorm_eq_of_reindex _ _ e₁ e₂ fun X ↦ ?_)
      ext ⟨y, a, c⟩ ⟨y', a', c'⟩
      rfl
    rw [diamondNorm, superopKronecker, tensorMapIdLM_comp]
    refine (superopTraceNorm_comp_le _ _).trans ?_
    rw [h1, h2, mul_comm]
    exact mul_le_mul (superopTraceNorm_tensorMapIdLM_le_diamondNorm S₁)
      (superopTraceNorm_tensorMapIdLM_le_diamondNorm S₂) (superopTraceNorm_nonneg _)
      (diamondNorm_nonneg S₁)
  · -- Lower bound: product inputs.
    set c := diamondNorm (superopKronecker S₁ S₂)
    have hc : 0 ≤ c := diamondNorm_nonneg _
    let σ : (m₁ × m₁) × (m₂ × m₂) ≃ (m₁ × m₂) × (m₁ × m₂) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let τ : (n₁ × m₁) × (n₂ × m₂) ≃ (n₁ × n₂) × (m₁ × m₂) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hprod (X₁ : Matrix (m₁ × m₁) (m₁ × m₁) ℂ) (X₂ : Matrix (m₂ × m₂) (m₂ × m₂) ℂ) :
        rectangularTraceNorm (tensorMapIdLM (δ := m₁) S₁ X₁) *
            rectangularTraceNorm (tensorMapIdLM (δ := m₂) S₂ X₂) ≤
          c * (rectangularTraceNorm X₁ * rectangularTraceNorm X₂) := by
      have hmap : tensorMapIdLM (δ := m₁ × m₂) (superopKronecker S₁ S₂) (reindex σ σ (X₁ ⊗ₖ X₂)) =
          reindex τ τ (tensorMapIdLM (δ := m₁) S₁ X₁ ⊗ₖ tensorMapIdLM (δ := m₂) S₂ X₂) := by
        ext ⟨⟨x, y⟩, c₁, d⟩ ⟨⟨x', y'⟩, c₁', d'⟩
        have hslice : bipartiteSlice (reindex σ σ (X₁ ⊗ₖ X₂)) (c₁, d) (c₁', d') =
            bipartiteSlice X₁ c₁ c₁' ⊗ₖ bipartiteSlice X₂ d d' := by
          ext ⟨a, b⟩ ⟨a', b'⟩
          rfl
        rw [tensorMapIdLM_apply, tensorMapId_apply, hslice, superopKronecker_kronecker]
        rfl
      have h := rectangularTraceNorm_map_le_superopTraceNorm
        (tensorMapIdLM (δ := m₁ × m₂) (superopKronecker S₁ S₂)) (reindex σ σ (X₁ ⊗ₖ X₂))
      rwa [hmap, rectangularTraceNorm_reindex, rectangularTraceNorm_reindex,
        rectangularTraceNorm_kronecker, rectangularTraceNorm_kronecker] at h
    set d₂ := diamondNorm S₂
    rcases eq_or_lt_of_le (show 0 ≤ d₂ from diamondNorm_nonneg S₂) with h0 | hpos
    · rw [← h0, mul_zero]; exact hc
    rw [← le_div_iff₀ hpos]
    refine superopTraceNorm_le _ (div_nonneg hc hpos.le) fun X₁ ↦ ?_
    set A₁ := rectangularTraceNorm (tensorMapIdLM (δ := m₁) S₁ X₁)
    rcases eq_or_lt_of_le (show 0 ≤ A₁ from rectangularTraceNorm_nonneg _) with hA | hA
    · rw [← hA]
      exact mul_nonneg (div_nonneg hc hpos.le) (rectangularTraceNorm_nonneg _)
    have hd : d₂ ≤ c * rectangularTraceNorm X₁ / A₁ := by
      refine superopTraceNorm_le _ (div_nonneg (mul_nonneg hc (rectangularTraceNorm_nonneg _))
        hA.le) fun X₂ ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hA]
      nlinarith [hprod X₁ X₂]
    rw [le_div_iff₀ hA] at hd
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith

/-! ### The induced trace norm does not tensorize -/

/-- The transpose map is positive and trace preserving, so its induced trace norm is one.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2 ($\lVert T\rVert_{1\to1}=1$ for the
transpose map). -/
theorem superopTraceNorm_transposeLinearMapComplex [Nonempty m] :
    superopTraceNorm (transposeLinearMapComplex m) = 1 :=
  superopTraceNorm_eq_one_of_isPositiveMap transposeLinearMapComplex_isPositiveMap
    transposeLinearMapComplex_isTracePreservingMap

/-- **The induced trace norm does not tensorize**: for the qubit transpose `T`,
$\lVert T\otimes\mathrm{id}\rVert_{1\to1}\ge2$, although $\lVert T\rVert_{1\to1}=
\lVert\mathrm{id}\rVert_{1\to1}=1$. The unnormalized maximally entangled vector
$|00\rangle+|11\rangle$ (trace norm two) is sent to the swap (trace norm four).

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, the paragraph before
Definition 2.4. -/
theorem two_le_superopTraceNorm_tensorMapIdLM_transpose :
    2 ≤ superopTraceNorm (tensorMapIdLM (δ := Fin 2) (transposeLinearMapComplex (Fin 2))) := by
  set φ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  set Φ := vecMulVec φ (star φ)
  set S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  have hmap : tensorMapIdLM (δ := Fin 2) (transposeLinearMapComplex (Fin 2)) Φ = S := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [tensorMapIdLM_apply, tensorMapId_apply, transposeLinearMapComplex,
      LinearEquiv.coe_toLinearMap, transposeLinearEquiv_apply, Φ, φ, S, of_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [vecMulVec]
  have hΦ : rectangularTraceNorm Φ = 2 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (posSemidef_vecMulVec_self_star φ),
      trace_vecMulVec]
    simp [φ, dotProduct, Fintype.sum_prod_type]
  have hSS : Sᴴ * S = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [S, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_two]
  have hS : 4 ≤ rectangularTraceNorm S := by
    have h := norm_trace_conjTranspose_mul_le_rectangularTraceNorm S S
      (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hSS)
    rw [hSS, trace_one] at h
    simpa using h
  have h := rectangularTraceNorm_map_le_superopTraceNorm
    (tensorMapIdLM (δ := Fin 2) (transposeLinearMapComplex (Fin 2))) Φ
  rw [hmap, hΦ] at h
  linarith

end Matrix
