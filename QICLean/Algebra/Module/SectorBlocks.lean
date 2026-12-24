/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Blocks of operators for a basis sorted into sectors

Let `b` be a basis of a complex vector space `W` indexed by pairs `(s, a)` of a sector `s` and an
index `a` of a finite set `Y s`. The set of sectors may be infinite. A linear operator `O` has the
blocks `⟨s, a| O |s', a'⟩` (`Module.Basis.sectorBlock`), which determine it
(`Module.Basis.ext_sectorBlock`), and a matrix `M` between two sectors gives the operator
`Σ M(a, a') |s, a⟩⟨s', a'|` (`Module.Basis.sectorOp`). An operator with finitely many nonzero blocks
(`Module.Basis.finiteBlockOperators`) is the sum of the operators of its blocks
(`Module.Basis.eq_sum_sectorOp`).

An operator `U` that keeps every sector and acts on it by a matrix `A s` commutes with `O` exactly
when `A s · O_{s s'} = O_{s s'} · A s'` for all `s`, `s'` (`Module.Basis.commute_iff_sectorBlock`).

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/SectorBlocks.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: the declarations are in the namespace
`Module.Basis`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Module.Basis

variable {S W : Type*} [AddCommGroup W] [Module ℂ W] {Y : S → Type*} [∀ s, Fintype (Y s)]
  (b : Module.Basis (Σ s, Y s) ℂ W)

omit [∀ s, Fintype (Y s)] in
/-- **The block `(s, s')` of an operator**: the matrix `⟨s, a| O |s', a'⟩` from the sector `s'` to
the sector `s`. -/
def sectorBlock (s s' : S) : Module.End ℂ W →ₗ[ℂ] Matrix (Y s) (Y s') ℂ where
  toFun O := Matrix.of fun a a' ↦ b.repr (O (b ⟨s', a'⟩)) ⟨s, a⟩
  map_add' O O' := by ext; simp
  map_smul' c O := by ext; simp

omit [∀ s, Fintype (Y s)] in
theorem sectorBlock_apply (s s' : S) (O : Module.End ℂ W) (a : Y s) (a' : Y s') :
    sectorBlock b s s' O a a' = b.repr (O (b ⟨s', a'⟩)) ⟨s, a⟩ :=
  rfl

omit [∀ s, Fintype (Y s)] in
/-- **An operator is determined by its blocks.** -/
theorem ext_sectorBlock {O O' : Module.End ℂ W}
    (h : ∀ s s', sectorBlock b s s' O = sectorBlock b s s' O') : O = O' :=
  b.ext fun p ↦ b.ext_elem fun q ↦ congrFun₂ (h q.1 p.1) q.2 p.2

/-- **The operator of a block**, `Σ_{a, a'} M(a, a') |s, a⟩⟨s', a'|`. -/
def sectorOp (s s' : S) : Matrix (Y s) (Y s') ℂ →ₗ[ℂ] Module.End ℂ W where
  toFun M := ∑ a, ∑ a', M a a' • (b.coord ⟨s', a'⟩).smulRight (b ⟨s, a⟩)
  map_add' M M' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp [mul_smul, Finset.smul_sum]

theorem sectorOp_apply (s s' : S) (M : Matrix (Y s) (Y s') ℂ) (Ψ : W) :
    sectorOp b s s' M Ψ = ∑ a, ∑ a', (M a a' * b.repr Ψ ⟨s', a'⟩) • b ⟨s, a⟩ := by
  simp [sectorOp, mul_smul]

/-- The entries of the operator of a block. -/
theorem repr_sectorOp [DecidableEq S] [∀ s, DecidableEq (Y s)] (s s' : S)
    (M : Matrix (Y s) (Y s') ℂ) (p q : Σ s, Y s) :
    b.repr (sectorOp b s s' M (b q)) p =
      ∑ a, ∑ a', if q = ⟨s', a'⟩ ∧ (⟨s, a⟩ : Σ s, Y s) = p then M a a' else 0 := by
  rw [sectorOp_apply]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  by_cases h : q = ⟨s', a'⟩ <;> by_cases h' : (⟨s, a⟩ : Σ s, Y s) = p <;> simp [h, h']

/-- The block `(s, s')` of the operator of a block `M` is `M`. -/
@[simp]
theorem sectorBlock_sectorOp (s s' : S) (M : Matrix (Y s) (Y s') ℂ) :
    sectorBlock b s s' (sectorOp b s s' M) = M := by
  classical
  ext a a'
  rw [sectorBlock_apply, repr_sectorOp]
  simp [ite_and]

/-- The operator of a block `(s, s')` has no other nonzero block. -/
theorem sectorBlock_sectorOp_of_ne {s s' t t' : S} (h : s ≠ t ∨ s' ≠ t')
    (M : Matrix (Y s) (Y s') ℂ) : sectorBlock b t t' (sectorOp b s s' M) = 0 := by
  classical
  ext a a'
  rw [sectorBlock_apply, repr_sectorOp]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ ite_eq_right ?_
  rintro ⟨h₁, h₂⟩
  exact h.elim (fun h ↦ h (congrArg Sigma.fst h₂)) fun h ↦ h (congrArg Sigma.fst h₁).symm

omit [∀ s, Fintype (Y s)] in
/-- **The operators with finitely many nonzero blocks**: the finite combinations of the operators
`|s, a⟩⟨s', a'|` (`Module.Basis.eq_sum_sectorOp`). -/
def finiteBlockOperators : Submodule ℂ (Module.End ℂ W) where
  carrier := {O | {p : S × S | sectorBlock b p.1 p.2 O ≠ 0}.Finite}
  add_mem' {O O'} hO hO' := (hO.union hO').subset fun p hp ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [map_add, h.1, h.2, add_zero])
  zero_mem' := by simp
  smul_mem' c O hO := hO.subset fun p hp h ↦ hp (by rw [map_smul, h, smul_zero])

/-- The operator of a block has finitely many nonzero blocks. -/
theorem sectorOp_mem_finiteBlockOperators (s s' : S) (M : Matrix (Y s) (Y s') ℂ) :
    sectorOp b s s' M ∈ finiteBlockOperators b := by
  refine (Set.finite_singleton (s, s')).subset fun p hp ↦ ?_
  by_contra h
  refine hp (sectorBlock_sectorOp_of_ne b ?_ M)
  by_contra h'
  simp only [not_or, not_not] at h'
  exact h (Prod.ext h'.1.symm h'.2.symm)

/-- **An operator with finitely many nonzero blocks is the sum of the operators of its blocks.** -/
theorem eq_sum_sectorOp {O : Module.End ℂ W} (hO : O ∈ finiteBlockOperators b) :
    O = ∑ p ∈ Set.Finite.toFinset hO, sectorOp b p.1 p.2 (sectorBlock b p.1 p.2 O) := by
  refine ext_sectorBlock b fun t t' ↦ ?_
  rw [map_sum]
  have hne : ∀ p : S × S, p ≠ (t, t') →
      sectorBlock b t t' (sectorOp b p.1 p.2 (sectorBlock b p.1 p.2 O)) = 0 := fun p hp ↦
    sectorBlock_sectorOp_of_ne b (by
      by_contra h
      simp only [not_or, not_not] at h
      exact hp (Prod.ext h.1 h.2)) _
  by_cases ht : (t, t') ∈ Set.Finite.toFinset hO
  · rw [Finset.sum_eq_single_of_mem _ ht fun p _ hp ↦ hne p hp, sectorBlock_sectorOp]
  · rw [Finset.sum_eq_zero fun p hp ↦ hne p fun h ↦ ht (h ▸ hp)]
    by_contra h
    exact ht ((Set.Finite.mem_toFinset hO).mpr h)

/-- **Operators preserving the sectors**: if `U |s, a⟩ = Σ_{a'} A_s(a', a) |s, a'⟩`, then `U`
commutes with `O` exactly when every block of `O` satisfies `A_s O_{s s'} = O_{s s'} A_{s'}`. This
holds for every linear operator `O`. -/
theorem commute_iff_sectorBlock {U : Module.End ℂ W} {A : ∀ s, Matrix (Y s) (Y s) ℂ}
    (hU : ∀ s a, U (b ⟨s, a⟩) = ∑ a', A s a' a • b ⟨s, a'⟩) (O : Module.End ℂ W) :
    Commute U O ↔ ∀ s s', A s * sectorBlock b s s' O = sectorBlock b s s' O * A s' := by
  classical
  have hrepr : ∀ (Ψ : W) (s : S) (a : Y s),
      b.repr (U Ψ) ⟨s, a⟩ = ∑ a', A s a a' * b.repr Ψ ⟨s, a'⟩ := by
    intro Ψ s a
    have h : b.coord ⟨s, a⟩ ∘ₗ U = ∑ a', A s a a' • b.coord ⟨s, a'⟩ := by
      refine b.ext fun p ↦ ?_
      obtain ⟨t, c⟩ := p
      rw [LinearMap.comp_apply, hU, map_sum]
      simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases ht : t = s
      · subst ht
        simp
      · simp [ht]
    simpa using LinearMap.congr_fun h Ψ
  have hl : ∀ s s', sectorBlock b s s' (U * O) = A s * sectorBlock b s s' O := fun s s' ↦ by
    ext a a'
    rw [sectorBlock_apply, mul_apply_eq_comp, hrepr, Matrix.mul_apply]
    rfl
  have hr : ∀ s s', sectorBlock b s s' (O * U) = sectorBlock b s s' O * A s' := fun s s' ↦ by
    ext a a'
    rw [sectorBlock_apply, mul_apply_eq_comp, hU, Matrix.mul_apply]
    simp [sectorBlock_apply, Finsupp.finsetSum_apply, mul_comm]
  constructor
  · intro h s s'
    rw [← hl, ← hr, h.eq]
  · intro h
    exact ext_sectorBlock b fun s s' ↦ by rw [hl, hr, h]

end Module.Basis
