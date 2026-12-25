/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.ManyBody.Sites.Support
import QICLean.Channel.Entanglement.OperatorSchmidtRankTwo

/-!
# Several sites with operator Schmidt rank two

A positive semidefinite matrix on sites `0, …, N - 1` whose operator Schmidt rank is at most two at
every cut between the first `k` sites and the others is a sum of products of positive semidefinite
matrices, with one summation index of two values between neighbouring sites. This strengthens
Theorem 2 of De las Cuevas, Drescher and Netzer, arXiv:1903.05373, which assumes a decomposition of
the same form with Hermitian factors.

The proof splits off one site after the other. The factors of
`Matrix.exists_posSemidef_pair_of_finrank_le_two` depend only on the space of the remaining blocks,
so two matrices with blocks in one such space get the same pair of factors.

## Main statements

* `ManyBody.exists_posSemidef_factors_of_cutRank_le_two`

## References

* G. De las Cuevas, T. Drescher and T. Netzer, *Separability for mixed states with operator Schmidt
  rank two*, arXiv:1903.05373, Theorem 2.
-/

public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

universe u

/-- The configuration equal to `x` at the first `k` sites and to `u` at the others. -/
private def withHead {N : ℕ} {X : Fin N → Type u} (k : ℕ) (x u : Config X) : Config X :=
  fun s ↦ if s.val < k then x s else u s

private theorem withHead_cons {N : ℕ} {X : Fin (N + 1) → Type u} (k : ℕ) (i j : X 0)
    (x u : Config fun s : Fin N ↦ X s.succ) :
    withHead (k + 1) (Fin.cons i x : Config X) (Fin.cons j u) = Fin.cons i (withHead k x u) := by
  ext s
  cases s using Fin.cases <;> simp [withHead]

/-- A selection of rows and columns as a linear map. -/
private def select {l m n o : Type*} (f : l → m) (g : o → n) :
    Matrix m n ℂ →ₗ[ℂ] Matrix l o ℂ where
  toFun A := A.submatrix f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem select_apply {l m n o : Type*} (f : l → m) (g : o → n) (A : Matrix m n ℂ) (i : l)
    (j : o) : select f g A i j = A (f i) (g j) := rfl

/-- The span of the blocks after the first `k` sites of the matrices in `V`, each block written as
a matrix on all sites that does not depend on the first `k`. -/
private def tailSpan {N : ℕ} {X : Fin N → Type u} (k : ℕ)
    (V : Submodule ℂ (Matrix (Config X) (Config X) ℂ)) :
    Submodule ℂ (Matrix (Config X) (Config X) ℂ) :=
  Submodule.span ℂ {B | ∃ A ∈ V, ∃ x y, B = select (withHead k x) (withHead k y) A}

/-- The span of the blocks after the first site of the matrices in `V`. -/
private def blockSpan {N : ℕ} {X : Fin (N + 1) → Type u}
    (V : Submodule ℂ (Matrix (Config X) (Config X) ℂ)) :
    Submodule ℂ (Matrix (Config fun s : Fin N ↦ X s.succ) (Config fun s : Fin N ↦ X s.succ) ℂ) :=
  Submodule.span ℂ {B | ∃ A ∈ V, ∃ i j, B = select (Fin.cons i) (Fin.cons j) A}

/-- Fixing the first site maps the blocks of `V` after `k + 1` sites onto those of `blockSpan V`
after `k` sites. -/
private theorem tailSpan_blockSpan_le {N : ℕ} {X : Fin (N + 1) → Type u} (k : ℕ) (i₀ : X 0)
    (V : Submodule ℂ (Matrix (Config X) (Config X) ℂ)) :
    tailSpan k (blockSpan V) ≤
      (tailSpan (k + 1) V).map (select (Fin.cons i₀) (Fin.cons i₀)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨A, hA, x, y, rfl⟩
  suffices h : blockSpan V ≤ ((tailSpan (k + 1) V).map
      (select (Fin.cons i₀) (Fin.cons i₀))).comap (select (withHead k x) (withHead k y)) from h hA
  refine Submodule.span_le.2 ?_
  rintro _ ⟨B, hB, i, j, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨B, hB, Fin.cons i x, Fin.cons j y, rfl⟩, ?_⟩
  ext u v
  simp only [select_apply, withHead_cons]

/-- The induction over the sites, for two matrices with blocks in the same spaces. -/
private theorem exists_factors_of_finrank_tailSpan_le_two : ∀ (N : ℕ) {X : Fin (N + 1) → Type u}
    [∀ s, Finite (X s)] (V : Submodule ℂ (Matrix (Config X) (Config X) ℂ))
    (_ : ∀ k, 0 < k → k ≤ N → Module.finrank ℂ (tailSpan k V) ≤ 2)
    (ρ : Fin 2 → Matrix (Config X) (Config X) ℂ) (_ : ∀ a, ρ a ∈ V ∧ (ρ a).PosSemidef),
    ∃ σ : ∀ s, Fin 2 → Fin 2 → Matrix (X s) (X s) ℂ, (∀ s a b, (σ s a b).PosSemidef) ∧
      ∀ a x y, ρ a x y = ∑ β : Fin (N + 1) → Fin 2,
        ∏ s, σ s ((Fin.cons a β : Fin (N + 2) → Fin 2) s.castSucc) (β s) (x s) (y s)
  | 0, X, _, V, _, ρ, hρ => by
    refine ⟨Fin.cons (fun a b ↦ if b = 0 then (ρ a).submatrix
      (fun i ↦ Fin.cons i finZeroElim) (fun i ↦ Fin.cons i finZeroElim) else 0) finZeroElim,
      ?_, fun a x y ↦ ?_⟩
    · intro s a b
      obtain rfl := Fin.fin_one_eq_zero s
      by_cases hb : b = 0
      · simpa [hb] using (hρ a).2.submatrix _
      · simpa [hb] using PosSemidef.zero
    · have hx (x : Config X) : (Fin.cons (x 0) finZeroElim : Config X) = x := by
        ext s; obtain rfl := Fin.fin_one_eq_zero s; rfl
      rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
      simp [hx]
  | N + 1, X, _, V, hV, ρ, hρ => by
    by_cases hne : Nonempty (Config X)
    swap
    · exact ⟨0, fun _ _ _ ↦ PosSemidef.zero, fun _ x ↦ (hne ⟨x⟩).elim⟩
    obtain ⟨x₀⟩ := hne
    have hle (k : ℕ) (hk : k ≤ N) : Module.finrank ℂ (tailSpan k (blockSpan V)) ≤ 2 :=
      (Submodule.finrank_mono (tailSpan_blockSpan_le k (x₀ 0) V)).trans
        ((Submodule.finrank_map_le _ _).trans (hV (k + 1) k.succ_pos (by omega)))
    have h0 : blockSpan V ≤ tailSpan 0 (blockSpan V) := fun A hA ↦
      Submodule.subset_span ⟨A, hA, Fin.tail x₀, Fin.tail x₀, rfl⟩
    obtain ⟨σ', hσ', H⟩ := exists_posSemidef_pair_of_finrank_le_two (m := X 0) (blockSpan V)
      ((Submodule.finrank_mono h0).trans (hle 0 N.zero_le))
    choose τ hτ hρτ using fun a ↦ H
      ((ρ a).submatrix (fun p ↦ Fin.cons p.1 p.2) (fun p ↦ Fin.cons p.1 p.2))
      ((hρ a).2.submatrix _) fun i j ↦ Submodule.subset_span ⟨ρ a, (hρ a).1, i, j, rfl⟩
    obtain ⟨σ, hσ, hσ'σ⟩ := exists_factors_of_finrank_tailSpan_le_two N (blockSpan V)
      (fun k _ hk ↦ hle k hk) σ' hσ'
    refine ⟨Fin.cons τ σ, fun s ↦ ?_, fun a x y ↦ ?_⟩
    · cases s using Fin.cases with
      | zero => exact hτ
      | succ s => exact hσ s
    · have h := congrFun (congrFun (hρτ a) (x 0, Fin.tail x)) (y 0, Fin.tail y)
      simp only [submatrix_apply, Fin.cons_self_tail, Matrix.sum_apply, kroneckerMap_apply,
        hσ'σ] at h
      rw [h, ← (Fin.consEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      rfl

/-- **Several sites with operator Schmidt rank two.** Let `ρ` be a positive semidefinite matrix on
`N ≥ 1` sites whose operator Schmidt rank between the first `k` sites and the others is at most two
for all `0 < k < N`. Then `ρ` is a sum of products of positive semidefinite matrices `σ s a b`,
where neighbouring sites share an index with two values. The first and the last factor also carry an
index on their outer side, which is summed as well.

This is arXiv:1903.05373, Theorem 2, without its assumption that `ρ` has a decomposition of this
form with Hermitian factors; such a decomposition bounds the ranks at all cuts by two. -/
theorem exists_posSemidef_factors_of_cutRank_le_two {N : ℕ} (hN : 0 < N) {X : Fin N → Type u}
    [∀ s, Fintype (X s)] {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef)
    (h : ∀ k : ℕ, 0 < k → k < N →
      operatorSchmidtRank (cutOperator ({s | s.val < k} : Finset (Fin N)) ρ) ≤ 2) :
    ∃ σ : ∀ s, Fin 2 → Fin 2 → Matrix (X s) (X s) ℂ, (∀ s a b, (σ s a b).PosSemidef) ∧
      ∀ x y, ρ x y = ∑ α : Fin (N + 1) → Fin 2,
        ∏ s, σ s (α s.castSucc) (α s.succ) (x s) (y s) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hrank (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
      Module.finrank ℂ (tailSpan k (Submodule.span ℂ {ρ})) ≤ 2 := by
    refine le_trans ?_ (h k hk (by omega))
    let D : Finset (Fin (N + 1)) := {s | s.val < k}
    rw [operatorSchmidtRank_eq_finrank_operatorBlockSpan]
    refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans (Submodule.finrank_map_le
      (select (fun u : Config X ↦ (cutEquiv X D u).2) fun u ↦ (cutEquiv X D u).2) _)
    rintro _ ⟨A, hA, x, y, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [map_smul]
    refine Submodule.smul_mem _ c ⟨_, Submodule.subset_span
      ⟨((cutEquiv X D x).1, (cutEquiv X D y).1), rfl⟩, ?_⟩
    have hx (x u : Config X) : (cutEquiv X D).symm ((cutEquiv X D x).1, (cutEquiv X D u).2) =
        withHead k x u := by
      ext s
      by_cases hs : s.val < k <;> simp [withHead, Equiv.piEquivPiSubtypeProd, D, hs]
    ext u v
    exact congrArg₂ ρ (hx x u) (hx y v)
  obtain ⟨σ, hσ, H⟩ := exists_factors_of_finrank_tailSpan_le_two N _ hrank ![ρ, 0] (by
    simp [Fin.forall_fin_two, hρ, PosSemidef.zero, Submodule.mem_span_singleton_self])
  refine ⟨σ, hσ, fun x y ↦ ?_⟩
  rw [← (Fin.consEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  have h2 : ρ x y = ∑ a, (![ρ, 0] : Fin 2 → Matrix (Config X) (Config X) ℂ) a x y := by simp
  rw [h2]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [H, Fin.consEquiv]

end ManyBody
