/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import QICLean.Init.Irreducible

/-!
# Spanning families indexed by the dimension bound

A subspace of dimension at most `D` is contained in the span of a family of `D` of its own
vectors. Applied to the slices of a bipartite vector, whose span has dimension at most the
Schmidt rank across the cut, it gives `D` slices, indexed by `Fin D`, that span all of them.
Conversely, a linearly independent family of vectors of a subspace bounds its dimension from
below, and spans it when the dimension is at most the size of the family.

This module also collects split-coordinate block-diagonalization for an internal direct sum
of invariant subspaces (`LinearMap.toMatrix_ofEquivFun` and
`exists_linearEquiv_blockDiagonal_of_isInternal`).

Moved from TNLean, `TNLean/Algebra/FinSpanOfFinrank.lean` and
`TNLean/Algebra/BlockDiagonalGauge.lean` at commit `49b78ed821` (Apache-2.0).

Moved from TNLean, `TNLean/MPS/FundamentalTheorem/WordModule/FiniteTraceTest.lean` at commit
`021ba0bd19` (Apache-2.0).

Moved from TNLean,
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/NestedChebyshevWordViability.lean` at commit
`021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open Module

/-- A subspace of dimension at most `D` lies in the span of a family indexed by `Fin D`
of its own vectors. -/
theorem Submodule.exists_fin_span_of_finrank_le {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (W : Submodule K M) [FiniteDimensional K W] {D : ℕ}
    (h : finrank K W ≤ D) :
    ∃ u : Fin D → M, (∀ α, u α ∈ W) ∧ W ≤ Submodule.span K (Set.range u) := by
  classical
  have hle : finrank K W ≤ finrank K (Fin D → K) := by simpa using h
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hle
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective e (LinearMap.ker_eq_bot.mpr he)
  refine ⟨fun α ↦ (g fun j ↦ if α = j then 1 else 0 : W), fun α ↦ (g _).property, fun w hw ↦ ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨e ⟨w, hw⟩, ?_⟩
  have hgw : (g (e ⟨w, hw⟩) : M) = w := congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, hw⟩)
  refine Eq.trans ?_ hgw
  rw [LinearMap.pi_apply_eq_sum_univ g]
  simp

/-- A subspace containing a linearly independent family has at least the dimension of its
size. -/
theorem LinearIndependent.card_le_finrank_of_mem {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι] {v : ι → V}
    (hv : LinearIndependent K v) {T : Submodule K V} (hvT : ∀ i, v i ∈ T) :
    Fintype.card ι ≤ finrank K T := by
  rw [← finrank_span_eq_card hv]
  exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hvT))

/-- A linearly independent family of vectors of a subspace spans it when the dimension of the
subspace is at most the size of the family. -/
theorem LinearIndependent.span_range_eq_of_finrank_le {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι] {v : ι → V}
    (hv : LinearIndependent K v) {T : Submodule K V} (hvT : ∀ i, v i ∈ T)
    (hT : finrank K T ≤ Fintype.card ι) : Submodule.span K (Set.range v) = T :=
  Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 hvT))
    (hT.trans_eq (finrank_span_eq_card hv).symm)

/-- A subspace of dimension larger than the size of a family of vectors has an element outside the
span of the family. -/
theorem Submodule.exists_mem_notMem_span_range {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Fintype ι] (T : Submodule K V) (v : ι → V)
    (h : Fintype.card ι < finrank K T) : ∃ x ∈ T, x ∉ Submodule.span K (Set.range v) := by
  by_contra! hle
  have : FiniteDimensional K (Submodule.span K (Set.range v)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range v)
  have h1 := Submodule.finrank_mono (show T ≤ Submodule.span K (Set.range v) from hle)
  have h2 : finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card ι := finrank_range_le_card v
  omega

/-- A linearly independent family is extended by a vector of any subspace whose dimension is larger
than the size of the family. -/
theorem LinearIndependent.exists_snoc_mem {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {n : ℕ} {v : Fin n → V} (hv : LinearIndependent K v) {T : Submodule K V}
    (h : n < finrank K T) : ∃ x ∈ T, LinearIndependent K (Fin.snoc v x : Fin (n + 1) → V) := by
  obtain ⟨x, hx, hxv⟩ := T.exists_mem_notMem_span_range v (by simpa using h)
  exact ⟨x, hx, linearIndependent_finSnoc.mpr ⟨hv, hxv⟩⟩

section

variable {d : ℕ}

/-- **Plateau lemma.** Let `S` be a monotone chain in a partial order with a strictly monotone
rank `r`, such that a single plateau `S (n + 1) = S n` forces `S (n + 2) = S (n + 1)`. If the
rank grows by at most `N` along the chain, then every `S n` lies below `S N`: the chain is
constant from `N` on. -/
theorem Monotone.le_of_plateau {α : Type*} [PartialOrder α] {S : ℕ → α} (hS : Monotone S)
    (hstep : ∀ n, S (n + 1) = S n → S (n + 2) = S (n + 1))
    {r : α → ℕ} (hr : StrictMono r) {N : ℕ} (hN : ∀ n, r (S n) ≤ r (S 0) + N) (n : ℕ) :
    S n ≤ S N := by
  have hex : ∃ m ≤ N, S (m + 1) = S m := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hgrow : ∀ k ≤ N + 1, r (S 0) + k ≤ r (S k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt : S k < S (k + 1) :=
          lt_of_le_of_ne (hS (Nat.le_succ k)) (fun h => hne k (by omega) h.symm)
        have h1 := hr hlt
        have h2 := ih (by omega)
        omega
    have h1 := hgrow (N + 1) le_rfl
    have h2 := hN (N + 1)
    omega
  obtain ⟨m, hm, hplat⟩ := hex
  have hsucc : ∀ j, S (m + j + 1) = S (m + j) := by
    intro j
    induction j with
    | zero => simpa using hplat
    | succ j ih => exact hstep (m + j) ih
  have hconst : ∀ j, S (m + j) = S m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc, hsucc j, ih]
  rcases le_or_gt n N with hn | hn
  · exact hS hn
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
    rw [hconst j]
    exact hS hm

/-- **Words in a finite dimensional algebra.** Let `z` be letters in a finite dimensional
algebra `A` and `k ≤ 1`. If `finrank A ≤ N + (1 - k)`, every word of length at least `k` lies in
the span of the words of lengths `k` to `N`. For `k = 1` the spans of the words of lengths
`1, …, n` start at `0`; for `k = 0` they start at the line through `1`. -/
theorem prod_map_mem_span_of_finrank_le {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (z : Fin d → A) {k N : ℕ} (hk : k ≤ 1)
    (hN : Module.finrank ℂ A ≤ N + (1 - k)) (w : List (Fin d)) (hw : k ≤ w.length) :
    (w.map z).prod ∈ Submodule.span ℂ
      {x | ∃ u : List (Fin d), k ≤ u.length ∧ u.length ≤ N ∧ (u.map z).prod = x} := by
  set S : ℕ → Submodule ℂ A := fun n => Submodule.span ℂ
    {x | ∃ u : List (Fin d), k ≤ u.length ∧ u.length ≤ n ∧ (u.map z).prod = x} with hSdef
  have hmono : Monotone S := by
    intro m n hmn
    refine Submodule.span_mono ?_
    rintro x ⟨u, hu1, hu2, rfl⟩
    exact ⟨u, hu1, hu2.trans hmn, rfl⟩
  have hmem : ∀ n (u : List (Fin d)), k ≤ u.length → u.length ≤ n → (u.map z).prod ∈ S n :=
    fun n u hu1 hu2 => Submodule.subset_span ⟨u, hu1, hu2, rfl⟩
  have hmul : ∀ n (i : Fin d) {x : A}, x ∈ S n → z i * x ∈ S (n + 1) := by
    intro n i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu1, hu2, rfl⟩ := hx
      have := hmem (n + 1) (i :: u) (by simp; omega) (by simp; omega)
      simpa using this
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have hstep : ∀ n, S (n + 1) = S n → S (n + 2) = S (n + 1) := by
    intro n hn
    refine le_antisymm ?_ (hmono (Nat.le_succ _))
    refine Submodule.span_le.mpr ?_
    rintro x ⟨u, hu1, hu2, rfl⟩
    rcases Nat.lt_or_ge u.length (n + 2) with hlt | hge
    · exact hmem (n + 1) u hu1 (by omega)
    · obtain ⟨i, u', rfl⟩ : ∃ i u', u = i :: u' := by
        cases u with
        | nil => simp at hge
        | cons i u' => exact ⟨i, u', rfl⟩
      have hu' : (u'.map z).prod ∈ S n := by
        rw [← hn]
        exact hmem (n + 1) u' (by simp at hu2 hge; omega) (by simp at hu2; omega)
      simpa using hmul n i hu'
  have hr : StrictMono fun s : Submodule ℂ A => Module.finrank ℂ s :=
    fun _ _ h => Submodule.finrank_lt_finrank_of_lt h
  have hbound : ∀ n, Module.finrank ℂ (S n) ≤ Module.finrank ℂ (S 0) + N := by
    intro n
    have hle : Module.finrank ℂ (S n) ≤ Module.finrank ℂ A := Submodule.finrank_le _
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      by_cases h1 : (1 : A) = 0
      · have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
        have : Module.finrank ℂ A = 0 := Module.finrank_zero_of_subsingleton
        omega
      · have h1mem : (1 : A) ∈ S 0 := by simpa using hmem 0 [] le_rfl le_rfl
        have hspan : Submodule.span ℂ {(1 : A)} ≤ S 0 :=
          Submodule.span_le.mpr (by simpa using h1mem)
        have hone := finrank_span_singleton (K := ℂ) h1
        have := Submodule.finrank_mono hspan
        omega
    · have : 1 - k = 0 := by omega
      omega
  have hplat := hmono.le_of_plateau hstep hr hbound w.length
  exact hplat (hmem w.length w hw le_rfl)

end

section


section

open Matrix

/-- Words of length one in a finite family of operators have the same images
as the operators themselves. Supporting ALVV, arXiv:1602.08828v2, `l:er`,
lines 597–622. -/
theorem Submodule.iSup_map_ofFn_prod_fin_one {M ι : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] (A : ι → M →L[ℂ] M) (S : Submodule ℂ M) :
    (⨆ w : Fin 1 → ι, S.map ((List.ofFn (fun j ↦ A (w j))).prod : M →ₗ[ℂ] M)) =
      ⨆ i, S.map (A i : M →ₗ[ℂ] M) := by
  rw [← (Equiv.funUnique (Fin 1) ι).symm.iSup_comp]
  simp only [Equiv.funUnique_symm_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, uniqueElim_const]

end

end

section DirectSumBlockDiagonal

open scoped Matrix

/-- The matrix of an endomorphism in the basis attached to a coordinate isomorphism `e` is the
standard matrix of the endomorphism conjugated by `e`. -/
theorem LinearMap.toMatrix_ofEquivFun {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (e : M ≃ₗ[R] (ι → R)) (g : M →ₗ[R] M) :
    LinearMap.toMatrix (Module.Basis.ofEquivFun e) (Module.Basis.ofEquivFun e) g =
      LinearMap.toMatrix' (e.conj g) := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix'_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, LinearEquiv.conj_apply_apply]

/-- **Block-diagonal coordinates**. If `V` is the internal direct sum of subspaces `W k`
preserved by every endomorphism `f i`, then the coordinates assembled from coordinates `ψ k` on
the summands turn every `f i` into a block-diagonal matrix whose `k`-th diagonal block is the
matrix of the restriction of `f i` to `W k`. -/
theorem exists_linearEquiv_blockDiagonal_of_isInternal {K V γ ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι] {W : ι → Submodule K V}
    (hW : DirectSum.IsInternal W) (n : ι → ℕ) (ψ : ∀ k, W k ≃ₗ[K] (Fin (n k) → K))
    (f : γ → Module.End K V) (hf : ∀ (i : γ) (k : ι), Set.MapsTo (f i) (W k) (W k)) :
    ∃ e : V ≃ₗ[K] ((Σ k : ι, Fin (n k)) → K), ∀ i : γ,
      LinearMap.toMatrix' (e.conj (f i)) =
        Matrix.blockDiagonal' fun k =>
          LinearMap.toMatrix' ((ψ k).conj ((f i).restrict (hf i k))) := by
  classical
  set b : ∀ k, Module.Basis (Fin (n k)) K (W k) := fun k => Module.Basis.ofEquivFun (ψ k) with hb
  refine ⟨(hW.collectedBasis b).equivFun, fun i => ?_⟩
  rw [← LinearMap.toMatrix_ofEquivFun, Module.Basis.ofEquivFun_equivFun,
    LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hW hW b b (hf i)]
  exact congrArg Matrix.blockDiagonal' (funext fun k => by rw [hb, LinearMap.toMatrix_ofEquivFun])

end DirectSumBlockDiagonal
