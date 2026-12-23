/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PID
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleModule.Rank
public import QICLean.Algebra.Module.CoveringMatching

/-!
# Subquotients of nested submodules

The subquotient `B ⧸ A` of two submodules `A ≤ B` of a module, as used for the composition
factors of a flag of invariant subspaces.

Moved from TNLean, `TNLean/Algebra/Subquotient.lean` at commit `49b78ed821` (Apache-2.0).

## Main definitions

* `Submodule.subquot A B`: the quotient of `B` by the preimage of `A` under the inclusion.
* `Submodule.subquotMap`: the endomorphism induced on a subquotient.

## Main results

* `Submodule.subquotCongr`: rewriting the two submodules.
* `Submodule.subquotMapEquiv`: subquotients are transported along the inclusion of a submodule.
* `Submodule.subquotTopEquiv`: the subquotient `⊤ ⧸ A` is the quotient `M ⧸ A`.
* `finrank_eq_sum_of_flag`, `exists_linearEquiv_blockTriangular_of_flag`: flag-adapted coordinates
  give block-triangular matrices.

Moved from TNLean, `TNLean/MPS/FundamentalTheorem/Compression/UniquenessBlocks.lean` at commit
`021ba0bd19` (Apache-2.0).
* `LinearMap.trace_eq_trace_restrict_add_trace_quotient`: trace additivity over an invariant
  submodule.
-/

@[expose] public section

section Subquotient

section Subquotient

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The subquotient `B ⧸ A` of two submodules; only meaningful when `A ≤ B`. -/
abbrev subquot (A B : Submodule R M) : Type _ := ↥B ⧸ A.comap B.subtype

/-- The map induced on a subquotient by an endomorphism preserving both submodules. -/
def subquotMap (A B : Submodule R M) (f : M →ₗ[R] M) (hA : ∀ x ∈ A, f x ∈ A)
    (hB : ∀ x ∈ B, f x ∈ B) : subquot A B →ₗ[R] subquot A B :=
  (A.comap B.subtype).mapQ (A.comap B.subtype) (f.restrict hB) fun x hx => by
    simpa [Submodule.mem_comap] using hA x hx

@[simp] lemma subquotMap_mk (A B : Submodule R M) (f : M →ₗ[R] M) (hA : ∀ x ∈ A, f x ∈ A)
    (hB : ∀ x ∈ B, f x ∈ B) (x : B) :
    subquotMap A B f hA hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, hB x x.2⟩ := rfl

/-- Rewriting the two submodules of a subquotient. -/
def subquotCongr {A A' B B' : Submodule R M} (hA : A = A') (hB : B = B') :
    subquot A B ≃ₗ[R] subquot A' B' := by
  subst hA; subst hB; exact LinearEquiv.refl R _

/-- Transport of a subquotient along the inclusion of a submodule `K`: the subquotient inside
`K` is the subquotient of the images in the ambient module. -/
noncomputable def subquotMapEquiv (K : Submodule R M) (A B : Submodule R K) :
    subquot A B ≃ₗ[R] subquot (A.map K.subtype) (B.map K.subtype) :=
  Submodule.Quotient.equiv _ _ (Submodule.equivMapOfInjective K.subtype K.subtype_injective B) (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe,
      Submodule.subtype_apply, Subtype.ext_iff, Submodule.coe_equivMapOfInjective_apply]
    constructor
    · rintro ⟨x, hxA, hxe⟩
      exact ⟨x, hxA, hxe⟩
    · rintro ⟨a, haA, hay⟩
      obtain ⟨b, hbB, hby⟩ := hy
      have hab : a = b := Subtype.coe_injective (hay.trans hby.symm)
      subst hab
      exact ⟨⟨a, hbB⟩, haA, hay⟩)

/-- The subquotient `⊤ ⧸ A` is the quotient by `A`. -/
noncomputable def subquotTopEquiv (A : Submodule R M) : subquot A ⊤ ≃ₗ[R] (M ⧸ A) :=
  Submodule.Quotient.equiv _ _ (Submodule.topEquiv (R := R) (M := M)) (by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, trivial⟩, hx, rfl⟩)

end Submodule

end Subquotient

section FlagBlockTriangular

/-!
## Flag-adapted coordinates give block-triangular matrices

Let `H : Fin (r + 1) → Submodule K V` be an increasing flag of subspaces of a finite-dimensional
vector space `V`, from `⊥` to `⊤`, and let `f : ι → Module.End K V` be a family of endomorphisms
each preserving every subspace of the flag. This file shows that coordinates on `V` may be chosen
so that every `f i` becomes block upper triangular with respect to the flag, with diagonal blocks
equal to the matrices induced by the `f i` on the successive subquotients `H (k+1) / H k`.

This is the composition-series triangular form, Lemma 7.6 of the TNLean note on asymmetric
compressions.

The subquotient `H (k+1) ⧸ H k` of two adjacent flag members is `Submodule.subquot (H k) (H (k+1))`
and the endomorphism induced on it by a flag-preserving endomorphism is `Submodule.subquotMap`,
both from `QICLean.Algebra.Module.Subquotient`.

Moved from TNLean, `TNLean/Algebra/FlagBlockTriangular.lean` at commit `49b78ed821`
(Apache-2.0).

### Main results

* `exists_linearEquiv_blockTriangular_of_flag`: a linear equivalence between `V` and a graded
  coordinate space `(Σ k, Fin (n k)) → ℂ` under which every `f i` is block upper triangular, with
  diagonal block `k` the matrix of the map induced by `f i` on the subquotient in the coordinates
  `ψ k`.
* `finrank_eq_sum_of_flag`: the dimension of `V` is the sum of the block sizes `n k`.
-/

open scoped Matrix

/-- The dimension of `V` is the sum of the block sizes `n k` recorded by coordinates `ψ k` on the
successive subquotients of an increasing flag from `⊥` to `⊤`. Proved by telescoping
`Submodule.finrank_quotient_add_finrank` along the flag (Lemma 7.6 of the TNLean note on
asymmetric compressions). -/
theorem finrank_eq_sum_of_flag {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {r : ℕ} (H : Fin (r + 1) → Submodule K V) (h0 : H 0 = ⊥)
    (htop : H (Fin.last r) = ⊤) (hmono : Monotone H) (n : Fin r → ℕ)
    (ψ : ∀ k, Submodule.subquot (H k.castSucc) (H k.succ) ≃ₗ[K] (Fin (n k) → K)) :
    Module.finrank K V = ∑ k, n k := by
  classical
  have step : ∀ k : Fin r, Module.finrank K (H k.succ) =
      n k + Module.finrank K (H k.castSucc) := by
    intro k
    have hle : H k.castSucc ≤ H k.succ := hmono k.castSucc_le_succ
    have h1 := Submodule.finrank_quotient_add_finrank
      ((H k.castSucc).comap (H k.succ).subtype)
    have h2 : Module.finrank K ((H k.castSucc).comap (H k.succ).subtype) =
        Module.finrank K (H k.castSucc) := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have h3 : Module.finrank K (Submodule.subquot (H k.castSucc) (H k.succ)) = n k := by
      rw [(ψ k).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [h3, h2] at h1
    omega
  have key : ∀ l : Fin (r + 1), Module.finrank K (H l) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.castSucc < l), n j := by
    intro l
    induction l using Fin.induction with
    | zero => simp [h0]
    | succ k ih =>
      have hins : Finset.univ.filter (fun j : Fin r => j.castSucc < k.succ) =
          insert k (Finset.univ.filter (fun j : Fin r => j.castSucc < k.castSucc)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        omega
      have hnotmem : k ∉ Finset.univ.filter (fun j : Fin r => j.castSucc < k.castSucc) := by
        simp
      rw [hins, Finset.sum_insert hnotmem, ← ih, step k]
  have hlast : Finset.univ.filter (fun j : Fin r => j.castSucc < Fin.last r) = Finset.univ := by
    ext j
    simp [Fin.lt_def]
  have hkey := key (Fin.last r)
  rw [htop, finrank_top, hlast] at hkey
  simpa using hkey

/-- The indices at most `k` are `k` together with the indices below `k`. -/
private lemma filter_le_eq_insert_filter_lt {r : ℕ} (k : Fin r) :
    Finset.univ.filter (fun l : Fin r => l ≤ k) =
      insert k (Finset.univ.filter (fun l : Fin r => l < k)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h; rcases lt_or_eq_of_le h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
  · rintro (rfl | h)
    · exact le_refl _
    · exact h.le

/-- **Composition-series triangular form** (Lemma 7.6 of the TNLean note on asymmetric
compressions). If `H` is an increasing flag of subspaces from `⊥` to `⊤` of a
finite-dimensional complex vector space `V`, and every endomorphism `f i` preserves every member
of the flag, then there are coordinates on `V`, graded by the flag, in which every `f i` is block
upper triangular with diagonal blocks the matrices induced on the successive subquotients. -/
theorem exists_linearEquiv_blockTriangular_of_flag {ι : Type*} {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {r : ℕ} (H : Fin (r + 1) → Submodule ℂ V)
    (h0 : H 0 = ⊥) (htop : H (Fin.last r) = ⊤) (hmono : Monotone H)
    (f : ι → Module.End ℂ V) (hf : ∀ i k, ∀ x ∈ H k, f i x ∈ H k)
    (n : Fin r → ℕ) (ψ : ∀ k, Submodule.subquot (H k.castSucc) (H k.succ) ≃ₗ[ℂ] (Fin (n k) → ℂ)) :
    ∃ e : V ≃ₗ[ℂ] ((Σ k : Fin r, Fin (n k)) → ℂ),
      (∀ i, (LinearMap.toMatrix' (e.conj (f i))).BlockTriangular Sigma.fst) ∧
      (∀ i k, Matrix.blockDiag' (LinearMap.toMatrix' (e.conj (f i))) k =
        LinearMap.toMatrix' ((ψ k).conj (Submodule.subquotMap (H k.castSucc) (H k.succ) (f i)
          (hf i k.castSucc) (hf i k.succ)))) ∧
      (∀ k, ∀ v : H k.succ, ∀ j, e (v : V) ⟨k, j⟩ = ψ k (Submodule.Quotient.mk v) j) ∧
      (∀ k, ∀ v ∈ H k.castSucc, ∀ l : Fin r, k ≤ l → ∀ j, e v ⟨l, j⟩ = 0) := by
  classical
  -- Complements of `H k.castSucc` inside `H k.succ`, giving explicit sections of the flag
  -- quotient maps.
  choose W hW using
    fun k : Fin r => Submodule.exists_isCompl ((H k.castSucc).comap (H k.succ).subtype)
  set equivK : ∀ k, Submodule.subquot (H k.castSucc) (H k.succ) ≃ₗ[ℂ] (W k) :=
    fun k => Submodule.quotientEquivOfIsCompl _ (W k) (hW k) with hequivK
  set σ : ∀ k, Submodule.subquot (H k.castSucc) (H k.succ) →ₗ[ℂ] H k.succ :=
    fun k => (W k).subtype ∘ₗ (equivK k).toLinearMap with hσdef
  have hσ : ∀ k (x : Submodule.subquot (H k.castSucc) (H k.succ)),
      Submodule.Quotient.mk (σ k x) = x := by
    intro k x
    exact Submodule.mk_quotientEquivOfIsCompl_apply (hW k) x
  -- The block-`k` term of the coordinate map.
  set term : ∀ k : Fin r, ((Σ k : Fin r, Fin (n k)) → ℂ) →ₗ[ℂ] V :=
    fun k => (H k.succ).subtype ∘ₗ σ k ∘ₗ (ψ k).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℂ ℂ (fun j => (⟨k, j⟩ : Σ k' : Fin r, Fin (n k'))) with hterm
  set Φ : ((Σ k : Fin r, Fin (n k)) → ℂ) →ₗ[ℂ] V := ∑ k : Fin r, term k with hΦ
  have hΦ_apply : ∀ x, Φ x = ∑ k : Fin r, term k x := by
    intro x; simp [hΦ, LinearMap.sum_apply]
  have hterm_apply : ∀ k x, term k x = (σ k ((ψ k).symm (fun j => x ⟨k, j⟩)) : V) := by
    intro k x; rfl
  have hterm_mem : ∀ k x, term k x ∈ H k.succ := by
    intro k x; rw [hterm_apply]; exact (σ k _).2
  have hmono_succ : ∀ k l : Fin r, k < l → H k.succ ≤ H l.castSucc := by
    intro k l hkl
    apply hmono
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    have := Fin.lt_def.mp hkl
    omega
  -- General triangularity lemma: if `Φ x` lies in a flag member `H p`, then every block of `x`
  -- past `p` vanishes. Specializing `p` recovers injectivity of `Φ` (`p = 0`), the block-support
  -- half of the flag-coordinate formula (`p = k.succ`), and the flag-visibility clause
  -- (`p = k.castSucc`).
  have general : ∀ (p : Fin (r + 1)) (x : (Σ k : Fin r, Fin (n k)) → ℂ), Φ x ∈ H p →
      ∀ m : Fin r, p ≤ m.castSucc → ∀ j, x ⟨m, j⟩ = 0 := by
    intro p x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨m0, hm0, j0, hj0⟩ := hcon
    set S : Finset (Fin r) :=
      Finset.univ.filter (fun m => p ≤ m.castSucc ∧ (fun j => x ⟨m, j⟩) ≠ 0) with hSdef
    have hSne : S.Nonempty := by
      refine ⟨m0, ?_⟩
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hm0, fun h => hj0 (congrFun h j0)⟩
    set l0 := S.max' hSne with hl0
    have hl0S : l0 ∈ S := S.max'_mem hSne
    have hl0p : p ≤ l0.castSucc ∧ (fun j => x ⟨l0, j⟩) ≠ 0 := by
      simpa [hSdef] using hl0S
    have hmax : ∀ m ∈ S, m ≤ l0 := fun m hm => S.le_max' m hm
    have hzero_above : ∀ m : Fin r, l0 < m → (fun j => x ⟨m, j⟩) = 0 := by
      intro m hm
      by_contra hne
      have hmS : m ∈ S := by
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_trans hl0p.1 (Fin.castSucc_lt_castSucc_iff.mpr hm).le, hne⟩
      exact absurd (hmax m hmS) (not_le.mpr hm)
    have hins := filter_le_eq_insert_filter_lt l0
    have hnotmem : l0 ∉ Finset.univ.filter (fun m : Fin r => m < l0) := by simp
    have hsplit : Φ x = (∑ m ∈ Finset.univ.filter (fun m : Fin r => m < l0), term m x) +
        term l0 x := by
      rw [hΦ_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m => m ≤ l0)
        (fun m => term m x), hins, Finset.sum_insert hnotmem]
      have h2 : ∑ m ∈ Finset.univ.filter (fun m : Fin r => ¬ m ≤ l0), term m x = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
        rw [hterm_apply, hzero_above m hm]
        simp
      rw [h2, add_zero]
      abel
    have hsum_lt_mem :
        (∑ m ∈ Finset.univ.filter (fun m : Fin r => m < l0), term m x) ∈ H l0.castSucc := by
      apply Submodule.sum_mem
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hmono_succ m l0 hm (hterm_mem m x)
    have hΦx_mem : Φ x ∈ H l0.castSucc := hmono hl0p.1 hx
    have hterm_l0_mem : term l0 x ∈ H l0.castSucc := by
      have heq2 : term l0 x =
          Φ x - ∑ m ∈ Finset.univ.filter (fun m : Fin r => m < l0), term m x := by
        rw [hsplit]; abel
      rw [heq2]
      exact Submodule.sub_mem _ hΦx_mem hsum_lt_mem
    have heq : term l0 x = (σ l0 ((ψ l0).symm (fun j => x ⟨l0, j⟩)) : V) := hterm_apply l0 x
    have hmem : σ l0 ((ψ l0).symm (fun j => x ⟨l0, j⟩)) ∈
        (H l0.castSucc).comap (H l0.succ).subtype := by
      rw [Submodule.mem_comap]
      change ↑(σ l0 ((ψ l0).symm (fun j => x ⟨l0, j⟩))) ∈ H l0.castSucc
      rw [← heq]
      exact hterm_l0_mem
    have hzero : Submodule.Quotient.mk (σ l0 ((ψ l0).symm (fun j => x ⟨l0, j⟩))) =
        (0 : Submodule.subquot (H l0.castSucc) (H l0.succ)) := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact hmem
    rw [hσ l0 ((ψ l0).symm (fun j => x ⟨l0, j⟩))] at hzero
    have hxzero : (fun j => x ⟨l0, j⟩) = 0 := by
      have h2 := congrArg (ψ l0) hzero
      simpa using h2
    exact hl0p.2 hxzero
  have hinj : Function.Injective Φ := by
    have hker : LinearMap.ker Φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      funext p
      obtain ⟨m, j⟩ := p
      have h0mem : Φ x ∈ H (0 : Fin (r + 1)) := by rw [hx, h0]; exact Submodule.zero_mem _
      have := general 0 x h0mem m (Fin.zero_le _) j
      simpa using this
    exact LinearMap.ker_eq_bot.mp hker
  have hdim : Module.finrank ℂ ((Σ k : Fin r, Fin (n k)) → ℂ) = Module.finrank ℂ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (finrank_eq_sum_of_flag H h0 htop hmono n ψ).symm
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  set e : V ≃ₗ[ℂ] ((Σ k : Fin r, Fin (n k)) → ℂ) :=
    (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm with he
  have hΦe : ∀ v, Φ (e v) = v := fun v => by
    rw [he]; exact (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).apply_symm_apply v
  have heΦ : ∀ x, e (Φ x) = x := fun x => by
    rw [he]; exact (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm_apply_apply x
  have he_symm : ∀ x, e.symm x = Φ x := by
    intro x
    have h2 : e.symm (e (Φ x)) = e.symm x := by rw [heΦ]
    rwa [e.symm_apply_apply] at h2
  -- A basis vector supported at a single block is sent by `Φ` entirely into that block's
  -- flag member; every other block-map term of the sum vanishes on it.
  have hΦ_single : ∀ (l : Fin r) (j : Fin (n l)),
      Φ (Pi.single (⟨l, j⟩ : Σ k : Fin r, Fin (n k)) (1 : ℂ)) =
        term l (Pi.single (⟨l, j⟩ : Σ k : Fin r, Fin (n k)) (1 : ℂ)) := by
    intro l j
    set u : (Σ k : Fin r, Fin (n k)) → ℂ := Pi.single (⟨l, j⟩ : Σ k : Fin r, Fin (n k)) (1 : ℂ)
      with hu
    rw [hΦ_apply]
    refine Finset.sum_eq_single_of_mem l (Finset.mem_univ l) ?_
    intro m _ hml
    rw [hterm_apply]
    have hzero : (fun j' => u ⟨m, j'⟩) = 0 := by
      funext j'
      have hne : (⟨m, j'⟩ : Σ k : Fin r, Fin (n k)) ≠ ⟨l, j⟩ := by
        intro h; exact hml (congrArg Sigma.fst h)
      simp [hu, hne]
    rw [hzero]
    simp
  -- Clause 3: the exact value of the coordinate on the flag member `H k.succ`.
  have hclause3 : ∀ (k : Fin r) (v : H k.succ) (j : Fin (n k)),
      e (v : V) ⟨k, j⟩ = ψ k (Submodule.Quotient.mk v) j := by
    intro k v j
    have hzero_above : ∀ l : Fin r, k < l → ∀ j', e (v : V) ⟨l, j'⟩ = 0 := by
      intro l hkl j'
      have hp : Φ (e (v : V)) ∈ H k.succ := by rw [hΦe]; exact v.2
      refine general k.succ (e (v : V)) hp l ?_ j'
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      have := Fin.lt_def.mp hkl
      omega
    have hins := filter_le_eq_insert_filter_lt k
    have hnotmem : k ∉ Finset.univ.filter (fun l : Fin r => l < k) := by simp
    have hsplit : Φ (e (v : V)) =
        (∑ l ∈ Finset.univ.filter (fun l : Fin r => l < k), term l (e (v : V))) +
          term k (e (v : V)) := by
      rw [hΦ_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ≤ k)
        (fun l => term l (e (v : V))), hins, Finset.sum_insert hnotmem]
      have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin r => ¬ l ≤ k), term l (e (v : V)) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
        rw [hterm_apply]
        have hz : (fun j' => e (v : V) ⟨l, j'⟩) = 0 := funext (hzero_above l hl)
        rw [hz]
        simp
      rw [h2, add_zero]
      abel
    have hsum_lt_mem :
        (∑ l ∈ Finset.univ.filter (fun l : Fin r => l < k), term l (e (v : V))) ∈
          H k.castSucc := by
      apply Submodule.sum_mem
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact hmono_succ l k hl (hterm_mem l (e (v : V)))
    have hterm_k_eq : term k (e (v : V)) = (v : V) -
        ∑ l ∈ Finset.univ.filter (fun l : Fin r => l < k), term l (e (v : V)) := by
      rw [hΦe] at hsplit
      rw [eq_sub_iff_add_eq, add_comm]
      exact hsplit.symm
    have hmk : (Submodule.Quotient.mk (⟨term k (e (v : V)), hterm_mem k (e (v : V))⟩ : H k.succ) :
        Submodule.subquot (H k.castSucc) (H k.succ)) = Submodule.Quotient.mk v := by
      rw [Submodule.Quotient.eq]
      rw [Submodule.mem_comap]
      change ((⟨term k (e (v : V)), hterm_mem k (e (v : V))⟩ : H k.succ) : V) - (v : V) ∈
        H k.castSucc
      have hval : (term k (e (v : V)) : V) - (v : V) ∈ H k.castSucc := by
        rw [hterm_k_eq]
        have hrw : (v : V) -
            (∑ l ∈ Finset.univ.filter (fun l : Fin r => l < k), term l (e (v : V))) - (v : V) =
            -(∑ l ∈ Finset.univ.filter (fun l : Fin r => l < k), term l (e (v : V))) := by abel
        rw [hrw]
        exact Submodule.neg_mem _ hsum_lt_mem
      exact hval
    have heq2 : (⟨term k (e (v : V)), hterm_mem k (e (v : V))⟩ : H k.succ) =
        σ k ((ψ k).symm (fun j' => e (v : V) ⟨k, j'⟩)) := by
      apply Subtype.ext
      exact hterm_apply k (e (v : V))
    rw [heq2] at hmk
    rw [hσ] at hmk
    have hcg := congrArg (ψ k) hmk
    simpa using congrFun hcg j
  -- Clause 4: coordinates past a flag member vanish.
  have hclause4 : ∀ (k : Fin r) (v : V), v ∈ H k.castSucc → ∀ l : Fin r, k ≤ l →
      ∀ j, e v ⟨l, j⟩ = 0 := by
    intro k v hv l hkl j
    have hp : Φ (e v) ∈ H k.castSucc := by rw [hΦe]; exact hv
    refine general k.castSucc (e v) hp l ?_ j
    rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
    exact Fin.le_iff_val_le_val.mp hkl
  -- Clause 1: block upper triangularity.
  have hclause1 : ∀ i, (LinearMap.toMatrix' (e.conj (f i))).BlockTriangular Sigma.fst := by
    intro i rowidx colidx hlt
    obtain ⟨l1, j1⟩ := rowidx
    obtain ⟨l2, j2⟩ := colidx
    simp only at hlt
    rw [LinearMap.toMatrix'_apply]
    set w : (Σ k : Fin r, Fin (n k)) → ℂ := Pi.single (⟨l2, j2⟩ : Σ k : Fin r, Fin (n k)) 1 with hw
    have hΦw_mem : Φ w ∈ H l2.succ := by rw [hΦ_single]; exact hterm_mem l2 w
    have hfΦw_mem : f i (Φ w) ∈ H l2.succ := hf i l2.succ (Φ w) hΦw_mem
    have hp : Φ (e (f i (Φ w))) ∈ H l2.succ := by rw [hΦe]; exact hfΦw_mem
    have hzero := general l2.succ (e (f i (Φ w))) hp l1 (by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      have := Fin.lt_def.mp hlt
      omega) j1
    rw [LinearEquiv.conj_apply_apply, he_symm]
    exact hzero
  -- Clause 2: diagonal blocks are the induced subquotient maps.
  have hclause2 : ∀ i k, Matrix.blockDiag' (LinearMap.toMatrix' (e.conj (f i))) k =
      LinearMap.toMatrix' ((ψ k).conj (Submodule.subquotMap (H k.castSucc) (H k.succ) (f i)
        (hf i k.castSucc) (hf i k.succ))) := by
    intro i k
    funext row col
    rw [Matrix.blockDiag'_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    set w : (Σ k' : Fin r, Fin (n k')) → ℂ := Pi.single (⟨k, col⟩ : Σ k' : Fin r, Fin (n k')) 1
      with hw
    have hΦw_mem : Φ w ∈ H k.succ := by rw [hΦ_single]; exact hterm_mem k w
    have hfΦw_mem : f i (Φ w) ∈ H k.succ := hf i k.succ (Φ w) hΦw_mem
    rw [LinearEquiv.conj_apply_apply, he_symm]
    rw [hclause3 k ⟨f i (Φ w), hfΦw_mem⟩ row]
    rw [LinearEquiv.conj_apply_apply]
    have hΦw_eq : Submodule.Quotient.mk (⟨Φ w, hΦw_mem⟩ : H k.succ) =
        (ψ k).symm (Pi.single col 1) := by
      have h1 : term k w = (σ k ((ψ k).symm (fun j' => w ⟨k, j'⟩)) : V) := hterm_apply k w
      have h2 : Φ w = term k w := hΦ_single k col
      have h3 : (fun j' => w ⟨k, j'⟩) = Pi.single col (1 : ℂ) := by
        funext j'
        simp [hw, Pi.single_apply, Sigma.ext_iff]
      rw [h3] at h1
      have h4 : (⟨Φ w, hΦw_mem⟩ : H k.succ) = σ k ((ψ k).symm (Pi.single col 1)) :=
        Subtype.ext (h2.trans h1)
      rw [h4]
      exact hσ k _
    have hfeq : Submodule.Quotient.mk (⟨f i (Φ w), hfΦw_mem⟩ : H k.succ) =
        Submodule.subquotMap (H k.castSucc) (H k.succ) (f i) (hf i k.castSucc) (hf i k.succ)
          (Submodule.Quotient.mk (⟨Φ w, hΦw_mem⟩ : H k.succ)) := by
      rw [Submodule.subquotMap_mk]
    rw [hfeq, hΦw_eq]
  exact ⟨e, hclause1, hclause2, hclause3, hclause4⟩

end FlagBlockTriangular

section

open scoped Matrix

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The second isomorphism theorem for a step: if `U ≤ Q`, `P ⊔ U = Q` and `U ⊓ P = K`, the
inclusion `U → Q` induces an isomorphism `U / K ≅ Q / P`. -/
noncomputable def subquotEquivOfSupEq {K U P Q : Submodule R M} (hUQ : U ≤ Q) (hsup : P ⊔ U = Q)
    (hinf : U ⊓ P = K) : subquot K U ≃ₗ[R] subquot P Q :=
  let f : U →ₗ[R] subquot P Q := (P.comap Q.subtype).mkQ ∘ₗ Submodule.inclusion hUQ
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨p, hp, u, hu, hpu⟩ := Submodule.mem_sup.1 (hsup.symm ▸ y.2 : (y : M) ∈ P ⊔ U)
    refine ⟨⟨u, hu⟩, (Submodule.Quotient.eq _).2 ?_⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
      Submodule.coe_inclusion, ← hpu, sub_add_cancel_right]
    exact P.neg_mem hp
  have hker : LinearMap.ker f = K.comap U.subtype := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.subtype_apply, Submodule.coe_inclusion, ← hinf]
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)

/-- The isomorphism `U / K ≅ Q / P` of the step lemma (blueprint `lem:asym_uniq_step`, *One step
against another*) for a step `P ⋖ Q` against `P'`, `Q'` with `P ⊔ (Q ⊓ P') < P ⊔ (Q ⊓ Q')`, where
`U = Q ⊓ Q'` and `K = P ⊓ Q'`. -/
noncomputable def subquotInfEquivOfLt {P₁ Q₁ P₂ Q₂ : Submodule R M} (h₁ : P₁ ⋖ Q₁)
    (h : P₁ ⊔ Q₁ ⊓ P₂ < P₁ ⊔ Q₁ ⊓ Q₂) :
    subquot (P₁ ⊓ Q₂) (Q₁ ⊓ Q₂) ≃ₗ[R] subquot P₁ Q₁ :=
  subquotEquivOfSupEq inf_le_left (CoveringMatching.step_sup_eq_of_lt h₁ h).1 <|
    le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
      (le_inf (le_inf (inf_le_left.trans h₁.le) inf_le_right) inf_le_left)

/-- The isomorphism `U / K ≅ Q' / P'` of the step lemma (blueprint `lem:asym_uniq_step`, *One step
against another*) for two steps `P ⋖ Q`, `P' ⋖ Q'` with `P ⊔ (Q ⊓ P') < P ⊔ (Q ⊓ Q')`, where
`U = Q ⊓ Q'` and `K = P ⊓ Q'`. -/
noncomputable def subquotInfEquivOfLt' {P₁ Q₁ P₂ Q₂ : Submodule R M} (h₁ : P₁ ⋖ Q₁)
    (h₂ : P₂ ⋖ Q₂) (h : P₁ ⊔ Q₁ ⊓ P₂ < P₁ ⊔ Q₁ ⊓ Q₂) :
    subquot (P₁ ⊓ Q₂) (Q₁ ⊓ Q₂) ≃ₗ[R] subquot P₂ Q₂ :=
  subquotEquivOfSupEq inf_le_right (CoveringMatching.step_sup_eq_of_lt' h₁ h₂ h).1 <| by
    rw [inf_assoc, inf_eq_right.2 h₂.le]
    exact (CoveringMatching.step_inf_eq_of_lt h₁ h₂ h).symm

/-- **One step against another** (blueprint `lem:asym_uniq_step`, *One step against another*): for
steps `P ⋖ Q` and `P' ⋖ Q'` of invariant subspaces with `P ⊔ (Q ⊓ P') < P ⊔ (Q ⊓ Q')` (the matching
condition), and `U = Q ⊓ Q'`, `K = P ⊓ Q'`, the inclusions induce isomorphisms `U / K ≅ Q / P` and
`U / K ≅ Q' / P'`. Stated for modules over any ring; for the word module of a tensor these are
isomorphisms commuting with the letters. No hypothesis on blocks. -/
theorem exists_subquotEquiv_of_covBy_of_lt {P₁ Q₁ P₂ Q₂ : Submodule R M} (h₁ : P₁ ⋖ Q₁)
    (h₂ : P₂ ⋖ Q₂) (h : P₁ ⊔ Q₁ ⊓ P₂ < P₁ ⊔ Q₁ ⊓ Q₂) :
    (∃ e : subquot (P₁ ⊓ Q₂) (Q₁ ⊓ Q₂) ≃ₗ[R] subquot P₁ Q₁,
      ∀ x : ↥(Q₁ ⊓ Q₂), e (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩) ∧
    (∃ e : subquot (P₁ ⊓ Q₂) (Q₁ ⊓ Q₂) ≃ₗ[R] subquot P₂ Q₂,
      ∀ x : ↥(Q₁ ⊓ Q₂), e (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨x.1, (Submodule.mem_inf.1 x.2).2⟩) :=
  ⟨⟨subquotInfEquivOfLt h₁ h, fun _ => rfl⟩, ⟨subquotInfEquivOfLt' h₁ h₂ h, fun _ => rfl⟩⟩

end Submodule

namespace CoveringMatching.CoveringChain

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Matched steps of two covering chains are isomorphic** (blueprint `prop:asym_uniq_matching`,
*The matching*): for any two chains of submodules with covering steps, not only the flags of two
reductions, the step `k` of the first and the matched step of the second are isomorphic modules. For
invariant flags of a tensor this is the coordinate-free form of "the induced letters are gauge
equivalent". -/
theorem nonempty_subquotEquiv_jumpEquiv {r r' : ℕ} (c : CoveringChain (Submodule R M) r)
    (c' : CoveringChain (Submodule R M) r') (k : Fin r) :
    Nonempty (Submodule.subquot (c.toFun k.castSucc) (c.toFun k.succ) ≃ₗ[R]
      Submodule.subquot (c'.toFun (c.jumpEquiv c' k).castSucc)
        (c'.toFun (c.jumpEquiv c' k).succ)) :=
  ⟨(Submodule.subquotInfEquivOfLt (c.covBy k) (c.jump_spec c' k)).symm.trans
    (Submodule.subquotInfEquivOfLt' (c.covBy k) (c'.covBy _) (c.jump_spec c' k))⟩

end CoveringMatching.CoveringChain

end

end Subquotient

section TraceInvariantSubmodule

/-!
## Trace additivity over an invariant submodule

This file proves that the trace of an endomorphism of a finite-dimensional vector space splits,
over any submodule invariant under the endomorphism, as the sum of the trace of its restriction
to the submodule and the trace of the endomorphism induced on the quotient.

Moved from TNLean, `TNLean/Algebra/TraceInvariantSubmodule.lean` at commit `49b78ed821`
(Apache-2.0).

### Main results

* `LinearMap.trace_eq_trace_restrict_add_trace_quotient`: for `p` a submodule of a
  finite-dimensional `K`-vector space `V` and `f : V →ₗ[K] V` with `f x ∈ p` whenever
  `x ∈ p`,
  `trace K V f = trace K p (f.restrict hf) + trace K (V ⧸ p) (p.mapQ p f hf')`.
-/

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The trace of an endomorphism `f` of a finite-dimensional vector space splits, over any
`f`-invariant submodule `p`, as the trace of the restriction of `f` to `p` plus the trace of the
endomorphism of `V ⧸ p` induced by `f`. -/
theorem trace_eq_trace_restrict_add_trace_quotient (p : Submodule K V) (f : V →ₗ[K] V)
    (hf : ∀ x ∈ p, f x ∈ p) :
    trace K V f =
      trace K p (f.restrict hf) + trace K (V ⧸ p) (p.mapQ p f fun x hx => hf x hx) := by
  classical
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  set P : V →ₗ[K] V := p.projection q hpq with hPdef
  have hPmem : ∀ x, P x ∈ p := fun x => Submodule.projection_apply_mem hpq x
  have hPfix : ∀ x ∈ p, P x = x := fun x hx => Submodule.projection_apply_of_mem_left hpq hx
  -- `f ∘ P` has range in `p`, and its restriction to `p` agrees with `f`'s restriction.
  have hcompmem : ∀ x, (f.comp P) x ∈ p := fun x => hf (P x) (hPmem x)
  have hrestr_eq : (f.comp P).restrict (fun x hx => hcompmem x) = f.restrict hf := by
    ext ⟨x, hx⟩
    simp [LinearMap.restrict_apply, hPfix x hx]
  have hstep1 : trace K V (f.comp P) = trace K p (f.restrict hf) := by
    rw [← LinearMap.trace_restrict_eq_of_forall_mem p (f.comp P) hcompmem, hrestr_eq]
  -- A section `σ : V ⧸ p → V` of the quotient map along the complement `q`.
  set σ : V ⧸ p →ₗ[K] V :=
    q.subtype.comp (p.quotientEquivOfIsCompl q hpq).toLinearMap with hσdef
  have hmkQσ : p.mkQ.comp σ = LinearMap.id := by
    ext x
    simp [σ, Submodule.Quotient.eq, sub_mem_comm_iff, Submodule.sub_projection_mem]
  have hσmkQ : σ.comp p.mkQ = LinearMap.id - P := by
    have h1 : (p.quotientEquivOfIsCompl q hpq).toLinearMap.comp p.mkQ
        = q.projectionOnto p hpq.symm := by
      rw [Submodule.toLinearMap_quotientEquivOfIsCompl, Submodule.liftQ_mkQ]
    calc σ.comp p.mkQ
        = q.subtype.comp ((p.quotientEquivOfIsCompl q hpq).toLinearMap.comp p.mkQ) := by
          rw [hσdef, LinearMap.comp_assoc]
      _ = q.subtype.comp (q.projectionOnto p hpq.symm) := by rw [h1]
      _ = q.projection p hpq.symm := rfl
      _ = LinearMap.id - P := Submodule.projection_eq_id_sub_projection hpq
  -- `f ∘ (1 - P)` and `mapQ f` are related by the cyclicity of the trace along `σ` and `mkQ`.
  have hstep2 : trace K V (f.comp (LinearMap.id - P)) =
      trace K (V ⧸ p) (p.mapQ p f fun x hx => hf x hx) := by
    have hcomp : f.comp (LinearMap.id - P) = f.comp σ ∘ₗ p.mkQ := by
      rw [← hσmkQ]
      exact (LinearMap.comp_assoc p.mkQ σ f).symm
    have hcyc : trace K V (f.comp σ ∘ₗ p.mkQ) =
        trace K (V ⧸ p) (p.mkQ ∘ₗ f.comp σ) := trace_comp_comm' p.mkQ (f.comp σ)
    have hmapq : p.mkQ.comp f = (p.mapQ p f fun x hx => hf x hx).comp p.mkQ := by
      ext x
      simp
    rw [hcomp, hcyc, ← LinearMap.comp_assoc, hmapq, LinearMap.comp_assoc, hmkQσ,
      LinearMap.comp_id]
  have hid : P + (LinearMap.id - P) = LinearMap.id := by abel
  calc trace K V f = trace K V (f.comp LinearMap.id) := by rw [LinearMap.comp_id]
    _ = trace K V (f.comp (P + (LinearMap.id - P))) := by rw [hid]
    _ = trace K V (f.comp P) + trace K V (f.comp (LinearMap.id - P)) := by
        rw [LinearMap.comp_add, map_add]
    _ = trace K p (f.restrict hf) + trace K (V ⧸ p) (p.mapQ p f fun x hx => hf x hx) := by
        rw [hstep1, hstep2]

end LinearMap

end TraceInvariantSubmodule
