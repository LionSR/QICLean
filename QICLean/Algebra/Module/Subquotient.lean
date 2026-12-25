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
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import QICLean.Algebra.Module.CoveringMatching
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.PID
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.SimpleModule.Rank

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
      Submodule.Quotient.mk ⟨f x, hB x x.property⟩ := rfl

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
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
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

/-- If the coordinates `g k` extend the coordinates `ψ k` of the subquotients, then a vector whose
coordinates past `p` all vanish lies in the flag member `H p`. -/
private lemma mem_flag_of_coord_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    {H : Fin (r + 1) → Submodule ℂ V} (htop : H (Fin.last r) = ⊤) {n : Fin r → ℕ}
    (ψ : ∀ k, Submodule.subquot (H k.castSucc) (H k.succ) ≃ₗ[ℂ] (Fin (n k) → ℂ))
    {g : ∀ k, V →ₗ[ℂ] (Fin (n k) → ℂ)}
    (hg : ∀ k (v : H k.succ), g k v = ψ k (Submodule.Quotient.mk v)) (v : V) (p : Fin (r + 1)) :
    (∀ m : Fin r, p ≤ m.castSucc → g m v = 0) → v ∈ H p := by
  induction p using Fin.reverseInduction with
  | last => exact fun _ ↦ htop ▸ Submodule.mem_top
  | cast k ih =>
    intro h
    have hk : v ∈ H k.succ := ih fun m hm ↦ h m (Fin.castSucc_lt_succ.le.trans hm)
    have h0 := (hg k ⟨v, hk⟩).symm.trans (h k le_rfl)
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h0
    exact h0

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
  -- Extend the coordinates of the subquotient `H k.succ / H k.castSucc` from `H k.succ` to `V`.
  choose g hg using fun k ↦ LinearMap.exists_extend
    ((ψ k).toLinearMap ∘ₗ ((H k.castSucc).comap (H k.succ).subtype).mkQ)
  have hg (k : Fin r) (v : H k.succ) : g k v = ψ k (Submodule.Quotient.mk v) :=
    LinearMap.congr_fun (hg k) v
  let E : V →ₗ[ℂ] ((Σ k : Fin r, Fin (n k)) → ℂ) := LinearMap.pi fun p ↦ LinearMap.proj p.2 ∘ₗ g p.1
  have hE (v : V) (k : Fin r) : (fun j ↦ E v ⟨k, j⟩) = g k v := rfl
  have hinj : Function.Injective E := LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr
    fun v hv ↦ (Submodule.mem_bot ℂ).mp <| h0 ▸ mem_flag_of_coord_eq_zero htop ψ hg v 0
      fun m _ ↦ by rw [← hE, LinearMap.mem_ker.mp hv]; rfl
  have hdim : Module.finrank ℂ V = Module.finrank ℂ ((Σ k : Fin r, Fin (n k)) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using finrank_eq_sum_of_flag H h0 htop hmono n ψ
  let e : V ≃ₗ[ℂ] ((Σ k : Fin r, Fin (n k)) → ℂ) := LinearEquiv.ofInjectiveOfFinrankEq E hinj hdim
  have he (v : V) (k : Fin r) (j : Fin (n k)) : e v ⟨k, j⟩ = g k v j := rfl
  have hpast (k : Fin r) (v : V) (hv : v ∈ H k.castSucc) (l : Fin r) (hkl : k ≤ l)
      (j : Fin (n l)) : e v ⟨l, j⟩ = 0 := by
    have hvl : v ∈ H l.castSucc := hmono (Fin.castSucc_le_castSucc_iff.mpr hkl) hv
    have h0 : (Submodule.Quotient.mk ⟨v, hmono l.castSucc_le_succ hvl⟩ :
        Submodule.subquot (H l.castSucc) (H l.succ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hvl
    rw [he, hg l ⟨v, hmono l.castSucc_le_succ hvl⟩, h0, map_zero, Pi.zero_apply]
  -- The basis vector with index `(k, j)` lies in `H k.succ`.
  have hbasis (k : Fin r) (j : Fin (n k)) : e.symm (Pi.single ⟨k, j⟩ 1) ∈ H k.succ := by
    refine mem_flag_of_coord_eq_zero htop ψ hg _ _ fun m hm ↦ funext fun j' ↦ ?_
    rw [← he, e.apply_symm_apply, Pi.single_eq_of_ne]
    · rfl
    · rintro h
      exact (Fin.succ_le_castSucc_iff.mp hm).ne' (congrArg Sigma.fst h)
  refine ⟨e, fun i ⟨l, j⟩ ⟨k, j'⟩ hkl ↦ ?_, fun i k ↦ ?_, fun k v j ↦ ?_, hpast⟩
  · rw [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply]
    exact hpast l _ (hmono (Fin.succ_le_castSucc_iff.mpr hkl) (hf i _ _ (hbasis k j'))) l le_rfl j
  · ext j j'
    rw [Matrix.blockDiag'_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
      LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, he,
      hg k ⟨_, hf i _ _ (hbasis k j')⟩,
      ← Submodule.subquotMap_mk _ _ _ (hf i k.castSucc) (hf i k.succ)
        (⟨_, hbasis k j'⟩ : H k.succ)]
    have hmk : (Submodule.Quotient.mk ⟨_, hbasis k j'⟩ :
        Submodule.subquot (H k.castSucc) (H k.succ)) = (ψ k).symm (Pi.single j' 1) := by
      rw [LinearEquiv.eq_symm_apply, ← hg]
      ext l
      rw [← he, e.apply_symm_apply]
      simp [Pi.single_apply, Sigma.ext_iff]
    rw [hmk]
  · rw [he, hg]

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
    obtain ⟨p, hp, u, hu, hpu⟩ := Submodule.mem_sup.1 (hsup.symm ▸ y.property : (y : M) ∈ P ⊔ U)
    refine ⟨⟨u, hu⟩, (Submodule.Quotient.eq _).2 ?_⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
      Submodule.coe_inclusion, ← hpu, sub_add_cancel_right]
    exact P.neg_mem hp
  have hker : LinearMap.ker f = K.comap U.subtype := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.subtype_apply, Submodule.coe_inclusion, ← hinf]
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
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
        Submodule.Quotient.mk ⟨x.val, (Submodule.mem_inf.1 x.property).1⟩) ∧
    (∃ e : subquot (P₁ ⊓ Q₂) (Q₁ ⊓ Q₂) ≃ₗ[R] subquot P₂ Q₂,
      ∀ x : ↥(Q₁ ⊓ Q₂), e (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨x.val, (Submodule.mem_inf.1 x.property).2⟩) :=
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
