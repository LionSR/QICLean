/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKroneckerProducts
public import QICLean.Representation.Matrix.MulVec
import QICLean.Algebra.Kronecker.PiKroneckerRange

/-!
# Invariants of a Kronecker product of matrix representations

Let `R_v : G →* M_{X_v}(ℂ)` be a finite family of matrix representations of a group `G`. The
product group `Π_v G` acts on the functions on `Π_v X_v` by the Kronecker product
`k ↦ ⊗_v R_v(k_v)` (`Matrix.piKroneckerHom`), each factor acting on its own variable. For any
group `G`, finite or not, the invariant vectors of this action are spanned by the product vectors
`b ↦ Π_v ι_v(b_v)` of invariant vectors `ι_v` of the factors, and their dimension is the product
of the dimensions of the invariants of the factors. In tensor language: the invariants of a
tensor product of representations of a product group acting factorwise are the tensor product of
the invariants.

The proof is algebraic and uses no averaging, so it applies to compact groups as well as to
finite groups. Acting by `R_a(g)` at the factor `a` alone, an invariant vector `C` has every
slice `z ↦ C(x with x_a replaced by z)` invariant under `R_a` (`Matrix.slice_mem_invariants`).
Hence any matrix `P_a` that fixes the invariants of `R_a` and has its columns among them fixes
every slice of `C`, so `⊗_v P_v` fixes `C` (`Matrix.piKronecker_mulVec_eq_self_of_slice`), and
expanding `C = (⊗_v P_v) C` in the columns of `⊗_v P_v` writes `C` as a combination of products
of invariant vectors. The dimension follows from the linear independence of products of linearly
independent families (`linearIndependent_fun_prod`).

Adapted from LGTLean, `LGTLean/Rep/PiKroneckerRepresentation.lean` at commit `6286afc`, ported
from Lean v4.36 to v4.37; `piKroneckerHom` is now `piKroneckerMonoidHom` composed with the
factorwise action, and the contragredient and the character formula moved to
`QICLean/Representation/Matrix/MulVec.lean`.

## Main definitions

* `Matrix.piKroneckerHom` — `k ↦ ⊗_v R_v(k_v)`, a representation of `Π_v G`.

## Main results

* `Matrix.prod_mem_invariants_piKroneckerHom` — a product of invariant vectors is invariant.
* `Matrix.slice_mem_invariants` — the slices of an invariant vector are invariant.
* `Matrix.invariants_piKroneckerHom_eq_span` — the invariants are spanned by such products, for
  any group.
* `linearIndependent_fun_prod` — products of linearly independent families are linearly
  independent.
* `Matrix.finrank_invariants_piKroneckerHom` — the dimension of the invariants is the product of
  the dimensions of the invariants of the factors, for any group.
-/

@[expose] public section

open scoped Matrix Kronecker

noncomputable section

namespace Matrix

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **The Kronecker product of a family of matrix representations**, a representation of the
product group: `k ↦ ⊗_v R_v(k_v)`, with entries `Π_v R_v(k_v)_{x_v y_v}`. -/
def piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    (V → G) →* Matrix (∀ v, X v) (∀ v, X v) ℂ :=
  piKroneckerMonoidHom.comp (MonoidHom.pi fun v ↦ (R v).comp (Pi.evalMonoidHom (fun _ ↦ G) v))

@[simp]
theorem piKroneckerHom_apply (R : ∀ v, G →* Matrix (X v) (X v) ℂ) (k : V → G) :
    piKroneckerHom R k = piKronecker fun v ↦ R v (k v) :=
  rfl

/-- **A product of invariant vectors is invariant** under the Kronecker product of the
representations. -/
theorem prod_mem_invariants_piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ)
    {T : ∀ v, X v → ℂ} (hT : ∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) :
    (fun b ↦ ∏ v, T v (b v)) ∈ (mulVecRepresentation (piKroneckerHom R)).invariants := by
  intro k
  rw [mulVecRepresentation_apply, piKroneckerHom_apply, piKronecker_mulVec_prod]
  funext b
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← mulVecRepresentation_apply, hT v (k v)]

/-- The product action of the element equal to `g` at the vertex `a` and to `1` elsewhere is the
Kronecker product of `R_a(g)` at the factor `a` with the identity at the others. -/
theorem piKroneckerHom_mulSingle (R : ∀ v, G →* Matrix (X v) (X v) ℂ) (a : V) (g : G) :
    piKroneckerHom R (Pi.mulSingle a g) =
      piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) a (R a g)) := by
  rw [piKroneckerHom_apply]
  congr 1
  funext v
  by_cases hv : v = a
  · subst hv
    simp
  · simp [hv]

/-- **The slices of an invariant vector are invariant**: for every `x`, the function
`z ↦ C(x with x_a replaced by z)` is invariant under `R_a`. -/
theorem slice_mem_invariants {R : ∀ v, G →* Matrix (X v) (X v) ℂ} {C : (∀ v, X v) → ℂ}
    (hC : C ∈ (mulVecRepresentation (piKroneckerHom R)).invariants) (a : V) (x : ∀ v, X v) :
    (fun z ↦ C (Function.update x a z)) ∈ (mulVecRepresentation (R a)).invariants := by
  intro g
  funext z
  rw [mulVecRepresentation_apply]
  have h := congrFun (hC (Pi.mulSingle a g)) (Function.update x a z)
  rw [mulVecRepresentation_apply, piKroneckerHom_mulSingle,
    piKronecker_update_one_mulVec_apply] at h
  simpa only [Function.update_idem, Function.update_self, mulVec, dotProduct] using h

/-- A matrix projecting onto a subspace: its columns lie in `W` and it fixes `W`. -/
theorem exists_mulVec_mem_and_mulVec_eq_self {n : Type*} [Fintype n] (W : Submodule ℂ (n → ℂ)) :
    ∃ P : Matrix n n ℂ, (∀ u, P *ᵥ u ∈ W) ∧ ∀ w ∈ W, P *ᵥ w = w := by
  classical
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ g), fun u ↦ ?_, fun w hw ↦ ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact (g u).property
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, hw⟩)

/-- **The invariants of a Kronecker product of representations of a product group are spanned by
the products of invariant vectors**, for any group. Each slice of an invariant vector in the
variable `a` is invariant under `R_a` (`Matrix.slice_mem_invariants`), so applying in the
variable `a` a projection `P_a` onto the invariants of `R_a` fixes it; hence the Kronecker
product of the projections fixes it, and expanding it in the columns of `⊗_v P_v` writes it as a
combination of products of invariant vectors. No averaging is needed. -/
theorem invariants_piKroneckerHom_eq_span (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    (mulVecRepresentation (piKroneckerHom R)).invariants =
      Submodule.span ℂ {C | ∃ T : ∀ v, X v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) ∧ C = fun b ↦ ∏ v, T v (b v)} := by
  refine le_antisymm (fun C hC ↦ ?_) (Submodule.span_le.mpr ?_)
  · choose P hPmem hPfix using fun v ↦
      exists_mulVec_mem_and_mulVec_eq_self (mulVecRepresentation (R v)).invariants
    have hfix : piKronecker P *ᵥ C = C :=
      piKronecker_mulVec_eq_self_of_slice P C fun v τ ↦
        hPfix v _ (slice_mem_invariants hC v τ)
    have hC' : C = ∑ b, C b • fun x ↦ ∏ v, P v (x v) (b v) := by
      conv_lhs => rw [← hfix]
      funext x
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hC']
    refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun v y ↦ P v y (b v), fun v ↦ ?_, rfl⟩
    have h := hPmem v (Pi.single (b v) 1)
    rwa [mulVec_single_one] at h
  · rintro C ⟨T, hT, rfl⟩
    exact prod_mem_invariants_piKroneckerHom R hT

end Matrix

section LinearIndependent

variable {V : Type*} [Fintype V]

/-- **Products of linearly independent families are linearly independent**: if every `b_v` is a
linearly independent family of functions on `X_v`, the functions `x ↦ Π_v b_v(σ_v)(x_v)`, one for
every choice `σ`, are linearly independent. -/
theorem linearIndependent_fun_prod {Y : V → Type*} [∀ v, Finite (Y v)] {κ : V → Type*}
    {b : ∀ v, κ v → Y v → ℂ} (hb : ∀ v, LinearIndependent ℂ (b v)) :
    LinearIndependent ℂ fun σ : (∀ v, κ v) ↦ fun x : ∀ v, Y v ↦ ∏ v, b v (σ v) (x v) := by
  classical
  have : ∀ v, Fintype (Y v) := fun v ↦ Fintype.ofFinite _
  -- functionals dual to every family
  have hdual : ∀ v, ∃ φ : κ v → (Y v → ℂ) →ₗ[ℂ] ℂ,
      ∀ i i', φ i (b v i') = if i = i' then 1 else 0 := by
    intro v
    obtain ⟨g, hg⟩ := (Submodule.span ℂ (Set.range (b v))).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    refine ⟨fun i ↦ Finsupp.lapply i ∘ₗ (hb v).repr ∘ₗ g, fun i i' ↦ ?_⟩
    have hg' : g (b v i') = ⟨b v i', Submodule.subset_span ⟨i', rfl⟩⟩ :=
      LinearMap.congr_fun hg ⟨b v i', Submodule.subset_span ⟨i', rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg', (hb v).repr_eq_single i' _ rfl,
      Finsupp.lapply_apply, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  choose φ hφ using hdual
  -- the dual vector of a choice `σ`
  set w : (∀ v, κ v) → (∀ v, Y v) → ℂ :=
    fun σ x ↦ ∏ v, φ v (σ v) fun y ↦ if x v = y then 1 else 0
  have hw : ∀ σ τ, (fun x ↦ ∏ v, b v (τ v) (x v)) ⬝ᵥ w σ = if σ = τ then 1 else 0 := by
    intro σ τ
    simp only [dotProduct, w, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun v y ↦ b v (τ v) y * φ v (σ v) fun y' ↦ if y = y' then 1 else 0]
    have h : ∀ v, ∑ y, b v (τ v) y * φ v (σ v) (fun y' ↦ if y = y' then 1 else 0) =
        if σ v = τ v then 1 else 0 := by
      intro v
      rw [← hφ v (σ v) (τ v), LinearMap.pi_apply_eq_sum_univ (φ v (σ v)) (b v (τ v))]
      rfl
    simp only [h, Fintype.prod_boole, ← funext_iff]
  rw [linearIndependent_iff']
  intro s c hs σ hσ
  have h := congrArg (· ⬝ᵥ w σ) hs
  simpa [sum_dotProduct, smul_dotProduct, hw, hσ] using h

end LinearIndependent

namespace Matrix

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **The dimension of the invariants of a Kronecker product of representations of a product
group is the product of the dimensions of the invariants of the factors**, for any group: the
products of basis vectors of the invariants of the factors are linearly independent
(`linearIndependent_fun_prod`) and span the invariants
(`Matrix.invariants_piKroneckerHom_eq_span`). -/
theorem finrank_invariants_piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    Module.finrank ℂ (mulVecRepresentation (piKroneckerHom R)).invariants =
      ∏ v, Module.finrank ℂ (mulVecRepresentation (R v)).invariants := by
  obtain ⟨b⟩ : Nonempty (∀ v, Module.Basis (Fin (Module.finrank ℂ
      (mulVecRepresentation (R v)).invariants)) ℂ (mulVecRepresentation (R v)).invariants) :=
    ⟨fun v ↦ Module.finBasis ℂ _⟩
  have hb : ∀ v, LinearIndependent ℂ fun i ↦ (b v i : X v → ℂ) := fun v ↦
    (b v).linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hli := linearIndependent_fun_prod hb
  have hspan : (mulVecRepresentation (piKroneckerHom R)).invariants =
      Submodule.span ℂ (Set.range fun (σ : ∀ v, Fin _) (x : ∀ v, X v) ↦
        ∏ v, (b v (σ v) : X v → ℂ) (x v)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [invariants_piKroneckerHom_eq_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨T, hT, rfl⟩
      have hT' : ∀ v y, T v y = ∑ i, (b v).repr ⟨T v, hT v⟩ i * (b v i : X v → ℂ) y := by
        intro v y
        have h := congrFun (congrArg Subtype.val ((b v).sum_repr ⟨T v, hT v⟩)) y
        rw [Submodule.coe_sum] at h
        simp only [Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
        exact h.symm
      have hexp : (fun x : ∀ v, X v ↦ ∏ v, T v (x v)) = ∑ σ : ∀ v, Fin _,
          (∏ v, (b v).repr ⟨T v, hT v⟩ (σ v)) •
            fun x : ∀ v, X v ↦ ∏ v, (b v (σ v) : X v → ℂ) (x v) := by
        funext x
        simp only [hT', Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.prod_mul_distrib]
      rw [hexp]
      exact Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
    · rintro _ ⟨σ, rfl⟩
      exact prod_mem_invariants_piKroneckerHom R fun v ↦ (b v (σ v)).property
  rw [hspan, finrank_span_eq_card hli, Fintype.card_pi]
  simp

end Matrix
