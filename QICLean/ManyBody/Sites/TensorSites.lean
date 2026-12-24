/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.LocalNet
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Operators on a tensor product of site spaces

For a family of modules `M s`, one for every site, the state space of the system is the tensor
product `⨂ s, M s`. An operator `K` on the space of one site acts on the system as `K` at that
site and the identity elsewhere. These embeddings are homomorphisms of algebras, operators at
different sites commute, and the system is a system of commuting site algebras inside the
algebra of all operators on the tensor product.

The site spaces are arbitrary modules. For finitely many sites with finite bases, the matrix of
the embedded operator in the product basis is the matrix at one site `ManyBody.placeAt`
(`ManyBody.toMatrix_siteEnd`); for finitely supported functions on an infinite basis it is the
algebra in which a gauge theory with a compact gauge group is treated in the flux or
representation basis. On product states the embedded operators act on one factor
(`ManyBody.siteEnd_tprod`), which is how identities between operators are checked on basis states.

## Main definitions

* `ManyBody.siteEnd`: an operator of one site as an operator of the system.
* `ManyBody.tensorSiteAlgebras`: the system of commuting site algebras of a tensor product.
* `ManyBody.basisVec`: product basis states of a system whose site spaces have bases.

## Main results

* `ManyBody.siteEnd_tprod`: the action on product states.
* `ManyBody.commute_siteEnd`: operators at different sites commute.
* `ManyBody.conjAlgEquiv_reindex_siteEnd`: relabelling identical sites moves the operators of
  a site to the relabelled site.
* `ManyBody.siteEnd_basisVec`: the action on product basis states.
* `ManyBody.toMatrix_siteEnd`: for finite bases, the matrix of an operator of one site is
  `ManyBody.placeAt`.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/TensorSites.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: a shorter proof that operators at different
sites commute, and the comparison with `ManyBody.placeAt`.
-/

@[expose] public section

open scoped TensorProduct

namespace ManyBody

variable {𝕜 S : Type*} [CommSemiring 𝕜] [DecidableEq S] {M : S → Type*}
  [∀ s, AddCommMonoid (M s)] [∀ s, Module 𝕜 (M s)]

/-- The operator `K` of the site `s` as an operator of the system: `K` at the site `s` and the
identity at every other site. -/
def siteEnd (s : S) : Module.End 𝕜 (M s) →ₐ[𝕜] Module.End 𝕜 (⨂[𝕜] i, M i) :=
  AlgHom.ofLinearMap
    { toFun := fun K ↦ PiTensorProduct.map (Pi.mulSingle s K)
      map_add' := fun K K' ↦
        PiTensorProduct.map_update_add (fun i ↦ (1 : Module.End 𝕜 (M i))) s K K'
      map_smul' := fun c K ↦
        PiTensorProduct.map_update_smul (fun i ↦ (1 : Module.End 𝕜 (M i))) s c K }
    (by
      change PiTensorProduct.map (Pi.mulSingle s (1 : Module.End 𝕜 (M s))) = 1
      rw [Pi.mulSingle_one]
      exact PiTensorProduct.map_one)
    (fun K K' ↦ by
      change PiTensorProduct.map (Pi.mulSingle s (K * K')) =
        PiTensorProduct.map (Pi.mulSingle s K) * PiTensorProduct.map (Pi.mulSingle s K')
      rw [Pi.mulSingle_mul]
      exact PiTensorProduct.map_mul _ _)

theorem siteEnd_apply (s : S) (K : Module.End 𝕜 (M s)) :
    siteEnd s K = PiTensorProduct.map (Pi.mulSingle s K) :=
  rfl

/-- On a product state, an operator of the site `s` acts on the factor of `s`. -/
@[simp]
theorem siteEnd_tprod (s : S) (K : Module.End 𝕜 (M s)) (v : ∀ i, M i) :
    siteEnd s K (PiTensorProduct.tprod 𝕜 v) =
      PiTensorProduct.tprod 𝕜 (Function.update v s (K (v s))) := by
  rw [siteEnd_apply, PiTensorProduct.map_tprod]
  congr 1
  funext i
  by_cases h : i = s
  · subst h
    simp
  · simp [h]

/-- Operators at different sites commute. -/
theorem commute_siteEnd {s t : S} (h : s ≠ t) (K : Module.End 𝕜 (M s))
    (K' : Module.End 𝕜 (M t)) : Commute (siteEnd s K) (siteEnd t K') :=
  (Pi.mulSingle_commute (f := fun i ↦ Module.End 𝕜 (M i)) h K K').map
    PiTensorProduct.mapMonoidHom

/-- **Relabelling identical sites**: conjugation by the reindexing of the tensor factors along
`σ`, which moves the factor of the site `s` to the site `σ s`, moves an operator of the site `s`
to the same operator of the site `σ s`. -/
theorem conjAlgEquiv_reindex_siteEnd {S' : Type*} [DecidableEq S'] {N : Type*} [AddCommMonoid N]
    [Module 𝕜 N] (σ : S ≃ S') (s : S) (K : Module.End 𝕜 N) :
    (PiTensorProduct.reindex 𝕜 (fun _ : S ↦ N) σ).conjAlgEquiv 𝕜 (siteEnd s K) =
      siteEnd (σ s) K := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_symm,
    PiTensorProduct.reindex_tprod, siteEnd_tprod]
  congr 1
  funext j
  by_cases h : j = σ s
  · subst h
    simp
  · rw [Function.update_of_ne (by rwa [Ne, Equiv.symm_apply_eq]), Function.update_of_ne h]
    simp

variable (𝕜 M) in
/-- The system of commuting site algebras of a tensor product of site spaces: the operators at
the site `s` are the operators acting on the factor of `s`. -/
def tensorSiteAlgebras : SiteAlgebras 𝕜 S (Module.End 𝕜 (⨂[𝕜] i, M i)) where
  site s := (siteEnd (𝕜 := 𝕜) (M := M) s).range
  commute := by
    rintro s t h _ ⟨K, rfl⟩ _ ⟨K', rfl⟩
    exact commute_siteEnd h K K'

section Basis

variable {X : S → Type*}

variable (𝕜) in
/-- The product basis state of a configuration `σ`, in a system whose site spaces are the
finitely supported functions on basis types `X s`. -/
noncomputable def basisVec (σ : ∀ s, X s) : ⨂[𝕜] s, (X s →₀ 𝕜) :=
  PiTensorProduct.tprod 𝕜 fun s ↦ Finsupp.single (σ s) 1

/-- An operator of the site `s` that sends the basis state `|σ s⟩` to `c |x⟩` sends the product
basis state of `σ` to `c` times the product basis state of `σ` with `x` at the site `s`. -/
theorem siteEnd_basisVec (s : S) (K : Module.End 𝕜 (X s →₀ 𝕜)) (σ : ∀ s, X s) (x : X s)
    (c : 𝕜) (hK : K (Finsupp.single (σ s) 1) = Finsupp.single x c) :
    siteEnd s K (basisVec 𝕜 σ) = c • basisVec 𝕜 (Function.update σ s x) := by
  have h1 : (Finsupp.single x c : X s →₀ 𝕜) = c • Finsupp.single x 1 := by simp
  rw [basisVec, siteEnd_tprod, hK, h1, MultilinearMap.map_update_smul, basisVec]
  congr 2
  funext i
  by_cases h : i = s
  · subst h
    simp
  · simp [h]

/-- The product basis states form a basis of the tensor product, for finitely many sites. -/
noncomputable def basisVecBasis (𝕜 : Type*) [CommSemiring 𝕜] [Finite S] (X : S → Type*) :
    Module.Basis (∀ s, X s) 𝕜 (⨂[𝕜] s, (X s →₀ 𝕜)) :=
  Basis.piTensorProduct fun _ ↦ Finsupp.basisSingleOne

omit [DecidableEq S] in
theorem basisVecBasis_apply [Finite S] (σ : ∀ s, X s) :
    basisVecBasis 𝕜 X σ = basisVec 𝕜 σ := by
  rw [basisVecBasis, Basis.piTensorProduct_apply]
  simp [basisVec]

omit [DecidableEq S] in
/-- Product basis states of distinct configurations are linearly independent. -/
theorem linearIndependent_basisVec [Finite S] :
    LinearIndependent 𝕜 (fun σ : ∀ s, X s ↦ basisVec 𝕜 σ) := by
  have h : (fun σ : ∀ s, X s ↦ basisVec 𝕜 σ) = basisVecBasis 𝕜 X :=
    funext fun σ ↦ (basisVecBasis_apply σ).symm
  rw [h]
  exact (basisVecBasis 𝕜 X).linearIndependent

end Basis

/-- **A finite system of sites with finite bases**: in the product basis of bases `b s` of the site
spaces, the operator `K` of the site `s` has the matrix `ManyBody.placeAt s` of the matrix of `K`
in the basis `b s`. -/
theorem toMatrix_siteEnd [Fintype S] {M : S → Type*} [∀ s, AddCommMonoid (M s)]
    [∀ s, Module ℂ (M s)] {X : S → Type*} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (b : ∀ s, Module.Basis (X s) ℂ (M s)) (s : S) (K : Module.End ℂ (M s)) :
    LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct b) (siteEnd s K) =
      placeAt s (LinearMap.toMatrix (b s) (b s) K) := by
  ext σ τ
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, siteEnd_tprod,
    Basis.piTensorProduct_repr_tprod_apply, placeAt_eq_piKronecker, Matrix.piKronecker_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases h : t = s
  · subst h
    simp [LinearMap.toMatrix_apply]
  · simp [h, Matrix.one_apply, Finsupp.single_apply, eq_comm]

end ManyBody
