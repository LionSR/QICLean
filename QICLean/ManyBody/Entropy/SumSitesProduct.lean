/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.EntropyDecomposition
public import QICLean.ManyBody.Entropy.RegionEntropy
public import QICLean.ManyBody.Sites.ReplicaSwap

/-!
# Regional entropies of a product over two systems of sites

Let `f` be a vector on the sites `A` and `g` a vector on the sites `B`. Their product `f ⊗ g`
lives on the sites `A ⊕ B`, and the reduction of `f ⊗ g` to a region `R ⊔ T`, with `R ⊆ A` and
`T ⊆ B`, is the Kronecker product of the reductions of `f` to `R` and of `g` to `T`. For unit
vectors the entropy of `R ⊔ T` is therefore `S_f(R) + S_g(T)`. Consequently the mutual
information of two regions of `A` does not change when the sites `B` are adjoined in a product
state, and a region of `B` has no mutual information with a region of `A`.

The local alphabets form one family on `A ⊕ B`; identical sites are the constant family.

Moved from TNLean, `TNLean/Lattice/SiteRelabelEntropy.lean` at commit `e41c3b63` (its second
half), restated for an arbitrary family of local alphabets. Relabelling the sites along a
bijection is `ManyBody.relabelVector`, with `ManyBody.regionEntropy_relabel`.

## Main definitions

* `ManyBody.sumSitesProduct` — the product vector `f ⊗ g` on the sites `A ⊕ B`.
* `ManyBody.disjSumEquiv` — configurations of `R ⊔ T` as pairs of configurations.

## Main results

* `ManyBody.norm_sumSitesProduct` — the norm of a product vector.
* `ManyBody.regionState_sumSitesProduct` — the reduction to `R ⊔ T` is a Kronecker
  product.
* `ManyBody.regionEntropy_sumSitesProduct` — `S_{f ⊗ g}(R ⊔ T) = S_f(R) + S_g(T)`.
* `ManyBody.regionMutualInformation_sumSitesProduct_inl`,
  `ManyBody.regionMutualInformation_sumSitesProduct_inr_inl` — mutual information after
  adjoining sites in a product state.
* `ManyBody.doubledVector_comp_sumArrowEquivProdArrow`,
  `ManyBody.regionMutualInformation_replicaSwap_eq_zero` — cores of the exchanged doubled vector
  are uncorrelated (`02-information.tex`, lines 355–365 and 597–616).

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  proof of Proposition 10.2 (`prop:amplification`), `09-amplification.tex`, lines 342–347
  and 547–553.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ManyBody

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {X : A ⊕ B → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- Configurations of the sites `S` of `A ⊕ B` whose left sites are `R` and right sites are
`T`, as pairs of configurations. -/
def sumConfigurationEquiv (S : A ⊕ B → Prop) (R : A → Prop) (T : B → Prop)
    (hR : ∀ a, S (.inl a) ↔ R a) (hT : ∀ b, S (.inr b) ↔ T b) :
    ((v : {v // S v}) → X v) ≃
      ((a : {a // R a}) → X (.inl a)) × ((b : {b // T b}) → X (.inr b)) where
  toFun c :=
    (fun a ↦ c ⟨.inl a, (hR a).mpr a.property⟩,
     fun b ↦ c ⟨.inr b, (hT b).mpr b.property⟩)
  invFun p x := match x with
    | ⟨.inl a, h⟩ => p.1 ⟨a, (hR a).mp h⟩
    | ⟨.inr b, h⟩ => p.2 ⟨b, (hT b).mp h⟩
  left_inv c := by
    funext ⟨x, h⟩
    cases x <;> rfl
  right_inv _ := rfl

/-- Configurations of a region `R ⊔ T` of `A ⊕ B` as pairs of configurations of `R` and
of `T`. -/
def disjSumEquiv (R : Finset A) (T : Finset B) :
    RegionConfig X (R.disjSum T) ≃
      RegionConfig (fun a ↦ X (.inl a)) R × RegionConfig (fun b ↦ X (.inr b)) T :=
  sumConfigurationEquiv (· ∈ R.disjSum T) (· ∈ R) (· ∈ T) (fun _ ↦ Finset.inl_mem_disjSum)
    fun _ ↦ Finset.inr_mem_disjSum

/-- Configurations outside `R ⊔ T` as pairs of configurations outside `R` and outside `T`. -/
private def disjSumComplEquiv (R : Finset A) (T : Finset B) :
    ComplConfig X (R.disjSum T) ≃
      ComplConfig (fun a ↦ X (.inl a)) R × ComplConfig (fun b ↦ X (.inr b)) T :=
  sumConfigurationEquiv (· ∉ R.disjSum T) (· ∉ R) (· ∉ T)
    (fun _ ↦ Finset.inl_mem_disjSum.not) fun _ ↦ Finset.inr_mem_disjSum.not

/-- The product vector `f ⊗ g` on the sites `A ⊕ B`. -/
noncomputable def sumSitesProduct (f : EuclideanSpace ℂ ((a : A) → X (.inl a)))
    (g : EuclideanSpace ℂ ((b : B) → X (.inr b))) : EuclideanSpace ℂ ((v : A ⊕ B) → X v) :=
  WithLp.toLp 2 fun c ↦ f (fun a ↦ c (.inl a)) * g (fun b ↦ c (.inr b))

omit [∀ v, DecidableEq (X v)] in
/-- The norm of a product vector is the product of the norms. -/
theorem norm_sumSitesProduct (f : EuclideanSpace ℂ ((a : A) → X (.inl a)))
    (g : EuclideanSpace ℂ ((b : B) → X (.inr b))) :
    ‖sumSitesProduct f g‖ = ‖f‖ * ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul_sum,
    ← Finset.sum_product']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun c ↦ by
    simp [sumSitesProduct, mul_pow]

omit [Fintype A] [Fintype B] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
private theorem cutEquiv_symm_inl (R : Finset A) (T : Finset B)
    (a : RegionConfig X (R.disjSum T)) (d : ComplConfig X (R.disjSum T)) :
    (fun x ↦ (cutEquiv X (R.disjSum T)).symm (a, d) (.inl x)) =
      (cutEquiv (fun a ↦ X (.inl a)) R).symm
        ((disjSumEquiv R T a).1, (disjSumComplEquiv R T d).1) := by
  funext x
  by_cases hx : x ∈ R
  · rw [cutEquiv_symm_apply_mem _ _ (Finset.inl_mem_disjSum.mpr hx),
      cutEquiv_symm_apply_mem _ _ hx]
    rfl
  · rw [cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hx (Finset.inl_mem_disjSum.mp h)),
      cutEquiv_symm_apply_not_mem _ _ hx]
    rfl

omit [Fintype A] [Fintype B] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
private theorem cutEquiv_symm_inr (R : Finset A) (T : Finset B)
    (a : RegionConfig X (R.disjSum T)) (d : ComplConfig X (R.disjSum T)) :
    (fun x ↦ (cutEquiv X (R.disjSum T)).symm (a, d) (.inr x)) =
      (cutEquiv (fun b ↦ X (.inr b)) T).symm
        ((disjSumEquiv R T a).2, (disjSumComplEquiv R T d).2) := by
  funext x
  by_cases hx : x ∈ T
  · rw [cutEquiv_symm_apply_mem _ _ (Finset.inr_mem_disjSum.mpr hx),
      cutEquiv_symm_apply_mem _ _ hx]
    rfl
  · rw [cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hx (Finset.inr_mem_disjSum.mp h)),
      cutEquiv_symm_apply_not_mem _ _ hx]
    rfl

omit [∀ v, DecidableEq (X v)] in
/-- The reduction of a product vector to `R ⊔ T` is the Kronecker product of the reductions of
the two factors. -/
theorem regionState_sumSitesProduct (f : EuclideanSpace ℂ ((a : A) → X (.inl a)))
    (g : EuclideanSpace ℂ ((b : B) → X (.inr b))) (R : Finset A) (T : Finset B) :
    regionState (sumSitesProduct f g) (R.disjSum T) =
      (regionState f R ⊗ₖ regionState g T).submatrix
        (disjSumEquiv R T) (disjSumEquiv R T) := by
  ext a b
  simp only [regionState, regionMatrix_apply, submatrix_apply,
      kroneckerMap_apply,
    vecMulVec_apply, Pi.star_apply, sumSitesProduct]
  rw [← (disjSumComplEquiv R T).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [cutEquiv_symm_inl, cutEquiv_symm_inl, cutEquiv_symm_inr, cutEquiv_symm_inr]
  simp only [Equiv.apply_symm_apply, star_mul]
  ring

/-- **The entropy of a region of a product vector.** For unit vectors `f` on the sites `A` and
`g` on the sites `B`, the region `R ⊔ T` of `f ⊗ g` has entropy `S_f(R) + S_g(T)`.
Two-dimensional area law, `09-amplification.tex`, lines 342–347. -/
theorem regionEntropy_sumSitesProduct {f : EuclideanSpace ℂ ((a : A) → X (.inl a))}
    {g : EuclideanSpace ℂ ((b : B) → X (.inr b))} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (R : Finset A) (T : Finset B) :
    regionEntropy (sumSitesProduct f g) (R.disjSum T) =
      regionEntropy f R + regionEntropy g T := by
  unfold regionEntropy
  have hR := regionState_posSemidef R f
  have hT := regionState_posSemidef T g
  rw [vonNeumannEntropy_congr (regionState_sumSitesProduct f g R T) _
    (((hR.kronecker hT).submatrix _).isHermitian),
    vonNeumannEntropy_submatrix_equiv _ _ (hR.kronecker hT).isHermitian]
  exact vonNeumannEntropy_kronecker hR hT (trace_regionState_eq_one hf (D := R))
    (trace_regionState_eq_one hg (D := T))

/-- **Adjoining sites in a product state** does not change the mutual information of two
regions of `A`. Two-dimensional area law, `09-amplification.tex`, lines 547–553. -/
theorem regionMutualInformation_sumSitesProduct_inl {f : EuclideanSpace ℂ ((a : A) → X (.inl a))}
    {g : EuclideanSpace ℂ ((b : B) → X (.inr b))} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (R T : Finset A) :
    regionMutualInformation (sumSitesProduct f g) (R.disjSum ∅) (T.disjSum ∅) =
      regionMutualInformation f R T := by
  have hunion : R.disjSum (∅ : Finset B) ∪ T.disjSum ∅ = (R ∪ T).disjSum ∅ := by
    ext x
    rcases x with x | x <;> simp
  simp only [regionMutualInformation, hunion, regionEntropy_sumSitesProduct hf hg,
      regionEntropy_empty _ g hg,
    add_zero]

/-- **A region of the adjoined sites** has no mutual information with a region of `A` in a
product vector. Two-dimensional area law, `09-amplification.tex`, lines 547–553. -/
theorem regionMutualInformation_sumSitesProduct_inr_inl
    {f : EuclideanSpace ℂ ((a : A) → X (.inl a))} {g : EuclideanSpace ℂ ((b : B) → X (.inr b))}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (T : Finset B) (R : Finset A) :
    regionMutualInformation (sumSitesProduct f g) ((∅ : Finset A).disjSum T)
        (R.disjSum ∅) = 0 := by
  have hunion : (∅ : Finset A).disjSum T ∪ R.disjSum ∅ = R.disjSum T := by
    ext x
    rcases x with x | x <;> simp
  simp only [regionMutualInformation, hunion, regionEntropy_sumSitesProduct hf hg,
      regionEntropy_empty _ g hg,
    regionEntropy_empty _ f hf]
  ring

section ReplicaSwap

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- **The doubled vector on two replicas.** The product vector `Ω ⊗ Ω` on the sites `V ⊕ V` is
the doubled vector `Matrix.doubledVector Ω` of two copies, read through the splitting of a
configuration of `V ⊕ V` into its two copies. Polynomial PEPS approximation,
`02-information.tex`, lines 356–360. -/
theorem doubledVector_comp_sumArrowEquivProdArrow (Ω : EuclideanSpace ℂ (Config fun _ : V ↦ α)) :
    doubledVector (WithLp.ofLp Ω) ∘ Equiv.sumArrowEquivProdArrow V V α =
      WithLp.ofLp (sumSitesProduct (X := fun _ : V ⊕ V ↦ α) Ω Ω) :=
  rfl

omit [Fintype V] in
private theorem mem_disjSum_iff_replicaSwap {R₀ C₀ R : Finset V} (hR₀ : R₀ ⊆ R)
    (hC₀ : Disjoint C₀ R) (w : V ⊕ V) :
    w ∈ C₀.disjSum R₀ ↔ replicaSwap R w ∈ (R₀ ∪ C₀).disjSum ∅ := by
  have hC (v : V) (hv : v ∈ C₀) : v ∉ R := Finset.disjoint_left.mp hC₀ hv
  rcases w with v | v <;> by_cases hv : v ∈ R
  · rw [replicaSwap_inl_of_mem hv]
    simpa using fun h ↦ hC v h hv
  · rw [replicaSwap_inl_of_notMem hv]
    simpa using fun h ↦ absurd (hR₀ h) hv
  · rw [replicaSwap_inr_of_mem hv]
    simpa using fun h ↦ absurd hv (hC v h)
  · rw [replicaSwap_inr_of_notMem hv]
    simpa using fun h ↦ hv (hR₀ h)

/-- **The cores of the exchanged doubled vector are uncorrelated.** For a unit vector `Ω`,
cores `R₀ ⊆ R` and `C₀` disjoint from `R`, both in the first replica, have no mutual
information in `F_R (Ω ⊗ Ω)`. Polynomial PEPS approximation, `02-information.tex`,
lines 355–365. -/
theorem regionMutualInformation_replicaSwap_eq_zero {Ω : EuclideanSpace ℂ (Config fun _ : V ↦ α)}
    (hΩ : ‖Ω‖ = 1) {R R₀ C₀ : Finset V} (hR₀ : R₀ ⊆ R) (hC₀ : Disjoint C₀ R) :
    regionMutualInformation
      (WithLp.toLp 2 (replicaSwapOp α R *ᵥ
        WithLp.ofLp (sumSitesProduct (X := fun _ : V ⊕ V ↦ α) Ω Ω)))
      (R₀.disjSum ∅) (C₀.disjSum ∅) = 0 := by
  set Ψ := sumSitesProduct (X := fun _ : V ⊕ V ↦ α) Ω Ω
  rw [← sitePermOp_replicaSwap, sitePermOp_mulVec_eq_relabelVector]
  have hent (D D' : Finset (V ⊕ V)) (hD : ∀ w, w ∈ D ↔ replicaSwap R w ∈ D') :
      regionEntropy
        (relabelVector (X := fun _ : V ⊕ V ↦ α) (X' := fun _ : V ⊕ V ↦ α) (replicaSwap R)
          (fun _ ↦ Equiv.refl α) Ψ) D' = regionEntropy Ψ D := by
    exact regionEntropy_relabel D D' _ hD _ Ψ
  have hswap (S : Finset V) (hS : Disjoint S R) (w : V ⊕ V) :
      w ∈ S.disjSum ∅ ↔ replicaSwap R w ∈ S.disjSum ∅ := by
    have hS' (v : V) (hv : v ∈ S) : v ∉ R := Finset.disjoint_left.mp hS hv
    rcases w with v | v <;> by_cases hv : v ∈ R
    · rw [replicaSwap_inl_of_mem hv]
      simpa using fun h ↦ hS' v h hv
    · rw [replicaSwap_inl_of_notMem hv]
    · rw [replicaSwap_inr_of_mem hv]
      simpa using fun h ↦ hS' v h hv
    · rw [replicaSwap_inr_of_notMem hv]
  have hR₀' (w : V ⊕ V) : w ∈ (∅ : Finset V).disjSum R₀ ↔ replicaSwap R w ∈ R₀.disjSum ∅ := by
    simpa using mem_disjSum_iff_replicaSwap hR₀ (Finset.disjoint_empty_left R) w
  have hunion : R₀.disjSum (∅ : Finset V) ∪ C₀.disjSum ∅ = (R₀ ∪ C₀).disjSum ∅ := by
    ext w
    rcases w with v | v <;> simp
  rw [regionMutualInformation, hunion, hent _ _ hR₀', hent _ _ (hswap C₀ hC₀),
    hent _ _ (mem_disjSum_iff_replicaSwap hR₀ hC₀)]
  have h₁ := regionEntropy_sumSitesProduct (X := fun _ : V ⊕ V ↦ α) hΩ hΩ ∅ R₀
  have h₂ := regionEntropy_sumSitesProduct (X := fun _ : V ⊕ V ↦ α) hΩ hΩ C₀ ∅
  have h₃ := regionEntropy_sumSitesProduct (X := fun _ : V ⊕ V ↦ α) hΩ hΩ C₀ R₀
  have h₀ := regionEntropy_empty (fun _ : V ↦ α) Ω hΩ
  rw [h₁, h₂, h₃, h₀]
  ring

end ReplicaSwap

end ManyBody
