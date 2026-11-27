/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Replica.Configuration.GoodConfigurationSingletonMoment
import QICLean.ManyBody.Entropy.RegionEntropy

/-!
# The original three physical marginal densities

Each singleton density is the partial trace of the same original physical
pure matrix. It is positive semidefinite for every physical vector and has
trace one when that vector is a unit vector. Empty coordinate spaces and
singular density matrices require no separate convention.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `07-comparators.tex`, lines 550--560, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

## Main results

* `Matrix.physicalSingletonEntropy_outer_sub_middle_nonneg`: the entropy difference of the original
  physical marginals.
-/

section PhysicalSingletonDensity

noncomputable section

open TensorPower
open scoped Matrix ComplexOrder

namespace Matrix

variable (ι : Fin 5 → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable (Ω : ι 0 × (ι 1 × ι 2) → ℂ)

/-- The original one-copy marginal on one of the three physical factors.
Source: `07-comparators.tex`, lines 550–560. -/
def physicalSingletonDensity (j : Fin 3) :
    Matrix (ι (j.castAdd 2)) (ι (j.castAdd 2)) ℂ :=
  partialTraceRight ((vecMulVec Ω (star Ω)).submatrix
    (physicalSingletonEquiv ι j).symm (physicalSingletonEquiv ι j).symm)

omit [∀ f, DecidableEq (ι f)] in
/-- The original singleton marginal is positive semidefinite.
Source: `07-comparators.tex`, lines 550–560. -/
theorem posSemidef_physicalSingletonDensity (j : Fin 3) :
    (physicalSingletonDensity ι Ω j).PosSemidef :=
  ((posSemidef_vecMulVec_self_star (R := ℂ) Ω).submatrix
    (physicalSingletonEquiv ι j).symm).partialTraceRight

omit [∀ f, DecidableEq (ι f)] in
/-- A unit original physical vector has trace-one singleton marginals.
Source: `07-comparators.tex`, lines 550–560. -/
theorem trace_physicalSingletonDensity (hΩ : ‖WithLp.toLp 2 Ω‖ = 1) (j : Fin 3) :
    (physicalSingletonDensity ι Ω j).trace = 1 := by
  rw [physicalSingletonDensity, trace_partialTraceRight, trace_submatrix_equiv,
    trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct
      (WithLp.toLp 2 Ω) (WithLp.toLp 2 Ω), inner_self_eq_norm_sq_to_K, hΩ]
  norm_num


end Matrix

end

end PhysicalSingletonDensity

section PhysicalSingletonEntropy

/-!
## The entropy difference of the original physical marginals

The three singleton densities are the reductions of one and the same
original pure physical state. Subadditivity on the two outer factors,
together with equality of complementary pure-state entropies, gives the
nonnegative difference `S(Q) + S(V) - S(Y)`. No marginal entropy identity
or full-rank condition is assumed.

Source: *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `07-comparators.tex`, lines 550--590, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section
open TensorPower
open scoped BigOperators Matrix ComplexOrder

namespace Matrix

private theorem entropy_piSplitAt_eq_regional
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (ψ : EuclideanSpace ℂ ((v : V) → β v)) (j : V) :
    vonNeumannEntropy
      (partialTraceRight (vecMulVec
        (fun x => ψ ((Equiv.piSplitAt j β).symm x))
        (star (fun x => ψ ((Equiv.piSplitAt j β).symm x)))))
      (posSemidef_vecMulVec_self_star
        (fun x => ψ ((Equiv.piSplitAt j β).symm x))).partialTraceRight.isHermitian =
      ManyBody.regionEntropy ψ {j} := by
  let a : ManyBody.RegionConfig β {j} ≃ β j :=
    { toFun := fun x => x ⟨j, Finset.mem_singleton_self j⟩
      invFun := fun x v => by
        rcases v with ⟨v, hv⟩
        have hvj : v = j := Finset.mem_singleton.mp hv
        subst v
        exact x
      left_inv := by
        intro x
        funext v
        rcases v with ⟨v, hv⟩
        have hvj : v = j := Finset.mem_singleton.mp hv
        subst v
        rfl
      right_inv := by intro x; rfl }
  let b : ManyBody.ComplConfig β ({j} : Finset V) ≃
      ((v : {v : V // v ≠ j}) → β v) :=
    { toFun := fun x v => x ⟨v, by simpa using v.property⟩
      invFun := fun x v => x ⟨v, fun hvj => v.property (Finset.mem_singleton.mpr hvj)⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hsplit (x : (v : V) → β v) :
      (a.prodCongr b) (ManyBody.cutEquiv β {j} x) =
        Equiv.piSplitAt j β x := rfl
  have hcoords (x : β j × ((v : {v : V // v ≠ j}) → β v)) :
      (ManyBody.cutEquiv β {j}).symm ((a.prodCongr b).symm x) =
        (Equiv.piSplitAt j β).symm x := by
    apply (Equiv.piSplitAt j β).injective
    rw [← hsplit, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  let R := (vecMulVec (fun x => ψ x) (star (fun x => ψ x))).submatrix
    (ManyBody.cutEquiv β {j}).symm (ManyBody.cutEquiv β {j}).symm
  have hρ : partialTraceRight (vecMulVec
      (fun x => ψ ((Equiv.piSplitAt j β).symm x))
      (star (fun x => ψ ((Equiv.piSplitAt j β).symm x)))) =
      (ManyBody.regionState ψ {j}).submatrix a.symm a.symm := by
    calc
      _ = partialTraceRight (R.submatrix (a.prodCongr b).symm
          (a.prodCongr b).symm) := by
        congr 1
        ext x y
        change ψ ((Equiv.piSplitAt j β).symm x) *
            star (ψ ((Equiv.piSplitAt j β).symm y)) =
          ψ ((ManyBody.cutEquiv β {j}).symm ((a.prodCongr b).symm x)) *
            star (ψ ((ManyBody.cutEquiv β {j}).symm ((a.prodCongr b).symm y)))
        rw [hcoords, hcoords]
      _ = _ := partialTraceRight_submatrix_prod_equiv a b R
  exact (vonNeumannEntropy_congr hρ _
    ((ManyBody.regionState_posSemidef {j} ψ).isHermitian.submatrix a.symm)).trans
      (vonNeumannEntropy_submatrix_equiv a.symm _
        (ManyBody.regionState_posSemidef {j} ψ).isHermitian)

variable (ι : Fin 5 → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]

/-- The two outer physical entropies minus the middle physical entropy
are nonnegative for the original unit pure state, with exactly the
singleton marginals used in the component moment estimates.
Source: `07-comparators.tex`, lines 550--590. -/
theorem physicalSingletonEntropy_outer_sub_middle_nonneg
    (Ω : ι 0 × (ι 1 × ι 2) → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1) :
    0 ≤ vonNeumannEntropy (physicalSingletonDensity ι Ω 0)
        (posSemidef_physicalSingletonDensity ι Ω 0).isHermitian +
      vonNeumannEntropy (physicalSingletonDensity ι Ω 2)
        (posSemidef_physicalSingletonDensity ι Ω 2).isHermitian -
      vonNeumannEntropy (physicalSingletonDensity ι Ω 1)
        (posSemidef_physicalSingletonDensity ι Ω 1).isHermitian := by
  let β := fun j : Fin 3 => ι (j.castAdd 2)
  let e := (physicalSingletonEquiv ι 0).trans (Equiv.piSplitAt 0 β).symm
  let ψ : EuclideanSpace ℂ ((j : Fin 3) → β j) := WithLp.toLp 2 (Ω ∘ e.symm)
  have hψ : ‖ψ‖ = 1 := by
    calc
      ‖ψ‖ = ‖WithLp.toLp 2 Ω‖ :=
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map (WithLp.toLp 2 Ω)
      _ = 1 := hΩ
  have he (j : Fin 3) : physicalSingletonEquiv ι j =
      e.trans (Equiv.piSplitAt j β) := by
    simp only [e, physicalSingletonEquiv, β, Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.trans_refl]
  have hS (j : Fin 3) :
      vonNeumannEntropy (physicalSingletonDensity ι Ω j)
        (posSemidef_physicalSingletonDensity ι Ω j).isHermitian =
      ManyBody.regionEntropy ψ {j} := by
    have hρ : physicalSingletonDensity ι Ω j =
        partialTraceRight (vecMulVec
          (fun x => ψ ((Equiv.piSplitAt j β).symm x))
          (star (fun x => ψ ((Equiv.piSplitAt j β).symm x)))) := by
      rw [physicalSingletonDensity, he]
      rfl
    rw [vonNeumannEntropy_congr hρ]
    exact entropy_piSplitAt_eq_regional β ψ j
  rw [hS, hS, hS]
  have hsub := ManyBody.regionEntropy_union_le β ψ hψ
    ({0} : Finset (Fin 3)) {2} (by simp)
  have hpure := ManyBody.regionEntropy_compl β ψ ({1} : Finset (Fin 3))
  have hregions : ({0} : Finset (Fin 3)) ∪ {2} = ({1} : Finset (Fin 3))ᶜ := by
    ext j
    fin_cases j <;> simp
  rw [hregions, hpure] at hsub
  exact sub_nonneg.mpr hsub

end Matrix

end

end PhysicalSingletonEntropy
