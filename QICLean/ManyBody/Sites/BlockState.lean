/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Block
public import QICLean.ManyBody.Sites.RegionState
import QICLean.ManyBody.Sites.Support

/-!
# States and supported operators of a blocked system

Merging the sites of a many-body system along a map `f` of sites does not change the entropy of a
region that is a union of blocks, and an operator supported on `T` is supported on the image of `T`.

## Main results

* `ManyBody.regionEntropy_block`: the entropy of a region of the blocked system.
* `ManyBody.reindex_blockConfigEquiv_symm_mem_supportedOperators`: supports after blocking.
-/

@[expose] public section

open Matrix

namespace ManyBody

variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (f : V → V')
  {X : V → Type}

/-- A vector of a system, read on the configurations of the blocked system. -/
noncomputable def blockVector (Ω : EuclideanSpace ℂ (Config X)) :
    EuclideanSpace ℂ (Config (blockSystem f X)) :=
  WithLp.toLp 2 fun z ↦ Ω (blockConfigEquiv f X z)

variable [∀ v, Fintype (X v)]

/-- The state of the blocked system on a region is the state of the system on the union of the
blocks of the region. -/
theorem regionState_blockVector (D' : Finset V') (Ω : EuclideanSpace ℂ (Config X)) :
    regionState (blockVector f Ω) D' = (regionState Ω (blockPreimage f D')).submatrix
      (blockRegionConfigEquiv f X D') (blockRegionConfigEquiv f X D') := by
  rw [regionState_eq_partialTraceRight_cutVector, regionState_eq_partialTraceRight_cutVector]
  refine Eq.trans ?_ (Matrix.partialTraceRight_submatrix_prod_equiv
    (blockRegionConfigEquiv f X D').symm (blockComplConfigEquiv f X D').symm _)
  have hinv (a : RegionConfig (blockSystem f X) D' × ComplConfig (blockSystem f X) D') :
      blockConfigEquiv f X ((cutEquiv (blockSystem f X) D').symm a) =
        (cutEquiv X (blockPreimage f D')).symm
          (blockRegionConfigEquiv f X D' a.1, blockComplConfigEquiv f X D' a.2) := by
    funext v
    by_cases h : f v ∈ D' <;>
      simp [Equiv.piEquivPiSubtypeProd, h, blockRegionConfigEquiv, blockComplConfigEquiv]
  refine congrArg Matrix.partialTraceRight ?_
  ext a b
  simp only [vecMulVec_apply, submatrix_apply, Pi.star_apply, blockVector, WithLp.ofLp_toLp, hinv]
  rfl

variable [∀ v, DecidableEq (X v)]

/-- The entropy of a region of the blocked system is that of the union of its blocks. -/
theorem regionEntropy_blockVector (D' : Finset V') (Ω : EuclideanSpace ℂ (Config X)) :
    regionEntropy (blockVector f Ω) D' = regionEntropy Ω (blockPreimage f D') := by
  simp only [regionEntropy, regionState_blockVector f D' Ω]
  exact vonNeumannEntropy_submatrix_equiv _ _ (regionState_isHermitian _ Ω)

/-- An operator supported on `T` is supported, on the blocked system, on the blocks that meet
`T`. -/
theorem reindex_blockConfigEquiv_symm_mem_supportedOperators {T : Finset V}
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X T) :
    reindex (blockConfigEquiv f X).symm (blockConfigEquiv f X).symm A ∈
      supportedOperators (blockSystem f X) (T.image f) := by
  have hT : T ⊆ blockPreimage f (T.image f) := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem f hv⟩
  obtain ⟨h1, h2⟩ := mem_supportedOperators_iff.mp (supportedOperators_mono hT hA)
  have hin {v : V} (hv : v ∈ blockPreimage f (T.image f)) : f v ∈ T.image f :=
    (Finset.mem_filter.mp hv).2
  have hout {v : V} (hv : v ∉ blockPreimage f (T.image f)) : f v ∉ T.image f :=
    fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine mem_supportedOperators_iff.mpr ⟨fun z w ⟨b, hb, hzw⟩ ↦ ?_, fun z w z' w' hz hw ho ho' ↦ ?_⟩
  · obtain ⟨⟨v, hv⟩, hne⟩ := Function.ne_iff.mp hzw
    obtain rfl := (mem_blockPreimage_singleton f).mp hv
    exact h1 _ _ ⟨v, fun h ↦ hb (hin h), hne⟩
  · exact h2 _ _ _ _ (fun v hv ↦ congrFun (hz _ (hin hv)) _) (fun v hv ↦ congrFun (hw _ (hin hv)) _)
      (fun v hv ↦ congrFun (ho _ (hout hv)) _) fun v hv ↦ congrFun (ho' _ (hout hv)) _

end ManyBody
