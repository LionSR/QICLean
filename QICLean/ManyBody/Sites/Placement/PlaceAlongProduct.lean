/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Product maps and placed operators

A product map `⊗ᵥ mᵥ` between two systems of sites intertwines operators placed along an injection
when its factors at the sites of the image intertwine the local operators.

## Main results

* `ManyBody.piKronecker_mul_placeAlong`

The proof is adapted from TNLean's
`TNLean/MPS/Symmetry/MPOSymmetry/MixedPath/Joint/JointMixedEndpointEdgeCompression.lean`, commit
`3a7962ea`, where it was stated in the namespace of matrix product operator symmetries.
-/

public section

open Matrix

namespace ManyBody

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X Y : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)]
  [∀ v, DecidableEq (Y v)]

/-- A local intertwining identity on the image of an injection `w` lifts to the operators placed
along `w`. -/
theorem piKronecker_mul_placeAlong (w : W ↪ V) (m : (v : V) → Matrix (X v) (Y v) ℂ)
    {K : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ}
    {K' : Matrix (Config fun u ↦ Y (w u)) (Config fun u ↦ Y (w u)) ℂ}
    (h : piKronecker (fun u ↦ m (w u)) * K' = K * piKronecker (fun u ↦ m (w u))) :
    piKronecker m * placeAlong (X := Y) w K' = placeAlong (X := X) w K * piKronecker m := by
  rw [placeAlong, placeAlong]
  refine piKronecker_mul_place m ?_
  let eX := windowConfigEquiv (X := X) w
  let eY := windowConfigEquiv (X := Y) w
  have hmD : piKronecker (ι := fun a : {v // v ∈ Finset.univ.map w} ↦ X a.val)
      (κ := fun a ↦ Y a.val) (fun a ↦ m a.val) =
      reindex eX eY (piKronecker fun u : W ↦ m (w u)) := by
    ext a b
    simp only [piKronecker_apply, reindex_apply, submatrix_apply]
    convert (Fintype.prod_equiv (windowEquiv w)
      (fun k : W ↦ m (w k) (eX.symm a k) (eY.symm b k))
      (fun v : {v // v ∈ Finset.univ.map w} ↦ m v.val (a v) (b v))
      fun k ↦ rfl).symm
  convert_to reindex eX eY (piKronecker fun u : W ↦ m (w u)) * reindex eY eY K' =
    reindex eX eX K * reindex eX eY (piKronecker fun u : W ↦ m (w u))
  · congr 1; convert hmD
  · congr 1; convert hmD
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, h]

end ManyBody
