/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import QICLean.Init.EmptyIndex
import QICLean.Analysis.Projection.Geometry
import Mathlib.Analysis.InnerProductSpace.Semisimple

/-!
# Products of complementary commuting projections

For a finite commuting family of orthogonal projections, the ordered product
of the complementary projections has range equal to the kernel of their sum.
The order of the product is retained in the statement, so the result applies
directly to cyclic chains of local operators. For the commuting projection terms of a
frustration-free Hamiltonian, the product of the complements is the projection onto the
ground space.

In a star-ordered ring, commuting projections satisfy the union bound `1 - ∏ Pᵢ ≤ ∑ (1 - Pᵢ)`
(`IsStarProjection.one_sub_list_prod_le`).

Moved from TNLean, `TNLean/Algebra/CommutingProjectionProduct.lean` at commit `414a18fb88`,
with no change to the statements.

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/Gap/Filtration/FixedAmbient.lean` at commit
`021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open scoped BigOperators

namespace IsStarProjection

/-- The product of a list of commuting projections is a projection. -/
theorem list_prod {R : Type*} [Semiring R] [StarRing R] :
    ∀ {l : List R}, (∀ P ∈ l, IsStarProjection P) → l.Pairwise Commute → IsStarProjection l.prod
  | [], _, _ => .one R
  | P :: l, hl, hc => by
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (hl P List.mem_cons_self).mul (list_prod (fun Q hQ ↦ hl Q (.tail P hQ)) hc.2)
      (Commute.list_prod_right l P hc.1)

/-- **Union bound for commuting projections**: `1 - ∏ Pᵢ ≤ ∑ (1 - Pᵢ)`. -/
theorem one_sub_list_prod_le {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] : ∀ {l : List R}, (∀ P ∈ l, IsStarProjection P) → l.Pairwise Commute →
      1 - l.prod ≤ (l.map (1 - ·)).sum
  | [], _, _ => by simp
  | P :: l, hl, hc => by
    have hl' := fun Q hQ ↦ hl Q (.tail P hQ)
    rw [List.pairwise_cons] at hc
    have h := ((hl P List.mem_cons_self).one_sub.mul (list_prod hl' hc.2).one_sub
      (((Commute.one_left _).sub_left ((Commute.one_right P).sub_right
        (Commute.list_prod_right l P hc.1))))).nonneg
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    calc 1 - P * l.prod = (1 - P) + (1 - l.prod) - (1 - P) * (1 - l.prod) := by noncomm_ring
      _ ≤ (1 - P) + (1 - l.prod) := sub_le_self _ h
      _ ≤ _ := add_le_add_right (one_sub_list_prod_le hl' hc.2) _

end IsStarProjection

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem apply_list_prod_one_sub_eq_self
    (P : List (E →ₗ[𝕜] E)) (v : E) (hP : ∀ p ∈ P, p v = 0) :
    (P.map fun p ↦ (1 : E →ₗ[𝕜] E) - p).prod v = v := by
  induction P with
  | nil => simp
  | cons p P ih =>
      simp only [List.map_cons, List.prod_cons]
      change (1 - p) ((P.map fun q ↦ (1 : E →ₗ[𝕜] E) - q).prod v) = v
      rw [ih (fun q hq ↦ hP q (List.mem_cons_of_mem p hq))]
      simp [hP p (List.mem_cons_self)]

private theorem mul_list_prod_one_sub_eq_zero
    (P : List (E →ₗ[𝕜] E)) (hcomm : P.Pairwise fun p q ↦ Commute p q)
    (hidem : ∀ p ∈ P, IsIdempotentElem p) {p : E →ₗ[𝕜] E} (hp : p ∈ P) :
    p * (P.map fun q ↦ (1 : E →ₗ[𝕜] E) - q).prod = 0 := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
      rw [List.pairwise_cons] at hcomm
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        rw [← mul_assoc, (hidem q (List.mem_cons_self)).mul_one_sub_self, zero_mul]
      · have hpq : Commute p q :=
          (hcomm.1 p hp).symm
        rw [← mul_assoc, ((Commute.one_right p).sub_right hpq).eq, mul_assoc,
          ih hcomm.2 (fun r hr ↦ hidem r (List.mem_cons_of_mem q hr)) hp, mul_zero]

private theorem list_prod_one_sub_isIdempotentElem
    (P : List (E →ₗ[𝕜] E)) (hcomm : P.Pairwise fun p q ↦ Commute p q)
    (hidem : ∀ p ∈ P, IsIdempotentElem p) :
    IsIdempotentElem (P.map fun p ↦ (1 : E →ₗ[𝕜] E) - p).prod := by
  induction P with
  | nil => exact IsIdempotentElem.one
  | cons p P ih =>
      rw [List.pairwise_cons] at hcomm
      simp only [List.map_cons, List.prod_cons]
      have hhead : IsIdempotentElem ((1 : E →ₗ[𝕜] E) - p) :=
        (hidem p List.mem_cons_self).one_sub
      have htail := ih hcomm.2 (fun q hq ↦ hidem q (List.mem_cons_of_mem p hq))
      apply hhead.mul_of_commute _ htail
      apply Commute.list_prod_right
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      exact (Commute.one_left ((1 : E →ₗ[𝕜] E) - r)).sub_left
        ((Commute.one_right p).sub_right (hcomm.1 r hr))

/-- For a finite commuting family of symmetric projections, the ordered
product of their complements has range equal to the kernel of their sum. -/
theorem range_listProd_one_sub_eq_ker_sum
    {N : ℕ} (P : Fin N → E →ₗ[𝕜] E)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (hcomm : ∀ i j, Commute (P i) (P j)) :
    range ((List.ofFn fun i ↦ 1 - P i).prod) = ker (∑ i, P i) := by
  classical
  let Ps : List (E →ₗ[𝕜] E) := List.ofFn P
  have hpair : Ps.Pairwise fun p q ↦ Commute p q := by
    simp only [Ps, List.pairwise_ofFn]
    intro i j _
    exact hcomm i j
  have hidem : ∀ p ∈ Ps, IsIdempotentElem p := by
    intro p hp
    simp only [Ps, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact (hP i).isIdempotentElem
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [mem_ker]
    simp only [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hkill := mul_list_prod_one_sub_eq_zero Ps hpair hidem
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change P i ((List.ofFn ((fun q ↦ (1 : E →ₗ[𝕜] E) - q) ∘ P)).prod x) = 0
    simpa [Ps] using LinearMap.congr_fun hkill x
  · intro v hv
    rw [mem_ker] at hv
    have heach : ∀ i, P i v = 0 := fun i ↦
      ProjectionGeometry.apply_eq_zero_of_sum_apply_eq_zero P hP hv i
    refine ⟨v, ?_⟩
    change (List.ofFn ((fun p ↦ (1 : E →ₗ[𝕜] E) - p) ∘ P)).prod v = v
    simpa [Ps] using apply_list_prod_one_sub_eq_self Ps v (by
      intro p hp
      simp only [Ps, List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact heach i)

/-- The ordered product of the complementary members of a finite commuting
family of symmetric projections is the projection onto the kernel of their
sum. -/
theorem isProj_ker_sum_listProd_one_sub
    {N : ℕ} (P : Fin N → E →ₗ[𝕜] E)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (hcomm : ∀ i j, Commute (P i) (P j)) :
    IsProj (ker (∑ i, P i)) ((List.ofFn fun i ↦ 1 - P i).prod) := by
  classical
  rw [← range_listProd_one_sub_eq_ker_sum P hP hcomm,
    isProj_range_iff_isIdempotentElem]
  simpa only [List.map_ofFn, Function.comp_def] using
    list_prod_one_sub_isIdempotentElem (List.ofFn P) (by
      rw [List.pairwise_ofFn]
      exact fun _ _ _ ↦ hcomm _ _) (by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact (hP i).isIdempotentElem)

end LinearMap

section

open scoped BigOperators InnerProductSpace


namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The kernel projection of a linear map commutes with the kernel projection
of a commuting symmetric operator.

Commutation makes \(\ker S\) invariant under \(T\); symmetry of \(T\) makes its
orthogonal complement invariant as well. Hence the orthogonal projection onto
\(\ker S\) commutes with \(T\), and the same invariant-subspace argument applied
to \(\ker T\) gives commutation of the two kernel projections. -/
theorem IsSymmetric.kernelProjection_commute_of_commute {S T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric)
    (hcomm : S.comp T = T.comp S) :
    (LinearMap.ker S).starProjection.toLinearMap.comp
        (LinearMap.ker T).starProjection.toLinearMap =
      (LinearMap.ker T).starProjection.toLinearMap.comp
        (LinearMap.ker S).starProjection.toLinearMap := by
  let PS := (LinearMap.ker S).starProjection.toLinearMap
  let PT := (LinearMap.ker T).starProjection.toLinearMap
  have hkerS : LinearMap.ker S ∈ Module.End.invtSubmodule T := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simpa [hx] using congrArg (fun f : E →ₗ[ℂ] E => f x) hcomm
  have hkerSperp : (LinearMap.ker S)ᗮ ∈ Module.End.invtSubmodule T :=
    hT.orthogonalComplement_mem_invtSubmodule hkerS
  have hPST : Commute PS T := by
    apply (LinearMap.IsIdempotentElem.commute_iff
      (Submodule.isSymmetricProjection_starProjection
        (LinearMap.ker S)).isIdempotentElem).mpr
    simpa only [PS, Submodule.range_starProjection, Submodule.ker_starProjection] using
      And.intro hkerS hkerSperp
  have hkerT : LinearMap.ker T ∈ Module.End.invtSubmodule PS := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simpa [hx] using congrArg (fun f : E →ₗ[ℂ] E => f x) hPST.eq.symm
  have hkerTperp : (LinearMap.ker T)ᗮ ∈ Module.End.invtSubmodule PS :=
    (Submodule.isSymmetricProjection_starProjection (LinearMap.ker S)).isSymmetric
      |>.orthogonalComplement_mem_invtSubmodule hkerT
  have hPTPS : Commute PT PS := by
    apply (LinearMap.IsIdempotentElem.commute_iff
      (Submodule.isSymmetricProjection_starProjection
        (LinearMap.ker T)).isIdempotentElem).mpr
    simpa only [PT, Submodule.range_starProjection, Submodule.ker_starProjection] using
      And.intro hkerT hkerTperp
  simpa only [PS, PT, Module.End.mul_eq_comp] using hPTPS.eq.symm

end LinearMap

/-- Orthogonal projections onto nested submodules commute. -/
theorem Submodule.starProjection_commute_of_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U V : Submodule ℂ E}
    (hUV : U ≤ V) :
    U.starProjection.toLinearMap.comp V.starProjection.toLinearMap =
      V.starProjection.toLinearMap.comp U.starProjection.toLinearMap := by
  have hleft : U.starProjection.toLinearMap.comp V.starProjection.toLinearMap =
      U.starProjection.toLinearMap := by
    apply LinearMap.ext
    intro x
    change U.starProjection (V.starProjection x) = U.starProjection x
    exact congrArg (fun f : E →L[ℂ] E => f x)
      (Submodule.starProjection_comp_starProjection_of_le hUV)
  have hright : V.starProjection.toLinearMap.comp U.starProjection.toLinearMap =
      U.starProjection.toLinearMap := by
    ext x
    apply ext_inner_left ℂ
    intro y
    calc
      ⟪y, V.starProjection (U.starProjection x)⟫_ℂ =
          ⟪V.starProjection y, U.starProjection x⟫_ℂ :=
        (V.starProjection_isSymmetric y (U.starProjection x)).symm
      _ = ⟪U.starProjection (V.starProjection y), x⟫_ℂ :=
        (U.starProjection_isSymmetric (V.starProjection y) x).symm
      _ = ⟪U.starProjection y, x⟫_ℂ := by
        rw [← ContinuousLinearMap.comp_apply,
          Submodule.starProjection_comp_starProjection_of_le hUV]
      _ = ⟪y, U.starProjection x⟫_ℂ := U.starProjection_isSymmetric y x
  exact hleft.trans hright.symm

end
