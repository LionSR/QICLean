/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Sites.RegionUnion
public import QICLean.Analysis.Norm.MatrixL2Contraction
public import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.TraceNorm.ProductCorrelation
import QICLean.ManyBody.Sites.NearbyUnitary

/-!
# Two regions of a many-body system with small correlations

Two unit vectors that have the same state on a region `P`, and nearly the same expectations of every
product `A B` of an operator of `P` and an operator of a disjoint region `Q`, have nearly the same
expectations of every operator of `P ∪ Q`, provided that the state on `P` is carried by a subspace of
small dimension `D` up to a small weight. The number `D` enters through `D²` times the error on
products. The projection onto this subspace is applied on one region only, so nothing is
assumed of the rank of the state on `Q`.

By Uhlmann's theorem a unitary supported outside `P ∪ Q` then maps one vector close to the other.

## Main definitions

* `ManyBody.placePair`: an operator on two disjoint regions, acting on the whole system.

## Main results

* `ManyBody.norm_inner_sub_inner_le_of_product`: agreement on `P ∪ Q`.
* `ManyBody.exists_supported_unitary_norm_sub_sq_le_of_product`: the unitary outside `P ∪ Q`.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024, where a
  decay of correlations is combined with a truncation of the Schmidt rank.
-/

@[expose] public section

open Matrix
open scoped Kronecker InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {P Q : Finset V}

/-- An operator on the configurations of two disjoint regions, acting on the whole system. -/
noncomputable def placePair (h : Disjoint P Q)
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  place (P ∪ Q) (K.submatrix (regionUnionEquiv h) (regionUnionEquiv h))

theorem placePair_kronecker (h : Disjoint P Q) (A : Matrix (RegionConfig X P) (RegionConfig X P) ℂ)
    (B : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ) :
    placePair h (A ⊗ₖ B) = place P A * place Q B :=
  place_union_kronecker h A B

theorem placePair_mul (h : Disjoint P Q)
    (K L : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    placePair h (K * L) = placePair h K * placePair h L := by
  rw [placePair, placePair, placePair, ← place_mul, submatrix_mul_equiv]

theorem exists_eq_placePair (h : Disjoint P Q) {Z : Matrix (Config X) (Config X) ℂ}
    (hZ : Z ∈ supportedOperators X (P ∪ Q)) :
    ∃ K, ‖K‖ ≤ ‖Z‖ ∧ Z = placePair h K := by
  rcases isEmpty_or_nonempty (Config X) with hX | ⟨⟨σ⟩⟩
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  · have (v : V) : Nonempty (X v) := ⟨σ v⟩
    obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hZ
    refine ⟨K.submatrix (regionUnionEquiv h).symm (regionUnionEquiv h).symm, ?_, ?_⟩
    · rw [norm_place]
      exact norm_submatrix_equiv_le _ _
    · rw [placePair, submatrix_submatrix]
      simp

theorem norm_placePair_le (h : Disjoint P Q)
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    ‖placePair h K‖ ≤ ‖K‖ :=
  (norm_place_le _).trans (norm_submatrix_equiv_le _ _)

/-- The expectation in `x` of an operator `Z` is continuous in `x`. -/
theorem norm_inner_toEuclideanLin_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ‖⟪x, toEuclideanLin Z x⟫_ℂ - ⟪y, toEuclideanLin Z y⟫_ℂ‖ ≤ ‖Z‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : ⟪x, toEuclideanLin Z x⟫_ℂ - ⟪y, toEuclideanLin Z y⟫_ℂ =
      ⟪x - y, toEuclideanLin Z x⟫_ℂ + ⟪y, toEuclideanLin Z (x - y)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have hZ (z : EuclideanSpace ℂ n) : ‖toEuclideanLin Z z‖ ≤ ‖Z‖ * ‖z‖ := Z.l2_opNorm_mulVec z
  rw [e]
  calc _ ≤ ‖x - y‖ * (‖Z‖ * ‖x‖) + ‖y‖ * (‖Z‖ * ‖x - y‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (by gcongr; exact hZ x))
          ((norm_inner_le_norm _ _).trans (by gcongr; exact hZ _)))
    _ = _ := by ring

/-- Cutting a unit vector by a projection `P₀` on a region changes the expectation of `Z` by at
most `2 √τ ‖Z‖` when the regional state has weight at most `τ` outside `P₀`. -/
theorem norm_inner_sub_inner_conj_projection_le {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀) {τ : ℝ}
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) (Z : Matrix (Config X) (Config X) ℂ) :
    ‖⟪ψ, toEuclideanLin Z ψ⟫_ℂ -
      ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ‖ ≤ 2 * √τ * ‖Z‖ := by
  set p := place P P₀ with hp
  have hpH : pᴴ = p := by
    rw [hp, ← place_conjTranspose, ← star_eq_conjTranspose, hP₀.isSelfAdjoint.star_eq]
  have hpp : p * p = p := by rw [hp, ← place_mul, hP₀.isIdempotentElem.eq]
  have hmul (A B : Matrix (Config X) (Config X) ℂ) (x : EuclideanSpace ℂ (Config X)) :
      toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin (A * B) x := by
    simp [toLpLin_apply, mulVec_mulVec]
  have hadj (A : Matrix (Config X) (Config X) ℂ) (x y : EuclideanSpace ℂ (Config X)) :
      ⟪toEuclideanLin A x, y⟫_ℂ = ⟪x, toEuclideanLin Aᴴ y⟫_ℂ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have h1 : ⟪ψ, toEuclideanLin (p * Z * p) ψ⟫_ℂ =
      ⟪toEuclideanLin p ψ, toEuclideanLin Z (toEuclideanLin p ψ)⟫_ℂ := by
    rw [hadj, hpH, hmul, hmul, Matrix.mul_assoc]
  have h2 : ‖ψ - toEuclideanLin p ψ‖ ≤ √τ := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hτ)
    have h3 : ψ - toEuclideanLin p ψ = toEuclideanLin (1 - p) ψ := by simp
    have h4 : (1 - p)ᴴ * (1 - p) = place P (1 - P₀) := by
      rw [conjTranspose_sub, conjTranspose_one, hpH, place_sub, place_one, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, hpp, ← hp]
      simp
    have h5 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toEuclideanLin (1 - p) ψ)
    rw [hadj, hmul, h4, inner_place, trace_mul_comm] at h5
    rw [h3, h5]
    norm_cast
  have hpn : ‖toEuclideanLin p ψ‖ ≤ 1 := by
    refine (Matrix.norm_toEuclideanLin_apply_le _ _).trans ?_
    rw [hψ, mul_one]
    exact (norm_place_le _).trans hP₀.norm_le
  rw [h1]
  refine (norm_inner_toEuclideanLin_sub_le Z _ _).trans ?_
  calc _ ≤ ‖Z‖ * √τ * (1 + 1) := by rw [hψ]; gcongr
    _ = _ := by ring

/-- **Expectations agree on two regions when they agree on product operators and one region has a
small rank.** Let `ψ` and `φ` be unit vectors with the same state on `P`, and let `P₀` be a
projection of rank `D` on `P` outside which this state has weight at most `τ`. If the expectations
in `ψ` and in `φ` of `A B` differ by at most `ε ‖A‖ ‖B‖` for `A` supported on `P` and `B` supported on
`Q`, then those of an operator `Z` supported on `P ∪ Q` differ by at most
`(D² ε + 4 √τ) ‖Z‖`. -/
theorem norm_inner_sub_inner_le_of_product {ψ φ : EuclideanSpace ℂ (Config X)} (h : Disjoint P Q)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hP : regionState ψ P = regionState φ P) {ε τ : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) {Z : Matrix (Config X) (Config X) ℂ}
    (hZ : Z ∈ supportedOperators X (P ∪ Q)) :
    ‖⟪ψ, toEuclideanLin Z ψ⟫_ℂ - ⟪φ, toEuclideanLin Z φ⟫_ℂ‖ ≤
      ((P₀.rank : ℝ) ^ 2 * ε + 4 * √τ) * ‖Z‖ := by
  obtain ⟨K, hK, rfl⟩ := exists_eq_placePair h hZ
  set Z := placePair h K
  -- the difference of the two expectations, as a functional on the operators of the two regions
  let ex (x : EuclideanSpace ℂ (Config X)) : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z ↦ ⟪x, toEuclideanLin Z x⟫_ℂ
      map_add' := fun A B ↦ by rw [map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := fun c A ↦ by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  let F : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ
      →ₗ[ℂ] ℂ :=
    { toFun := fun K ↦ (ex ψ - ex φ) (placePair h K)
      map_add' := fun A B ↦ by
        rw [show placePair h (A + B) = placePair h A + placePair h B from place_add _ _, map_add]
      map_smul' := fun c A ↦ by
        rw [show placePair h (c • A) = c • placePair h A from place_smul _ _, map_smul,
          RingHom.id_apply] }
  have hF (A : Matrix (RegionConfig X P) (RegionConfig X P) ℂ)
      (B : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ) : ‖F (A ⊗ₖ B)‖ ≤ ε * ‖A‖ * ‖B‖ := by
    change ‖(ex ψ - ex φ) (placePair h (A ⊗ₖ B))‖ ≤ _
    rw [placePair_kronecker]
    refine (hprod _ (place_mem_supportedOperators _) _ (place_mem_supportedOperators _)).trans ?_
    gcongr <;> exact norm_place_le _
  have h1 := norm_map_conj_projection_le F hF hε hP₀ K
  have h2 : F ((P₀ ⊗ₖ (1 : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ)) * K *
      (P₀ ⊗ₖ (1 : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ))) =
      ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ -
        ⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ := by
    change (ex ψ - ex φ) (placePair h _) = _
    rw [placePair_mul, placePair_mul, placePair_kronecker, place_one, Matrix.mul_one]
    rfl
  rw [h2] at h1
  have h3 := norm_inner_sub_inner_conj_projection_le hψ hP₀ hτ Z
  have h4 := norm_inner_sub_inner_conj_projection_le hφ hP₀ (hP ▸ hτ) Z
  have h5 : (P₀.rank : ℝ) ^ 2 * ε * ‖K‖ ≤ (P₀.rank : ℝ) ^ 2 * ε * ‖Z‖ := by gcongr
  rw [norm_sub_rev] at h4
  calc _ = ‖(⟪ψ, toEuclideanLin Z ψ⟫_ℂ - ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ) +
        (⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ -
          ⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ) +
        (⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ -
          ⟪φ, toEuclideanLin Z φ⟫_ℂ)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ ≤ _ := by linarith

/-- **Vectors that agree on product operators of two regions are related by a unitary outside the
regions.** Let `ψ` and `φ` be unit vectors with the same state on `P`, and let `P₀` be a projection
of rank `D` on `P` outside which this state has weight at most `τ`. If the expectations in `ψ` and in
`φ` of `A B` differ by at most `ε ‖A‖ ‖B‖` for `A` supported on `P` and `B` supported on `Q`, then a
unitary `U` supported outside `P ∪ Q` satisfies `‖U ψ - φ‖² ≤ D² ε + 4 √τ`. -/
theorem exists_supported_unitary_norm_sub_sq_le_of_product {ψ φ : EuclideanSpace ℂ (Config X)}
    (h : Disjoint P Q) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hP : regionState ψ P = regionState φ P)
    {ε τ : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X (P ∪ Q)ᶜ ∧
      ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤ (P₀.rank : ℝ) ^ 2 * ε + 4 * √τ :=
  exists_supported_unitary_norm_sub_sq_le fun _ hZ hZ1 ↦
    (norm_inner_sub_inner_le_of_product h hψ hφ hP hε hprod hP₀ hτ hZ).trans
      (mul_le_of_le_one_right (by positivity) hZ1)

end ManyBody
