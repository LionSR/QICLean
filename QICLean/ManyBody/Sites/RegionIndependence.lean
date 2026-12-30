/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Norm.MatrixToEuclidean
public import QICLean.Analysis.TraceNorm.ProductCorrelation
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.Sites.NearbyUnitary
import QICLean.ManyBody.Sites.RegionUnion

/-!
# Two regions of a many-body system with small correlations

Two unit vectors that have the same state on a region `P`, and nearly the same expectations of
every product `A B` of an operator of `P` and an operator of a disjoint region `Q`, have nearly the
same expectations of every operator of `P ∪ Q`, provided that the state on `P` is carried by a
subspace of small dimension `D` up to a small weight. This costs at most `2D` times
the error on products. The projection is applied on one region only, so nothing is assumed
of the rank of the state on `Q`.

By Uhlmann's theorem a unitary supported outside `P ∪ Q` then maps one vector close to the other.

## Main definitions

* `ManyBody.placePair`: an operator on two disjoint regions, acting on the whole system.

## Main results

* `ManyBody.norm_inner_projected_sub_le_of_product` controls projected expectations.
* `ManyBody.exists_supported_unitary_of_projected_product` bounds squared recovery error by
  the product-test cost plus twice the total discarded weight of the two marginals.
* `ManyBody.exists_supported_unitary_norm_sub_sq_le_linear` specializes to equal marginals.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024, where a
  decay of correlations is combined with a truncation of the Schmidt rank.
-/

@[expose] public section

open Matrix Matrix.Grothendieck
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

/-- The squared norm of the part discarded by a local projection
is exactly its weight in the marginal. Normalization is unnecessary. -/
theorem norm_sub_place_projection_sq (ψ : EuclideanSpace ℂ (Config X))
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀) :
    ‖ψ - toEuclideanLin (place P P₀) ψ‖ ^ 2 = ((1 - P₀) * regionState ψ P).trace.re := by
  have h : (1 - P₀)ᴴ * (1 - P₀) = 1 - P₀ := by
    rw [← star_eq_conjTranspose, hP₀.one_sub.isSelfAdjoint.star_eq,
      hP₀.one_sub.isIdempotentElem.eq]
  have he : ψ - toEuclideanLin (place P P₀) ψ =
      toEuclideanLin (place P (1 - P₀)) ψ := by simp [place_sub, place_one]
  rw [he, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
    ← place_conjTranspose, ← place_mul, h, inner_place, trace_mul_comm]
  rfl

private theorem inner_place_projection (ψ : EuclideanSpace ℂ (Config X))
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    (Z : Matrix (Config X) (Config X) ℂ) :
    ⟪toEuclideanLin (place P P₀) ψ, toEuclideanLin Z (toEuclideanLin (place P P₀) ψ)⟫_ℂ =
      ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← place_conjTranspose, ← star_eq_conjTranspose, hP₀.isSelfAdjoint.star_eq,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]

/-- Cutting a unit vector by a projection `P₀` on a region changes the expectation of `Z` by at
most `2 √τ ‖Z‖` when the regional state has weight at most `τ` outside `P₀`. -/
theorem norm_inner_sub_inner_conj_projection_le {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀) {τ : ℝ}
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) (Z : Matrix (Config X) (Config X) ℂ) :
    ‖⟪ψ, toEuclideanLin Z ψ⟫_ℂ -
      ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ‖ ≤ 2 * √τ * ‖Z‖ := by
  set p := place P P₀
  have h1 := (inner_place_projection ψ hP₀ Z).symm
  have h2 : ‖ψ - toEuclideanLin p ψ‖ ≤ √τ :=
    Real.le_sqrt_of_sq_le ((norm_sub_place_projection_sq ψ hP₀).le.trans hτ)
  have hpn : ‖toEuclideanLin p ψ‖ ≤ 1 := by
    refine (Matrix.norm_toEuclideanLin_apply_le _ _).trans ?_
    rw [hψ, mul_one]
    exact (norm_place_le _).trans hP₀.norm_le
  rw [h1]
  refine (norm_inner_toEuclideanLin_sub_le Z _ _).trans ?_
  calc _ ≤ ‖Z‖ * √τ * (1 + 1) := by rw [hψ]; gcongr
    _ = _ := by ring

/-- Agreement on products gives agreement on arbitrary joint tests
after one local projection. This costs at most twice the smaller
of the projection rank and the dimension of the opposite region. -/
theorem norm_inner_projected_sub_le_of_product {ψ φ : EuclideanSpace ℂ (Config X)}
    (h : Disjoint P Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    {Z : Matrix (Config X) (Config X) ℂ} (hZ : Z ∈ supportedOperators X (P ∪ Q)) :
    ‖⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ -
      ⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ‖ ≤
        testCost (min P₀.rank (Fintype.card (RegionConfig X Q))) * ε * ‖Z‖ := by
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
  have h1 := norm_map_conj_projection_le_testCost F hF hε hP₀ K
  have h2 : F ((P₀ ⊗ₖ (1 : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ)) * K *
      (P₀ ⊗ₖ (1 : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ))) =
      ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ -
        ⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ := by
    change (ex ψ - ex φ) (placePair h _) = _
    rw [placePair_mul, placePair_mul, placePair_kronecker, place_one, Matrix.mul_one]
    rfl
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hK (mul_nonneg (testCost_nonneg _) hε))

/-- **Expectations agree on two regions when they agree on product operators and one region has a
small rank.** Let `ψ` and `φ` be unit vectors with the same state on `P`, and let `P₀` be a
projection of rank `D` on `P` outside which this state has weight at most `τ`. If the expectations
in `ψ` and in `φ` of `A B` differ by at most `ε ‖A‖ ‖B‖` for `A` supported on `P` and `B` supported
on `Q`, then those of an operator `Z` supported on `P ∪ Q` differ by at most
`(min(d²,2d) ε + 4 √τ) ‖Z‖` with `d = min(D,dim Q)`.
-/
theorem norm_inner_sub_inner_le_of_product_testCost
    {ψ φ : EuclideanSpace ℂ (Config X)} (h : Disjoint P Q)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hP : regionState ψ P = regionState φ P) {ε τ : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) {Z : Matrix (Config X) (Config X) ℂ}
    (hZ : Z ∈ supportedOperators X (P ∪ Q)) :
    ‖⟪ψ, toEuclideanLin Z ψ⟫_ℂ - ⟪φ, toEuclideanLin Z φ⟫_ℂ‖ ≤
      (testCost (min P₀.rank (Fintype.card (RegionConfig X Q))) * ε + 4 * √τ) * ‖Z‖ := by
  have h1 := norm_inner_projected_sub_le_of_product h hε hprod hP₀ hZ
  have h3 := norm_inner_sub_inner_conj_projection_le hψ hP₀ hτ Z
  have h4 := norm_inner_sub_inner_conj_projection_le hφ hP₀ (hP ▸ hτ) Z
  rw [norm_sub_rev] at h4
  calc _ = ‖(⟪ψ, toEuclideanLin Z ψ⟫_ℂ - ⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ) +
        (⟪ψ, toEuclideanLin (place P P₀ * Z * place P P₀) ψ⟫_ℂ -
          ⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ) +
        (⟪φ, toEuclideanLin (place P P₀ * Z * place P P₀) φ⟫_ℂ -
          ⟪φ, toEuclideanLin Z φ⟫_ℂ)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ ≤ _ := by linarith

/-- **Expectations agree on two regions when they agree on product operators and one region has a
small rank.** Let `ψ` and `φ` be unit vectors with the same state on `P`, and let `P₀` be a
projection of rank `D` on `P` outside which this state has weight at most `τ`. If the expectations
in `ψ` and in `φ` of `A B` differ by at most `ε ‖A‖ ‖B‖` for `A` supported on `P` and `B` supported
on `Q`, then those of an operator `Z` supported on `P ∪ Q` differ by at most `(D² ε + 4 √τ) ‖Z‖`.
-/
theorem norm_inner_sub_inner_le_of_product {ψ φ : EuclideanSpace ℂ (Config X)} (h : Disjoint P Q)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hP : regionState ψ P = regionState φ P) {ε τ : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) {Z : Matrix (Config X) (Config X) ℂ}
    (hZ : Z ∈ supportedOperators X (P ∪ Q)) :
    ‖⟪ψ, toEuclideanLin Z ψ⟫_ℂ - ⟪φ, toEuclideanLin Z φ⟫_ℂ‖ ≤
      ((P₀.rank : ℝ) ^ 2 * ε + 4 * √τ) * ‖Z‖ := by
  refine (norm_inner_sub_inner_le_of_product_testCost h hψ hφ hP hε hprod hP₀ hτ hZ).trans ?_
  gcongr
  exact testCost_le_sq (min_le_left _ _)

/-- **Vectors that agree on product operators of two regions are related by a unitary outside the
regions.** Let `ψ` and `φ` be unit vectors with the same state on `P`, and let `P₀` be a projection
of rank `D` on `P` outside which this state has weight at most `τ`. If the expectations in `ψ` and
in `φ` of `A B` differ by at most `ε ‖A‖ ‖B‖` for `A` supported on `P` and `B` supported on `Q`,
then a unitary `U` supported outside `P ∪ Q` satisfies `‖U ψ - φ‖² ≤ D² ε + 4 √τ`. -/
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

/-- **Recovery with a linear discarded weight.** Apply Uhlmann to
the projected vectors first. The two sectors remain orthogonal under
any unitary supported outside the tested regions, so their squared
errors add. The vectors need neither normalization nor identical
marginals. -/
theorem exists_supported_unitary_of_projected_product {ψ φ : EuclideanSpace ℂ (Config X)}
    (h : Disjoint P Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X (P ∪ Q)ᶜ ∧
      ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤
        testCost (min P₀.rank (Fintype.card (RegionConfig X Q))) * ε +
        2 * ((1 - P₀) * (regionState ψ P + regionState φ P)).trace.re := by
  let p := place P P₀
  let L := toEuclideanLin p
  obtain ⟨U, hu, hs, hu'⟩ := exists_supported_unitary_norm_sub_sq_le
    (ψ := L ψ) (φ := L φ) (D := P ∪ Q)
    (ε := testCost (min P₀.rank (Fintype.card (RegionConfig X Q))) * ε) fun Z hZ hZ1 ↦ by
      unfold L p
      rw [inner_place_projection ψ hP₀, inner_place_projection φ hP₀]
      exact (norm_inner_projected_sub_le_of_product h hε hprod hP₀ hZ).trans
        (mul_le_of_le_one_right (mul_nonneg (testCost_nonneg _) hε) hZ1)
  refine ⟨U, hu, hs, ?_⟩
  let x := toEuclideanLin U ψ - φ
  have hcomm : Commute p U := commute_of_mem_supportedOperators_of_disjoint
    (supportedOperators_mono Finset.subset_union_left (place_mem_supportedOperators _))
    hs disjoint_compl_right
  have hx : L x = toEuclideanLin U (L ψ) - L φ := by
    unfold x L
    rw [map_sub, ← toEuclideanLin_mul_apply, hcomm.eq, toEuclideanLin_mul_apply]
  have hp : pᴴ = p := by
    rw [show p = place P P₀ from rfl, ← place_conjTranspose, ← star_eq_conjTranspose,
      hP₀.isSelfAdjoint.star_eq]
  have hpp : p * p = p := by
    unfold p
    rw [← place_mul, hP₀.isIdempotentElem.eq]
  have ho : ⟪L x, x - L x⟫_ℂ = 0 := by
    unfold L
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hp,
      map_sub, ← toEuclideanLin_mul_apply, hpp, sub_self, inner_zero_right]
  have hsplit : ‖x‖ ^ 2 = ‖L x‖ ^ 2 + ‖x - L x‖ ^ 2 := by
    simpa only [add_sub_cancel, add_sub_cancel_left, ← sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  have htail : ‖x - L x‖ ≤ ‖ψ - L ψ‖ + ‖φ - L φ‖ := by
    have he : x - L x = toEuclideanLin U (ψ - L ψ) - (φ - L φ) := by
      rw [hx, map_sub]
      unfold x
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add_left ((Matrix.norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hu)))) _)
  rw [hx] at htail
  rw [hsplit, hx, Matrix.mul_add, trace_add, Complex.add_re,
    ← norm_sub_place_projection_sq ψ hP₀, ← norm_sub_place_projection_sq φ hP₀]
  refine add_le_add hu' ((pow_le_pow_left₀ (norm_nonneg _) htail 2).trans ?_)
  change (‖ψ - L ψ‖ + ‖φ - L φ‖) ^ 2 ≤ 2 * (‖ψ - L ψ‖ ^ 2 + ‖φ - L φ‖ ^ 2)
  nlinarith [sq_nonneg (‖ψ - L ψ‖ - ‖φ - L φ‖)]

/-- For a common marginal with discarded weight `τ` and retained
rank `D`, squared vector error is at most `2 D ε + 4 τ`. -/
theorem exists_supported_unitary_norm_sub_sq_le_linear {ψ φ : EuclideanSpace ℂ (Config X)}
    (h : Disjoint P Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)
    {P₀ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hP₀ : IsStarProjection P₀)
    (hP : regionState ψ P = regionState φ P) {τ : ℝ}
    (hτ : ((1 - P₀) * regionState ψ P).trace.re ≤ τ) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X (P ∪ Q)ᶜ ∧
      ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤ 2 * P₀.rank * ε + 4 * τ := by
  obtain ⟨U, hu, hs, he⟩ := exists_supported_unitary_of_projected_product h hε hprod hP₀
  refine ⟨U, hu, hs, he.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (testCost_le_two_mul (min_le_left _ _)) hε
  · rw [← hP, Matrix.mul_add, trace_add, Complex.add_re]
    linarith

end ManyBody
