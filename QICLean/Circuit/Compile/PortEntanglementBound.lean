/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Schmidt.Rank
import QICLean.Circuit.Compile.PortCode
import QICLean.Circuit.Geometry.Port
import QICLean.Circuit.Geometry.Ring
import QICLean.ManyBody.Sites.Config

/-!
# Entanglement capacity of physical-port circuits

Across any bipartition `(A, Aᶜ)` of the sites of a circuit, every layer acts locally on each side
except at the cells crossing the cut. Grouping the crossing cells shows that applying one Kraus
operator of a layer multiplies the Schmidt rank across `A` by at most the product of the input and
output dimensions of the crossing sites inside `A` (`Layer.cutSchmidtRank_mulVec_le`). The same
bound holds for the adjoint of a layer, so a circuit cannot destroy entanglement faster than it
can create it (`Layer.cutSchmidtRank_conjTranspose_mulVec_le`).

On the ring with physical ports `Geometry.portRing N W`, whole-site cells never cross a site-level
cut `S₀ ×ˢ univ`, and every crossing port-pair cell puts a single port wire `(i, 0)` on the `S₀`
side. When every port wire lies outside the environment set `D` and has dimension at most `d`,
each layer of depth `0` leaves the Schmidt rank unchanged and each layer of depth `1` multiplies
it by at most `d ^ (2 * ringBoundaryCount N S₀)`. Consequently, any depth-`T` circuit on
`portRing N W` multiplies the Schmidt rank across `S₀ ×ˢ univ` by at most
`d ^ (2 * ringBoundaryCount N S₀ * T)`, regardless of the sizes of the onsite ancillas
(`Circuit.cutSchmidtRank_portRing_le`). Across a single site `{0}` on a ring of `N ≥ 2` sites,
`ringBoundaryCount N {0} = 2`, giving the factor `d ^ (4 * T)`.

In particular, if a `portRing` unitary dilation maps `ψ ⊗ e₀` to `φ ⊗ η` with `φ` a product state
across `S₀ ×ˢ univ`, then the input entanglement forces
`cutSchmidtRank (S₀ ×ˢ univ) ψ ≤ d ^ (2 * b * c.depth) * cutSchmidtRank (S₀ ×ˢ univ) η`
(`Circuit.cutSchmidtRank_env_lower_bound_of_portRing`), obstructing site-factorization of the
final environment whenever the input Schmidt rank exceeds `d ^ (2 * b * c.depth)` (and in
particular for any entangled input at depth `0`).

## Main definitions

* `QuantumCircuit.cutSchmidtRank` — the Schmidt rank of a many-body vector across a region `A`.
* `QuantumCircuit.ringBoundaryCount` — the number of ring bonds crossing a subset `S₀ ⊆ Fin N`.

## Main results

* `QuantumCircuit.Layer.cutSchmidtRank_mulVec_le`,
  `QuantumCircuit.Layer.cutSchmidtRank_conjTranspose_mulVec_le` — Schmidt-rank growth through one
  circuit layer and its adjoint.
* `QuantumCircuit.Circuit.cutSchmidtRank_portRing_le`,
  `QuantumCircuit.Circuit.cutSchmidtRank_portRing_conjTranspose_le` — `d ^ (2 * b * T)` capacity
  bounds on `Geometry.portRing N W`, independent of onsite ancilla dimensions.
* `QuantumCircuit.Circuit.cutSchmidtRank_env_lower_bound_of_portRing` — lower bound forcing an
  entangled, non-factorizable final environment `η`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8 (entanglement
  generation across a cut by local circuits with fixed physical ports and arbitrary onsite
  ancillas).
-/

open Matrix ManyBody

namespace QuantumCircuit

/-! ### Bipartite Schmidt rank across a cut -/

section CutRank

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The Schmidt rank of a many-body vector `ψ : Config X → ℂ` across the bipartition `(A, Aᶜ)`. -/
noncomputable def cutSchmidtRank {X : S → Type} [∀ s, Fintype (X s)]
    (A : Finset S) (ψ : Config X → ℂ) : ℕ :=
  Matrix.schmidtRank (fun p : RegionConfig X A × ComplConfig X A ↦ ψ ((cutEquiv X A).symm p))

/-- Rectangular sum-of-products rank bound: a sum over `ι` of terms `P t * C * (Q t)ᵀ` has rank
at most `|ι| * C.rank`. -/
private theorem rank_sum_mul_mul_transpose_le {ι m m' n n' : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Finite n']
    (P : ι → Matrix m' m ℂ) (Q : ι → Matrix n' n ℂ) (C : Matrix m n ℂ) :
    (∑ t : ι, P t * C * (Q t)ᵀ).rank ≤ Fintype.card ι * C.rank := by
  classical
  obtain ⟨U, V, hUV⟩ := Matrix.exists_mul_eq_of_rank_le (k := C.rank) C le_rfl
  let L : Matrix m' (ι × Fin C.rank) ℂ := Matrix.of fun i z ↦ (P z.1 * U) i z.2
  let R : Matrix (ι × Fin C.rank) n' ℂ := Matrix.of fun z j ↦ (V * (Q z.1)ᵀ) z.2 j
  have hfac : (∑ t : ι, P t * C * (Q t)ᵀ) = L * R := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, L, R, Matrix.of_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmul : P t * C * (Q t)ᵀ = (P t * U) * (V * (Q t)ᵀ) := by
      calc
        P t * C * (Q t)ᵀ = P t * (U * V) * (Q t)ᵀ := by rw [hUV]
        _ = (P t * U) * (V * (Q t)ᵀ) := by simp only [Matrix.mul_assoc]
    simpa only [Matrix.mul_apply] using congrFun (congrFun hmul i) j
  rw [hfac]
  refine (Matrix.rank_mul_le_left L R).trans ?_
  simpa only [Fintype.card_prod, Fintype.card_fin] using Matrix.rank_le_card_width L

/-- General bipartite rank bound for any matrix admitting a finite sum-of-products decomposition
across a cut `(A, Aᶜ)`. -/
private theorem cutSchmidtRank_mulVec_le_of_decomp {X Y : S → Type}
    [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)] (A : Finset S)
    (M : Matrix (Config Y) (Config X) ℂ) {ι : Type*} [Fintype ι]
    (P : ι → Matrix (RegionConfig Y A) (RegionConfig X A) ℂ)
    (Q : ι → Matrix (ComplConfig Y A) (ComplConfig X A) ℂ)
    (hM : ∀ (yA : RegionConfig Y A) (yC : ComplConfig Y A)
      (xA : RegionConfig X A) (xC : ComplConfig X A),
      M ((cutEquiv Y A).symm (yA, yC)) ((cutEquiv X A).symm (xA, xC)) =
        ∑ t : ι, P t yA xA * Q t yC xC)
    (ψ : Config X → ℂ) :
    cutSchmidtRank A (M *ᵥ ψ) ≤ Fintype.card ι * cutSchmidtRank A ψ := by
  let C : Matrix (RegionConfig X A) (ComplConfig X A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦ ψ ((cutEquiv X A).symm p))
  have hcoeff : Matrix.schmidtCoeffMatrix (fun p : RegionConfig Y A × ComplConfig Y A ↦
      (M *ᵥ ψ) ((cutEquiv Y A).symm p)) = ∑ t : ι, P t * C * (Q t)ᵀ := by
    ext yA yC
    simp only [Matrix.schmidtCoeffMatrix_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [← (cutEquiv X A).symm.sum_comp, Fintype.sum_prod_type]
    have hstep1 :
        ∑ xA : RegionConfig X A, ∑ xC : ComplConfig X A,
            M ((cutEquiv Y A).symm (yA, yC)) ((cutEquiv X A).symm (xA, xC)) *
              ψ ((cutEquiv X A).symm (xA, xC)) =
          ∑ xA : RegionConfig X A, ∑ t : ι, ∑ xC : ComplConfig X A,
            P t yA xA * ψ ((cutEquiv X A).symm (xA, xC)) * Q t yC xC := by
      refine Finset.sum_congr rfl fun xA _ ↦ ?_
      have hin :
          ∑ xC : ComplConfig X A,
              M ((cutEquiv Y A).symm (yA, yC)) ((cutEquiv X A).symm (xA, xC)) *
                ψ ((cutEquiv X A).symm (xA, xC)) =
            ∑ xC : ComplConfig X A, ∑ t : ι,
              P t yA xA * ψ ((cutEquiv X A).symm (xA, xC)) * Q t yC xC := by
        refine Finset.sum_congr rfl fun xC _ ↦ ?_
        rw [hM yA yC xA xC, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hin, Finset.sum_comm]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xC _ ↦ ?_
    rw [Finset.sum_mul]
    rfl
  change (Matrix.schmidtCoeffMatrix _).rank ≤ Fintype.card ι * C.rank
  rw [hcoeff]
  exact rank_sum_mul_mul_transpose_le P Q C

omit [Fintype S] in
/-- A product across the cut `(A, Aᶜ)` has Schmidt rank at most `1`. -/
theorem cutSchmidtRank_factor_le_one {X : S → Type} [∀ s, Fintype (X s)] (A : Finset S)
    (u : RegionConfig X A → ℂ) (v : ComplConfig X A → ℂ) :
    cutSchmidtRank A (fun x ↦ u (fun s ↦ x s.val) * v (fun s ↦ x s.val)) ≤ 1 := by
  have heq : (fun p : RegionConfig X A × ComplConfig X A ↦
      u (fun s ↦ (cutEquiv X A).symm p s.val) * v (fun s ↦ (cutEquiv X A).symm p s.val)) =
      fun p ↦ u p.1 * v p.2 := by
    funext ⟨a, b⟩
    congr 1
    · congr 1; funext s; exact cutEquiv_symm_apply_mem a b s.property
    · congr 1; funext s; exact cutEquiv_symm_apply_not_mem a b s.property
  rw [cutSchmidtRank, heq]
  exact Matrix.schmidtRank_product_le_one u v

/-- A sitewise product vector has Schmidt rank at most `1` across every cut. -/
theorem cutSchmidtRank_piProduct_le_one {X : S → Type} [∀ s, Fintype (X s)] (A : Finset S)
    (v : ∀ s : S, X s → ℂ) :
    cutSchmidtRank A (fun x ↦ ∏ s : S, v s (x s)) ≤ 1 := by
  have hprod : (fun x : Config X ↦ ∏ s : S, v s (x s)) =
      fun x ↦ (∏ s : {s // s ∈ A}, v s.val (x s.val)) *
        (∏ s : {s // s ∉ A}, v s.val (x s.val)) := by
    funext x
    convert (Fintype.prod_subtype_mul_prod_subtype (p := (· ∈ A)) (fun s ↦ v s (x s))).symm
  rw [hprod]
  exact cutSchmidtRank_factor_le_one A (fun a ↦ ∏ s : {s // s ∈ A}, v s.val (a s))
    (fun b ↦ ∏ s : {s // s ∉ A}, v s.val (b s))

omit [Fintype S] in
/-- Tensoring a vector with a nonzero environment does not decrease its Schmidt rank across any
cut `A`. -/
theorem cutSchmidtRank_le_tensor [Finite S] {X E : S → Type} [∀ s, Fintype (X s)]
    [∀ s, Fintype (E s)]
    (A : Finset S) (ψ : Config X → ℂ) (η : Config E → ℂ) (hη : η ≠ 0) :
    cutSchmidtRank A ψ ≤
      cutSchmidtRank (X := fun s ↦ X s × E s) A
        (fun w ↦ ψ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hex : ∃ e : Config E, η e ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (funext h)
  obtain ⟨e₀, he₀⟩ := hex
  let eA : RegionConfig E A := fun s ↦ e₀ s.val
  let eC : ComplConfig E A := fun s ↦ e₀ s.val
  let injA : RegionConfig X A → RegionConfig (fun s ↦ X s × E s) A :=
    fun xA s ↦ (xA s, eA s)
  let injC : ComplConfig X A → ComplConfig (fun s ↦ X s × E s) A :=
    fun xC s ↦ (xC s, eC s)
  let M : Matrix (RegionConfig (fun s ↦ X s × E s) A)
      (ComplConfig (fun s ↦ X s × E s) A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦
      ψ (fun s ↦ ((cutEquiv (fun s ↦ X s × E s) A).symm p s).1) *
        η (fun s ↦ ((cutEquiv (fun s ↦ X s × E s) A).symm p s).2))
  let C : Matrix (RegionConfig X A) (ComplConfig X A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦ ψ ((cutEquiv X A).symm p))
  let L : Matrix (RegionConfig X A) (RegionConfig (fun s ↦ X s × E s) A) ℂ :=
    Matrix.of fun xA wA ↦ if wA = injA xA then (η e₀)⁻¹ else 0
  let R : Matrix (ComplConfig (fun s ↦ X s × E s) A) (ComplConfig X A) ℂ :=
    Matrix.of fun wC xC ↦ if wC = injC xC then 1 else 0
  have hfac : C = L * M * R := by
    ext xA xC
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
    have hfst : (fun s ↦ ((cutEquiv (fun s ↦ X s × E s) A).symm (injA xA, injC xC) s).1) =
        (cutEquiv X A).symm (xA, xC) := by
      funext s
      by_cases hs : s ∈ A
      · rw [cutEquiv_symm_apply_mem _ _ hs, cutEquiv_symm_apply_mem _ _ hs]
      · rw [cutEquiv_symm_apply_not_mem _ _ hs, cutEquiv_symm_apply_not_mem _ _ hs]
    have hsnd : (fun s ↦ ((cutEquiv (fun s ↦ X s × E s) A).symm (injA xA, injC xC) s).2) = e₀ := by
      funext s
      by_cases hs : s ∈ A
      · rw [cutEquiv_symm_apply_mem _ _ hs]
      · rw [cutEquiv_symm_apply_not_mem _ _ hs]
    change ψ ((cutEquiv X A).symm (xA, xC)) =
      (η e₀)⁻¹ * (ψ (fun s ↦ ((cutEquiv (fun s ↦ X s × E s) A).symm (injA xA, injC xC) s).1) *
        η (fun s ↦ ((cutEquiv (fun s ↦ X s × E s) A).symm (injA xA, injC xC) s).2))
    rw [hfst, hsnd, mul_comm (ψ _), ← mul_assoc, inv_mul_cancel₀ he₀, one_mul]
  change C.rank ≤ M.rank
  rw [hfac]
  exact (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)

omit [Fintype S] in
/-- Tensoring a vector `η` with a vector `φ` of Schmidt rank at most `1` across `A` does not
increase the Schmidt rank beyond `cutSchmidtRank A η`. -/
theorem cutSchmidtRank_tensor_le_of_le_one [Finite S] {Z F : S → Type}
    [∀ s, Fintype (Z s)] [∀ s, Fintype (F s)] (A : Finset S)
    (φ : Config Z → ℂ) (hφ : cutSchmidtRank A φ ≤ 1) (η : Config F → ℂ) :
    cutSchmidtRank (X := fun s ↦ Z s × F s) A
      (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) ≤ cutSchmidtRank A η := by
  classical
  let Cφ : Matrix (RegionConfig Z A) (ComplConfig Z A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦ φ ((cutEquiv Z A).symm p))
  let Cη : Matrix (RegionConfig F A) (ComplConfig F A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦ η ((cutEquiv F A).symm p))
  obtain ⟨u, v, huv⟩ := Matrix.exists_mul_eq_of_rank_le (k := 1) Cφ hφ
  obtain ⟨P, Q, hPQ⟩ := Matrix.exists_mul_eq_of_rank_le (k := Cη.rank) Cη le_rfl
  let L : Matrix (RegionConfig (fun s ↦ Z s × F s) A) (Fin Cη.rank) ℂ :=
    Matrix.of fun wA k ↦ u (fun s ↦ (wA s).1) 0 * P (fun s ↦ (wA s).2) k
  let R : Matrix (Fin Cη.rank) (ComplConfig (fun s ↦ Z s × F s) A) ℂ :=
    Matrix.of fun k wC ↦ v 0 (fun s ↦ (wC s).1) * Q k (fun s ↦ (wC s).2)
  have hfac : Matrix.schmidtCoeffMatrix (fun p : RegionConfig (fun s ↦ Z s × F s) A ×
      ComplConfig (fun s ↦ Z s × F s) A ↦
      φ (fun s ↦ ((cutEquiv (fun s ↦ Z s × F s) A).symm p s).1) *
        η (fun s ↦ ((cutEquiv (fun s ↦ Z s × F s) A).symm p s).2)) = L * R := by
    ext wA wC
    have hfst : (fun s ↦ ((cutEquiv (fun s ↦ Z s × F s) A).symm (wA, wC) s).1) =
        (cutEquiv Z A).symm (fun s ↦ (wA s).1, fun s ↦ (wC s).1) := by
      funext s
      by_cases hs : s ∈ A
      · rw [cutEquiv_symm_apply_mem _ _ hs, cutEquiv_symm_apply_mem _ _ hs]
      · rw [cutEquiv_symm_apply_not_mem _ _ hs, cutEquiv_symm_apply_not_mem _ _ hs]
    have hsnd : (fun s ↦ ((cutEquiv (fun s ↦ Z s × F s) A).symm (wA, wC) s).2) =
        (cutEquiv F A).symm (fun s ↦ (wA s).2, fun s ↦ (wC s).2) := by
      funext s
      by_cases hs : s ∈ A
      · rw [cutEquiv_symm_apply_mem _ _ hs, cutEquiv_symm_apply_mem _ _ hs]
      · rw [cutEquiv_symm_apply_not_mem _ _ hs, cutEquiv_symm_apply_not_mem _ _ hs]
    have hφval : φ ((cutEquiv Z A).symm (fun s ↦ (wA s).1, fun s ↦ (wC s).1)) =
        u (fun s ↦ (wA s).1) 0 * v 0 (fun s ↦ (wC s).1) := by
      have h := congrFun (congrFun huv (fun s ↦ (wA s).1)) (fun s ↦ (wC s).1)
      simpa [Cφ, Matrix.mul_apply] using h.symm
    have hηval : η ((cutEquiv F A).symm (fun s ↦ (wA s).2, fun s ↦ (wC s).2)) =
        ∑ k : Fin Cη.rank, P (fun s ↦ (wA s).2) k * Q k (fun s ↦ (wC s).2) := by
      have h := congrFun (congrFun hPQ (fun s ↦ (wA s).2)) (fun s ↦ (wC s).2)
      simpa [Cη, Matrix.mul_apply] using h.symm
    simp only [Matrix.schmidtCoeffMatrix_apply, Matrix.mul_apply, L, R, Matrix.of_apply]
    rw [hfst, hsnd, hφval, hηval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  change (Matrix.schmidtCoeffMatrix _).rank ≤ Cη.rank
  rw [hfac]
  refine (Matrix.rank_mul_le_left L R).trans ?_
  simpa only [Fintype.card_fin] using Matrix.rank_le_card_width L

/-- Sitewise embeddings preserve Schmidt rank across every cut. -/
theorem cutSchmidtRank_basisInclusion_eq {X Y : S → Type} [∀ s, Fintype (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (A : Finset S) (e : ∀ s, X s ↪ Y s) (ψ : Config X → ℂ) :
    cutSchmidtRank A (basisInclusion (Function.Embedding.piCongrRight e) *ᵥ ψ) =
      cutSchmidtRank A ψ := by
  classical
  let fA : RegionConfig X A ↪ RegionConfig Y A :=
    { toFun := fun xA s ↦ e s.val (xA s)
      inj' := fun x₁ x₂ h ↦ funext fun s ↦ (e s.val).injective (congrFun h s) }
  let fC : ComplConfig X A ↪ ComplConfig Y A :=
    { toFun := fun xC s ↦ e s.val (xC s)
      inj' := fun x₁ x₂ h ↦ funext fun s ↦ (e s.val).injective (congrFun h s) }
  let Cψ : Matrix (RegionConfig X A) (ComplConfig X A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦ ψ ((cutEquiv X A).symm p))
  let Cemb : Matrix (RegionConfig Y A) (ComplConfig Y A) ℂ :=
    Matrix.schmidtCoeffMatrix (fun p ↦
      (basisInclusion (Function.Embedding.piCongrRight e) *ᵥ ψ) ((cutEquiv Y A).symm p))
  have hC : Cemb = basisInclusion fA * Cψ * (basisInclusion fC)ᵀ := by
    ext yA yC
    have hmul : (basisInclusion (Function.Embedding.piCongrRight e) *ᵥ ψ)
        ((cutEquiv Y A).symm (yA, yC)) =
        ∑ x : Config X, (if (cutEquiv Y A).symm (yA, yC) =
            (fun s ↦ e s (x s)) then 1 else 0) * ψ x := by
      simp only [Matrix.mulVec, dotProduct, basisInclusion, Matrix.submatrix_apply,
        Matrix.one_apply, id_eq]
      rfl
    have hrhs : (basisInclusion fA * Cψ * (basisInclusion fC)ᵀ) yA yC =
        ∑ xA : RegionConfig X A, ∑ xC : ComplConfig X A,
          (if yA = fA xA then (1 : ℂ) else 0) * ψ ((cutEquiv X A).symm (xA, xC)) *
            (if yC = fC xC then 1 else 0) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, basisInclusion, Matrix.submatrix_apply,
        Matrix.one_apply, id_eq, Cψ, Matrix.schmidtCoeffMatrix_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xA _ ↦ ?_
      rw [Finset.sum_mul]
    change (basisInclusion (Function.Embedding.piCongrRight e) *ᵥ ψ)
      ((cutEquiv Y A).symm (yA, yC)) = _
    rw [hmul, hrhs, ← (cutEquiv X A).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xA _ ↦ Finset.sum_congr rfl fun xC _ ↦ ?_
    have hiff : (cutEquiv Y A).symm (yA, yC) = (fun s ↦ e s ((cutEquiv X A).symm (xA, xC) s)) ↔
        yA = fA xA ∧ yC = fC xC := by
      constructor
      · intro h
        refine ⟨funext fun s ↦ ?_, funext fun s ↦ ?_⟩
        · have hs := congrFun h s.val
          rw [cutEquiv_symm_apply_mem _ _ s.property, cutEquiv_symm_apply_mem _ _ s.property] at hs
          exact hs
        · have hs := congrFun h s.val
          rw [cutEquiv_symm_apply_not_mem _ _ s.property,
            cutEquiv_symm_apply_not_mem _ _ s.property] at hs
          exact hs
      · rintro ⟨rfl, rfl⟩
        funext s
        by_cases hs : s ∈ A
        · rw [cutEquiv_symm_apply_mem _ _ hs, cutEquiv_symm_apply_mem _ _ hs]; rfl
        · rw [cutEquiv_symm_apply_not_mem _ _ hs, cutEquiv_symm_apply_not_mem _ _ hs]; rfl
    by_cases h1 : yA = fA xA <;> by_cases h2 : yC = fC xC
    · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right (fun h ↦ h2 (hiff.mp h).2), ite_eq_right h2]
      ring
    · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).1), ite_eq_right h1]
      ring
    · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).1), ite_eq_right h1]
      ring
  change Cemb.rank = Cψ.rank
  refine le_antisymm ?_ ?_
  · rw [hC]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hback : Cψ = (basisInclusion fA)ᴴ * Cemb * ((basisInclusion fC)ᴴ)ᵀ := by
      rw [hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basisInclusion_isIsometry fA,
        Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
        show ((basisInclusion fC)ᴴ : Matrix _ _ ℂ) * basisInclusion fC = 1 from
          basisInclusion_isIsometry fC, Matrix.transpose_one, Matrix.mul_one]
    rw [hback]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end CutRank

/-! ### Schmidt-rank growth through one layer -/

section LayerBound

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]

/-- The cells of a layer `L` that cross the cut `A` (meet both `A` and `Aᶜ`). -/
def layerCrossingCells {X Y : S → Type} (L : Layer Γ G X Y)
    (A : Finset S) : Finset Γ.Cell :=
  L.cells.filter fun b ↦ (∃ s ∈ Γ.cell b, s ∈ A) ∧ ∃ s ∈ Γ.cell b, s ∉ A

omit [Fintype S] [GateFamily G] in
private theorem mem_layerCrossingCells {X Y : S → Type} {L : Layer Γ G X Y} {A : Finset S}
    {b : Γ.Cell} :
    b ∈ layerCrossingCells L A ↔
      b ∈ L.cells ∧ (∃ s ∈ Γ.cell b, s ∈ A) ∧ ∃ s ∈ Γ.cell b, s ∉ A :=
  Finset.mem_filter

/-- The sites of `A` lying inside at least one crossing cell of `L`. -/
def layerCrossingLeft {X Y : S → Type} (L : Layer Γ G X Y)
    (A : Finset S) : Finset S :=
  (layerCrossingCells L A).biUnion Γ.cell ∩ A

omit [Fintype S] [GateFamily G] in
/-- The cells of a layer split disjointly into those inside `A`, those disjoint from `A`, and
those crossing the cut `(A, Aᶜ)`. -/
private theorem layer_cells_partition {X Y : S → Type} (L : Layer Γ G X Y) (A : Finset S) :
    L.cells = L.cells.filter (fun b ↦ Γ.cell b ⊆ A) ∪
        (L.cells.filter (fun b ↦ ¬ Γ.cell b ⊆ A ∧ Disjoint (Γ.cell b) A) ∪
          layerCrossingCells L A) ∧
      Disjoint (L.cells.filter fun b ↦ Γ.cell b ⊆ A)
        (L.cells.filter (fun b ↦ ¬ Γ.cell b ⊆ A ∧ Disjoint (Γ.cell b) A) ∪
          layerCrossingCells L A) ∧
      Disjoint (L.cells.filter fun b ↦ ¬ Γ.cell b ⊆ A ∧ Disjoint (Γ.cell b) A)
        (layerCrossingCells L A) := by
  let Cin : Finset Γ.Cell := L.cells.filter fun b ↦ Γ.cell b ⊆ A
  let Cout : Finset Γ.Cell := L.cells.filter fun b ↦ ¬ Γ.cell b ⊆ A ∧ Disjoint (Γ.cell b) A
  let Ccross : Finset Γ.Cell := layerCrossingCells L A
  change L.cells = Cin ∪ (Cout ∪ Ccross) ∧ Disjoint Cin (Cout ∪ Ccross) ∧ Disjoint Cout Ccross
  have hpart : ∀ b ∈ L.cells,
      (b ∈ Cin ∧ b ∉ Cout ∧ b ∉ Ccross) ∨
      (b ∉ Cin ∧ b ∈ Cout ∧ b ∉ Ccross) ∨
      (b ∉ Cin ∧ b ∉ Cout ∧ b ∈ Ccross) := by
    intro b hb
    by_cases hsub : Γ.cell b ⊆ A
    · left
      refine ⟨Finset.mem_filter.mpr ⟨hb, hsub⟩, ?_, ?_⟩
      · simp [Cout, hsub]
      · intro hc
        obtain ⟨-, -, s, hs, hsA⟩ := Finset.mem_filter.mp hc
        exact hsA (hsub hs)
    · by_cases hdisj : Disjoint (Γ.cell b) A
      · right; left
        refine ⟨by simp [Cin, hsub], Finset.mem_filter.mpr ⟨hb, hsub, hdisj⟩, ?_⟩
        intro hc
        obtain ⟨-, ⟨s, hs, hsA⟩, -⟩ := Finset.mem_filter.mp hc
        exact Finset.disjoint_left.mp hdisj hs hsA
      · right; right
        refine ⟨by simp [Cin, hsub], by simp [Cout, hdisj], ?_⟩
        rw [Finset.not_subset] at hsub
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨s₂, hs₂, hs₂A⟩ := hsub
        obtain ⟨s₁, hs₁, hs₁A⟩ := hdisj
        exact Finset.mem_filter.mpr ⟨hb, ⟨s₁, hs₁, hs₁A⟩, ⟨s₂, hs₂, hs₂A⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · ext b
    constructor
    · intro hb
      rcases hpart b hb with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
    · intro hb
      rcases Finset.mem_union.mp hb with h | h
      · exact (Finset.mem_filter.mp h).1
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
  · rw [Finset.disjoint_left]
    intro b hb hbc
    rcases hpart b (Finset.mem_filter.mp hb).1 with ⟨_, hno1, hno2⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
    · rcases Finset.mem_union.mp hbc with h | h
      · exact hno1 h
      · exact hno2 h
    · exact hno hb
    · exact hno hb
  · rw [Finset.disjoint_left]
    intro b hb hbc
    rcases hpart b (Finset.mem_filter.mp hb).1 with ⟨_, hno, _⟩ | ⟨_, _, hno⟩ | ⟨_, hno, _⟩
    · exact hno hb
    · exact hno hbc
    · exact hno hb

/-- The onsite factor of a layer Kraus operator splits across the cut `(A, Aᶜ)`. -/
private theorem layer_onsite_prod_split {X Y : S → Type} (L : Layer Γ G X Y) (i : L.Index)
    (A : Finset S) (yA : RegionConfig Y A) (yC : ComplConfig Y A) (xA : RegionConfig X A)
    (xC : ComplConfig X A) :
    ∏ s : L.Free, (L.onsite s).op (i.2 s) ((cutEquiv Y A).symm (yA, yC) s)
        ((cutEquiv X A).symm (xA, xC) s) =
      (∏ s : {s : L.Free // s.val ∈ A},
        (L.onsite s.val).op (i.2 s.val) (yA ⟨s.val.val, s.property⟩)
          (xA ⟨s.val.val, s.property⟩)) *
      (∏ s : {s : L.Free // s.val ∉ A},
        (L.onsite s.val).op (i.2 s.val) (yC ⟨s.val.val, s.property⟩)
          (xC ⟨s.val.val, s.property⟩)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun s : L.Free ↦ s.val ∈ A)]
  congr 1
  · refine Fintype.prod_congr _ _ fun s ↦ ?_
    rw [cutEquiv_symm_apply_mem yA yC s.property, cutEquiv_symm_apply_mem xA xC s.property]
  · refine Fintype.prod_congr _ _ fun s ↦ ?_
    rw [cutEquiv_symm_apply_not_mem yA yC s.property,
      cutEquiv_symm_apply_not_mem xA xC s.property]

/-- **Schmidt-rank growth through a single layer.** Applying one Kraus operator of a layer `L`
multiplies the Schmidt rank across `A` by at most the product of the input and output dimensions
of the crossing sites on the `A` side. In particular, a layer with no cells crossing `A` does not
increase the Schmidt rank across `A`.

Source: arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8. -/
theorem Layer.cutSchmidtRank_mulVec_le (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (i : L.Index) (A : Finset S) (ψ : Config X → ℂ) :
    cutSchmidtRank A (L.kraus ev i *ᵥ ψ) ≤
      (∏ s ∈ layerCrossingLeft L A, Nat.card (Y s)) *
        (∏ s ∈ layerCrossingLeft L A, Nat.card (X s)) *
          cutSchmidtRank A ψ := by
  let Cin : Finset Γ.Cell := L.cells.filter fun b ↦ Γ.cell b ⊆ A
  let Cout : Finset Γ.Cell := L.cells.filter fun b ↦ ¬ Γ.cell b ⊆ A ∧ Disjoint (Γ.cell b) A
  let Ccross : Finset Γ.Cell := layerCrossingCells L A
  let DL : Finset S := layerCrossingLeft L A
  obtain ⟨hcells_union, hdisj1, hdisj2⟩ :
      L.cells = Cin ∪ (Cout ∪ Ccross) ∧ Disjoint Cin (Cout ∪ Ccross) ∧ Disjoint Cout Ccross :=
    layer_cells_partition L A
  let Lin (yA : RegionConfig Y A) (xA : RegionConfig X A) : ℂ :=
    (∏ b : Cin,
      let hb := (Finset.mem_filter.mp b.property).1
      let hsub := (Finset.mem_filter.mp b.property).2
      ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩)
        (fun v ↦ yA ⟨v.val, hsub v.property⟩) (fun v ↦ xA ⟨v.val, hsub v.property⟩)) *
    (∏ s : {s : L.Free // s.val ∈ A},
      (L.onsite s.val).op (i.2 s.val) (yA ⟨s.val.val, s.property⟩) (xA ⟨s.val.val, s.property⟩))
  let Lout (yC : ComplConfig Y A) (xC : ComplConfig X A) : ℂ :=
    (∏ b : Cout,
      let hb := (Finset.mem_filter.mp b.property).1
      let hdisj := (Finset.mem_filter.mp b.property).2.2
      ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩)
        (fun v ↦ yC ⟨v.val, Finset.disjoint_left.mp hdisj v.property⟩)
        (fun v ↦ xC ⟨v.val, Finset.disjoint_left.mp hdisj v.property⟩)) *
    (∏ s : {s : L.Free // s.val ∉ A},
      (L.onsite s.val).op (i.2 s.val) (yC ⟨s.val.val, s.property⟩) (xC ⟨s.val.val, s.property⟩))
  let ι := RegionConfig Y DL × RegionConfig X DL
  let P : ι → Matrix (RegionConfig Y A) (RegionConfig X A) ℂ := fun t yA xA ↦
    if (fun s : {s // s ∈ DL} ↦ yA ⟨s.val, (Finset.mem_inter.mp s.property).2⟩) = t.1 ∧
       (fun s : {s // s ∈ DL} ↦ xA ⟨s.val, (Finset.mem_inter.mp s.property).2⟩) = t.2
    then Lin yA xA else 0
  let Q : ι → Matrix (ComplConfig Y A) (ComplConfig X A) ℂ := fun t yC xC ↦
    Lout yC xC * ∏ b : Ccross,
      let hb := (Finset.mem_filter.mp b.property).1
      ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩)
        (fun v ↦ if hv : v.val ∈ A then
          t.1 ⟨v.val, Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨b.val, b.property, v.property⟩, hv⟩⟩
          else yC ⟨v.val, hv⟩)
        (fun v ↦ if hv : v.val ∈ A then
          t.2 ⟨v.val, Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨b.val, b.property, v.property⟩, hv⟩⟩
          else xC ⟨v.val, hv⟩)
  have hdecomp : ∀ (yA : RegionConfig Y A) (yC : ComplConfig Y A)
      (xA : RegionConfig X A) (xC : ComplConfig X A),
      L.kraus ev i ((cutEquiv Y A).symm (yA, yC)) ((cutEquiv X A).symm (xA, xC)) =
        ∑ t : ι, P t yA xA * Q t yC xC := by
    intro yA yC xA xC
    let t₀ : ι := (fun s ↦ yA ⟨s.val, (Finset.mem_inter.mp s.property).2⟩,
      fun s ↦ xA ⟨s.val, (Finset.mem_inter.mp s.property).2⟩)
    have hsum : ∑ t : ι, P t yA xA * Q t yC xC = Lin yA xA * Q t₀ yC xC := by
      rw [Finset.sum_eq_single t₀]
      · simp [P, t₀]
      · intro t _ ht
        have hne :
            ¬ ((fun s : {s // s ∈ DL} ↦ yA ⟨s.val, (Finset.mem_inter.mp s.property).2⟩) = t.1 ∧
              (fun s : {s // s ∈ DL} ↦ xA ⟨s.val, (Finset.mem_inter.mp s.property).2⟩) = t.2) := by
          rintro ⟨h1, h2⟩
          exact ht (Prod.ext h1.symm h2.symm)
        simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Layer.kraus_apply]
    set y := (cutEquiv Y A).symm (yA, yC)
    set x := (cutEquiv X A).symm (xA, xC)
    have hcell_split :
        ∏ b : L.cells, ev (L.gate b) (i.1 b) (fun v ↦ y v) (fun v ↦ x v) =
          (∏ b : Cin,
            let hb := (Finset.mem_filter.mp b.property).1
            ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) *
          ((∏ b : Cout,
            let hb := (Finset.mem_filter.mp b.property).1
            ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) *
           (∏ b : Ccross,
            let hb := (Finset.mem_filter.mp b.property).1
            ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v))) := by
      let f : Γ.Cell → ℂ := fun b ↦ if hb : b ∈ L.cells then
        ev (L.gate ⟨b, hb⟩) (i.1 ⟨b, hb⟩) (fun v ↦ y v) (fun v ↦ x v) else 1
      have hL : ∏ b : L.cells, ev (L.gate b) (i.1 b) (fun v ↦ y v) (fun v ↦ x v) =
          ∏ b ∈ L.cells, f b := by
        rw [← Finset.prod_coe_sort L.cells f]
        exact Fintype.prod_congr _ _ fun b ↦ by simp [f, b.property]
      have hCin : (∏ b : Cin,
            let hb := (Finset.mem_filter.mp b.property).1
            ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) =
          ∏ b ∈ Cin, f b := by
        rw [← Finset.prod_coe_sort Cin f]
        exact Fintype.prod_congr _ _ fun b ↦ by
          simp [f, (Finset.mem_filter.mp b.property).1]
      have hCout : (∏ b : Cout,
            let hb := (Finset.mem_filter.mp b.property).1
            ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) =
          ∏ b ∈ Cout, f b := by
        rw [← Finset.prod_coe_sort Cout f]
        exact Fintype.prod_congr _ _ fun b ↦ by
          simp [f, (Finset.mem_filter.mp b.property).1]
      have hCcross : (∏ b : Ccross,
            let hb := (Finset.mem_filter.mp b.property).1
            ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) =
          ∏ b ∈ Ccross, f b := by
        rw [← Finset.prod_coe_sort Ccross f]
        exact Fintype.prod_congr _ _ fun b ↦ by
          simp [f, (Finset.mem_filter.mp b.property).1]
      rw [hL, hCin, hCout, hCcross, hcells_union, Finset.prod_union hdisj1,
        Finset.prod_union hdisj2]
    have hfree_split :
        ∏ s : L.Free, (L.onsite s).op (i.2 s) (y s) (x s) =
          (∏ s : {s : L.Free // s.val ∈ A},
            (L.onsite s.val).op (i.2 s.val) (yA ⟨s.val.val, s.property⟩)
              (xA ⟨s.val.val, s.property⟩)) *
          (∏ s : {s : L.Free // s.val ∉ A},
            (L.onsite s.val).op (i.2 s.val) (yC ⟨s.val.val, s.property⟩)
              (xC ⟨s.val.val, s.property⟩)) :=
      layer_onsite_prod_split L i A yA yC xA xC
    have hCin_eq : (∏ b : Cin,
        let hb := (Finset.mem_filter.mp b.property).1
        ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) =
        ∏ b : Cin,
          let hb := (Finset.mem_filter.mp b.property).1
          let hsub := (Finset.mem_filter.mp b.property).2
          ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩)
            (fun v ↦ yA ⟨v.val, hsub v.property⟩) (fun v ↦ xA ⟨v.val, hsub v.property⟩) := by
      refine Fintype.prod_congr _ _ fun b ↦ ?_
      have hsub := (Finset.mem_filter.mp b.property).2
      exact congrArg₂ (ev (L.gate ⟨b.val, (Finset.mem_filter.mp b.property).1⟩)
          (i.1 ⟨b.val, (Finset.mem_filter.mp b.property).1⟩))
        (funext fun v ↦ cutEquiv_symm_apply_mem yA yC (hsub v.property))
        (funext fun v ↦ cutEquiv_symm_apply_mem xA xC (hsub v.property))
    have hCout_eq : (∏ b : Cout,
        let hb := (Finset.mem_filter.mp b.property).1
        ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) =
        ∏ b : Cout,
          let hb := (Finset.mem_filter.mp b.property).1
          let hdisj := (Finset.mem_filter.mp b.property).2.2
          ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩)
            (fun v ↦ yC ⟨v.val, Finset.disjoint_left.mp hdisj v.property⟩)
            (fun v ↦ xC ⟨v.val, Finset.disjoint_left.mp hdisj v.property⟩) := by
      refine Fintype.prod_congr _ _ fun b ↦ ?_
      have hdisj := (Finset.mem_filter.mp b.property).2.2
      exact congrArg₂ (ev (L.gate ⟨b.val, (Finset.mem_filter.mp b.property).1⟩)
          (i.1 ⟨b.val, (Finset.mem_filter.mp b.property).1⟩))
        (funext fun v ↦
          cutEquiv_symm_apply_not_mem yA yC (Finset.disjoint_left.mp hdisj v.property))
        (funext fun v ↦
          cutEquiv_symm_apply_not_mem xA xC (Finset.disjoint_left.mp hdisj v.property))
    have hCcross_eq : (∏ b : Ccross,
        let hb := (Finset.mem_filter.mp b.property).1
        ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩) (fun v ↦ y v) (fun v ↦ x v)) =
        ∏ b : Ccross,
          let hb := (Finset.mem_filter.mp b.property).1
          ev (L.gate ⟨b.val, hb⟩) (i.1 ⟨b.val, hb⟩)
            (fun v ↦ if hv : v.val ∈ A then
              t₀.1 ⟨v.val, Finset.mem_inter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨b.val, b.property, v.property⟩, hv⟩⟩
              else yC ⟨v.val, hv⟩)
            (fun v ↦ if hv : v.val ∈ A then
              t₀.2 ⟨v.val, Finset.mem_inter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨b.val, b.property, v.property⟩, hv⟩⟩
              else xC ⟨v.val, hv⟩) := by
      refine Fintype.prod_congr _ _ fun b ↦ congrArg₂
        (ev (L.gate ⟨b.val, (Finset.mem_filter.mp b.property).1⟩)
          (i.1 ⟨b.val, (Finset.mem_filter.mp b.property).1⟩)) ?_ ?_
      · funext v
        by_cases hv : v.val ∈ A
        · rw [dite_eq_left hv]; exact cutEquiv_symm_apply_mem yA yC hv
        · rw [dite_eq_right hv]; exact cutEquiv_symm_apply_not_mem yA yC hv
      · funext v
        by_cases hv : v.val ∈ A
        · rw [dite_eq_left hv]; exact cutEquiv_symm_apply_mem xA xC hv
        · rw [dite_eq_right hv]; exact cutEquiv_symm_apply_not_mem xA xC hv
    rw [hcell_split, hfree_split, hCin_eq, hCout_eq, hCcross_eq]
    dsimp only [Lin, Lout, Q]
    ring
  have hbound := cutSchmidtRank_mulVec_le_of_decomp A (L.kraus ev i) P Q hdecomp ψ
  have hcard : Fintype.card ι =
      (∏ s ∈ DL, Nat.card (Y s)) * (∏ s ∈ DL, Nat.card (X s)) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    congr 1 <;> rw [← Finset.prod_coe_sort DL] <;>
      exact Fintype.prod_congr _ _ fun s ↦ (Nat.card_eq_fintype_card).symm
  rw [hcard] at hbound
  exact hbound

/-- The same Schmidt-rank growth bound holds for the conjugate transpose of a layer's Kraus
operator (exchanging input and output bases). -/
theorem Layer.cutSchmidtRank_conjTranspose_mulVec_le (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (i : L.Index) (A : Finset S) (ψ : Config Y → ℂ) :
    cutSchmidtRank A ((L.kraus ev i)ᴴ *ᵥ ψ) ≤
      (∏ s ∈ layerCrossingLeft L A, Nat.card (X s)) *
        (∏ s ∈ layerCrossingLeft L A, Nat.card (Y s)) *
          cutSchmidtRank A ψ := by
  let L' : Layer Γ KrausGate Y X :=
    { cells := L.cells
      pairwiseDisjoint := L.pairwiseDisjoint
      gate := fun b ↦ KrausFamily.single (ev (L.gate b) (i.1 b))ᴴ
      onsite := fun s ↦ KrausFamily.single ((L.onsite s).op (i.2 s))ᴴ }
  let i' : L'.Index := (fun _ ↦ (), fun _ ↦ ())
  have hkraus : L'.kraus KrausGate.ev i' = (L.kraus ev i)ᴴ := by
    ext x y
    rw [Matrix.conjTranspose_apply, Layer.kraus_apply, Layer.kraus_apply, star_mul', star_prod,
      star_prod]
    rfl
  have hDL : layerCrossingLeft L' A = layerCrossingLeft L A := rfl
  rw [← hkraus]
  simpa only [hDL] using L'.cutSchmidtRank_mulVec_le KrausGate.ev i' A ψ

end LayerBound

/-! ### Physical-port ring entanglement capacity -/

section PortRingCapacity

variable {N W : ℕ} [NeZero W]

/-- The number of ring bonds `{i, i + 1}` crossing the bipartition `(S₀, S₀ᶜ)`. -/
def ringBoundaryCount (N : ℕ) (S₀ : Finset (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦
    (i ∈ S₀ ∧ finRotate N i ∉ S₀) ∨ (i ∉ S₀ ∧ finRotate N i ∈ S₀)).card

/-- A singleton `{0}` on a ring of `N ≥ 2` sites has exactly two boundary bonds. -/
theorem ringBoundaryCount_singleton_zero (hN : 2 ≤ N) :
    ringBoundaryCount N ({⟨0, by omega⟩} : Finset (Fin N)) = 2 := by
  have : NeZero N := ⟨by omega⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  have hlast_ne : last ≠ i₀ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, last] at this
    omega
  have h1 : (1 : Fin N).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hrot0 : finRotate N i₀ ≠ i₀ := by
    rw [finRotate_apply]
    intro h
    have hv := congrArg Fin.val h
    change (i₀.val + (1 : Fin N).val) % N = 0 at hv
    rw [h1, show i₀.val = 0 from rfl, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
    exact Nat.one_ne_zero hv
  have hrot_last : finRotate N last = i₀ := by
    rw [finRotate_apply]
    ext
    change (last.val + (1 : Fin N).val) % N = 0
    rw [h1, show last.val = N - 1 from rfl, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hset : (Finset.univ.filter fun i : Fin N ↦
      (i ∈ ({i₀} : Finset (Fin N)) ∧ finRotate N i ∉ ({i₀} : Finset (Fin N))) ∨
      (i ∉ ({i₀} : Finset (Fin N)) ∧ finRotate N i ∈ ({i₀} : Finset (Fin N)))) = {i₀, last} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, hrot⟩)
      · exact Or.inl rfl
      · right
        exact (finRotate N).injective (hrot.trans hrot_last.symm)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hrot0⟩
      · exact Or.inr ⟨hlast_ne, hrot_last⟩
  unfold ringBoundaryCount
  rw [hset, Finset.card_pair hlast_ne.symm]

/-- Every site in `layerCrossingLeft L (S₀ ×ˢ univ)` on `Geometry.portRing N W` is a port wire
`(i, 0)`, and the set has cardinality at most `ringBoundaryCount N S₀` (and is empty when
`L.depth = 0`). -/
private theorem portRing_layerCrossingLeft_spec
    {X Y : Fin N × Fin W → Type} (L : Layer (Geometry.portRing N W) KrausGate X Y)
    (S₀ : Finset (Fin N)) :
    (∀ w ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), w.2 = 0) ∧
    (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card ≤
      if L.depth = 0 then 0 else ringBoundaryCount N S₀ := by
  let A : Finset (Fin N × Fin W) := S₀ ×ˢ Finset.univ
  have hno_inl : ∀ i : Fin N, Sum.inl i ∉ layerCrossingCells L A := by
    intro i hi
    obtain ⟨-, ⟨w₁, hw₁, hw₁A⟩, ⟨w₂, hw₂, hw₂A⟩⟩ := mem_layerCrossingCells.mp hi
    simp only [Geometry.portRing_cell_inl, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, A] at hw₁ hw₂ hw₁A hw₂A
    exact hw₂A (hw₂.symm ▸ hw₁ ▸ hw₁A)
  have hport : ∀ w ∈ layerCrossingLeft L A, w.2 = 0 := by
    intro w hw
    obtain ⟨hbi, -⟩ := Finset.mem_inter.mp hw
    obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hbi
    rcases b with i | i
    · exact absurd hb (hno_inl i)
    · simp only [Geometry.portRing_cell_inr, Finset.mem_insert, Finset.mem_singleton] at hwb
      rcases hwb with rfl | rfl <;> rfl
  refine ⟨hport, ?_⟩
  by_cases hd : L.depth = 0
  · rw [ite_eq_left hd]
    suffices hemp : layerCrossingCells L A = ∅ by
      change (layerCrossingLeft L A).card ≤ 0
      rw [layerCrossingLeft, hemp, Finset.biUnion_empty, Finset.empty_inter, Finset.card_empty]
    refine Finset.eq_empty_of_forall_notMem fun b hb ↦ ?_
    rcases b with i | i
    · exact hno_inl i hb
    · have hmem : Sum.inr i ∈ L.cells := (mem_layerCrossingCells.mp hb).1
      have hpos : 0 < (Geometry.portRing N W).cost (Sum.inr i) := Nat.one_pos
      have hne : (L.cells.filter fun c ↦ 0 < (Geometry.portRing N W).cost c).Nonempty :=
        ⟨Sum.inr i, Finset.mem_filter.mpr ⟨hmem, hpos⟩⟩
      simp [Layer.depth, hne] at hd
  · rw [ite_eq_right hd]
    let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
      (i ∈ S₀ ∧ finRotate N i ∉ S₀) ∨ (i ∉ S₀ ∧ finRotate N i ∈ S₀)
    let pick : Fin N → Fin N × Fin W := fun i ↦
      if i ∈ S₀ then (i, 0) else (finRotate N i, 0)
    have hsub : layerCrossingLeft L A ⊆ B.image pick := by
      intro w hw
      obtain ⟨hbi, hwA⟩ := Finset.mem_inter.mp hw
      obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hbi
      rcases b with i | i
      · exact absurd hb (hno_inl i)
      · obtain ⟨-, ⟨w₁, hw₁, hw₁A⟩, ⟨w₂, hw₂, hw₂A⟩⟩ := mem_layerCrossingCells.mp hb
        simp only [Geometry.portRing_cell_inr, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_product, Finset.mem_univ, and_true, A] at hwb hwA hw₁ hw₁A hw₂ hw₂A
        have hiB : i ∈ B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
          · exact absurd hw₁A hw₂A
          · exact Or.inl ⟨hw₁A, hw₂A⟩
          · exact Or.inr ⟨hw₂A, hw₁A⟩
          · exact absurd hw₁A hw₂A
        refine Finset.mem_image.mpr ⟨i, hiB, ?_⟩
        rcases hwb with rfl | rfl
        · simp [pick, hwA]
        · have hi_not : i ∉ S₀ := by
            rcases (Finset.mem_filter.mp hiB).2 with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact absurd hwA hno
            · exact hno
          simp [pick, hi_not]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- One layer of `portRing N W` with port wires bounded by `d ≥ 1` multiplies the Schmidt rank
across `S₀ ×ˢ univ` by at most `(d ^ (2 * ringBoundaryCount N S₀)) ^ L.depth`. -/
private theorem portRing_layer_bound {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D)
    {X Y : Fin N × Fin W → Type}
    (hX : ∀ w ∈ Dᶜ, 0 < Nat.card (X w) ∧ Nat.card (X w) ≤ d)
    (hY : ∀ w ∈ Dᶜ, 0 < Nat.card (Y w) ∧ Nat.card (Y w) ≤ d)
    (L : Layer (Geometry.portRing N W) KrausGate X Y) (S₀ : Finset (Fin N)) :
    (∏ s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), Nat.card (Y s)) *
      (∏ s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), Nat.card (X s)) ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ L.depth := by
  obtain ⟨hport, hcard⟩ := portRing_layerCrossingLeft_spec L S₀
  have hprod : ∀ (Z : Fin N × Fin W → Type),
      (∀ w ∈ Dᶜ, 0 < Nat.card (Z w) ∧ Nat.card (Z w) ≤ d) →
      ∏ s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), Nat.card (Z s) ≤
        d ^ (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card := fun Z hZ ↦ by
    calc
      ∏ s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), Nat.card (Z s)
        ≤ ∏ _s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), d := by
          refine Finset.prod_le_prod fun s hs ↦ (hZ s ?_).2
          rw [Finset.mem_compl, show s = (s.1, 0) from Prod.ext rfl (hport s hs)]
          exact hportD s.1
      _ = d ^ (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card := by simp
  calc
    (∏ s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), Nat.card (Y s)) *
        (∏ s ∈ layerCrossingLeft L (S₀ ×ˢ Finset.univ), Nat.card (X s))
      ≤ d ^ (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card *
          d ^ (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card :=
        Nat.mul_le_mul (hprod Y hY) (hprod X hX)
    _ = d ^ (2 * (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card) := by
        rw [← pow_add, two_mul]
    _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ L.depth := by
        rw [← pow_mul]
        refine Nat.pow_le_pow_right hd ?_
        by_cases h0 : L.depth = 0
        · rw [ite_eq_left h0] at hcard
          omega
        · rw [ite_eq_right h0] at hcard
          have hpos : 1 ≤ L.depth := Nat.pos_of_ne_zero h0
          calc
            2 * (layerCrossingLeft L (S₀ ×ˢ Finset.univ)).card
              ≤ 2 * ringBoundaryCount N S₀ := Nat.mul_le_mul_left 2 hcard
            _ = 2 * ringBoundaryCount N S₀ * 1 := (Nat.mul_one _).symm
            _ ≤ 2 * ringBoundaryCount N S₀ * L.depth := Nat.mul_le_mul_left _ hpos

/-- **Entanglement-capacity bound on the physical-port ring (forward).** Let `c` be any circuit on
`Geometry.portRing N W` whose port wires `(i, 0)` lie outside `D` and have dimension at most
`d ≥ 1` throughout (`c.IsDimBounded Dᶜ d`), with arbitrary onsite ancilla dimensions on `D`.
Then along every branch `p : c.Index`, `c.kraus KrausGate.ev p` multiplies the Schmidt rank across
`S₀ ×ˢ univ` by at most `(d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth`.

Source: arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8. -/
theorem Circuit.cutSchmidtRank_portRing_le {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N)) :
    {X Z : Fin N × Fin W → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] →
    (c : Circuit (Geometry.portRing N W) KrausGate X Z) →
    c.IsDimBounded Dᶜ d →
    ∀ (p : c.Index) (ψ : Config X → ℂ),
      cutSchmidtRank (S₀ ×ˢ Finset.univ) (c.kraus KrausGate.ev p *ᵥ ψ) ≤
        (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
          cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ
  | _, _, i₁, _, i₂, Circuit.done _, _ => by
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
    intro p ψ
    rw [Circuit.kraus_done, Matrix.one_mulVec]
    change cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ 0 * cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ
    rw [pow_zero, one_mul]
  | _, _, _, _, _, Circuit.step L next, hdim => by
    rintro ⟨i, q⟩ ψ
    have hkraus : (Circuit.step L next).kraus KrausGate.ev ⟨i, q⟩ *ᵥ ψ =
        (next i).kraus KrausGate.ev q *ᵥ (L.kraus KrausGate.ev i *ᵥ ψ) := by
      rw [Circuit.kraus_step, ← Matrix.mulVec_mulVec]
    rw [hkraus]
    have hstep := Circuit.cutSchmidtRank_portRing_le hd hportD S₀ (next i) (hdim.2 i) q
      (L.kraus KrausGate.ev i *ᵥ ψ)
    have hlayer := L.cutSchmidtRank_mulVec_le KrausGate.ev i (S₀ ×ˢ Finset.univ) ψ
    have hLdim := portRing_layer_bound hd hportD hdim.1 (hdim.2 i).input L S₀
    have hdp : (next i).depth ≤ Finset.univ.sup fun j ↦ (next j).depth :=
      Finset.le_sup (f := fun j ↦ (next j).depth) (Finset.mem_univ i)
    have hbase : 1 ≤ d ^ (2 * ringBoundaryCount N S₀) := Nat.one_le_pow _ _ hd
    calc
      cutSchmidtRank (S₀ ×ˢ Finset.univ)
          ((next i).kraus KrausGate.ev q *ᵥ (L.kraus KrausGate.ev i *ᵥ ψ))
        ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ (next i).depth *
            cutSchmidtRank (S₀ ×ˢ Finset.univ) (L.kraus KrausGate.ev i *ᵥ ψ) := hstep
      _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ (next i).depth *
            ((d ^ (2 * ringBoundaryCount N S₀)) ^ L.depth *
              cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ) :=
          Nat.mul_le_mul_left _ (hlayer.trans (Nat.mul_le_mul_right _ hLdim))
      _ = (d ^ (2 * ringBoundaryCount N S₀)) ^ (L.depth + (next i).depth) *
            cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ := by
          rw [← Nat.mul_assoc, ← pow_add, Nat.add_comm]
      _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ (Circuit.step L next).depth *
            cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ := by
          refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hbase ?_)
          rw [Circuit.depth_step]
          exact Nat.add_le_add_left hdp _

/-- **Entanglement-capacity bound on the physical-port ring (adjoint).** The conjugate transpose of
each Kraus operator of `c` satisfies the same Schmidt-rank growth bound across `S₀ ×ˢ univ`. -/
theorem Circuit.cutSchmidtRank_portRing_conjTranspose_le {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N)) :
    {X Z : Fin N × Fin W → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] →
    (c : Circuit (Geometry.portRing N W) KrausGate X Z) →
    c.IsDimBounded Dᶜ d →
    ∀ (p : c.Index) (ψ : Config Z → ℂ),
      cutSchmidtRank (S₀ ×ˢ Finset.univ) ((c.kraus KrausGate.ev p)ᴴ *ᵥ ψ) ≤
        (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
          cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ
  | _, _, i₁, _, i₂, Circuit.done _, _ => by
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
    intro p ψ
    rw [Circuit.kraus_done, Matrix.conjTranspose_one, Matrix.one_mulVec]
    change cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ 0 * cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ
    rw [pow_zero, one_mul]
  | _, _, _, _, _, Circuit.step (Y := Y) L next, hdim => by
    rintro ⟨i, q⟩ ψ
    have hkraus : ((Circuit.step L next).kraus KrausGate.ev ⟨i, q⟩)ᴴ *ᵥ ψ =
        (L.kraus KrausGate.ev i)ᴴ *ᵥ (((next i).kraus KrausGate.ev q)ᴴ *ᵥ ψ) := by
      rw [Circuit.kraus_step, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
    rw [hkraus]
    have hlayer := L.cutSchmidtRank_conjTranspose_mulVec_le KrausGate.ev i (S₀ ×ˢ Finset.univ)
      (((next i).kraus KrausGate.ev q)ᴴ *ᵥ ψ)
    have hLdim := portRing_layer_bound hd hportD hdim.1 (hdim.2 i).input L S₀
    rw [Nat.mul_comm (∏ s ∈ layerCrossingLeft L _, Nat.card (Y s))] at hLdim
    have hstep := Circuit.cutSchmidtRank_portRing_conjTranspose_le hd hportD S₀ (next i)
      (hdim.2 i) q ψ
    have hdp : (next i).depth ≤ Finset.univ.sup fun j ↦ (next j).depth :=
      Finset.le_sup (f := fun j ↦ (next j).depth) (Finset.mem_univ i)
    have hbase : 1 ≤ d ^ (2 * ringBoundaryCount N S₀) := Nat.one_le_pow _ _ hd
    calc
      cutSchmidtRank (S₀ ×ˢ Finset.univ)
          ((L.kraus KrausGate.ev i)ᴴ *ᵥ (((next i).kraus KrausGate.ev q)ᴴ *ᵥ ψ))
        ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ L.depth *
            cutSchmidtRank (S₀ ×ˢ Finset.univ) (((next i).kraus KrausGate.ev q)ᴴ *ᵥ ψ) :=
          hlayer.trans (Nat.mul_le_mul_right _ hLdim)
      _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ L.depth *
            ((d ^ (2 * ringBoundaryCount N S₀)) ^ (next i).depth *
              cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ) :=
          Nat.mul_le_mul_left _ hstep
      _ = (d ^ (2 * ringBoundaryCount N S₀)) ^ (L.depth + (next i).depth) *
            cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ := by
          rw [← Nat.mul_assoc, ← pow_add]
      _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ (Circuit.step L next).depth *
            cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ := by
          refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hbase ?_)
          rw [Circuit.depth_step]
          exact Nat.add_le_add_left hdp _

/-- **Obstruction to site-factorized final environments.** If a unitary dilation `c` on
`Geometry.portRing N W` (with port wires outside `D` of dimension at most `d ≥ 1`) sends
`ψ ⊗ e₀` to `φ ⊗ η` where `φ` has Schmidt rank at most `1` across `S₀ ×ˢ univ` (for instance, a
sitewise product state), then
`cutSchmidtRank (S₀ ×ˢ univ) ψ ≤ (d ^ (2 * b)) ^ c.depth * cutSchmidtRank (S₀ ×ˢ univ) η`
where `b = ringBoundaryCount N S₀`. Whenever `cutSchmidtRank (S₀ ×ˢ univ) ψ > (d ^ (2 * b)) ^ T`
(and in particular for any entangled input when `c.depth = 0`), the discarded environment `η`
must have Schmidt rank at least `2` across `S₀ ×ˢ univ` and cannot factor across the cut.

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC" and
Supplement, Proposition 2, pp. 7–8. -/
theorem Circuit.cutSchmidtRank_env_lower_bound_of_portRing {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N))
    {X Z E F : Fin N × Fin W → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)] [∀ s, Fintype (F s)]
    (e₀ : ∀ s, E s)
    (c : Circuit (Geometry.portRing N W) KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (hc : c.Forall KrausGate.ev KrausFamily.IsUnitary) (hdim : c.IsDimBounded Dᶜ d)
    (p : c.Index) (ψ : Config X → ℂ) (φ : Config Z → ℂ) (η : Config F → ℂ)
    (hφ : cutSchmidtRank (S₀ ×ˢ Finset.univ) φ ≤ 1)
    (hvec : (c.kraus KrausGate.ev p *ᵥ fun w ↦
        if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) =
      fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) :
    cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
        cutSchmidtRank (S₀ ×ˢ Finset.univ) η := by
  classical
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hc.mono fun _ hK ↦ hK.1)
  let _ : Unique (c.krausFamily KrausGate.ev).Index := u
  have hp : p = default := u.uniq p
  subst hp
  have hUU : (c.kraus KrausGate.ev default)ᴴ * c.kraus KrausGate.ev default = 1 := by
    have hTP := Circuit.isTP_krausFamily KrausGate.ev c (hc.mono fun _ hK ↦ hK.isTP)
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect, Fintype.sum_unique] at hTP
  set δ : Config E → ℂ := fun e ↦ if e = e₀ then 1 else 0
  have hδ : δ ≠ 0 := fun h ↦ by
    have := congrFun h e₀
    simp [δ] at this
  have hprep : (fun w : Config (fun s ↦ X s × E s) ↦
      if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) =
      fun w ↦ ψ (fun s ↦ (w s).1) * δ (fun s ↦ (w s).2) := by
    funext w
    by_cases hw : (fun s ↦ (w s).2) = e₀ <;> simp [δ, hw]
  have hback : (fun w : Config (fun s ↦ X s × E s) ↦
      ψ (fun s ↦ (w s).1) * δ (fun s ↦ (w s).2)) =
      (c.kraus KrausGate.ev default)ᴴ *ᵥ
        (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) := by
    rw [← hvec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, hprep]
  calc
    cutSchmidtRank (S₀ ×ˢ Finset.univ) ψ
      ≤ cutSchmidtRank (X := fun s ↦ X s × E s) (S₀ ×ˢ Finset.univ)
          (fun w ↦ ψ (fun s ↦ (w s).1) * δ (fun s ↦ (w s).2)) :=
        cutSchmidtRank_le_tensor (S₀ ×ˢ Finset.univ) ψ δ hδ
    _ = cutSchmidtRank (S₀ ×ˢ Finset.univ)
          ((c.kraus KrausGate.ev default)ᴴ *ᵥ
            (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2))) := by rw [hback]
    _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
          cutSchmidtRank (X := fun s ↦ Z s × F s) (S₀ ×ˢ Finset.univ)
            (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) :=
        c.cutSchmidtRank_portRing_conjTranspose_le hd hportD S₀ hdim default _
    _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
          cutSchmidtRank (S₀ ×ˢ Finset.univ) η :=
        Nat.mul_le_mul_left _ (cutSchmidtRank_tensor_le_of_le_one (S₀ ×ˢ Finset.univ) φ hφ η)

end PortRingCapacity

end QuantumCircuit
