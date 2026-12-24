/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.BlockPermutation
public import QICLean.Algebra.MatrixAlgebra.SkolemNoetherUnitary
public import QICLean.Algebra.Matrix.MatrixReindex
public import Mathlib.RingTheory.SimpleRing.Matrix
public import QICLean.Analysis.Order.SchwarzIsomorphism
public import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockRetraction

/-!
# Isomorphisms between direct sums of matrix algebras

A star-algebra isomorphism between two finite direct sums of full matrix algebras matches their
summands, and acts on each matched pair, which has equal dimensions, by conjugation with a unitary.

Two mutually inverse linear maps between such direct sums whose trace adjoints both satisfy the
Schwarz inequality are star-algebra isomorphisms, and hence have this form. In particular this
applies to mutually inverse completely positive trace-preserving maps.

This is the relabelling and dimension-matching step of arXiv:1606.00608, Appendix C.4, line 1997,
for which that paper cites Wolf--Perez-Garcia, arXiv:1005.4545, Theorem 8, source lines 306--324.
The cited proof uses extreme states; here the Schwarz inequality for the map and its inverse gives
multiplicativity directly.

## Main results

* `Matrix.exists_blockEquiv_unitary_of_starAlgEquiv_pi_matrix`,
  `Matrix.exists_perm_unitary_of_starAlgEquiv_pi_matrix`: the form of a star-algebra isomorphism,
  indexed by the source and by the target summands.
* `Matrix.exists_starAlgEquiv_of_traceAdjoint_schwarz`: mutually inverse maps with Schwarz trace
  adjoints are star-algebra isomorphisms.
* `Matrix.exists_blockEquiv_dim_eq_unitary_forward_of_mutual_inverse_kraus_direct_sum_maps`: the
  form of mutually inverse completely positive trace-preserving maps.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace Matrix

variable {ι κ : Type*}
variable [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
variable {d : ι → ℕ} {e : κ → ℕ}
variable [∀ i, NeZero (d i)] [∀ j, NeZero (e j)]

local instance matrixFin_isSimpleRing (n : ℕ) [NeZero n] :
    IsSimpleRing (Matrix (Fin n) (Fin n) ℂ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact IsSimpleRing.matrix (Fin n) ℂ

/-- The linear map from one source summand to its paired target summand.

This is the linear restriction used to compare summand dimensions in
arXiv:1005.4545, Theorem 8, source lines 322--324. -/
private noncomputable def blockComponentLinearMap
    (T : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ))
    (σ : ι ≃ κ) (i : ι) :
    Matrix (Fin (d i)) (Fin (d i)) ℂ →ₗ[ℂ]
      Matrix (Fin (e (σ i))) (Fin (e (σ i))) ℂ := by
  classical
  exact
    { toFun := fun M ↦ T (Pi.single i M) (σ i)
      map_add' := fun M N ↦ by
        simp only [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c M ↦ by
        simp only [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }

/-- A star-algebra equivalence between two finite products of nonzero full
matrix algebras matches their simple summands and their matrix dimensions.

This is the first conclusion of the relabeling argument in arXiv:1606.00608,
Appendix C.4, line 1997, following Wolf--Perez-Garcia,
arXiv:1005.4545, Theorem 8, source lines 322--324. -/
theorem exists_blockEquiv_dim_eq_of_starAlgEquiv_pi_matrix
    (T : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ)) :
    ∃ σ : ι ≃ κ,
      (∀ i, T.toRingEquiv.mapTwoSidedIdeal
        (TwoSidedIdeal.blockIdeal (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) ℂ) i) =
          TwoSidedIdeal.blockIdeal (fun k ↦ Matrix (Fin (e k)) (Fin (e k)) ℂ) (σ i)) ∧
      ∀ i, d i = e (σ i) := by
  classical
  obtain ⟨σ, hσ⟩ :=
    TwoSidedIdeal.exists_blockEquiv_of_ringEquiv_pi_simple T.toRingEquiv
  refine ⟨σ, hσ, ?_⟩
  intro i
  let φ := blockComponentLinearMap T σ i
  have hφBij : Function.Bijective φ := by
    exact TwoSidedIdeal.blockComponentMap_bijective T.toRingEquiv σ hσ i
  have hfinrank := (LinearEquiv.ofBijective φ hφBij).finrank_eq
  rw [Module.finrank_matrix, Module.finrank_matrix] at hfinrank
  simp only [Module.finrank_self, Fintype.card_fin, mul_one] at hfinrank
  exact Nat.mul_self_inj.mp hfinrank

/-- **Star-algebra isomorphisms of direct sums of matrix algebras.** A star-algebra isomorphism
between finite products of nonzero full matrix algebras carries each summand onto its matched
summand, of the same dimension, by conjugation with a unitary, and its inverse acts by the inverse
conjugations.

This is the blockwise-unitary step of arXiv:1606.00608, Appendix C.4, line 1997, following
Wolf--Perez-Garcia, arXiv:1005.4545, Theorem 8, source lines 322--324. -/
theorem exists_blockEquiv_unitary_of_starAlgEquiv_pi_matrix
    (E : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ)) :
    ∃ sigma : ι ≃ κ, ∃ hDim : ∀ i, d i = e (sigma i),
      ∃ U : ∀ i, Matrix.unitaryGroup (Fin (e (sigma i))) ℂ,
        (∀ (i : ι) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ),
            E (Pi.single i M) = Pi.single (sigma i)
              ((U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
                Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) M *
                  (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ)) ∧
          ∀ (i : ι) (N : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ),
            E.symm (Pi.single (sigma i) N) = Pi.single i
              ((Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i))).symm
                ((U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ * N *
                  (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ))) := by
  obtain ⟨sigma, hsigma, hDim⟩ := exists_blockEquiv_dim_eq_of_starAlgEquiv_pi_matrix E
  obtain ⟨U, hU⟩ :=
    Matrix.exists_unitary_block_implementers_of_starAlgEquiv_pi_matrix E sigma hsigma hDim
  have hE (i : ι) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
      E (Pi.single i M) = Pi.single (sigma i)
        ((U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) M *
            (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ) := by
    funext j
    obtain rfl | hj := eq_or_ne j (sigma i)
    · rw [Pi.single_eq_same, hU]
    · rw [Pi.single_eq_of_ne hj]
      exact TwoSidedIdeal.ringEquiv_maps_single_support_between E.toRingEquiv sigma hsigma M j hj
  refine ⟨sigma, hDim, U, hE, fun i N ↦ E.symm_apply_eq.2 ?_⟩
  have hUU : (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) * (U i).valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (U i).property
  rw [hE, AlgEquiv.apply_symm_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The action of a star-algebra isomorphism of direct sums of matrix algebras, read off in each
target summand: `(E X)ₖ = Vₖ X_{π(k)} Vₖ†`, where the summands `π(k)` and `k` have equal
dimensions. -/
theorem exists_perm_unitary_of_starAlgEquiv_pi_matrix
    (E : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ)) :
    ∃ (π : κ ≃ ι) (hπ : ∀ k, d (π k) = e k) (V : ∀ k, Matrix.unitaryGroup (Fin (e k)) ℂ),
      ∀ X k, E X k = (V k : Matrix (Fin (e k)) (Fin (e k)) ℂ) *
        Matrix.reindex (finCongr (hπ k)) (finCongr (hπ k)) (X (π k)) *
          (V k : Matrix (Fin (e k)) (Fin (e k)) ℂ)ᴴ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨sigma, hDim, U, hE, -⟩ := exists_blockEquiv_unitary_of_starAlgEquiv_pi_matrix E
  have h (k : κ) : ∃ (h : d (sigma.symm k) = e k) (V : Matrix.unitaryGroup (Fin (e k)) ℂ),
      ∀ X, E X k = (V : Matrix (Fin (e k)) (Fin (e k)) ℂ) *
        Matrix.reindex (finCongr h) (finCongr h) (X (sigma.symm k)) *
          (V : Matrix (Fin (e k)) (Fin (e k)) ℂ)ᴴ := by
    obtain ⟨i, rfl⟩ := sigma.surjective k
    suffices ∀ i', i' = i → ∃ (h : d i' = e (sigma i))
        (V : Matrix.unitaryGroup (Fin (e (sigma i))) ℂ),
        ∀ X, E X (sigma i) = (V : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
          Matrix.reindex (finCongr h) (finCongr h) (X i') *
            (V : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ from
      this _ (sigma.symm_apply_apply i)
    rintro _ rfl
    refine ⟨hDim _, U _, fun X ↦ ?_⟩
    conv_lhs => rw [← Finset.univ_sum_single X, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun j _ hj ↦ ?_, hE, Pi.single_eq_same]
    · rfl
    · rw [hE, Pi.single_eq_of_ne (sigma.injective.ne hj.symm)]
  choose hπ V hV using h
  exact ⟨sigma.symm, hπ, V, fun X k ↦ hV k X⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- A star-algebra isomorphism of direct sums of matrix algebras preserves the total trace. -/
theorem isTracePreservingDirectSumMap_of_starAlgEquiv [Fintype ι] [Fintype κ]
    (E : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ)) :
    IsTracePreservingDirectSumMap E.toAlgEquiv.toLinearEquiv.toLinearMap := by
  obtain ⟨π, hπ, V, hV⟩ := exists_perm_unitary_of_starAlgEquiv_pi_matrix E
  intro X
  rw [← π.sum_comp fun i ↦ (X i).trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (E X k).trace = _
  rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hVV : (V k : Matrix (Fin (e k)) (Fin (e k)) ℂ)ᴴ * (V k).val = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (V k).property
  rw [hVV, Matrix.one_mul, Matrix.trace_reindex]

/-- **Mutually inverse maps with Schwarz trace adjoints are isomorphisms.** Let `T` and `S` be
mutually inverse linear maps between finite direct sums of full matrix algebras whose trace
adjoints satisfy the Schwarz inequality. Then `T` is a star-algebra isomorphism with inverse `S`:
the trace adjoints are star-algebra isomorphisms, hence preserve the trace, and the trace adjoint
of a trace-preserving isomorphism is its inverse. -/
theorem exists_starAlgEquiv_of_traceAdjoint_schwarz [Fintype ι] [Fintype κ]
    {T : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₗ[ℂ] (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ)}
    {S : (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ) →ₗ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)}
    (hT : ∀ Y, star (directSumTraceAdjointMap T Y) * directSumTraceAdjointMap T Y ≤
      directSumTraceAdjointMap T (star Y * Y))
    (hS : ∀ X, star (directSumTraceAdjointMap S X) * directSumTraceAdjointMap S X ≤
      directSumTraceAdjointMap S (star X * X))
    (hST : S.comp T = LinearMap.id) (hTS : T.comp S = LinearMap.id) :
    ∃ E : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ] (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ),
      (∀ X, E X = T X) ∧ ∀ Y, E.symm Y = S Y := by
  have h₁ : (directSumTraceAdjointMap T).comp (directSumTraceAdjointMap S) = LinearMap.id := by
    rw [← directSumTraceAdjointMap_comp, hST, directSumTraceAdjointMap_id]
  have h₂ : (directSumTraceAdjointMap S).comp (directSumTraceAdjointMap T) = LinearMap.id := by
    rw [← directSumTraceAdjointMap_comp, hTS, directSumTraceAdjointMap_id]
  let F := StarAlgEquiv.ofSchwarz (directSumTraceAdjointMap T) (directSumTraceAdjointMap S)
    (LinearMap.congr_fun h₂) (LinearMap.congr_fun h₁) hT hS
  have hF := directSumTraceAdjointMap_starAlgEquiv_eq_symm F
    (isTracePreservingDirectSumMap_of_starAlgEquiv F)
  have hF' := directSumTraceAdjointMap_starAlgEquiv_eq_symm F.symm
    (isTracePreservingDirectSumMap_of_starAlgEquiv F.symm)
  rw [show F.toAlgEquiv.toLinearEquiv.toLinearMap = directSumTraceAdjointMap T from rfl,
    directSumTraceAdjointMap_involutive] at hF
  rw [show F.symm.toAlgEquiv.toLinearEquiv.toLinearMap = directSumTraceAdjointMap S from rfl,
    directSumTraceAdjointMap_involutive] at hF'
  exact ⟨F.symm, fun X ↦ (LinearMap.congr_fun hF X).symm, fun Y ↦ (LinearMap.congr_fun hF' Y).symm⟩

omit [Finite ι] [DecidableEq ι] [Finite κ] in
/-- The trace adjoint of a completely positive trace-preserving map between finite direct sums of
full matrix algebras satisfies the Schwarz inequality. -/
theorem IsKrausDirectSumMap.traceAdjoint_star_mul_self_le {n : ι → Type*} {m : κ → Type*}
    [Fintype ι] [Fintype κ] [∀ i, Fintype (n i)] [∀ j, Fintype (m j)]
    {T : (∀ i, Matrix (n i) (n i) ℂ) →ₗ[ℂ] (∀ j, Matrix (m j) (m j) ℂ)}
    (hT : IsKrausDirectSumMap T) (hTP : IsTracePreservingDirectSumMap T)
    (Y : ∀ j, Matrix (m j) (m j) ℂ) :
    star (Matrix.directSumTraceAdjointMap T Y) * Matrix.directSumTraceAdjointMap T Y ≤
      Matrix.directSumTraceAdjointMap T (star Y * Y) := by
  classical
  have hone : directSumExtension (Matrix.directSumTraceAdjointMap T) 1 = 1 := by
    have hm : directSumDiagonalEmbedding (1 : ∀ j, Matrix (m j) (m j) ℂ) = 1 :=
      Matrix.blockDiagonal'_one
    have hn : directSumDiagonalEmbedding (1 : ∀ i, Matrix (n i) (n i) ℂ) = 1 :=
      Matrix.blockDiagonal'_one
    rw [← hm, directSumExtension_apply, directSumDiagonalCompression_embedding,
      hTP.directSumTraceAdjointMap_one, hn]
  have h := IsCPMap.kadison_schwarz_of_map_one_eq_one hT.directSumTraceAdjointMap hone
    (directSumDiagonalEmbedding Y)
  simp only [directSumExtension_apply, directSumDiagonalCompression_embedding,
    ← directSumDiagonalEmbedding_conjTranspose, ← directSumDiagonalEmbedding_mul, ← map_sub] at h
  intro i
  have hi := directSumDiagonalCompression_posSemidef h i
  rw [directSumDiagonalCompression_embedding] at hi
  exact Matrix.le_iff.2 hi

/-- Mutually inverse completely positive trace-preserving maps act on paired
simple matrix summands by conjugation with the same unitaries.

This is the form used for the transported maps in arXiv:1606.00608, Appendix C.4, line 1997. -/
theorem exists_blockEquiv_dim_eq_unitary_forward_of_mutual_inverse_kraus_direct_sum_maps
    [Fintype ι] [Fintype κ]
    (T : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₗ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ))
    (S : (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ) →ₗ[ℂ]
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (hT : IsKrausDirectSumMap T) (hS : IsKrausDirectSumMap S)
    (hTTP : IsTracePreservingDirectSumMap T)
    (hSTP : IsTracePreservingDirectSumMap S)
    (hST : S.comp T = LinearMap.id) (hTS : T.comp S = LinearMap.id) :
    ∃ sigma : ι ≃ κ, ∃ hDim : ∀ i, d i = e (sigma i),
      ∃ U : ∀ i, Matrix.unitaryGroup (Fin (e (sigma i))) ℂ,
        (∀ (i : ι) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ),
            T (Pi.single i M) = Pi.single (sigma i)
              ((U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
                Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) M *
                  (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ)) ∧
          ∀ (i : ι) (N : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ),
            S (Pi.single (sigma i) N) = Pi.single i
              ((Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i))).symm
                ((U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ * N *
                  (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ))) := by
  obtain ⟨E, hE, hE'⟩ := exists_starAlgEquiv_of_traceAdjoint_schwarz
    (hT.traceAdjoint_star_mul_self_le hTTP) (hS.traceAdjoint_star_mul_self_le hSTP) hST hTS
  simpa only [hE, hE'] using exists_blockEquiv_unitary_of_starAlgEquiv_pi_matrix E

end Matrix
