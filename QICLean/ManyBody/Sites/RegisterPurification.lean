/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import Mathlib.Analysis.Matrix.Order

/-!
# Regional marginal monotonicity and purification on a register

Equal regional partial traces on a region agree on every subset of that region, and on the empty
region the regional matrix records only the trace. Any positive semidefinite matrix has a Gram
factor whose columns are indexed by a prescribed finite register of cardinality at least its rank;
for a density matrix, the corresponding bipartite vector is a unit purification on the product
with that register.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]

/-- Equal regional matrices on a region imply equal regional matrices on every subset. -/
theorem regionMatrix_eq_on_subset {A B : Matrix (Config X) (Config X) ℂ} {R S : Finset V}
    (h : R ⊆ S) (he : regionMatrix A S = regionMatrix B S) :
    regionMatrix A R = regionMatrix B R := by
  have hu : R ∪ (S \ R) = S := Finset.union_sdiff_of_subset h
  have he' : regionMatrix A (R ∪ (S \ R)) = regionMatrix B (R ∪ (S \ R)) := by
    rw [← regionMatrix_congr_region X A hu, ← regionMatrix_congr_region X B hu, he]
  have hd : Disjoint R (S \ R) := Finset.disjoint_sdiff
  rw [← partialTraceRight_regionMatrix_union X A R _ hd,
    ← partialTraceRight_regionMatrix_union X B R _ hd, he']

/-- Operators with equal trace have equal regional matrices on the empty region. -/
theorem regionMatrix_empty_eq_of_trace_eq {A B : Matrix (Config X) (Config X) ℂ}
    (h : A.trace = B.trace) : regionMatrix A ∅ = regionMatrix B ∅ := by
  classical
  have hs : Subsingleton (RegionConfig X ∅) :=
    inferInstanceAs (Subsingleton (∀ v : (∅ : Finset V), X v.val))
  ext a b
  rw [Subsingleton.elim b a]
  have tr (M : Matrix (Config X) (Config X) ℂ) : regionMatrix M ∅ a a = M.trace := by
    rw [← trace_regionMatrix X M ∅, Matrix.trace, Finset.sum_eq_single a]
    · rfl
    · intro b _ hb
      exact (hb (Subsingleton.elim _ _)).elim
    · intro hn
      exact (hn (Finset.mem_univ a)).elim
  rw [tr, tr, h]

end ManyBody

namespace Matrix

set_option linter.unusedFintypeInType false in
/-- A positive semidefinite matrix admits a Gram factor with columns indexed by any finite
register of cardinality at least its rank. -/
theorem exists_gram_on_register {B P : Type*} [Fintype B] [Fintype P] {A : Matrix B B ℂ}
    (hA : A.PosSemidef) (hP : A.rank ≤ Fintype.card P) :
    ∃ C : Matrix B P ℂ, C * Cᴴ = A := by
  classical
  obtain ⟨a, U, ha, _, he⟩ := hA.exists_compact_spectral_isometry
  let e := (Fin.castLEEmb hP).trans (Fintype.equivFin P).symm.toEmbedding
  let K := coordinateInclusion e
  have hK : Kᴴ * K = 1 := coordinateInclusion_isometry e
  let G := diagonal (fun i ↦ (a i : ℂ))
  have hG : G.PosDef := posDef_diagonal_iff.mpr (fun i ↦ by simpa [G] using ha i)
  let S := CFC.sqrt G
  have hS : S * Sᴴ = G := by
    rw [show Sᴴ = S from (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  refine ⟨U * S * Kᴴ, ?_⟩
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Kᴴ K, hK, Matrix.one_mul, ← Matrix.mul_assoc S Sᴴ, hS]
  exact (Matrix.mul_assoc U G Uᴴ).symm.trans he.symm

/-- A density matrix on a finite basis is the partial trace of a unit vector on the product with
any finite register whose cardinality is at least the rank of the density matrix. -/
theorem exists_unit_purification_on_register {B P : Type*} [Fintype B] [Fintype P]
    {A : Matrix B B ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) (hr : A.rank ≤ Fintype.card P) :
    ∃ ψ : EuclideanSpace ℂ (B × P), ‖ψ‖ = 1 ∧
      partialTraceRight (vecMulVec ψ.ofLp (star ψ.ofLp)) = A := by
  obtain ⟨C, hC⟩ := exists_gram_on_register hA hr
  let ψ : EuclideanSpace ℂ (B × P) := WithLp.toLp 2 fun p ↦ C p.1 p.2
  have hm : partialTraceRight (vecMulVec ψ.ofLp (star ψ.ofLp)) = A := by
    rw [partialTraceRight_vecMulVec_eq]
    exact hC
  refine ⟨ψ, ?_, hm⟩
  have h := (congrArg trace hm).trans htr
  rw [trace_partialTraceRight, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).mp
  change (‖ψ‖ : ℂ) ^ 2 = 1 at h
  rw [one_pow]
  exact_mod_cast h

end Matrix
