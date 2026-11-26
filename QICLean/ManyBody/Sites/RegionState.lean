/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Sites.RegionUnion
import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.Algebra.Matrix.MatrixTracePairing
import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Regional pure states and expectations

The regional state is the unnormalized partial trace of the outer product of a vector.
Expectations of placed matrices are its trace pairings. The statements allow arbitrary
finite basis types, empty bases and unnormalized vectors. The supported-operator trace
argument needs no reference configuration. A unitary supported away from a region leaves
the regional state unchanged, and the regional state is the regional matrix
`ManyBody.regionMatrix` of the projection onto the vector.

The definitions and proofs generalize `Entropy.LocalLift`; the dimension-indexed API
is retained there as a specialization.
-/

open Complex Matrix
open scoped InnerProductSpace ComplexOrder Kronecker

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)]

/-- A vector expressed in the coordinates of a regional cut. -/
noncomputable abbrev cutVector (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    EuclideanSpace ℂ (RegionConfig X D × ComplConfig X D) :=
  WithLp.toLp 2 fun x ↦ φ ((cutEquiv X D).symm x)

/-- Cutting a vector preserves its Euclidean norm. -/
@[simp] theorem norm_cutVector (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    ‖cutVector D φ‖ = ‖φ‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv X D)).norm_map φ

/-- The regional state `ρ_{φ,D} = Tr_{Dᶜ} |φ⟩⟨φ|`: the regional matrix of the projection onto
`φ`. -/
noncomputable def regionState (φ : EuclideanSpace ℂ (Config X)) (D : Finset V) :
    Matrix (RegionConfig X D) (RegionConfig X D) ℂ :=
  regionMatrix (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) D

/-- The regional state in the coordinates of the cut along `D`: the partial trace of the outer
product of the cut vector. -/
theorem regionState_eq_partialTraceRight_cutVector (D : Finset V)
    (φ : EuclideanSpace ℂ (Config X)) :
    regionState φ D = partialTraceRight
      (vecMulVec (WithLp.ofLp (cutVector D φ)) (star (WithLp.ofLp (cutVector D φ)))) := by
  rfl

/-- Regional pure-state matrices are positive semidefinite. -/
theorem regionState_posSemidef (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    (regionState φ D).PosSemidef :=
  regionMatrix_posSemidef X (posSemidef_vecMulVec_self_star _) D

/-- Regional pure-state matrices are Hermitian. -/
theorem regionState_isHermitian (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    (regionState φ D).IsHermitian :=
  (regionState_posSemidef D φ).isHermitian

/-- The trace of a regional state is the squared norm of the original vector. -/
theorem trace_regionState (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    (regionState φ D).trace = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [regionState, trace_regionMatrix, trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  simp

/-- A unit vector has regional states of unit trace. -/
theorem trace_regionState_eq_one {D : Finset V} {φ : EuclideanSpace ℂ (Config X)}
    (hφ : ‖φ‖ = 1) : (regionState φ D).trace = 1 := by
  rw [trace_regionState, hφ]
  simp

variable [∀ v, DecidableEq (X v)]

/-- The entropy `S_Ω(D)` of the regional state of `Ω` on `D`. -/
noncomputable def regionEntropy (Ω : EuclideanSpace ℂ (Config X)) (D : Finset V) : ℝ :=
  vonNeumannEntropy (regionState Ω D) (regionState_isHermitian D Ω)

variable {D : Finset V}

/-- **Expectations of lifted operators.** `⟨φ, lift_D K φ⟩ = Tr (ρ_{φ,D} K)`. -/
theorem inner_place (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (φ : EuclideanSpace ℂ (Config X)) :
    ⟪φ, toEuclideanLin (place D K) φ⟫_ℂ = (regionState φ D * K).trace := by
  rw [inner_toEuclideanLin_eq_trace, regionState_eq_partialTraceRight_cutVector,
    trace_partialTraceRight_mul]
  have hv : vecMulVec (WithLp.ofLp (cutVector D φ)) (star (WithLp.ofLp (cutVector D φ))) =
      (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))).submatrix (cutEquiv X D).symm
        (cutEquiv X D).symm := by
    ext a b; simp [vecMulVec_apply]
  rw [hv, place, reindex_apply, Equiv.symm_symm,
    ← trace_submatrix_equiv (cutEquiv X D).symm,
    ← submatrix_mul_equiv _ _ _ (cutEquiv X D).symm]
  simp

/-- Expectations of reindexed regional states. -/
theorem trace_regionState_submatrix_mul {D : Finset V} {κ : Type*} [Fintype κ]
    (f : RegionConfig X D ≃ κ) (Ω : EuclideanSpace ℂ (Config X)) (K : Matrix κ κ ℂ) :
    ((regionState Ω D).submatrix f.symm f.symm * K).trace =
      ⟪Ω, toEuclideanLin (place D (K.submatrix f f)) Ω⟫_ℂ := by
  rw [inner_place]
  have : (regionState Ω D).submatrix f.symm f.symm * K =
      (regionState Ω D * K.submatrix f f).submatrix f.symm f.symm := by
    rw [← submatrix_mul_equiv _ _ _ f.symm, submatrix_submatrix]
    simp
  rw [this, trace_submatrix_equiv]

omit [∀ v, DecidableEq (X v)] in
/-- The `B` marginal of the `B ∪ C` state. -/
theorem partialTraceRight_regionState_union {B C : Finset V} (hBC : Disjoint B C)
    (Ω : EuclideanSpace ℂ (Config X)) :
    partialTraceRight ((regionState Ω (B ∪ C)).submatrix (regionUnionEquiv hBC).symm
      (regionUnionEquiv hBC).symm) = regionState Ω B := by
  classical
  refine eq_of_forall_trace_mul_eq fun N ↦ ?_
  rw [trace_partialTraceRight_mul, trace_regionState_submatrix_mul, ← inner_place]
  have h : (N ⊗ₖ (1 : Matrix (RegionConfig X C) (RegionConfig X C) ℂ)).submatrix
      (regionUnionEquiv hBC) (regionUnionEquiv hBC) =
      reindex (regionUnionEquiv hBC).symm (regionUnionEquiv hBC).symm
        (N ⊗ₖ (1 : Matrix (RegionConfig X C) (RegionConfig X C) ℂ)) := by
    rw [reindex_apply, Equiv.symm_symm]
  rw [h, place_union_kronecker, place_one, Matrix.mul_one]

/-- **The trace argument.** If `K` is invertible and commutes with the regional state
`ρ_{φ,D}`, then conjugating a lifted observable by the lift of `K` does not change its
expectation in `φ`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 368–372. -/
theorem inner_place_conj_eq [Fintype (RegionConfig X D)]
    [DecidableEq (RegionConfig X D)] {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    (hK : IsUnit K.det) {φ : EuclideanSpace ℂ (Config X)}
    (hcomm : K * regionState φ D = regionState φ D * K)
    (A : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    ⟪φ, toEuclideanLin (place D K * place D A * place D K⁻¹) φ⟫_ℂ =
      ⟪φ, toEuclideanLin (place D A) φ⟫_ℂ := by
  obtain rfl : ‹Fintype (RegionConfig X D)› = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq (RegionConfig X D)› = Fintype.decidablePiFintype :=
    Subsingleton.elim _ _
  rw [← place_mul, ← place_mul, inner_place, inner_place]
  have h1 : K⁻¹ * regionState φ D * K = regionState φ D := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.one_mul]
  calc (regionState φ D * (K * A * K⁻¹)).trace
      = (K⁻¹ * regionState φ D * K * A).trace := by
        rw [show K⁻¹ * regionState φ D * K * A = K⁻¹ * (regionState φ D * K * A) by
          simp only [Matrix.mul_assoc], trace_mul_comm K⁻¹]
        simp only [Matrix.mul_assoc]
    _ = (regionState φ D * A).trace := by rw [h1]

/-- The trace argument for an arbitrary operator supported on `D`. -/
theorem inner_conj_eq_of_mem_supportedOperators [Fintype (RegionConfig X D)]
    [DecidableEq (RegionConfig X D)] {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    (hK : IsUnit K.det) {φ : EuclideanSpace ℂ (Config X)}
    (hcomm : K * regionState φ D = regionState φ D * K)
    {Y : Matrix (Config X) (Config X) ℂ} (hY : Y ∈ supportedOperators X D) :
    ⟪φ, toEuclideanLin (place D K * Y * place D K⁻¹) φ⟫_ℂ =
      ⟪φ, toEuclideanLin Y φ⟫_ℂ := by
  obtain rfl : ‹Fintype (RegionConfig X D)› = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq (RegionConfig X D)› = Fintype.decidablePiFintype :=
    Subsingleton.elim _ _
  obtain ⟨A, rfl⟩ := exists_eq_place_of_mem_supportedOperators hY
  exact inner_place_conj_eq hK hcomm A

/-- **A unitary away from a region leaves the regional state unchanged.** If `U` is unitary and
supported on a region `S` disjoint from `D`, then `ρ_{Uφ,D} = ρ_{φ,D}` for every vector `φ`,
which may be entangled across the cut. Two-dimensional area law, `09-amplification.tex`,
lines 547–550. -/
theorem regionState_toEuclideanLin_of_mem_supportedOperators {S : Finset V}
    (hSD : Disjoint S D) {U : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ supportedOperators X S) (hUu : Uᴴ * U = 1) (φ : EuclideanSpace ℂ (Config X)) :
    regionState (toEuclideanLin U φ) D = regionState φ D := by
  have hmul (A B : Matrix (Config X) (Config X) ℂ) (x : EuclideanSpace ℂ (Config X)) :
      toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin (A * B) x := by
    simp [toLpLin_apply, mulVec_mulVec]
  refine eq_of_forall_trace_mul_eq fun N ↦ ?_
  have hc := commute_of_mem_supportedOperators_of_disjoint hU
    (place_mem_supportedOperators (D := D) N) hSD
  rw [← inner_place, ← inner_place, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hmul, hmul, Matrix.mul_assoc, ← hc.eq,
    ← Matrix.mul_assoc, hUu, Matrix.one_mul]

end ManyBody

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- Expectations can be computed in cut coordinates. -/
theorem inner_cutOperator (B : Finset V) (Y : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (φ : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ⟪ManyBody.cutVector B φ, toEuclideanLin (ManyBody.cutOperator B Y) (ManyBody.cutVector B φ)⟫_ℂ =
      ⟪φ, toEuclideanLin Y φ⟫_ℂ := by
  rw [Matrix.inner_toEuclideanLin_eq_trace, Matrix.inner_toEuclideanLin_eq_trace]
  have hv : vecMulVec (WithLp.ofLp (ManyBody.cutVector B φ))
      (star (WithLp.ofLp (ManyBody.cutVector B φ))) =
      (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))).submatrix
          (ManyBody.cutEquiv (fun v ↦ Fin (n v)) B).symm
        (ManyBody.cutEquiv (fun v ↦ Fin (n v)) B).symm := by
    ext a b; simp [vecMulVec_apply]
  rw [hv, ManyBody.cutOperator, reindex_apply, submatrix_mul_equiv, trace_submatrix_equiv]

end Entropy

section RegionalStates

/-!
## Regional density matrices of pure vectors

Partial trace preserves positivity and the squared-norm trace of a pure-state
matrix. Consequently a unit vector gives trace-one regional density matrices and
nonnegative regional entropy; the zero entropy of the empty and full regions is
QICLean's `ManyBody.regionEntropy_empty` and `ManyBody.regionEntropy_univ`.
The configuration splitting includes the one-dimensional empty tensor product.
No gap or locality assumption is needed for these finite-dimensional identities.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, Section 2 (`sec:prelim`), lines 10–25.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

open scoped ComplexOrder

namespace ManyBody

/-- The trace of a reduced pure-state matrix is the squared norm of its vector.
Source: area-law `sec:prelim`, lines 10–25, normalization of density operators
and the one-dimensional empty tensor product. -/
theorem trace_regionState_eq_norm_sq (Λ : Finset (ℤ × ℤ)) (q : ℕ)
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (A : Finset ↥Λ) :
    (ManyBody.regionState Ω A).trace = (‖Ω‖ : ℂ) ^ 2 := by
  rw [ManyBody.trace_regionState A Ω, Complex.ofReal_pow]

/-- Regional entropy of a unit vector is nonnegative.
Source: area-law `sec:prelim`, lines 10–25, entropy of normalized density operators. -/
theorem regionEntropy_nonneg (Λ : Finset (ℤ × ℤ)) (q : ℕ)
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (A : Finset ↥Λ) :
    0 ≤ ManyBody.regionEntropy Ω A :=
  vonNeumannEntropy_nonneg_of_posSemidef_trace_one
    (ManyBody.regionState_posSemidef A Ω) (ManyBody.trace_regionState_eq_one hΩ (D := A))

end ManyBody

end RegionalStates
