/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.HardCore.NumberSectors
public import QICLean.ManyBody.Hamiltonian.HardCore.OneParticle
public import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeHamiltonian
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The all-sector gap of the Hastings tree Hamiltonian

A nonzero eigenvector has a nonzero occupation-sector component. The
vacuum is killed, the one-particle restriction is the vertex Gram matrix,
and the sector bounds apply to every remaining component.

Source: Section 3 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace ManyBody.HardCore.RootedTree

/-- The Hastings tree Hamiltonian preserves the number of particles. -/
theorem hastingsHamiltonian_preservesOccupation (L : ℕ) :
    PreservesOccupation (hastingsHamiltonian L) :=
  preservesOccupation_quadraticLift (hastingsVertexGram L)

/-- The zero-particle part of any vector is killed by the tree Hamiltonian. -/
theorem hastingsHamiltonian_mulVec_numberSectorPart_zero (L : ℕ)
    (x : Configuration L → ℂ) :
    (hastingsHamiltonian L).mulVec (numberSectorPart 0 x) = 0 := by
  rw [numberSectorPart_zero, Matrix.mulVec_smul, hastingsHamiltonian_mulVec_vacuum, smul_zero]

/-- The Hastings tree Hamiltonian acts by the vertex Gram matrix on one-particle vectors. -/
theorem hastingsHamiltonian_oneParticleIsometry (L : ℕ) (x : EuclideanSpace ℂ (Site 256 L)) :
    Matrix.toEuclideanLin (hastingsHamiltonian L) (oneParticleIsometry x) =
      oneParticleIsometry (Matrix.toEuclideanLin (hastingsVertexGram L) x) :=
  toEuclideanLin_quadraticLift_oneParticleIsometry (hastingsVertexGram L) x

/-- Every nonzero real eigenvalue of the full tree Hamiltonian is at least `735/2048`. -/
theorem hastingsHamiltonian_eigenvalue_ge (L : ℕ) {μ : ℝ} (hμ : μ ≠ 0)
    {x : Configuration L → ℂ} (hx : x ≠ 0)
    (he : (hastingsHamiltonian L).mulVec x = (μ : ℂ) • x) :
    735 / 2048 ≤ μ := by
  obtain ⟨m, hm⟩ := exists_numberSectorPart_ne_zero hx
  let y := numberSectorPart m x
  let φ : EuclideanSpace ℂ (Configuration L) := WithLp.toLp 2 y
  have hφ : φ ≠ 0 := by
    intro h
    apply hm
    exact congrArg WithLp.ofLp h
  have hsector : IsParticleSector m φ := isParticleSector_numberSectorPart m x
  have hey : (hastingsHamiltonian L).mulVec y = (μ : ℂ) • y :=
    (hastingsHamiltonian_preservesOccupation L).mulVec_numberSectorPart_of_eigen he m
  have heφ : Matrix.toEuclideanLin (hastingsHamiltonian L) φ = (μ : ℂ) • φ := by
    apply WithLp.ofLp_injective 2
    exact hey
  rcases m with _ | m
  · have h := hastingsHamiltonian_mulVec_numberSectorPart_zero L x
    change (hastingsHamiltonian L).mulVec (numberSectorPart 0 x) =
      (μ : ℂ) • numberSectorPart 0 x at hey
    rw [h] at hey
    exact ((smul_eq_zero.mp hey.symm).elim (Complex.ofReal_ne_zero.mpr hμ) hm).elim
  rcases m with _ | m
  · obtain ⟨z, hz⟩ := (isParticleSector_one_iff φ).mp hsector
    have hz0 : z.ofLp ≠ 0 := by
      intro hz0
      have hzz : z = 0 := WithLp.ofLp_injective 2 hz0
      exact hφ (by simp [hz, hzz])
    have hGz : Matrix.toEuclideanLin (hastingsVertexGram L) z = (μ : ℂ) • z := by
      apply oneParticleIsometry.injective
      rw [← hastingsHamiltonian_oneParticleIsometry, ← hz, heφ, hz, map_smul]
    have hG : (hastingsVertexGram L).mulVec z.ofLp = (μ : ℂ) • z.ofLp :=
      congrArg WithLp.ofLp hGz
    have hgap := hastings_vertexGram_eigenvalue_ge hμ hz0
      (by simpa only [hastingsVertexGram, RCLike.real_smul_eq_coe_smul (K := ℂ)] using! hG)
    exact (by norm_num : (735 / 2048 : ℝ) ≤ 49 / 64).trans hgap
  · have hbound := hastingsHamiltonian_sector_energy_ge L (by omega) hsector
    rw [heφ, inner_smul_right, inner_self_eq_norm_sq_to_K] at hbound
    change (735 / 2048 : ℝ) * ‖φ‖ ^ 2 ≤ ((μ : ℂ) * (‖φ‖ : ℂ) ^ 2).re at hbound
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hbound
    exact le_of_mul_le_mul_right hbound (sq_pos_of_pos (norm_pos_iff.mpr hφ))

/-- The full Hastings Hamiltonian has a nonzero zero-energy eigenspace
and a gap of at least `735/2048`. -/
theorem hastingsHamiltonian_isGapped (L : ℕ) :
    IsGapped (hastingsHamiltonian L) 0 (735 / 2048) := by
  let H := hastingsHamiltonian L
  have hH := (hastingsHamiltonian_posSemidef L).isHermitian
  apply (isGapped_iff_eigenvalues hH).mpr
  refine ⟨?_, fun k ↦ ?_⟩
  · let vac : Configuration L → ℂ := Pi.single 0 1
    have hmem : WithLp.toLp 2 vac ∈ groundSpace H 0 := by
      apply mem_groundSpace_iff_mulVec.mpr
      simpa only [Complex.ofReal_zero, zero_smul] using hastingsHamiltonian_mulVec_vacuum L
    intro hbot
    change groundSpace H 0 = ⊥ at hbot
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrFun (congrArg WithLp.ofLp hmem) (0 : Configuration L)
    simp [vac] at h1
  · by_cases hk : hH.eigenvalues k = 0
    · exact Or.inl hk
    · have hne : (⇑(hH.eigenvectorBasis k) : Configuration L → ℂ) ≠ 0 := by
        intro h
        apply hH.eigenvectorBasis.orthonormal.ne_zero k
        apply WithLp.ofLp_injective 2
        exact h
      exact Or.inr (by
        simpa only [zero_add] using hastingsHamiltonian_eigenvalue_ge L hk hne
          (by simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
            hH.mulVec_eigenvectorBasis k))

/-- The one-particle depth mode embedded in physical occupation space. -/
noncomputable def hastingsPhysicalMode (L : ℕ) : Configuration L → ℂ :=
  oneParticleEmbedding (hastingsComplexMode L)

/-- The embedded depth mode is a zero-energy vector. -/
theorem hastingsHamiltonian_mulVec_physicalMode (L : ℕ) :
    (hastingsHamiltonian L).mulVec (hastingsPhysicalMode L) = 0 := by
  change (quadraticLift lowering (hastingsVertexGram L)).mulVec
    (oneParticleEmbedding (hastingsComplexMode L)) = 0
  rw [quadraticLift_mulVec_oneParticleEmbedding,
    (hastingsVertexGram_mulVec_eq_zero_iff L _).mpr ⟨1, (one_smul ℂ _).symm⟩]
  simp [oneParticleEmbedding]

/-- A zero-energy vector has no component of particle number at least two. -/
theorem numberSectorPart_eq_zero_of_hastingsHamiltonian_mulVec_eq_zero (L : ℕ)
    {x : Configuration L → ℂ} (hx : (hastingsHamiltonian L).mulVec x = 0)
    {m : ℕ} (hm : 2 ≤ m) :
    numberSectorPart m x = 0 := by
  let φ : EuclideanSpace ℂ (Configuration L) := WithLp.toLp 2 (numberSectorPart m x)
  have hH : Matrix.toEuclideanLin (hastingsHamiltonian L) φ = 0 := by
    apply WithLp.ofLp_injective 2
    change (hastingsHamiltonian L).mulVec (numberSectorPart m x) = 0
    rw [(hastingsHamiltonian_preservesOccupation L).mulVec_numberSectorPart, hx]
    funext σ
    simp [numberSectorPart]
  have hb := hastingsHamiltonian_sector_energy_ge L hm (isParticleSector_numberSectorPart m x)
  change (735 / 2048 : ℝ) * ‖φ‖ ^ 2 ≤ _ at hb
  rw [hH, inner_zero_right, Complex.zero_re] at hb
  by_contra hne
  have hφ : φ ≠ 0 := fun h ↦ hne (congrArg WithLp.ofLp h)
  exact (not_lt_of_ge hb) (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hφ)))

/-- The kernel of the Hastings Hamiltonian consists exactly of the vacuum and
the embedded one-particle depth mode and their linear combinations. -/
theorem hastingsHamiltonian_mulVec_eq_zero_iff (L : ℕ) (x : Configuration L → ℂ) :
    (hastingsHamiltonian L).mulVec x = 0 ↔ ∃ a c : ℂ,
      x = a • Pi.single (0 : Configuration L) 1 + c • hastingsPhysicalMode L := by
  constructor
  · intro hx
    let y := numberSectorPart 1 x
    have hy : (numberOperator : Matrix (Configuration L) (Configuration L) ℂ).mulVec y = y := by
      simpa only [Nat.cast_one, one_smul] using numberOperator_mulVec_numberSectorPart 1 x
    obtain ⟨z, hz⟩ := (numberOperator_mulVec_eq_self_iff y).mp hy
    have hH : (hastingsHamiltonian L).mulVec y = 0 := by
      rw [(hastingsHamiltonian_preservesOccupation L).mulVec_numberSectorPart 1 x, hx]
      funext σ
      simp [numberSectorPart]
    have hG : (hastingsVertexGram L).mulVec z = 0 := by
      change (quadraticLift lowering (hastingsVertexGram L)).mulVec y = 0 at hH
      rw [hz, quadraticLift_mulVec_oneParticleEmbedding] at hH
      apply oneParticleEmbedding_injective
      simpa [oneParticleEmbedding] using hH
    obtain ⟨c, hc⟩ := (hastingsVertexGram_mulVec_eq_zero_iff L z).mp hG
    have hmode : y = c • hastingsPhysicalMode L := by
      rw [hz, hc]
      simp only [hastingsPhysicalMode, oneParticleEmbedding, Pi.smul_apply, Finset.smul_sum,
        smul_eq_mul, smul_smul]
    refine ⟨x 0, c, funext fun σ ↦ ?_⟩
    by_cases hσ0 : occupation σ = 0
    · have hv := (occupation_eq_zero_iff σ).mp hσ0
      subst σ
      have hp : hastingsPhysicalMode L 0 = 0 :=
        oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one _ _ (by simp [occupation])
      simp [hp]
    · have hs : σ ≠ 0 := fun h ↦ hσ0 ((occupation_eq_zero_iff σ).mpr h)
      by_cases hσ1 : occupation σ = 1
      · have hp := congrFun hmode σ
        simpa [y, numberSectorPart, hσ1, Pi.single_eq_of_ne hs] using hp
      · have hm : 2 ≤ occupation σ := by omega
        have hzero := numberSectorPart_eq_zero_of_hastingsHamiltonian_mulVec_eq_zero L hx hm
        have hzσ : x σ = 0 := by
          simpa [numberSectorPart] using congrFun hzero σ
        have hp : hastingsPhysicalMode L σ = 0 :=
          oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one _ _ hσ1
        simp [hzσ, hp, Pi.single_eq_of_ne hs]
  · rintro ⟨a, c, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hastingsHamiltonian_mulVec_vacuum, hastingsHamiltonian_mulVec_physicalMode]
    simp

/-- The physical vacuum vector of the tree. -/
noncomputable def hastingsVacuum (L : ℕ) : EuclideanSpace ℂ (Configuration L) :=
  WithLp.toLp 2 (Pi.single 0 1)

/-- The physical depth mode in Euclidean coordinates. -/
noncomputable def hastingsModeVector (L : ℕ) : EuclideanSpace ℂ (Configuration L) :=
  WithLp.toLp 2 (hastingsPhysicalMode L)

/-- The vacuum and the physical depth mode span the full zero-energy eigenspace. -/
theorem hastings_groundSpace_eq_span (L : ℕ) :
    groundSpace (hastingsHamiltonian L) 0 =
      Submodule.span ℂ {hastingsVacuum L, hastingsModeVector L} := by
  ext x
  rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul,
    hastingsHamiltonian_mulVec_eq_zero_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, c, hx⟩
    refine ⟨a, c, ?_⟩
    apply WithLp.ofLp_injective 2
    exact hx.symm
  · rintro ⟨a, c, hx⟩
    exact ⟨a, c, (congrArg WithLp.ofLp hx).symm⟩

/-- The vacuum is a unit vector. -/
theorem norm_hastingsVacuum (L : ℕ) : ‖hastingsVacuum L‖ = 1 := by
  change ‖(PiLp.single 2 (0 : Configuration L) 1 :
    EuclideanSpace ℂ (Configuration L))‖ = 1
  rw [PiLp.norm_single, norm_one]

/-- The embedded depth mode is a unit vector. -/
theorem norm_hastingsModeVector (L : ℕ) : ‖hastingsModeVector L‖ = 1 := by
  change ‖WithLp.toLp 2 (oneParticleEmbedding (hastingsComplexMode L))‖ = 1
  rw [norm_toLp_oneParticleEmbedding]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have he : (star (hastingsComplexMode L) ⬝ᵥ hastingsComplexMode L).re =
      ‖WithLp.toLp 2 (hastingsComplexMode L)‖ ^ 2 :=
    Matrix.re_star_dotProduct_self_eq_norm_sq _
  rw [← he, hastingsComplexMode_self_dotProduct, Complex.one_re, one_pow]

/-- The vacuum is orthogonal to the embedded mode in the one-particle sector. -/
theorem inner_hastingsVacuum_hastingsModeVector (L : ℕ) :
    ⟪hastingsVacuum L, hastingsModeVector L⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  let vac : Configuration L → ℂ := Pi.single 0 1
  change hastingsPhysicalMode L ⬝ᵥ star vac = 0
  have hstar : star vac = vac := by
    funext σ
    by_cases hσ : σ = 0 <;> simp [vac, hσ, Pi.single_eq_of_ne]
  rw [hstar]
  change hastingsPhysicalMode L ⬝ᵥ (Pi.single 0 1 : Configuration L → ℂ) = 0
  rw [dotProduct_single_one]
  exact oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one _ _ (by simp [occupation])

/-- The two displayed ground vectors are an orthonormal family. -/
theorem hastings_ground_vectors_orthonormal (L : ℕ) :
    Orthonormal ℂ ![hastingsVacuum L, hastingsModeVector L] := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := inner_hastingsVacuum_hastingsModeVector L
  have h' : ⟪hastingsModeVector L, hastingsVacuum L⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h]
    simp
  fin_cases i <;> fin_cases j <;>
    simp [h, h', inner_self_eq_norm_sq_to_K, norm_hastingsVacuum, norm_hastingsModeVector]

/-- The zero-energy eigenspace has dimension exactly two. -/
theorem finrank_hastings_groundSpace (L : ℕ) :
    Module.finrank ℂ (groundSpace (hastingsHamiltonian L) 0) = 2 := by
  rw [hastings_groundSpace_eq_span]
  have hr : Set.range ![hastingsVacuum L, hastingsModeVector L] =
      ({hastingsVacuum L, hastingsModeVector L} : Set (EuclideanSpace ℂ (Configuration L))) := by
    ext x
    simp [or_comm]
  rw [← hr, finrank_span_eq_card (hastings_ground_vectors_orthonormal L).linearIndependent,
    Fintype.card_fin]

end ManyBody.HardCore.RootedTree
