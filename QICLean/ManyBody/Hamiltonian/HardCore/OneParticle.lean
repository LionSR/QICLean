/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HardCore.HardCoreNumber
public import QICLean.ManyBody.Hamiltonian.HardCore.PositiveLift

/-!
# The one-particle restriction of the hard-core lift

A vector indexed by sites embeds into occupation space as a superposition of
configurations with exactly one occupied site. On the image of this map the
quadratic lift of a coefficient matrix acts by that coefficient matrix.

Source: Section 2 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

@[expose] public section

open Matrix

namespace ManyBody.HardCore

variable {ι : Type*} [DecidableEq ι]

/-- The occupation configuration with exactly site `v` occupied. -/
def oneParticleConfig (v : ι) : ι → Fin 2 :=
  Pi.single v 1

/-- The occupied site is uniquely determined by its one-particle configuration. -/
theorem oneParticleConfig_injective : Function.Injective (oneParticleConfig : ι → ι → Fin 2) := by
  intro u v h
  by_contra huv
  have hc := congrFun h u
  simp [oneParticleConfig, Pi.single_eq_of_ne huv] at hc

variable [Fintype ι]

/-- The occupation-basis vector with exactly site `v` occupied. -/
noncomputable def oneParticleBasis (v : ι) : (ι → Fin 2) → ℂ :=
  Pi.single (oneParticleConfig v) 1

private theorem qubitLowering_apply (i j : Fin 2) :
    qubitLowering i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [qubitLowering]

private theorem lowering_apply (v : ι) (σ τ : ι → Fin 2) :
    lowering v σ τ =
      if (σ v = 0 ∧ τ v = 1) ∧ (∀ u, u ≠ v → σ u = τ u) then 1 else 0 := by
  rw [lowering, ManyBody.placeAt_apply, qubitLowering_apply]
  by_cases h : ∀ u, u ≠ v → σ u = τ u
  · rw [ite_eq_left h]
    exact if_congr (and_iff_left h).symm rfl rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.2)]

/-- A lowering sends the one-particle basis state to the vacuum at its own site
and annihilates the states at all other sites. -/
theorem lowering_mulVec_oneParticleBasis (u v : ι) :
    (lowering u).mulVec (oneParticleBasis v) =
      if u = v then Pi.single (0 : ι → Fin 2) (1 : ℂ) else 0 := by
  by_cases huv : u = v
  · subst u
    rw [ite_eq_left rfl]
    funext σ
    rw [oneParticleBasis, mulVec_single_one, col_apply, lowering_apply]
    have hσ : (σ v = 0 ∧ oneParticleConfig v v = 1) ∧
        (∀ j, j ≠ v → σ j = oneParticleConfig v j) ↔ σ = 0 := by
      constructor
      · intro h
        funext j
        by_cases hj : j = v
        · subst j
          exact h.1.1
        · simpa [oneParticleConfig, Pi.single_eq_of_ne hj] using h.2 j hj
      · rintro rfl
        exact ⟨⟨rfl, by simp [oneParticleConfig]⟩, fun j hj ↦
          by simp [oneParticleConfig, Pi.single_eq_of_ne hj]⟩
    simp only [hσ]
    by_cases h : σ = 0 <;> simp [h]
  · rw [ite_eq_right huv]
    funext σ
    rw [oneParticleBasis, mulVec_single_one, col_apply, lowering_apply]
    simp [oneParticleConfig, Pi.single_eq_of_ne huv]

/-- Raising at site `v` maps the vacuum to the one-particle basis vector at `v`. -/
theorem lowering_adjoint_mulVec_vacuum (v : ι) :
    (lowering v)ᴴ.mulVec (Pi.single (0 : ι → Fin 2) (1 : ℂ)) = oneParticleBasis v := by
  funext σ
  rw [mulVec_single_one, col_apply, conjTranspose_apply, lowering_apply]
  have hσ : ((0 : ι → Fin 2) v = 0 ∧ σ v = 1) ∧
      (∀ j, j ≠ v → (0 : ι → Fin 2) j = σ j) ↔ σ = oneParticleConfig v := by
    constructor
    · intro h
      funext j
      by_cases hj : j = v
      · subst j
        simpa [oneParticleConfig] using h.1.2
      · simpa [oneParticleConfig, Pi.single_eq_of_ne hj] using (h.2 j hj).symm
    · rintro rfl
      exact ⟨⟨rfl, by simp [oneParticleConfig]⟩, fun j hj ↦
        by simp [oneParticleConfig, Pi.single_eq_of_ne hj]⟩
  simp only [hσ]
  by_cases h : σ = oneParticleConfig v <;> simp [h, oneParticleBasis]

/-- Embed site coordinates as occupation amplitudes with one occupied site. -/
noncomputable def oneParticleEmbedding (x : ι → ℂ) : (ι → Fin 2) → ℂ :=
  ∑ v, x v • oneParticleBasis v

/-- Reading the one-particle configuration at `v` recovers the original site coordinate. -/
theorem oneParticleEmbedding_apply_oneParticleConfig (x : ι → ℂ) (v : ι) :
    oneParticleEmbedding x (oneParticleConfig v) = x v := by
  simp only [oneParticleEmbedding, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp [oneParticleBasis]
  · intro u _ huv
    have hn : oneParticleConfig v ≠ oneParticleConfig u :=
      fun h ↦ huv (oneParticleConfig_injective h.symm)
    simp [oneParticleBasis, Pi.single_eq_of_ne hn]
  · simp

/-- One-particle amplitudes determine the original site vector. -/
theorem oneParticleEmbedding_injective :
    Function.Injective (oneParticleEmbedding : (ι → ℂ) → (ι → Fin 2) → ℂ) := by
  intro x y h
  funext v
  simpa only [oneParticleEmbedding_apply_oneParticleConfig] using congrFun h (oneParticleConfig v)

/-- An occupation configuration has particle number one exactly when it
has a single occupied site. -/
theorem occupation_eq_one_iff (σ : ι → Fin 2) :
    occupation σ = 1 ↔ ∃ v, σ = oneParticleConfig v := by
  classical
  constructor
  · intro h
    have hex : ∃ v, σ v ≠ 0 := by
      by_contra! hn
      simp [occupation, hn] at h
    obtain ⟨v, hv⟩ := hex
    have hv1 : (σ v : ℕ) = 1 := by
      have hne : (σ v : ℕ) ≠ 0 := fun he ↦ hv (Fin.ext he)
      have hlt := (σ v).isLt
      omega
    have hsum := Finset.sum_erase_add (s := Finset.univ)
      (fun u ↦ (σ u : ℕ)) (Finset.mem_univ v)
    change (∑ u ∈ Finset.univ.erase v, (σ u : ℕ)) + (σ v : ℕ) = occupation σ at hsum
    have hz : (∑ u ∈ Finset.univ.erase v, (σ u : ℕ)) = 0 := by omega
    refine ⟨v, funext fun u ↦ ?_⟩
    by_cases hu : u = v
    · subst u
      simpa [oneParticleConfig] using (Fin.ext hv1 : σ v = 1)
    · have hu0 : (σ u : ℕ) = 0 := by
        have hb := Finset.single_le_sum (f := fun j ↦ (σ j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
        omega
      simpa [oneParticleConfig, Pi.single_eq_of_ne hu] using (Fin.ext hu0 : σ u = 0)
  · rintro ⟨v, rfl⟩
    unfold occupation
    rw [Finset.sum_eq_single v]
    · simp [oneParticleConfig]
    · intro u _ hu
      simp [oneParticleConfig, Pi.single_eq_of_ne hu]
    · simp

/-- One-particle vectors vanish on every occupation configuration outside that sector. -/
theorem oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one (x : ι → ℂ)
    (σ : ι → Fin 2) (hσ : occupation σ ≠ 1) : oneParticleEmbedding x σ = 0 := by
  simp only [oneParticleEmbedding, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hne : σ ≠ oneParticleConfig v := fun h ↦ hσ ((occupation_eq_one_iff σ).mpr ⟨v, h⟩)
  simp [oneParticleBasis, Pi.single_eq_of_ne hne]

/-- The one-particle embedding preserves the Euclidean norm. -/
theorem norm_toLp_oneParticleEmbedding (x : ι → ℂ) :
    ‖WithLp.toLp 2 (oneParticleEmbedding x)‖ = ‖WithLp.toLp 2 x‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ σ : ι → Fin 2, ‖oneParticleEmbedding x σ‖ ^ 2) = ∑ v, ‖x v‖ ^ 2
  let s := Finset.univ.image (oneParticleConfig : ι → ι → Fin 2)
  calc
    _ = ∑ σ ∈ s, ‖oneParticleEmbedding x σ‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      have hne : occupation σ ≠ 1 := by
        intro h
        obtain ⟨v, rfl⟩ := (occupation_eq_one_iff σ).mp h
        exact hσ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      simp [oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one x σ hne]
    _ = _ := by
      dsimp [s]
      rw [Finset.sum_image oneParticleConfig_injective.injOn]
      simp only [oneParticleEmbedding_apply_oneParticleConfig]

/-- The one-particle embedding as a linear isometry of Euclidean spaces. -/
noncomputable def oneParticleIsometry :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Fin 2) where
  toFun x := WithLp.toLp 2 (oneParticleEmbedding x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    change oneParticleEmbedding (x.ofLp + y.ofLp) =
      oneParticleEmbedding x.ofLp + oneParticleEmbedding y.ofLp
    simp only [oneParticleEmbedding, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    change oneParticleEmbedding (c • x.ofLp) = c • oneParticleEmbedding x.ofLp
    simp only [oneParticleEmbedding, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  norm_map' x := norm_toLp_oneParticleEmbedding x.ofLp

/-- The image of the site embedding is exactly the unit-eigenvalue space of number. -/
theorem numberOperator_mulVec_eq_self_iff (x : (ι → Fin 2) → ℂ) :
    (numberOperator : Matrix (ι → Fin 2) (ι → Fin 2) ℂ).mulVec x = x ↔
      ∃ y : ι → ℂ, x = oneParticleEmbedding y := by
  rw [numberOperator_eq_diagonal, funext_iff]
  simp only [Matrix.mulVec_diagonal]
  constructor
  · intro h
    refine ⟨fun v ↦ x (oneParticleConfig v), funext fun σ ↦ ?_⟩
    by_cases hσ : occupation σ = 1
    · obtain ⟨v, rfl⟩ := (occupation_eq_one_iff σ).mp hσ
      exact (oneParticleEmbedding_apply_oneParticleConfig
        (fun u : ι ↦ x (oneParticleConfig u)) v).symm
    · have hcast : (occupation σ : ℂ) ≠ 1 := by exact_mod_cast hσ
      have hz : ((occupation σ : ℂ) - 1) * x σ = 0 := by
        rw [sub_mul, one_mul, h σ, sub_self]
      rw [oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one _ _ hσ]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hcast)
  · rintro ⟨y, rfl⟩ σ
    by_cases hσ : occupation σ = 1
    · simp [hσ]
    · simp [oneParticleEmbedding_apply_eq_zero_of_occupation_ne_one y σ hσ]

/-- The Euclidean isometry has range exactly the physical one-particle sector. -/
theorem isParticleSector_one_iff (x : EuclideanSpace ℂ (ι → Fin 2)) :
    IsParticleSector 1 x ↔ ∃ y : EuclideanSpace ℂ ι, x = oneParticleIsometry y := by
  have h : IsParticleSector 1 x ↔ (numberOperator : Matrix (ι → Fin 2) (ι → Fin 2) ℂ).mulVec
      x.ofLp = x.ofLp := by
    simp only [IsParticleSector, Nat.cast_one, one_smul]
    constructor
    · intro hx
      exact congrArg WithLp.ofLp hx
    · intro hx
      apply WithLp.ofLp_injective 2
      exact hx
  rw [h, numberOperator_mulVec_eq_self_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨WithLp.toLp 2 y, WithLp.ofLp_injective 2 hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.ofLp, rfl⟩

/-- Lowering at a site reads that site's coordinate of a one-particle vector. -/
theorem lowering_mulVec_oneParticleEmbedding (v : ι) (x : ι → ℂ) :
    (lowering v).mulVec (oneParticleEmbedding x) =
      x v • Pi.single (0 : ι → Fin 2) (1 : ℂ) := by
  rw [oneParticleEmbedding, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, lowering_mulVec_oneParticleBasis, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The hard-core lift restricts to its coefficient matrix on the one-particle image. -/
theorem quadraticLift_mulVec_oneParticleEmbedding (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (quadraticLift lowering A).mulVec (oneParticleEmbedding x) =
      oneParticleEmbedding (A.mulVec x) := by
  change (∑ u, ∑ v, A u v • ((lowering u)ᴴ * lowering v)).mulVec (oneParticleEmbedding x) =
    oneParticleEmbedding (A.mulVec x)
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    lowering_mulVec_oneParticleEmbedding, Matrix.mulVec_smul, lowering_adjoint_mulVec_vacuum,
    smul_smul]
  conv_rhs => rw [oneParticleEmbedding]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]

/-- The quadratic lift intertwines the Euclidean one-particle isometry
with its coefficient operator. -/
theorem toEuclideanLin_quadraticLift_oneParticleIsometry (A : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (quadraticLift lowering A) (oneParticleIsometry x) =
      oneParticleIsometry (Matrix.toEuclideanLin A x) := by
  apply WithLp.ofLp_injective 2
  exact quadraticLift_mulVec_oneParticleEmbedding A x.ofLp

end ManyBody.HardCore
