/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ActiveTerms
public import QICLean.Spectral.Eigenvalue.DiagonalResponse

/-!
# Particle moves from one common configuration

Localizing number conservation gives one sector per term and basis
configuration. The sector estimate allows a separate final configuration
per term while requiring a single initial one for the whole interaction.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

/-- The basis states in which the number of particles is unchanged
and no site outside `S` has been touched. -/
def particleSector (S : Finset V) (σ : V → Bool) : Finset (V → Bool) :=
  univ.filter fun τ ↦ (occupied τ).card = (occupied σ).card ∧ ∀ x ∉ S, τ x = σ x

theorem mem_particleSector {σ τ : V → Bool} :
    τ ∈ particleSector S σ ↔
      (occupied τ).card = (occupied σ).card ∧ ∀ x ∉ S, τ x = σ x := by
  simp [particleSector]

theorem particleSector_eq_of_mem {σ τ : V → Bool} (h : τ ∈ particleSector S σ) :
    particleSector S σ = particleSector S τ := by
  obtain ⟨he, hv⟩ := mem_particleSector.mp h
  ext ρ
  rw [mem_particleSector, mem_particleSector, he]
  exact and_congr_right fun _ ↦ ⟨fun hu x hx ↦ (hu x hx).trans (hv x hx).symm,
    fun hu x hx ↦ (hu x hx).trans (hv x hx)⟩

theorem mem_particleSector_of_ne_zero (ha : A ∈ supportedOperators Spins S)
    (hc : Commute A (regionCharge occupation Finset.univ)) {σ τ : V → Bool} (h : A σ τ ≠ 0) :
    τ ∈ particleSector S σ := by
  refine mem_particleSector.mpr ⟨(occupied_card_eq_of_commute hc h).symm, fun x hx ↦ ?_⟩
  exact (of_not_not fun he ↦ h (apply_eq_zero_of_mem_supportedOperators ha hx he)).symm

/-- The whole response is controlled by one starting configuration and
individual moves conserving number within each support. -/
theorem exists_particle_moves
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (f : V → ℝ) (z : ι → ℂ) (hk : 0 < k) :
    ∃ σ, ∃ τ : ι → V → Bool, (∀ i, τ i ∈ particleSector (T i) σ) ∧
      ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
        ∑ i, ‖Φ.term i - z i • 1‖ *
          |(∑ x ∈ occupied σ, f x) - ∑ x ∈ occupied (τ i), f x| ^ k := by
  classical
  let Ψ := Φ.symmetrize {Φ.hamiltonian}
  let A (i : ι) : Op := Ψ.term i - z i • 1
  have hs (i : ι) (σ) : σ ∈ particleSector (T i) σ :=
    mem_particleSector.mpr ⟨rfl, fun _ _ ↦ rfl⟩
  have ha (i : ι) (σ τ) (h : A i σ τ ≠ 0) : particleSector (T i) σ = particleSector (T i) τ :=
    particleSector_eq_of_mem (mem_particleSector_of_ne_zero
      (sub_mem (Ψ.mem i) (SMulMemClass.smul_mem _ (one_mem _)))
      ((onSite.observable.commute_symmetrize_singleton hc i).sub_left
        ((Commute.one_left _).smul_left _)) h)
  obtain ⟨σ, τ, hτ, hr⟩ := exists_common_sector_response hs ha
    (fun σ ↦ ∑ x ∈ occupied σ, f x) k
  refine ⟨σ, τ, hτ, ?_⟩
  have he : ∑ i, A i = Φ.hamiltonian - (∑ i, z i) • 1 := by
    rw [← show Ψ.hamiltonian = Φ.hamiltonian from Φ.hamiltonian_symmetrize _ rfl]
    simp only [A, sum_sub_distrib, LocalInteraction.hamiltonian, Finset.sum_smul]
  rw [he, ← field_diagonal, commutatorCLM_pow_sub _ ((Commute.one_right _).smul_right _) hk]
    at hr
  exact hr.trans (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Φ.norm_symmetrize_sub_scalar_le _ i _) (by positivity))

end ManyBody.Wire
