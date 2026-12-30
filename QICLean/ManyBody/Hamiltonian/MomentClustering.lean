/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.BoundaryWeight
public import QICLean.ManyBody.Hamiltonian.GroundLocality

/-!
# Clustering from one spatial moment, with boundary weights

For arbitrary range and graph, a weighted incidence bound controls correlations.
The spatial factor is a fractional power of the smaller of two sums of inverse
distance weights. In particular even on a growing region there need be no penalty
for sites deep in the interior. The bound is independent of the on-site fields
and of the rank of the low-energy projection.
-/

@[expose] public section

open Matrix GaussianFilter Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {V : Type*} {G : SimpleGraph V} {W : ℕ → ℝ} {S Y D : Finset V} {R l : ℕ}
variable [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {κ : Type*} [Fintype κ] {T : κ → Finset V}
  {Φ : Interaction X T} {A B : Matrix (Config X) (Config X) ℂ} {M : ℝ}
variable {P : Matrix (Config X) (Config X) ℂ} {w γ E : ℝ}

/-- Unsymmetrized low-band estimate with the optimal threshold on `w`. -/
theorem IsLowEnergyPatch.norm_connected_le_boundaryWeight
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hγ : w < γ)
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) :
    ‖P * A * (1 - P) * B * P‖ ≤
      6 * min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) ^
        clusteringPower ((γ - w) / 2) (2 * M) * (‖A‖ * ‖B‖) :=
  hP.norm_connected_le_rpow (Φ.isHermitian_hamiltonian hH) hγ (by positivity)
    (le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW))
    (Interaction.norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB hSY R)

/-- Full spectral separation for the ordinary correlation of any ground space. -/
theorem IsGapped.norm_excursion_le_boundaryWeight (hgap : IsGapped Φ.hamiltonian E γ)
    (hγ : 0 < γ)
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    ‖P * A * (1 - P) * B * P‖ ≤
      9 * min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) ^
        clusteringPower γ (2 * M) * (‖A‖ * ‖B‖) :=
  hgap.norm_excursion_le_rpow (Φ.isHermitian_hamiltonian hH) hγ (by positivity)
    (le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW))
    (Interaction.norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB hSY R)

/-- The two ground-space compressions almost commute. -/
theorem IsGapped.norm_compressed_commutator_le_boundaryWeight
    (hgap : IsGapped Φ.hamiltonian E γ) (hγ : 0 < γ)
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤
      6 * min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) ^
        clusteringPower γ (2 * M) * (‖A‖ * ‖B‖) := by
  have hc : 0 ≤ min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) :=
    le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW)
  refine hgap.norm_compressed_commutator_le_rpow (Φ.isHermitian_hamiltonian hH) hγ hc
    (v := 2 * M) fun t ↦ ?_
  exact (Interaction.norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB hSY R t).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))

/-- Rank-one covariance, without centering the observables. -/
theorem IsGapped.norm_ground_correlation_le_boundaryWeight
    (hgap : IsGapped Φ.hamiltonian E γ) (hγ : 0 < γ)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) :
    ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
      ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
      6 * min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) ^
        clusteringPower γ (2 * M) * (‖A‖ * ‖B‖) :=
  hgap.norm_ground_correlation_le_rpow (Φ.isHermitian_hamiltonian hH) hΩ hline hγ
    (by positivity) (le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW))
    (Interaction.norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB hSY R)

/-- Explicit distance and support dependence with no radial-growth assumption. -/
theorem IsGapped.norm_excursion_le_of_moment (hgap : IsGapped Φ.hamiltonian E γ)
    (hγ : 0 < γ)
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : IsGraphSeparated G S Y l) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    ‖P * A * (1 - P) * B * P‖ ≤
      9 * ((min S.card Y.card : ℕ) / W (l + 1)) ^ clusteringPower γ (2 * M) * (‖A‖ * ‖B‖) :=
  hgap.norm_excursion_le_rpow (Φ.isHermitian_hamiltonian hH) hγ (by positivity)
    (div_nonneg (Nat.cast_nonneg _) (hW.pos _).le)
    (Interaction.norm_heisenberg_commutator_le_of_moment hH hW hM h hA hB hSY)

end ManyBody
