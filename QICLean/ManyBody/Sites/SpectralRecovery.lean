/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionIndependence
public import QICLean.Entropy.Renyi.CappedTrace

/-!
# Recovery from product tests using the marginal spectrum

Project first, then apply Uhlmann. The rank term and the discarded
weight have the same coefficient at the spectral cut `ε / 2`. The
resulting truncated spectral sum gives a Rényi bound and can also
be controlled by a surprisal tail at a freely chosen width.
-/

@[expose] public section

open Matrix Matrix.Grothendieck
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {P Q : Finset V}

variable {ψ φ : EuclideanSpace ℂ (Config X)}
    {ε : ℝ} (h : Disjoint P Q) (hε : 0 ≤ ε)
    (hprod : ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤ ε * ‖A‖ * ‖B‖)

include h hε hprod

/-- **Spectrum-dependent recovery.** For two arbitrary vectors, take
`ρ` to be the average of the two marginals. The squared error of one
exterior unitary is at most four times the spectral mass capped at
`ε / 2`. No rank hypothesis or tail parameter is needed. -/
theorem exists_supported_unitary_of_product_spectrum
    {ρ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hρ : ρ.PosSemidef)
    (havg : regionState ψ P + regionState φ P = ρ + ρ) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X (P ∪ Q)ᶜ ∧
      ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤
        4 * ∑ i, min (ε / 2) (hρ.isHermitian.eigenvalues i) := by
  let p := spectralProjectionGE ρ (ε / 2)
  have hp : IsStarProjection p := hρ.isHermitian.isStarProjection_spectralProjectionGE _
  obtain ⟨U, hu, hs, he⟩ := exists_supported_unitary_of_projected_product h hε hprod hp
  refine ⟨U, hu, hs, he.trans ?_⟩
  rw [havg, Matrix.mul_add, trace_add, Complex.add_re,
    ← hρ.isHermitian.rank_add_tail_eq_sum_min]
  have hcost := mul_le_mul_of_nonneg_right (testCost_le_two_mul
    (min_le_left p.rank (Fintype.card (RegionConfig X Q)))) hε
  unfold p at *
  linarith

/-- **Rényi recovery.** One unitary obeys every order `0 < α < 1`
simultaneously. For normalized states the error is controlled by the
effective dimension `exp(S_α)` of the average marginal. -/
theorem exists_supported_unitary_of_product_renyi
    {ρ : Matrix (RegionConfig X P) (RegionConfig X P) ℂ} (hρ : ρ.PosSemidef)
    (havg : regionState ψ P + regionState φ P = ρ + ρ) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X (P ∪ Q)ᶜ ∧
      ∀ α : ℝ, 0 < α → α < 1 → ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤
        4 * (ε / 2 * Real.exp (renyiEntropy ρ hρ.isHermitian α)) ^ (1 - α) := by
  obtain ⟨U, hu, hs, he⟩ := exists_supported_unitary_of_product_spectrum h hε hprod hρ havg
  exact ⟨U, hu, hs, fun _ hα hα' ↦ he.trans
    (mul_le_mul_of_nonneg_left (hρ.sum_min_le_renyi (by positivity) hα hα') (by norm_num))⟩

/-- **Tail recovery.** For a shared normalized marginal there is a
single exterior unitary valid for every spectral center and width. -/
theorem exists_supported_unitary_of_product_surprisal
    (hψ : ‖ψ‖ = 1) (hP : regionState ψ P = regionState φ P) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X (P ∪ Q)ᶜ ∧
      ∀ S w : ℝ, ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤ 2 * Real.exp (S + w) * ε +
        4 * Entropy.surprisalTail (regionState_posSemidef P ψ).isHermitian.eigenvalues S w := by
  have hρ := regionState_posSemidef P ψ
  obtain ⟨U, hu, hs, he⟩ := exists_supported_unitary_of_product_spectrum h hε hprod hρ
    (by rw [hP])
  refine ⟨U, hu, hs, fun S w ↦ he.trans ?_⟩
  have hproj := hρ.isHermitian.isStarProjection_spectralProjectionGE (Real.exp (-(S + w)))
  have hopt := (hρ.isHermitian.sum_min_variational (ε / 2)).2.2
    (show _ ∈ _ from ⟨_, hproj, rfl⟩)
  have hr := mul_le_mul_of_nonneg_right
    (hρ.rank_spectralProjectionGE_exp_le (trace_regionState_eq_one hψ) S w) hε
  have ht := hρ.trace_complement_spectralProjectionGE_le_surprisalTail S w
  linarith

end ManyBody
