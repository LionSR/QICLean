/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.CrossingWeight
public import QICLean.ManyBody.Hamiltonian.StripClustering
public import QICLean.Analysis.Real.LogGapRate

/-!
# Optimized spatial rates for gapped correlations

Measure distance between the interaction boundaries. The decay rate per range
is asymptotic to `x/e` for small gap ratio `x` and to `log x` for large `x`.
The growth budget only counts terms that can leave a multi-site support.
There is no bound on the ambient volume, degree, on-site fields or ground rank.
-/

@[expose] public section

open Matrix Real SineStrip
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {V κ : Type*} {T : κ → Finset V} {S Y : Finset V} {G : SimpleGraph V}
  {W : ℕ → ℝ} {R N r : ℕ} {a b c k : ℝ}
variable [Fintype κ]
variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
  {Φ : LocalInteraction 𝓡 T} {P A B : Matrix n n ℂ}
  {γ w μ η E : ℝ} {z : ℂ}

/-- **Optimized spatial clustering** with an arbitrary bound on boundary moments.
Use `step_le_of_card_exponential` for a uniform arity budget, or exploit smaller
boundaries and nonuniform step lengths. -/
theorem IsLowEnergyPatch.norm_bandCorrelation_le_optimalRate
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (z = 0 ∧ η + w ≤ μ) ∨ (z = 1 / 2 ∧ w = 0 ∧ μ = 0))
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ a : ℝ, 0 ≤ a → 1 ≤ a * R → ∀ i, ∀ x ∈ T i,
      ∑ y ∈ interactionBoundary T (T i), exp (a * capDistance r (G.edist x y)) ≤
        k * exp (a * R))
    (hc : 0 ≤ c) (hb : 0 < b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y)
    (hr : ∀ x ∈ interactionBoundary T S, ∀ y ∈ interactionBoundary T Y, (r : ℕ∞) ≤ G.edist x y) :
    let x := η / (2 * k * b)
    ‖bandCorrelation z P A B‖ ≤ 12 * (c * (interactionBoundary T S).card / k) ^ optimalPower x *
      exp (-(optimalRate x * (r / R))) * (‖A‖ * ‖B‖) := by
  intro x
  refine le_optimalRate hη (by positivity : 0 < 2 * k * b)
    (by positivity : 0 < (R : ℝ)) (by positivity) fun a ha haR ↦ ?_
  exact hP.norm_bandCorrelation_le_stripPower (LocalInteraction.isHermitian_hamiltonian hH)
    hη hγ hμ (by positivity) (by positivity)
    (norm_heisenberg_commutator_le_boundaryDistance hH ha hR hk (hJ a ha haR)
      hb.le hstep hfirst hd hA hB hr)

/-- Count only sites where an interaction can leave the current support. -/
theorem IsLowEnergyPatch.norm_bandCorrelation_le_of_boundaryCard
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (z = 0 ∧ η + w ≤ μ) ∨ (z = 1 / 2 ∧ w = 0 ∧ μ = 0))
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ i, ((interactionBoundary T (T i)).card : ℝ) ≤ k)
    (hc : 0 ≤ c) (hb : 0 < b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y)
    (hr : ∀ x ∈ interactionBoundary T S, ∀ y ∈ interactionBoundary T Y, (r : ℕ∞) ≤ G.edist x y) :
    let x := η / (2 * k * b)
    ‖bandCorrelation z P A B‖ ≤ 12 * (c * (interactionBoundary T S).card / k) ^ optimalPower x *
      exp (-(optimalRate x * (r / R))) * (‖A‖ * ‖B‖) :=
  hP.norm_bandCorrelation_le_optimalRate hH hη hγ hμ hR₀ hR hk
    (fun _ ha _ ↦ (IsRadialWeight.exponential ha).step_le_of_boundary hR hJ r)
    hc hb hstep hfirst hd hA hB hr

/-- The unique ground state uses the full gap. The same fractional power
applies to the relative strength and the number of sites on the initial cut. -/
theorem IsGapped.norm_ground_correlation_le_optimalRate
    (hH : ∀ i, (Φ.term i).IsHermitian) (hgap : IsGapped Φ.hamiltonian E γ)
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω}) (hγ : 0 < γ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ a : ℝ, 0 ≤ a → 1 ≤ a * R → ∀ i, ∀ x ∈ T i,
      ∑ y ∈ interactionBoundary T (T i), exp (a * capDistance r (G.edist x y)) ≤
        k * exp (a * R))
    (hc : 0 ≤ c) (hb : 0 < b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y)
    (hr : ∀ x ∈ interactionBoundary T S, ∀ y ∈ interactionBoundary T Y, (r : ℕ∞) ≤ G.edist x y) :
    let x := γ / (2 * k * b)
    ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
      ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
      12 * (c * (interactionBoundary T S).card / k) ^ optimalPower x *
        exp (-(optimalRate x * (r / R))) * (‖A‖ * ‖B‖) := by
  intro x
  rw [← norm_bandCorrelation_vecMulVec (1 / 2) hΩ]
  have hP := hgap.isLowEnergyPatch_vecMulVec (LocalInteraction.isHermitian_hamiltonian hH)
    hΩ hline
  exact hP.norm_bandCorrelation_le_optimalRate hH hγ (μ := 0) (by simp)
    (.inr ⟨rfl, rfl, rfl⟩) hR₀ hR hk hJ hc hb hstep hfirst hd hA hB hr

end ManyBody
