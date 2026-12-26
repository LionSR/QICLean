/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# Entropy bounds on zero modes are open conditions

On a finite system, the matrices all of whose normalized zero modes have entropy above a constant
on a given region form an open set. Hence the absence of a weakly entangled zero mode at one value
of the couplings persists for all small changes of the couplings, within any symmetry class. The
statement concerns the entropy only: the zero modes themselves may disappear.

## Main results

* `ManyBody.continuousOn_regionEntropy` — the entropy of a region is continuous on unit vectors.
* `ManyBody.eventually_forall_zeroMode_lt_regionEntropy` — the open condition.
-/

public section

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

omit [∀ v, DecidableEq (X v)] in
/-- The regional state depends continuously on the vector. -/
theorem continuous_regionState (D : Finset V) :
    Continuous fun Ω : EuclideanSpace ℂ (Config X) ↦ regionState Ω D := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [regionState, regionMatrix_apply, vecMulVec_apply, Pi.star_apply]
  fun_prop

/-- The entropy of a region is continuous on the unit sphere. -/
theorem continuousOn_regionEntropy (D : Finset V) :
    ContinuousOn (fun Ω : EuclideanSpace ℂ (Config X) ↦ regionEntropy Ω D)
      (Metric.sphere 0 1) := by
  refine Matrix.continuousOn_vonNeumannEntropy (fun Ω ↦ regionState_isHermitian D Ω)
    (continuous_regionState D).continuousOn fun Ω hΩ i ↦ ?_
  have hpos := regionState_posSemidef D Ω
  have hsum : ∑ i, hpos.isHermitian.eigenvalues i = 1 := by
    have h1 := hpos.isHermitian.trace_eq_sum_eigenvalues
    rw [trace_regionState_eq_one (by simpa using hΩ)] at h1
    exact Complex.ofReal_injective (by simpa using h1.symm)
  refine ⟨hpos.eigenvalues_nonneg i, ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ hpos.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- **An entropy bound on all zero modes is an open condition.** If every normalized zero mode of
`H₀` has entropy above `C` on the region `D`, then so has every normalized zero mode of every
matrix close to `H₀`. -/
theorem eventually_forall_zeroMode_lt_regionEntropy {H₀ : Matrix (Config X) (Config X) ℂ}
    {D : Finset V} {C : ℝ}
    (h : ∀ Ψ ∈ groundSpace H₀ 0, ‖Ψ‖ = 1 → C < regionEntropy Ψ D) :
    ∀ᶠ H in 𝓝 H₀, ∀ Ψ ∈ groundSpace H 0, ‖Ψ‖ = 1 → C < regionEntropy Ψ D := by
  have hzero (H : Matrix (Config X) (Config X) ℂ) (Ψ : EuclideanSpace ℂ (Config X)) :
      Ψ ∈ groundSpace H 0 ↔ H *ᵥ WithLp.ofLp Ψ = 0 := by
    rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
  have key := (isCompact_sphere (0 : EuclideanSpace ℂ (Config X)) 1)
    |>.eventually_forall_of_forall_eventually (x₀ := H₀)
      (P := fun H Ψ ↦ ‖Ψ‖ = 1 → H *ᵥ WithLp.ofLp Ψ = 0 → C < regionEntropy Ψ D) fun Ψ hΨ ↦ ?_
  · filter_upwards [key] with H hH Ψ hΨ hnorm
    exact hH Ψ (by simpa using hnorm) hnorm ((hzero H Ψ).mp hΨ)
  · by_cases h0 : H₀ *ᵥ WithLp.ofLp Ψ = 0
    · have h1 : C < regionEntropy Ψ D := h Ψ ((hzero H₀ Ψ).mpr h0) (by simpa using hΨ)
      have h2 : ∀ᶠ Φ in 𝓝 Ψ, Φ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Config X)) 1 →
          C < regionEntropy Φ D :=
        eventually_nhdsWithin_iff.mp ((continuousOn_regionEntropy D Ψ hΨ).eventually_const_lt h1)
      exact (continuous_snd.tendsto (H₀, Ψ) |>.eventually h2).mono
        fun z hz hnorm _ ↦ hz (by simpa using hnorm)
    · have hc : Continuous fun z : Matrix (Config X) (Config X) ℂ × EuclideanSpace ℂ (Config X) ↦
          z.1 *ᵥ WithLp.ofLp z.2 := by fun_prop
      exact ((hc.tendsto (H₀, Ψ)).eventually_ne h0).mono fun z hz _ h1 ↦ absurd h1 hz

end ManyBody
