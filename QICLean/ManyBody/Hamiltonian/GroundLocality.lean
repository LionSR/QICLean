/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ClusteringRate
public import QICLean.ManyBody.Hamiltonian.GroundCompression
import QICLean.Analysis.Calculus.BalancedAverage
import QICLean.Analysis.Norm.Commutator

/-!
# Full-gap clustering for a degenerate ground space

The ordinary excursion differs from its symmetrization by half the commutator of
the ground-space compressions. A Gaussian average leaves each compression unchanged.
Using the same balanced tilt to control the commutator and the symmetrized excursion
recovers the full-gap exponent for the unsymmetrized product, at arbitrary ground rank.
-/

@[expose] public section

open Matrix GaussianFilter MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator Topology

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H A B : Matrix n n ℂ}
  {γ E v q L C D : ℝ}

/-- Any bounded linear test of the Heisenberg orbit admits the optimized estimate. -/
theorem norm_map_gaussianFilteredTerm_le_balanced (hH : H.IsHermitian) (A : Matrix n n ℂ)
    (f : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (hγ : 0 < γ) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (heq : q = 2 * clusteringPower γ v * L)
    (hb : ∀ t, ‖f (heisenbergEvolution H t A)‖ ≤ D)
    (hl : ∀ t, ‖f (heisenbergEvolution H t A)‖ ≤ D * exp (-L + v * |t|)) :
    ‖f (gaussianFilteredTerm q γ H A)‖ ≤ 2 * D * exp (-q / 2) := by
  rw [gaussianFilteredTerm, gaussianIntertwiner, ← f.integral_comp_comm
    (integrable_intertwinerIntegrand _ hH hH A)]
  exact norm_integral_le_balanced hγ hD hq heq (fun t ↦ f (heisenbergEvolution H t A)) hb hl

/-- A commutator amplitude `exp(-L)` at growth rate `v` gives an exponentially
small commutator with the Gaussian-filtered observable. -/
theorem norm_commutator_gaussianFilteredTerm_le_balanced (hH : H.IsHermitian) (hγ : 0 < γ)
    (hq : 0 ≤ q) (heq : q = 2 * clusteringPower γ v * L)
    (hl : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * exp (-L + v * |t|)) :
    ‖gaussianFilteredTerm q γ H A * B - B * gaussianFilteredTerm q γ H A‖ ≤
      4 * (‖A‖ * ‖B‖) * exp (-q / 2) := by
  rw [norm_sub_rev, show (4 : ℝ) * (‖A‖ * ‖B‖) = 2 * (2 * (‖A‖ * ‖B‖)) by ring]
  refine norm_map_gaussianFilteredTerm_le_balanced hH A (GaussianFilter.commutatorCLM B)
    hγ (by positivity) hq heq ?_ ?_
  · intro t
    exact (norm_commutator_le B _).trans_eq (by rw [norm_heisenbergEvolution hH, mul_assoc])
  intro t
  rw [GaussianFilter.commutatorCLM_apply, norm_sub_rev]
  exact hl t

/-- Small commutators of ground compressions at the full gap. The input need
not vanish at time zero. -/
theorem IsGapped.norm_compressed_commutator_le_rpow (hgap : IsGapped H E γ)
    (hH : H.IsHermitian) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * exp (v * |t|)) :
    let P := kernelProjection (H - (E : ℂ) • 1)
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤
      6 * C ^ clusteringPower γ v * (‖A‖ * ‖B‖) := by
  intro P
  have hθ := clusteringPower_pos hγ v
  have hlim := (show Filter.Tendsto (fun x : ℝ ↦ x) (𝓝[>] C) (𝓝 C) from
    nhdsWithin_le_nhds).rpow_const (Or.inr hθ.le)
  refine ge_of_tendsto ((hlim.const_mul 6).mul_const (‖A‖ * ‖B‖)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hCx : C < x := hx
  have hx' := hC.trans_lt hCx
  rcases le_total x 1 with hx1 | hx1
  · let q := 2 * clusteringPower γ v * -log x
    have hq : 0 ≤ q := mul_nonneg (by positivity) (neg_nonneg.mpr (log_nonpos hx'.le hx1))
    have he : x ^ clusteringPower γ v = exp (-q / 2) := by
      rw [rpow_def_of_pos hx']
      unfold q
      congr 1
      ring
    have hl t : ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
        2 * (‖A‖ * ‖B‖) * exp (- -log x + v * |t|) := by
      refine (hLR t).trans ?_
      rw [exp_add, neg_neg, exp_log hx', ← mul_assoc _ x (exp _)]
      gcongr
    rw [he]
    refine (hgap.norm_compressed_commutator_le hH hq hγ A B).trans ?_
    have hs := norm_commutator_gaussianFilteredTerm_le_balanced hH hγ hq
      (v := v) (L := -log x) rfl hl
    linarith
  have ht := hgap.norm_compressed_commutator_le hH le_rfl hγ A B
  refine ht.trans ?_
  rw [norm_sub_rev, neg_zero, zero_div, exp_zero, mul_one]
  have hs := (norm_commutator_le B (gaussianFilteredTerm 0 γ H A)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_gaussianFilteredTerm_le 0 γ hH A) zero_le_two) (norm_nonneg _))
  have h1 := one_le_rpow hx1 hθ.le
  linarith [show 0 ≤ ‖A‖ * ‖B‖ by positivity,
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖A‖ * ‖B‖)]

/-- **Unsymmetrized clustering at the full spectral gap** for the entire ground
projection, with a constant independent of the ground degeneracy. -/
theorem IsGapped.norm_excursion_le_rpow (hgap : IsGapped H E γ)
    (hH : H.IsHermitian) (hγ : 0 < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    let P := kernelProjection (H - (E : ℂ) • 1)
    ‖P * A * (1 - P) * B * P‖ ≤ 9 * C ^ clusteringPower γ v * (‖A‖ * ‖B‖) := by
  intro P
  have hs := (hgap.isLowEnergyPatch hH).norm_symmetrized_le_rpow hH hγ hv hC hLR
  have hc := hgap.norm_compressed_commutator_le_rpow hH hγ hC (v := v) (A := A) (B := B)
    fun t ↦ (hLR t).trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
  let K := P * A * P * B * P - P * B * P * A * P
  calc
    _ = ‖bandCorrelation (1 / 2) P A B - (1 / 2 : ℂ) • K‖ := by
      rw [bandCorrelation, add_sub_cancel_right]
    _ ≤ ‖bandCorrelation (1 / 2) P A B‖ + ‖(1 / 2 : ℂ) • K‖ := norm_sub_le _ _
    _ ≤ 6 * C ^ clusteringPower γ v * (‖A‖ * ‖B‖) +
        1 / 2 * (6 * C ^ clusteringPower γ v * (‖A‖ * ‖B‖)) := by
      refine add_le_add hs ?_
      rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = _ := by ring

end ManyBody
