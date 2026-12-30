/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.CutoffPower
public import QICLean.ManyBody.Dynamics.Propagation.TruncatedGrowth
import QICLean.ManyBody.ChargeTransport.Average.Profiles
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

/-!
# Optimized localization of extensive observables

A closest regional approximant works simultaneously for every
choice of diameter cutoff. The volume-averaged tail and the
propagation cost are multiplied by the volume and by the size
of the initial support, respectively.
-/

public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {f g : ℕ → ℝ}
variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
    {G : SimpleGraph V} {S : Finset V} {L d l K : ℕ} {t : ℝ}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
variable {D : Finset V}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A single local approximant for every cutoff. -/
theorem exists_norm_conj_sub_le_all_cutoffs
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, HasAveragedBound G T (Φ s).multiWeight f g)
    (hA : A ∈ supportedOperators X S) (hD : graphNeighborhood G S l ⊆ D)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ B ∈ supportedOperators X D, ∀ K : ℕ, 0 < K →
      ‖(U t)ᴴ * A * U t - B‖ ≤ ‖A‖ * t *
        (2 * Fintype.card V * |f K| + S.card * cutoffPropagation K |g K| 1 (l + 1)) := by
  let 𝓐 := supportedOperators X D
  have h : IsClosed (𝓐 : Set Op) :=
    Submodule.isClosed_of_finiteDimensional 𝓐.toSubalgebra.toSubmodule
  let _ : ProperSpace Op := FiniteDimensional.proper_rclike ℂ _
  obtain ⟨B, hB, hmin⟩ := h.exists_infDist_eq_dist ⟨0, zero_mem 𝓐⟩ ((U t)ᴴ * A * U t)
  refine ⟨B, hB, fun K hK ↦ ?_⟩
  have htail (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      diameterTail G T (Φ s).multiWeight K ≤ Fintype.card V * |f K| :=
    ((hb s ⟨hs.1, hs.2.trans ht.2⟩).tail K hK).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  obtain ⟨C, hC, he⟩ := exists_norm_conj_sub_le_of_diameterTail hH hc hU₀ hU
    hK (abs_nonneg (g K)) (fun s hs ↦ (hb s hs).strength_le hK) htail hA hD ht
  rw [← dist_eq_norm, ← hmin]
  refine (Metric.infDist_le_dist_of_mem (show C ∈ (𝓐 : Set Op) from hC)).trans ?_
  rw [dist_eq_norm]
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (cutoffPropagation_le_mul _ _ ht _) (Nat.cast_nonneg _)))
      (norm_nonneg _)).trans_eq ?_)
  ring

/-- Uniform estimate for a source of arbitrary size. -/
theorem exists_norm_conj_sub_le_averagedError
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, HasAveragedBound G T (Φ s).multiWeight f g)
    (hA : A ∈ supportedOperators X S) (hD : graphNeighborhood G S l ⊆ D)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ B ∈ supportedOperators X D, ‖(U t)ᴴ * A * U t - B‖ ≤
      ‖A‖ * t * Fintype.card V * averagedError 0 f g l := by
  obtain ⟨B, hB, h⟩ := exists_norm_conj_sub_le_all_cutoffs hH hc hU₀ hU hb hA hD ht
  have ht₀ := ht.1
  refine ⟨B, hB, le_mul_averagedEnvelope (by positivity) fun K hK ↦ (h K hK).trans ?_⟩
  simp only [averagedCost, pow_zero, mul_one, one_mul]
  rw [mul_assoc (‖A‖ * t), mul_add (Fintype.card V : ℝ), add_comm (2 * _ * _),
    mul_left_comm (Fintype.card V : ℝ) 2, ← mul_assoc 2]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S))
    (cutoffPropagation_nonneg _ (abs_nonneg _) zero_le_one _)

end ManyBody
