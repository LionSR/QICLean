/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.DiameterCut
public import QICLean.ManyBody.Dynamics.Propagation.RegionFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.ManyBody.Dynamics.Propagation.RapidCut
import QICLean.Analysis.Exponential.UnitarySpeedInterval
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring

/-!
# Locality from a global diameter tail

First remove long terms using their total norm and the sharp unitary
chord. Then discard the exterior using only the truncated local
strength. The resulting error separates the global and local costs.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}
  {G : SimpleGraph V} {W : ℕ → ℝ} {r s t : ℝ}

open Real Finset

variable {K l : ℕ} {M η : ℝ}

/-- The propagation cost over distance `R` for a diameter cutoff `K`.
It vanishes at time zero and at zero truncated strength. -/
noncomputable def cutoffPropagation (K : ℕ) (M t : ℝ) (R : ℕ) : ℝ :=
  (exp (2 * (exp 1 * M) * t) - 1) / exp ((K : ℝ)⁻¹ * R)

theorem cutoffPropagation_nonneg (K : ℕ) (hM : 0 ≤ M) (ht : 0 ≤ t) (R : ℕ) :
    0 ≤ cutoffPropagation K M t R :=
  div_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) (exp_pos _).le

theorem cutoffPropagation_le_exp (K : ℕ) (M t : ℝ) (R : ℕ) :
    cutoffPropagation K M t R ≤ exp (2 * (exp 1 * M) * t - (K : ℝ)⁻¹ * R) := by
  rw [exp_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (exp_pos _).le

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ Ψ : ℝ → Interaction X T} {U Y : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

theorem Interaction.norm_hamiltonian_sub_below (Φ : Interaction X T) (hK : 0 < K) :
    ‖Φ.hamiltonian - (Φ.below G K).hamiltonian‖ ≤ diameterTail G T Φ.multiWeight K := by
  rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans_eq (Φ.sum_norm_sub_below hK)

/-- An explicit approximant generated inside `D`. The angular cost
of removing long terms is independent of the source size. -/
theorem IsRegionalFlow.norm_conj_sub_cos_smul_le_of_diameterTail
    (hY : IsRegionalFlow (fun s ↦ (Φ s).below G K) D Y)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, diameterTail G T (Φ s).multiWeight K ≤ η)
    (hA : A ∈ supportedOperators X S) (hD : graphNeighborhood G S l ⊆ D)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - cos (min (2 * (η * t)) (π / 2)) • ((Y t)ᴴ * A * Y t)‖ ≤
      ‖A‖ * (sin (min (2 * (η * t)) (π / 2)) +
        cos (min (2 * (η * t)) (π / 2)) * S.card * cutoffPropagation K M t (l + 1)) := by
  let Ψ (s : ℝ) := (Φ s).below G K
  have hH' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Ψ s).term k).IsHermitian :=
    fun s hs k ↦ LocalInteraction.isHermitian_restrict_term (hH s hs k)
  have hc' : ∀ k, ContinuousOn (fun s ↦ (Ψ s).term k) (Icc 0 1) :=
    Interaction.continuousOn_restrict_term hc _
  have hΨ (s) (hs : s ∈ Icc (0 : ℝ) 1) := Interaction.isHermitian_hamiltonian (hH' s hs)
  obtain ⟨P, hP₀, hP, -⟩ := MatrixEvolution.exists_unitary_solution_Icc
    (G := fun s ↦ (Ψ s).hamiltonian) zero_le_one (LocalInteraction.continuousOn_hamiltonian hc') hΨ
  have hu := MatrixEvolution.norm_conj_sub_cos_smul_le_Icc
    (G := fun s ↦ (Φ s).hamiltonian) (H := fun s ↦ (Ψ s).hamiltonian)
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs)) hΨ hU₀ hP₀ hU hP
    (fun s hs ↦ ((Φ s).norm_hamiltonian_sub_below hK).trans (hη s hs)) ht A
  have hp := norm_propagator_sub_restrict_le_of_moment hH' hc'
    (IsRadialWeight.exponential (by positivity : 0 ≤ (K : ℝ)⁻¹))
    (show 0 ≤ exp 1 * M by positivity)
    (fun s hs ↦ Interaction.hasSiteMoment_below_exp hK (hM s hs) hM₀) hP₀ hP
    hY.zero hY.deriv hA hD ht
  have hη₀ : 0 ≤ η :=
    (norm_nonneg _).trans (((Φ t).norm_hamiltonian_sub_below hK).trans
      (hη t (right_mem_Icc.mpr ht.1)))
  have ht₀ := ht.1
  let θ := min (2 * (η * t)) (π / 2)
  have hθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc
    ⟨le_trans (neg_nonpos.mpr (by positivity)) (by unfold θ; positivity), min_le_right _ _⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cos θ • ((P t)ᴴ * A * P t)) _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hθ]
  exact (add_le_add hu (mul_le_mul_of_nonneg_left hp hθ)).trans_eq (by
    unfold θ cutoffPropagation
    ring)

/-- The global tail enters just once, even for a macroscopic
source. The approximant has support in any allowed region. -/
theorem exists_norm_conj_sub_le_of_diameterTail
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, diameterTail G T (Φ s).multiWeight K ≤ η)
    (hA : A ∈ supportedOperators X S) (hD : graphNeighborhood G S l ⊆ D)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ B ∈ supportedOperators X D, ‖(U t)ᴴ * A * U t - B‖ ≤
      ‖A‖ * (2 * (η * t) + S.card * cutoffPropagation K M t (l + 1)) := by
  let Ψ (s : ℝ) := (Φ s).below G K
  have hc' : ∀ k, ContinuousOn (fun s ↦ (Ψ s).term k) (Icc 0 1) :=
    Interaction.continuousOn_restrict_term hc _
  obtain ⟨Y, hY⟩ := exists_isRegionalFlow (Φ := Ψ)
    (fun s hs k ↦ LocalInteraction.isHermitian_restrict_term (hH s hs k)) hc' D
  let θ := min (2 * (η * t)) (π / 2)
  have hmem := hY.conj_mem_of_continuous hc' hA (subset_trans subset_graphNeighborhood hD) ht
  have hsc : cos θ • ((Y t)ᴴ * A * Y t) ∈ supportedOperators X D :=
    (supportedOperators X D).toSubalgebra.toSubmodule.smul_of_tower_mem _ hmem
  refine ⟨_, hsc, ?_⟩
  have he := hY.norm_conj_sub_cos_smul_le_of_diameterTail (Φ := Φ) hH hc hU₀ hU hK hM₀ hM hη
    hA hD ht
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg _))
  · have hη₀ : 0 ≤ η :=
      (norm_nonneg _).trans (((Φ t).norm_hamiltonian_sub_below hK).trans
        (hη t (right_mem_Icc.mpr ht.1)))
    have ht₀ := ht.1
    exact (sin_le (by unfold θ; positivity : 0 ≤ θ)).trans (min_le_left _ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (cos_le_one _))
    (cutoffPropagation_nonneg _ hM₀ ht.1 _)

/-- The same cut gives an approximation by the usual conditional
expectation. The zero support case is exact. -/
theorem norm_propagator_sub_regionExpectation_le_of_diameterTail
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, truncatedStrength G T (Φ s).multiWeight K x ≤ M)
    (hη : ∀ s ∈ Icc (0 : ℝ) t, diameterTail G T (Φ s).multiWeight K ≤ η)
    (hA : A ∈ supportedOperators X S) (l : ℕ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * S.card * (2 * (η * t) + cutoffPropagation K M t (l + 1)) := by
  by_cases hS : S = ∅
  · have hu := MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (G := fun s ↦ (Φ s).hamiltonian)
      (fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs)) hU₀ hU ht
    have hcomm := commute_of_mem_supportedOperators_of_disjoint hA (show U t ∈
      supportedOperators X Finset.univ by rw [supportedOperators_univ]; trivial) (by simp [hS])
    rw [mul_assoc, hcomm.eq, ← mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hu, one_mul, regionExpectation_of_mem_supportedOperators
        (supportedOperators_mono subset_graphNeighborhood hA)]
    simp [hS]
  obtain ⟨B, hB, he⟩ := exists_norm_conj_sub_le_of_diameterTail hH hc hU₀ hU hK hM₀ hM hη
    hA (Finset.Subset.refl (graphNeighborhood G S l)) ht
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ B hB).trans
    ((mul_le_mul_of_nonneg_left he zero_le_two).trans ?_)
  rw [← mul_assoc, mul_assoc (2 * ‖A‖), mul_add (S.card : ℝ)]
  have hη₀ : 0 ≤ η :=
    (norm_nonneg _).trans (((Φ t).norm_hamiltonian_sub_below hK).trans
      (hη t (right_mem_Icc.mpr ht.1)))
  have ht₀ := ht.1
  have hn : (1 : ℝ) ≤ S.card := by
    exact_mod_cast (card_pos.mpr (ne_empty_iff_nonempty.mp hS))
  exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hn) le_rfl)
    (by positivity)

end ManyBody
