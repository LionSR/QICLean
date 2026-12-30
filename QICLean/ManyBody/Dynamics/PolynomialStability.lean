/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.PolynomialPropagation
import QICLean.ManyBody.Dynamics.TruncatedEvolution
import QICLean.Algebra.Combinatorics.GateIncidence

/-!
# Stability against extensive perturbations

A perturbation at every site with incident norm at most `ε` changes an
observable on `S` by `O(ε |S| |t| (1 + |t|)^d)` in operator norm.
Only the reference Hamiltonian has a range or support-size constraint.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V n κ : Type*} [Fintype n] [DecidableEq n] [DecidableEq V] [Fintype κ]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡] {T : κ → Finset V}

/-- An incident perturbation budget implies a local commutator bound.
There is no restriction on the sizes or diameters of the supports. -/
theorem LocalInteraction.commBound_hamiltonian (Φ : LocalInteraction 𝓡 T) {w : ℝ}
    (h : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ w) :
    CommBound 𝓡 Φ.hamiltonian (fun Z ↦ w * Z.card) := by
  intro S A hA
  have hs := Finset.sum_filter_not_disjoint_le T (fun j ↦ norm_nonneg (Φ.term j)) h S
  rw [LocalInteraction.hamiltonian, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity)))
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hd : Disjoint (T j) S
  · rw [ite_eq_right (not_not.mpr hd), (IsLocalNet.commute_of_disjoint hd (Φ.mem j) hA).eq,
      sub_self, norm_zero, mul_zero]
  rw [ite_eq_left hd]
  exact norm_commutator_le _ _

variable (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
  (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
  (v : ℕ) (hv : ∀ j, (T j).card ≤ v) {b : ℝ} (hb : 0 ≤ b)
  (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
  (d : ℕ) {W : ℝ} {t : ℝ} {K : ℕ} (hK : propagationSteps d (2 * v * b * |t|) ≤ K)
  {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
  (hg : ∀ x ∈ S, BallGrowthAt G x (K * R) d W)

include hHerm hDiam hv hb hbudget hK hA hg

/-- **Polynomial stability in time**, assuming only that the difference
of the two generators satisfies a local commutator bound. -/
theorem norm_heisenbergEvolution_sub_le_polynomial {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {w : ℝ} (hw : 0 ≤ w) (he : CommBound 𝓡 (Φ.hamiltonian - H) (fun Z ↦ w * Z.card)) :
    ‖heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution H t A‖ ≤
      2 * ‖A‖ * w * S.card * (1 + 5 / 2 * W) * |t| := by
  refine norm_heisenbergEvolution_sub_le_of_commutator_bound hH A t _ fun s hs ↦ ?_
  have hst : |s| ≤ |t| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hs
  exact he.against_evolution_polynomial hw G Φ hHerm R hDiam v hv hb hbudget d
    ((propagationSteps_mono _ (mul_le_mul_of_nonneg_left hst (by positivity))).trans hK) hA hg

/-- **Local errors in Hamiltonian terms.** Only the incident sum of
the changes enters, even if every interaction term is perturbed. -/
theorem LocalInteraction.norm_heisenbergEvolution_sub_le_incident
    (Ψ : LocalInteraction 𝓡 T) (hΨ : ∀ j, (Ψ.term j).IsHermitian) {ε : ℝ} (hε : 0 ≤ ε)
    (hchange : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j - Ψ.term j‖ ≤ ε) :
    ‖heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution Ψ.hamiltonian t A‖ ≤
      2 * ‖A‖ * ε * S.card * (1 + 5 / 2 * W) * |t| := by
  let Δ : LocalInteraction 𝓡 T := ⟨fun j ↦ Φ.term j - Ψ.term j,
    fun j ↦ sub_mem (Φ.mem j) (Ψ.mem j)⟩
  have he : Φ.hamiltonian - Ψ.hamiltonian = Δ.hamiltonian := (Finset.sum_sub_distrib _ _).symm
  apply norm_heisenbergEvolution_sub_le_polynomial G Φ hHerm R hDiam v hv hb hbudget d hK hA hg
    (LocalInteraction.isHermitian_hamiltonian hΨ) hε
  rw [he]
  exact Δ.commBound_hamiltonian hchange

end ManyBody
