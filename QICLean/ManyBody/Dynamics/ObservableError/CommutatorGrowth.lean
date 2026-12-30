/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.Cost
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.ManyBody.Dynamics.WeightedCommutator
import QICLean.Analysis.Calculus.PowerRemainder
import QICLean.Algebra.Combinatorics.GateIncidence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity.Finset

/-!
# Local commutator bounds for the error in a product formula

A bound on commutators with each test region suffices for comparison with
an exactly evolved local observable. It is much weaker than a bound on the
operator norm of an extensive generator. A single local gate enlarges it only
on regions that meet the gate.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}

/-- The norm of `[M,A]` is at most `2 W(S) ‖A‖` for all operators `A` on `S`.
The function `W` need not arise from a local decomposition of `M`. -/
def CommBound (𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ)
    (W : Finset V → ℝ) : Prop :=
  ∀ ⦃S : Finset V⦄ ⦃A : Matrix n n ℂ⦄, A ∈ 𝓡 S →
    ‖M * A - A * M‖ ≤ 2 * ‖A‖ * W S

namespace CommBound

variable {W U : Finset V → ℝ} {M N : Matrix n n ℂ}

theorem zero : CommBound 𝓡 0 (fun _ ↦ 0) := fun _ _ _ ↦ by simp

theorem mono (h : CommBound 𝓡 M W) (hWU : ∀ S, W S ≤ U S) : CommBound 𝓡 M U :=
  fun S _ hA ↦ (h hA).trans (mul_le_mul_of_nonneg_left (hWU S) (by positivity))

theorem add (h : CommBound 𝓡 M W) (h' : CommBound 𝓡 N U) :
    CommBound 𝓡 (M + N) (fun S ↦ W S + U S) := by
  intro S A hA
  rw [add_mul, mul_add, add_sub_add_comm, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h hA) (h' hA))

theorem smul (h : CommBound 𝓡 M W) (z : ℂ) :
    CommBound 𝓡 (z • M) (fun S ↦ ‖z‖ * W S) := by
  intro S A hA
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, mul_left_comm (2 * ‖A‖)]
  exact mul_le_mul_of_nonneg_left (h hA) (norm_nonneg _)

/-- Integrate a local bound on the derivative. -/
theorem sub_of_deriv {f f' : ℝ → Matrix n n ℂ}
    (hd : ∀ s, HasDerivAt f (f' s) s) (m : ℕ) (t : ℝ)
    (h : ∀ s, CommBound 𝓡 (f' s) (fun S ↦ W S * |s| ^ m)) :
    CommBound 𝓡 (f t - f 0) (fun S ↦ W S * |t| ^ (m + 1) / (m + 1 : ℝ)) := by
  intro S A hA
  have hd' (s : ℝ) : HasDerivAt (fun u ↦ f u * A - A * f u)
      (f' s * A - A * f' s) s :=
    ((hd s).mul_const A).sub ((hd s).const_mul A)
  rw [sub_mul, mul_sub, sub_sub_sub_comm]
  refine (norm_sub_le_of_hasDerivAt_segment_pow hd' m t (C := 2 * ‖A‖ * W S)
    (fun u _ ↦ (h (t * u) hA).trans_eq (mul_assoc _ _ _).symm)).trans_eq ?_
  ring

variable [DecidableEq V] [IsLocalNet 𝓡]

/-- A single gate only spreads the commutator budget to regions meeting
its support. This is a linear update, even for a large gate. -/
theorem evolve (h : CommBound 𝓡 M W) {p : LocalTerm 𝓡} (hp : p.op.IsHermitian) (t : ℝ) :
    CommBound 𝓡 (heisenbergEvolution p.op t M)
      (fun S ↦ W S + 2 * |t| * LocalTerm.incidence S p * W p.support) := by
  intro S A hA
  dsimp only
  by_cases hd : Disjoint p.support S
  · rw [norm_commutator_heisenbergEvolution_neg hp,
      heisenbergEvolution_of_commute (IsLocalNet.commute_of_disjoint hd p.mem hA).symm,
      norm_sub_rev,
      LocalTerm.incidence, ite_eq_left hd, mul_zero, zero_mul, add_zero]
    exact h hA
  have hmove := norm_heisenbergEvolution_sub_self_le hp M t
  rw [norm_sub_rev (p.op * M)] at hmove
  have hdiff := hmove.trans (mul_le_mul_of_nonneg_left (h p.mem) (abs_nonneg _))
  rw [LocalTerm.incidence, ite_eq_right hd]
  have he (X : Matrix n n ℂ) : X * A - A * X =
      (M * A - A * M) + ((X - M) * A - A * (X - M)) := by rw [sub_mul, mul_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (h hA)
    ((norm_commutator_le _ _).trans (mul_le_mul_of_nonneg_left hdiff (by positivity)))).trans_eq ?_)
  ring

/-- Transfer a uniform local commutator bound to a test observable evolving
under any interaction with a weighted site budget `r`. -/
theorem against_evolution {b : ℝ} (h : CommBound 𝓡 M (fun Z ↦ b * Z.card))
    {κ : Type*} [Fintype κ] {T : κ → Finset V} (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ j, (Φ.term j).IsHermitian) (hb : 0 ≤ b)
    {r : ℝ} (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j),
      ‖Φ.term j‖ * (T j).card ≤ r)
    {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S) (t : ℝ) :
    ‖M * heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution Φ.hamiltonian t A * M‖ ≤
      2 * ‖A‖ * (b * S.card) * Real.exp (2 * r * |t|) := by
  have h0 (Z : Finset V) :
      heisenbergCommutatorNorm 𝓡 Φ.hamiltonian M Z 0 ≤ 2 * b * Z.card := by
    refine heisenbergCommutatorNorm_le_of_forall _ _ _ _ (by positivity) fun C hC ↦ ?_
    rw [heisenbergEvolution_zero, norm_sub_rev]
    exact (h hC).trans_eq (by ring)
  have hr (Z : Finset V) :
      ∑ j, (if Disjoint Z (T j) then 0 else ‖Φ.term j‖ * (T j).card) ≤ r * Z.card := by
    have hsum := Finset.sum_filter_not_disjoint_le T (fun j ↦ by positivity) hbudget Z
    rw [Finset.sum_filter] at hsum
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) hsum
    by_cases hd : Disjoint Z (T j)
    · rw [ite_eq_left hd, ite_eq_right (not_not.mpr hd.symm)]
    · rw [ite_eq_right hd, ite_eq_left (fun he ↦ hd he.symm)]
  have he := heisenbergCommutatorNorm_le_of_weight Φ hHerm M
    (fun Z ↦ (Z.card : ℝ)) (by positivity) h0 hr S t
  rw [norm_sub_rev]
  refine (norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ _ S t hA).trans
    ((mul_le_mul_of_nonneg_right (he.trans (add_le_add (h0 S) le_rfl)) (norm_nonneg _)).trans_eq ?_)
  ring

end CommBound
end ManyBody
