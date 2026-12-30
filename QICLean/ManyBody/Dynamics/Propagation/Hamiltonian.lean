/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Commutator
import QICLean.ManyBody.Dynamics.PropagatorDifference
import QICLean.Analysis.Norm.Commutator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# A local bound for changing the generator

The perturbation is charged to its strength at each site. Starting
from an observable on `S`, the final error involves only the sum of
the propagated weights on `S`, irrespective of the number of terms.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ Ψ : ℝ → Interaction X T} {U Y : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

open Real

/-- Sum the perturbations touching a region, with no cost for terms
disjoint from it. -/
theorem norm_commutator_hamiltonian_sub_le_of_incident {Φ Ψ : Interaction X T}
    (h : ∀ x, 2 * (∑ i with x ∈ T i, ‖Φ.term i - Ψ.term i‖) ≤ w x)
    (hA : A ∈ supportedOperators X S) :
    ‖A * (Φ.hamiltonian - Ψ.hamiltonian) - (Φ.hamiltonian - Ψ.hamiltonian) * A‖ ≤
      (∑ x ∈ S, w x) * ‖A‖ := by
  let d (i : ι) := Φ.term i - Ψ.term i
  rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ x ∈ S, if x ∈ T i then 2 * ‖d i‖ * ‖A‖ else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hn (x : V) (_ : x ∈ S) : (0 : ℝ) ≤ if x ∈ T i then 2 * ‖d i‖ * ‖A‖ else 0 :=
        ite_nonneg (by positivity) le_rfl
      by_cases hi : Disjoint S (T i)
      · have hc := commute_of_mem_supportedOperators_of_disjoint hA
          (sub_mem (H := supportedOperators X (T i)) (Φ.mem i) (Ψ.mem i)) hi
        rw [hc.eq, sub_self, norm_zero]
        exact Finset.sum_nonneg hn
      obtain ⟨x, hx, hxi⟩ := Finset.not_disjoint_iff.mp hi
      have hs := Finset.single_le_sum hn hx
      rw [ite_eq_left hxi] at hs
      exact (_root_.norm_commutator_le _ _).trans hs
    _ = ∑ x ∈ S, 2 * (∑ i with x ∈ T i, ‖d i‖) * ‖A‖ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
        zero_mul, mul_zero]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- The interaction `Φ` propagates the weights. The difference with
`Ψ` is bounded through each site, with no regularity needed for the
individual terms of `Ψ` beyond existence of its flow. -/
theorem norm_propagator_sub_le_of_siteSum
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ((Ψ t).hamiltonian).IsHermitian)
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, siteSum T (Φ t).multiWeight w x ≤ b * w x)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      2 * (∑ i with x ∈ T i, ‖(Ψ t).term i - (Φ t).term i‖) ≤ w x)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hY₀ : Y 0 = 1)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (Complex.I • ((Ψ t).hamiltonian * Y t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * A * Y t - (U t)ᴴ * A * U t‖ ≤
      ∫ s in (0 : ℝ)..t, exp (2 * b * (t - s)) * (∑ x ∈ S, w x) * ‖A‖ := by
  refine norm_conj_propagator_sub_le_integral_Icc (G := fun s ↦ (Ψ s).hamiltonian)
    (H := fun s ↦ (Φ s).hamiltonian) hK
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs))
    hY₀ hU₀ hY hU A (by fun_prop) ht ?_
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  exact norm_commutator_propagator_mul_le_of_siteSum hH hc hb hw h hU₀ hU hA
    (fun _ _ hM ↦ norm_commutator_hamiltonian_sub_le_of_incident (hd s hs') hM)
    hs' hs.2 ht.2

/-- Integrating the source term with the same rate as the
homogeneous recursion, including the zero-rate case. -/
theorem integral_propagation (b t w : ℝ) :
    (∫ s in (0 : ℝ)..t, exp (2 * b * (t - s)) * (2 * b * w)) =
      (exp (2 * b * t) - 1) * w := by
  let f (s : ℝ) := -exp (2 * b * (t - s)) * w
  have hf (s : ℝ) : HasDerivAt f (exp (2 * b * (t - s)) * (2 * b * w)) s := by
    have h := (((hasDerivAt_id' s).const_sub t).const_mul (2 * b)).exp
    refine (h.neg.mul_const w).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [f, sub_self, mul_zero, exp_zero, sub_zero]
  ring

end ManyBody
