/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Static
public import QICLean.ManyBody.Dynamics.CutPropagator
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted propagation through crossing terms

A propagation path entering a support can only continue through terms that cross
the support, so the current term and every subterm are excluded. The estimate
charges the initial cut separately. The growth test is imposed only on multi-site
supports away from the target and holds for continuous time-dependent couplings.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V κ : Type*} [Fintype κ] {T : κ → Finset V} {Z S Y : Finset V}
  {p : κ → ℝ} {β : κ → ℝ → ℝ} {M C t : ℝ}

/-- The weighted sum on the terms crossing a prescribed cut. -/
noncomputable def crossingLoad (T : κ → Finset V) (a p : κ → ℝ) (Z : Finset V) : ℝ :=
  ∑ j ∈ crossingTerms T Z, a j * p j

private theorem continuous_load (hβ : ∀ j, Continuous (β j)) (Z : Finset V) :
    Continuous fun s ↦ exp (2 * M * s) * crossingLoad T (fun j ↦ β j s) p Z :=
  (by fun_prop : Continuous fun s ↦ exp (2 * M * s)).mul
    (continuous_finsetSum _ fun j _ ↦ (hβ j).mul continuous_const)

private theorem step_integral_le (hβ : ∀ j, Continuous (β j)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, crossingLoad T (fun j ↦ β j s) p Z ≤ M * C) :
    2 * (∫ s in (0 : ℝ)..t, exp (2 * M * s) * crossingLoad T (fun j ↦ β j s) p Z) ≤
      (exp (2 * M * t) - 1) * C := by
  have he := integral_propagation M t C
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ exp (2 * M * s) * (2 * M * C)) t,
    sub_self, sub_zero] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.1
    ((continuous_const.mul (continuous_load hβ Z)).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZ s
    ⟨hs.1, hs.2.trans ht.2⟩) (exp_pos (2 * M * s)).le) zero_le_two).trans_eq (by ring)

variable [DecidableEq V]

private theorem cross_sum (Z : Finset V) (u : κ → ℝ) :
    ∑ j, (if Disjoint Z (T j) ∨ T j ⊆ Z then 0 else u j) =
      ∑ j ∈ crossingTerms T Z, u j := by
  classical
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun j ↦ j ∈ crossingTerms T Z)
    (by
      intro j _ h
      apply mem_crossingTerms_iff_not.mpr
      rw [disjoint_comm]
      by_contra! hn
      exact h (ite_eq_left (or_iff_not_imp_right.mpr hn)))]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hs, hd⟩ := mem_crossingTerms_iff_not.mp hj
  exact ite_eq_right (not_or.mpr ⟨fun h ↦ hd h.symm, hs⟩)

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
  {U : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}

omit [DecidableEq V] in
/-- **Crossing recursion with independent first step.** The integral contains
the actual time profile of the terms crossing the initial region. -/
theorem norm_commutator_propagator_le_crossingLoad {Φ : ℝ → LocalInteraction 𝓡 T}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ s).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun s ↦ (Φ s).term k) (Icc 0 1))
    (hβ : ∀ j, Continuous (β j)) (hβ₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 0 ≤ β j s)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 1 < (T j).card → ‖(Φ s).term j‖ ≤ β j s)
    (hU₀ : U 0 = 1) (hU : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ s).hamiltonian * U s)) (Icc 0 1) s)
    (hp : ∀ j, 0 ≤ p j) (hpY : ∀ j, ¬Disjoint (T j) Y → 1 ≤ p j)
    (hM : 0 ≤ M)
    (hload : ∀ j, 1 < (T j).card → Disjoint (T j) Y → ∀ s ∈ Icc (0 : ℝ) 1,
      crossingLoad T (fun i ↦ β i s) p (T j) ≤ M * p j)
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * ‖B‖ * (2 * ∫ s in (0 : ℝ)..t,
        exp (2 * M * s) * crossingLoad T (fun i ↦ β i s) p S) := by
  classical
  let cost (Z : Finset V) (s : ℝ) := exp (2 * M * s) * crossingLoad T (fun i ↦ β i s) p Z
  let ψ (j : κ) (s : ℝ) :=
    if Disjoint (T j) Y then 2 * ∫ r in (0 : ℝ)..s, cost (T j) r else 1
  have hψ (j : κ) : Continuous (ψ j) := by
    unfold ψ
    split_ifs
    · exact continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
        ((continuous_load (T := T) (M := M) (p := p) hβ (T j)).integral_hasStrictDerivAt
          0 s).hasDerivAt.continuousAt)
    exact continuous_const
  have hb (j : κ) (hj : 1 < (T j).card) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ψ j s ≤ exp (2 * M * s) * p j := by
    unfold ψ
    split
    next hd' =>
      exact (step_integral_le hβ hs (hload j hj hd')).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hp j))
    next hd' =>
      exact one_le_mul_of_one_le_of_one_le (one_le_exp (mul_nonneg (by positivity) hs.1))
        (hpY j hd')
  have hstep (Z : Finset V) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      2 * ∑ j, (if Disjoint Z (T j) ∨ T j ⊆ Z then 0 else
        ∫ r in (0 : ℝ)..s, β j r * ψ j r) ≤ 2 * ∫ r in (0 : ℝ)..s, cost Z r := by
    rw [cross_sum, ← intervalIntegral.integral_finsetSum (f := fun i r ↦ β i r * ψ i r)
      (fun i _ ↦ ((hβ i).mul (hψ i)).intervalIntegrable _ _)]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    refine intervalIntegral.integral_mono_on hs.1
      ((continuous_finsetSum _ fun i _ ↦ (hβ i).mul (hψ i)).intervalIntegrable _ _)
      ((continuous_load hβ Z).intervalIntegrable _ _) fun r hr ↦ ?_
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
    unfold cost crossingLoad
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hn, hm⟩ := mem_crossingTerms_iff_not.mp hi
    have hi' := one_lt_card_of_crossing (fun h ↦ hm h.symm) hn
    exact (mul_le_mul_of_nonneg_left (hb i hi' r hr') (hβ₀ r hr' i)).trans_eq (mul_left_comm ..)
  refine (norm_commutator_propagator_le_of_supersolution hH hc hβ hβ₀ he hU₀ hU hd hA hB
    hψ (fun s _ j hj ↦ (ite_eq_right hj).ge) ?_ ht).trans
    (mul_le_mul_of_nonneg_left (hstep S t ht) (by positivity))
  intro s hs k hk
  rw [show ψ k s = _ from ite_eq_left hk]
  exact hstep _ _ hs

omit [DecidableEq V] in
/-- A bounded first step yields an exponential with no singularity at zero rate. -/
theorem norm_commutator_propagator_le_of_crossing {Φ : ℝ → LocalInteraction 𝓡 T}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ s).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun s ↦ (Φ s).term k) (Icc 0 1))
    (hβ : ∀ j, Continuous (β j)) (hβ₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 0 ≤ β j s)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 1 < (T j).card → ‖(Φ s).term j‖ ≤ β j s)
    (hU₀ : U 0 = 1) (hU : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ s).hamiltonian * U s)) (Icc 0 1) s)
    (hp : ∀ j, 0 ≤ p j) (hpY : ∀ j, ¬Disjoint (T j) Y → 1 ≤ p j)
    (hM : 0 ≤ M)
    (hload : ∀ j, 1 < (T j).card → Disjoint (T j) Y → ∀ s ∈ Icc (0 : ℝ) 1,
      crossingLoad T (fun i ↦ β i s) p (T j) ≤ M * p j)
    (hfirst : ∀ s ∈ Icc (0 : ℝ) 1, crossingLoad T (fun i ↦ β i s) p S ≤ M * C)
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (2 * M * t) - 1) := by
  refine (norm_commutator_propagator_le_crossingLoad hH hc hβ hβ₀ he hU₀ hU hp hpY
    hM hload hd hA hB ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (step_integral_le hβ ht hfirst)
    (by positivity : 0 ≤ 2 * ‖A‖ * ‖B‖)).trans_eq ?_
  ring

omit [DecidableEq V] in
/-- **Static crossing estimate** for both signs of time. Only the couplings on
crossing terms are charged. -/
theorem norm_heisenberg_commutator_le_of_crossing {Φ : LocalInteraction 𝓡 T}
    (hH : ∀ k, (Φ.term k).IsHermitian)
    (hp : ∀ j, 0 ≤ p j) (hpY : ∀ j, ¬Disjoint (T j) Y → 1 ≤ p j)
    (hM : 0 ≤ M) (hload : ∀ j, 1 < (T j).card → Disjoint (T j) Y →
      crossingLoad T (fun i ↦ ‖Φ.term i‖) p (T j) ≤ M * p j)
    (hfirst : crossingLoad T (fun i ↦ ‖Φ.term i‖) p S ≤ M * C)
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (2 * M * |t|) - 1) := by
  let Ψ := (-t) • Φ
  have hs {Z : Finset V} {u : ℝ} (h : crossingLoad T (fun i ↦ ‖Φ.term i‖) p Z ≤ M * u) :
      crossingLoad T (fun i ↦ ‖Ψ.term i‖) p Z ≤ M * |t| * u := by
    simp only [Ψ, crossingLoad, LocalInteraction.norm_smul_term, abs_neg, mul_assoc,
      ← Finset.mul_sum]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg t)
  have hb := norm_commutator_propagator_le_of_crossing (Φ := fun _ ↦ Ψ)
    (U := hermitianUnitaryPath Ψ.hamiltonian) (β := fun j _ ↦ ‖Ψ.term j‖)
    (fun _ _ k ↦ LocalInteraction.isHermitian_smul_term (-t) (hH k))
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuous_const) (fun _ _ _ ↦ norm_nonneg _)
    (fun _ _ _ _ ↦ le_rfl) (hermitianUnitaryPath_zero _)
    (fun s _ ↦ hasDerivWithinAt_hermitianUnitaryPath _ _ s) hp hpY
    (mul_nonneg hM (abs_nonneg t)) (fun j hj hY _ _ ↦ hs (hload j hj hY))
    (fun _ _ ↦ hs hfirst) hd hA hB ⟨zero_le_one, le_rfl⟩
  unfold Ψ at hb
  rwa [LocalInteraction.hamiltonian_smul,
    conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul
      (LocalInteraction.isHermitian_hamiltonian hH), mul_one, ← mul_assoc 2 M] at hb

end ManyBody
