/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.SeparatorAreaLaw
import QICLean.ManyBody.Thermal.SharpChain

/-!
# Optimal uniform quadratic area constant

At unit bond strength the optimal coefficient on finite boxes is
`r/2`, both for the all-temperature commuting problem and for the
leading high-temperature term without commutation. The lower bounds
already follow from a single edge of a binary chain.
-/

@[expose] public section

open Finset Matrix Filter Topology ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

/-- The sum of incident term norms controls the norm of the incident coupling. -/
theorem Interaction.bondStrength_le_of_budget {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {ι : Type*} [Fintype ι] {S : ι → Finset V} (Φ : Interaction X S) {J : ℝ}
    (hJ : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J) (x : V) :
    Φ.bondStrength x ≤ J := by
  refine (Φ.bondStrength_le x).trans (le_trans ?_ (hJ x))
  refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ norm_nonneg _
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩

/-- **Optimal uniform coefficient for commuting Gibbs states**, with arbitrary
local dimensions and temperature and with fields excluded from the site budget. -/
theorem commuting_quadratic_area_law_iff (r : ℕ) (hr : 0 < r) (c : ℝ) :
    (∀ (D : ℕ) (l u : Fin D → ℤ) (X : integerBox l u → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (ι : Type) [Fintype ι] (S : ι → Finset (integerBox l u)) (Φ : Interaction X S)
      (hh : ∀ i, (Φ.term i).IsHermitian),
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) →
      (∀ x, Φ.bondStrength x ≤ 1) → Pairwise (fun i j ↦ Commute (Φ.term i) (Φ.term j)) →
      ∀ (A : Finset (integerBox l u)) (β : ℝ), stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
          c * β ^ 2 * (edgeBoundary (integerBoxGraph l u) A).card) ↔ (r : ℝ) / 2 ≤ c := by
  constructor
  · intro h
    apply Ising.half_range_le_of_quadratic_area_law r hr
    intro l u A S Φ hh he _ hs hd hJ
    have hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j) :=
      fun i j hij ↦ commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (Φ.mem j) (hs hij)
    filter_upwards with β
    simpa only [he, Nat.cast_one, mul_one] using
      h 1 l u (fun _ ↦ Bool) (Fin r) S Φ hh hd (Φ.bondStrength_le_of_budget hJ) hc A β
  intro h D l u X _ _ _ ι _ S Φ hh hd hJ hc A β
  refine (Φ.stateMutualInformation_le_box_of_commute hh hJ hd hc A β).trans ?_
  rw [Nat.cast_mul, mul_one]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg β))
    (Nat.cast_nonneg (edgeBoundary (integerBoxGraph l u) A).card) using 1
  ring

/-- **Optimal leading area coefficient with no commutation hypothesis.**
By `tendsto_stateMutualInformation_div_sq` the quantity on the left of the
inequality is the exact limit of the information divided by `β²`. -/
theorem leading_quadratic_area_law_iff (r : ℕ) (hr : 0 < r) (c : ℝ) :
    (∀ (D : ℕ) (l u : Fin D → ℤ) (X : integerBox l u → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (ι : Type) [Fintype ι] (S : ι → Finset (integerBox l u)) (Φ : Interaction X S),
      (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) →
      (∀ x, Φ.bondStrength x ≤ 1) → ∀ A : Finset (integerBox l u),
      ((jointFluctuation A Aᶜ Φ.hamiltonian) ^ 2).trace.re / (2 * Fintype.card (Config X)) ≤
        c * (edgeBoundary (integerBoxGraph l u) A).card) ↔ (r : ℝ) / 2 ≤ c := by
  constructor
  · intro h
    obtain ⟨l, u, A, S, Φ, hh, he, _, _, hd, hJ, _, ht⟩ := Ising.exists_sharp_chain r hr 1
    rw [abs_one] at hJ
    rw [one_pow, mul_one] at ht
    have hb := h 1 l u (fun _ ↦ Bool) (Fin r) S Φ hh hd (Φ.bondStrength_le_of_budget hJ) A
    rw [tendsto_nhds_unique
      (tendsto_stateMutualInformation_div_sq (Φ.isHermitian_hamiltonian hh) A) ht, he,
      Nat.cast_one, mul_one] at hb
    exact hb
  intro h D l u X _ _ _ ι _ S Φ hh hd hJ A
  refine (Φ.jointFluctuation_le_box hh hJ hd A).trans ?_
  rw [Nat.cast_mul, one_pow, mul_one, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end ManyBody
