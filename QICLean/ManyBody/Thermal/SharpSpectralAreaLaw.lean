/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.SpectralAreaLaw
import QICLean.ManyBody.Thermal.CyclicMatching
import QICLean.ManyBody.Thermal.OptimalAreaLaw

/-!
# Exact dimension-independent area law at each temperature

At unit bond strength the least uniform coefficient per cut edge on
boxes for commuting models is the range times the logarithmic Specht
ratio at width `2|β|`. This includes the infinite-temperature endpoint.
The lower bound allows the finite local dimension to vary.
-/

@[expose] public section

open Finset Matrix ManyBody.GlobalMarkov SimpleGraph
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

/-- **Sharp temperature law on finite boxes.** The budget is only on
the coupling across each one-site cut. -/
theorem Interaction.stateMutualInformation_le_logSpecht_box
    {D : ℕ} {l u : Fin D → ℤ} {X : integerBox l u → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset (integerBox l u)} (Φ : Interaction X S) (hh : ∀ i, (Φ.term i).IsHermitian)
    {J : ℝ} (hJ : ∀ x, Φ.bondStrength x ≤ J) (hj : 0 ≤ J)
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j)) {r : ℕ}
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r)
    (A : Finset (integerBox l u)) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      r * Real.logSpecht (2 * (|β| * J)) * (edgeBoundary (integerBoxGraph l u) A).card := by
  refine (Φ.stateMutualInformation_le_logSpecht_of_separator hh hJ hc (fun i x hx y hy ↦ ?_)
    (integerBoxGraph.exists_cut_separator A r) hj β).trans_eq ?_
  · rw [integerBoxGraph.edist, Nat.cast_le]
    exact hd i x hx y hy
  rw [Nat.cast_mul, mul_right_comm]

/-- All finite abelian Cayley graphs, including rectangular periodic systems. -/
theorem Interaction.stateMutualInformation_le_logSpecht_circulant
    {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
    {ι : Type*} [Fintype ι] {S : ι → Finset V} (Φ : Interaction X S)
    (hh : ∀ i, (Φ.term i).IsHermitian) {J : ℝ} (hJ : ∀ x, Φ.bondStrength x ≤ J) (hj : 0 ≤ J)
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j)) {r : ℕ} (T : Set V)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, (circulantGraph T).edist x y ≤ r)
    (A : Finset V) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      r * Real.logSpecht (2 * (|β| * J)) * (edgeBoundary (circulantGraph T) A).card := by
  refine (Φ.stateMutualInformation_le_logSpecht_of_separator hh hJ hc hd
    (exists_cut_separator_circulant T A r) hj β).trans_eq ?_
  rw [Nat.cast_mul, mul_right_comm]

/-- **Exact uniform coefficient at any fixed signed inverse temperature.**
The same value is necessary even on disjoint classical two-site couplings. -/
theorem commuting_fixed_temperature_area_law_iff (r : ℕ) (hr : 0 < r) (β c : ℝ) :
    (∀ (D : ℕ) (l u : Fin D → ℤ) (X : integerBox l u → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (ι : Type) [Fintype ι] (S : ι → Finset (integerBox l u)) (Φ : Interaction X S)
      (hh : ∀ i, (Φ.term i).IsHermitian),
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) →
      (∀ x, Φ.bondStrength x ≤ 1) → Pairwise (fun i j ↦ Commute (Φ.term i) (Φ.term j)) →
      ∀ A : Finset (integerBox l u), stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
          c * (edgeBoundary (integerBoxGraph l u) A).card) ↔ r * Real.logSpecht (2 * |β|) ≤ c := by
  constructor
  · intro h
    apply SumBond.logSpecht_le_of_area_law r hr β
    intro n _ l u A S Φ hh he _ hs hd hJ
    have hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j) :=
      fun i j hij ↦ commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (Φ.mem j) (hs hij)
    simpa only [he, Nat.cast_one, mul_one] using
      h 1 l u (fun _ ↦ ZMod n) (Fin r) S Φ hh hd (Φ.bondStrength_le_of_budget hJ) hc A
  intro h D l u X _ _ _ ι _ S Φ hh hd hJ hc A
  refine (Φ.stateMutualInformation_le_logSpecht_box hh hJ zero_le_one hc hd A β).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end ManyBody
