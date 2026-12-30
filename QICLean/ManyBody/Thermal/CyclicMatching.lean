/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.CyclicBond
public import QICLean.ManyBody.Thermal.BlockBounds
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Realizing the sharp temperature dependence on one cut edge

For every rational mixing fraction `m/n` use `n`-state clock spins on
a chain. A matching of `r` disjoint bonds crosses one cut edge.
Continuity in the fraction yields a universal lower bound for each
fixed temperature, without requiring a maximizer of finite dimension.
-/

@[expose] public section

open Finset Matrix Filter Topology ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.SumBond

/-- One cut edge, with a prescribed rational fraction of low-energy levels in
each of the `r` disjoint bonds. The formula is exact at every temperature. -/
theorem exists_chain (r : ℕ) (hr : 0 < r) (n m : ℕ) [NeZero n] (hm : m ≤ n) :
    ∃ (l u : Fin 1 → ℤ) (A : Finset (integerBox l u))
      (S : Fin r → Finset (integerBox l u)) (Φ : Interaction (fun _ ↦ ZMod n) S)
      (hh : ∀ i, (Φ.term i).IsHermitian),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 ∧
      (∀ i, (S i).card = 2) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) ∧
      (∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ 1) ∧
      ∀ β, stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ =
          r * Real.binaryTiltInformation (m / (n : ℝ)) (2 * β) := by
  obtain ⟨l, u, A, p, q, he, hp, hq, hd, hs⟩ := integerBoxGraph.exists_cut_matching r hr
  obtain ⟨T, _, ht⟩ := exists_subset_card_eq (show m ≤ (univ : Finset (ZMod n)).card by
    rw [card_univ, ZMod.card]
    exact hm)
  let S (i : Fin r) : Finset (integerBox l u) := {p i, q i}
  let Φ : Interaction (fun _ ↦ ZMod n) S :=
    ⟨fun i ↦ bond (p i) (q i) T, fun i ↦ bond_mem _ _ _⟩
  have hh (i) : (Φ.term i).IsHermitian := bond_isHermitian _ _ _
  have hc : crossingTerms S A = univ := eq_univ_of_forall fun i ↦
    mem_crossingTerms.mpr ⟨⟨p i, by simp [S], hp i⟩, ⟨q i, by simp [S], hq i⟩⟩
  refine ⟨l, u, A, S, Φ, hh, he, ?_, hs, ?_, ?_, ?_⟩
  · intro i
    simp [S, ne_of_mem_of_not_mem (hp i) (hq i)]
  · intro i x hx y hy
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact (hd i).le
    · rw [l1Dist_comm]; exact (hd i).le
    simp
  · intro x
    simp only [Φ, norm_bond, sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le_one.mpr (card_le_one.mpr ?_)
    intro i hi j hj
    by_contra hne
    exact disjoint_left.mp (hs hne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro β
  rw [Φ.stateMutualInformation_gibbsState_eq_sum_crossing hh hs, hc]
  trans ∑ _i : Fin r, Real.binaryTiltInformation ((T.card : ℝ) / Fintype.card (ZMod n)) (2 * β)
  · exact sum_congr rfl fun i _ ↦ stateMutualInformation_bond (hp i) (hq i) T β
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ht, ZMod.card]

/-- A universal fixed-temperature bound for disjoint clock-spin chains must
pay at least the logarithmic Specht ratio per unit of range. -/
theorem logSpecht_le_of_area_law (r : ℕ) (hr : 0 < r) (β c : ℝ)
    (h : ∀ (n : ℕ) [NeZero n] (l u : Fin 1 → ℤ) (A : Finset (integerBox l u))
      (S : Fin r → Finset (integerBox l u)) (Φ : Interaction (fun _ ↦ ZMod n) S)
      (hh : ∀ i, (Φ.term i).IsHermitian),
      (edgeBoundary (integerBoxGraph l u) A).card = 1 →
      (∀ i, (S i).card = 2) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r) →
      (∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ 1) →
      stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤ c) :
    r * Real.logSpecht (2 * |β|) ≤ c := by
  obtain ⟨p, hp, he⟩ := Real.exists_binaryTiltInformation_eq_logSpecht_abs (2 * β)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  have ht := (tendsto_nat_floor_mul_div_atTop hp.1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := ((Real.continuousAt_binaryTiltInformation hp (2 * β)).tendsto.comp ht).const_mul
    (r : ℝ)
  rw [he] at hu
  refine le_of_tendsto hu ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  have hm : ⌊p * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hp.2)
  obtain ⟨l, u, A, S, Φ, hh, h1, h2, hs, hd, hJ, heq⟩ := exists_chain r hr n _ hm
  exact (heq β).symm.trans_le (h n l u A S Φ hh h1 h2 hs hd hJ)

end ManyBody.SumBond
