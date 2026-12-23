/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Sion

/-!
# Minimax certificates for finite matrix games

The mixed-strategy simplices of a finite real matrix game are nonempty compact convex sets,
and the expected bilinear payoff is continuous and affine in each player's strategy.
Instantiating Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) directly gives a
saddle point certified against every pure strategy. This is the finite minimax theorem of
[von Neumann](https://doi.org/10.1007/BF01448847).
-/

@[expose] public section

open Convexity
open scoped BigOperators

noncomputable section

namespace FiniteGame

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def probabilityVectors (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem isCompact_probabilityVectors : IsCompact (probabilityVectors ι) := by
  have heq : probabilityVectors ι = Set.range (fun p : StdSimplex ℝ ι ↦ ⇑p.weights) := by
    rw [StdSimplex.range_toFun_comp_weights]
    ext p
    simp [probabilityVectors]
  rw [heq]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

private theorem convex_probabilityVectors : Convex ℝ (probabilityVectors ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

private theorem single_mem_probabilityVectors [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probabilityVectors ι := by
  refine ⟨fun j ↦ ?_, by simp⟩
  simp only [Pi.single_apply]
  split <;> norm_num

private def bilinearPayoff (A : ι → κ → ℝ) (p : ι → ℝ) (q : κ → ℝ) : ℝ :=
  ∑ i, p i * ∑ j, q j * A i j

private theorem continuous_bilinearPayoff_left (A : ι → κ → ℝ) (q : κ → ℝ) :
    Continuous (fun p : ι → ℝ ↦ bilinearPayoff A p q) := by
  unfold bilinearPayoff
  fun_prop

private theorem continuous_bilinearPayoff_right (A : ι → κ → ℝ) (p : ι → ℝ) :
    Continuous (fun q : κ → ℝ ↦ bilinearPayoff A p q) := by
  unfold bilinearPayoff
  fun_prop

private theorem convexOn_bilinearPayoff_left (A : ι → κ → ℝ) (q : κ → ℝ) :
    ConvexOn ℝ (probabilityVectors ι) (fun p ↦ bilinearPayoff A p q) := by
  refine ⟨convex_probabilityVectors, fun p _ p' _ a b _ _ _ ↦ le_of_eq ?_⟩
  simp only [bilinearPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

private theorem concaveOn_bilinearPayoff_right (A : ι → κ → ℝ) (p : ι → ℝ) :
    ConcaveOn ℝ (probabilityVectors κ) (fun q ↦ bilinearPayoff A p q) := by
  refine ⟨convex_probabilityVectors, fun q _ q' _ a b _ _ _ ↦ le_of_eq ?_⟩
  simp only [bilinearPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_add]
  congr 1 <;> rw [Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A finite real payoff matrix has probability vectors and a value certified by
all pure strategies. The row player minimizes and the column player maximizes. -/
theorem exists_probability_saddle [Nonempty ι] [Nonempty κ] (A : ι → κ → ℝ) :
    ∃ (p : ι → ℝ) (q : κ → ℝ) (v : ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
      (∀ j, (∑ i, p i * A i j) ≤ v) ∧
      (∀ i, v ≤ ∑ j, q j * A i j) := by
  classical
  have hneI : (probabilityVectors ι).Nonempty :=
    ⟨Pi.single (Classical.choice ‹Nonempty ι›) 1, single_mem_probabilityVectors _⟩
  have hneK : (probabilityVectors κ).Nonempty :=
    ⟨Pi.single (Classical.choice ‹Nonempty κ›) 1, single_mem_probabilityVectors _⟩
  obtain ⟨p, hp, q, hq, hsp⟩ := Sion.exists_isSaddlePointOn
    hneI convex_probabilityVectors isCompact_probabilityVectors
    (fun y _ ↦ (continuous_bilinearPayoff_left A y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ (convexOn_bilinearPayoff_left A y).quasiconvexOn)
    convex_probabilityVectors hneK isCompact_probabilityVectors
    (fun x _ ↦ (continuous_bilinearPayoff_right A x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ ↦ (concaveOn_bilinearPayoff_right A x).quasiconcaveOn)
  refine ⟨p, q, bilinearPayoff A p q, hp.1, hp.2, hq.1, hq.2, ?_, ?_⟩
  · intro j
    have h := hsp p hp (Pi.single j 1) (single_mem_probabilityVectors j)
    simpa [bilinearPayoff, Pi.single_apply] using h
  · intro i
    have h := hsp (Pi.single i 1) (single_mem_probabilityVectors i) q hq
    simpa [bilinearPayoff, Pi.single_apply] using h

/-- Weak duality for finite games: a column player's guaranteed payoff cannot
exceed a row player's worst-case bound. Average the pure-strategy inequalities
against the two distributions and interchange the finite sums. -/
theorem le_of_probability_certificates (A : ι → κ → ℝ)
    (p : ι → ℝ) (q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) {u v : ℝ}
    (hu : ∀ i, u ≤ ∑ j, q j * A i j) (hv : ∀ j, (∑ i, p i * A i j) ≤ v) :
    u ≤ v := by
  calc
    u = ∑ i, p i * u := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ i, p i * ∑ j, q j * A i j :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) (hp i)
    _ = ∑ j, q j * ∑ i, p i * A i j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm]
    _ ≤ ∑ j, q j * v :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (hq j)
    _ = v := by rw [← Finset.sum_mul, hq1, one_mul]

/-- The least achievable upper bound against every column and the greatest
achievable lower bound against every row are the same attained value. -/
theorem exists_isLeast_isGreatest_mixed_bounds [Nonempty ι] [Nonempty κ] (A : ι → κ → ℝ) :
    ∃ v : ℝ,
      IsLeast {x : ℝ | ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ∀ j, (∑ i, p i * A i j) ≤ x} v ∧
      IsGreatest {x : ℝ | ∃ q : κ → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
        ∀ i, x ≤ ∑ j, q j * A i j} v := by
  obtain ⟨p, q, v, hp, hp1, hq, hq1, hcol, hrow⟩ := exists_probability_saddle A
  refine ⟨v, ⟨⟨p, hp, hp1, hcol⟩, ?_⟩, ⟨⟨q, hq, hq1, hrow⟩, ?_⟩⟩
  · rintro x ⟨p', hp', hp1', hx⟩
    exact le_of_probability_certificates A p' q hp' hp1' hq hq1 hrow hx
  · rintro x ⟨q', hq', hq1', hx⟩
    exact le_of_probability_certificates A p q' hp hp1 hq' hq1' hx hcol

end FiniteGame
