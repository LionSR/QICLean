/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.PairResponse
public import QICLean.Analysis.Optimization.Cycle.WeightedPairs
public import QICLean.Analysis.Optimization.Cycle.Staircase

/-!
# Cancellation in the optimal field response

The supremal sum of local responses exceeds the optimum for the
whole Hamiltonian by at most a factor `1+1/(k+4)` on any pair graph.
The five-cycle attains the first-order constant. The same comparison
holds for positive interactions because both optima scale by one half.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

/-- Compare the optimized quantities from an orbit certificate. -/
theorem exists_pair_response_comparison_of_orbits (ht : ∀ i, (T i).card ≤ 2)
    (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) {g : ℝ} (hg : Perm.OrbitBound (PairRelation T) k g) :
    ∃ M A : ℝ, 0 ≤ M ∧ M ≤ A ∧ A ≤ (1 + g) * M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (M / 2) ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k IsHermitian) A ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k PosSemidef) (A / 2) := by
  classical
  let d (i) := (T i).medianCost f ^ k
  obtain ⟨M₁, M₂⟩ := isGreatest_pair_response ht hb f hk
  obtain ⟨w, c, hw, hc, he, h₁, h₂⟩ := exists_optimal_fieldResponses T (fun _ ↦ hb) f hk
  refine ⟨_, _, mul_nonneg hb (matchingValue_nonneg T d), ?_, ?_, M₁, M₂, h₁, h₂⟩
  · obtain ⟨J, hj, he⟩ := exists_matchingValue T d
    have h := (packing_of_disjoint hj.disjoint hb).le hc
    rw [← he]
    simpa only [d, ite_mul, zero_mul, sum_ite_mem, univ_inter, Finset.mul_sum] using h
  rw [← he, mul_left_comm]
  exact (hw.sum_power_le_matching_of_orbits hb ht f hk hg).trans_eq (mul_assoc _ _ _)

/-- Compare the two optimized physical quantities. Local norms are
summed under termwise symmetry. For the full norm only the sum is
required to conserve number. -/
theorem exists_pair_response_comparison (ht : ∀ i, (T i).card ≤ 2)
    (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) {g : ℝ} (hg : Real.IsCycleBound k g) :
    ∃ M A : ℝ, 0 ≤ M ∧ M ≤ A ∧ A ≤ (1 + g) * M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) M ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (M / 2) ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k IsHermitian) A ∧
      IsGreatest (fieldResponses T (fun _ ↦ B) f k PosSemidef) (A / 2) :=
  exists_pair_response_comparison_of_orbits ht hb f hk (Perm.OrbitBound.of_cycleBound hk hg)

/-- The ratio for profiles with a positive total optimum. -/
def HasResponseExcess (T : ι → Finset V) (f : V → ℝ) (k : ℕ) (g : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ IsGreatest (hamiltonianResponses T 1 f k IsHermitian) M ∧
    IsGreatest (fieldResponses T 1 f k IsHermitian) ((1 + g) * M)

variable {g a : ℝ}

/-- Any uniform bound for single orbits is valid for the response ratio. -/
theorem HasResponseExcess.bounds_of_orbits (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) (ha : Perm.OrbitBound (PairRelation T) k a) :
    0 ≤ g ∧ g ≤ a := by
  obtain ⟨M, hM, hm, hl⟩ := h
  obtain ⟨X, Y, _, h₁, h₂, hx, _, hy, _⟩ := exists_pair_response_comparison_of_orbits
    ht zero_le_one f hk ha
  rw [hx.unique hm, hy.unique hl] at h₁ h₂
  exact ⟨(mul_nonneg_iff_of_pos_right hM).mp (by linarith),
    le_of_mul_le_mul_right (by linarith) hM⟩

theorem HasResponseExcess.bounds (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) (ha : Real.IsCycleBound k a) :
    0 ≤ g ∧ g ≤ a :=
  h.bounds_of_orbits ht hk (Perm.OrbitBound.of_cycleBound hk ha)

theorem HasResponseExcess.le (h : HasResponseExcess T f k g)
    (ht : ∀ i, (T i).card ≤ 2) (hk : 0 < k) : g ≤ 1 / (k + 4 : ℝ) :=
  (h.bounds ht hk (Real.isCycleBound_reciprocal k)).2

open Incidence.Staircase

/-- The two Hamiltonian optimization problems on the staircase have
relative excess exactly the odd-cycle bound. -/
theorem staircase_excess {m : ℕ} (hm : 0 < m) (hk : 0 < k) :
    HasResponseExcess (edge m) (profile m) k (Real.cycleExcess (2 * m) k) := by
  have hh := (isGreatest_pair_response (fun i ↦ (edge_card hm i).le)
    zero_le_one (profile m) hk).1
  rw [one_mul, matchingValue_eq hm] at hh
  obtain ⟨h₁, h₂⟩ := fractional_eq hm k
  have hf := (isGreatest_fieldResponses_of_eq (half_packing hm) (cover hm k) hk h₂).1
  rw [matchingValue_eq hm] at h₁
  rw [h₁] at hf
  exact ⟨matched m k, matched_pos hm k, hh, hf⟩

/-- Explicit optima on five sites. -/
theorem five_cycle_optima :
    IsGreatest (hamiltonianResponses (edge 1) 1 (profile 1) 1 IsHermitian) (5 / 2) ∧
    IsGreatest (fieldResponses (edge 1) 1 (profile 1) 1 IsHermitian) 3 := by
  obtain ⟨M, _, h, h'⟩ := staircase_excess one_pos one_pos
  have he := h.unique (isGreatest_pair_response (fun i ↦ (edge_card one_pos i).le)
    zero_le_one (profile 1) one_pos).1
  rw [he, matchingValue_eq one_pos] at h h'
  norm_num [matched, Staircase.slope, Real.cycleExcess] at h h'
  exact ⟨h, h'⟩

end ManyBody.Wire
