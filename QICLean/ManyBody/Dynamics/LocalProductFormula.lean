/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HermitianProductFormula
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.LocalNet
import QICLean.Algebra.Combinatorics.GateIncidence
import QICLean.Analysis.Norm.Commutator
import Mathlib.Tactic.Positivity.Finset

/-!
# Extensive product formula errors for local interactions

Count each noncommuting pair at a site common to its two supports. For a
double commutator, the third term has to meet the union of those supports.
Its cost is therefore local even if the norm of the total Hamiltonian is large.

For terms on at most `v` sites, total incident norm at most `b` per site and
active region `L`, the Lie and Strang errors are at most `|L| b² t² / (2n)`
and `|L| b³ (2v-1) |t|³ / (6n²)`. Neither the number of terms at a site nor
the dimension of the Hilbert space enters these bounds. Zero terms can have
supports outside `L`, as occurs when simulating a truncated interaction.
-/

@[expose] public section

open Matrix ProductFormula
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalInteraction

section Counting

variable {V κ 𝔸 : Type*} [DecidableEq V] [NormedRing 𝔸] {B : Type*} [SetLike B 𝔸]
  {𝓡 : Finset V → B} [IsLocalNet 𝓡] {T : κ → Finset V}
  (Φ : LocalInteraction 𝓡 T)

/-- Norm contributed by term `i` to the interaction budget at `x`. -/
noncomputable def siteWeight (x : V) (i : κ) : ℝ := if x ∈ T i then ‖Φ.term i‖ else 0

omit [IsLocalNet 𝓡] in
private theorem siteWeight_nonneg (x : V) (i : κ) : 0 ≤ Φ.siteWeight x i := by
  unfold siteWeight
  split <;> simp

private theorem pair_le {L : Finset V} (hL : ∀ i, Φ.term i ≠ 0 → T i ⊆ L) (i j : κ) :
    ‖Φ.term i * Φ.term j - Φ.term j * Φ.term i‖ ≤
      ∑ x ∈ L, 2 * Φ.siteWeight x i * Φ.siteWeight x j := by
  have h0 (x : V) (_ : x ∈ L) : 0 ≤ 2 * Φ.siteWeight x i * Φ.siteWeight x j :=
    mul_nonneg (mul_nonneg (by norm_num) (Φ.siteWeight_nonneg _ _)) (Φ.siteWeight_nonneg _ _)
  by_cases hi : Φ.term i = 0
  · rw [hi, zero_mul, mul_zero, sub_self, norm_zero]
    exact Finset.sum_nonneg h0
  by_cases hd : Disjoint (T i) (T j)
  · rw [(IsLocalNet.commute_of_disjoint hd (Φ.mem i) (Φ.mem j)).eq, sub_self, norm_zero]
    exact Finset.sum_nonneg h0
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hd
  refine (norm_commutator_le _ _).trans (le_trans ?_ (Finset.single_le_sum h0 (hL i hi hx)))
  simp only [siteWeight, ite_eq_left hx, ite_eq_left hx']
  exact le_of_eq (by ring)

/-- A nonuniform estimate that removes the diagonal from the square of the
total weight at each site. It vanishes when each site meets at most one term. -/
theorem commSum_le_sum_siteWeight {L : Finset V}
    (hL : ∀ i, Φ.term i ≠ 0 → T i ⊆ L) {l : List κ} (hl : l.Nodup) :
    commSum Φ.term l ≤ ∑ x ∈ L, ((l.map (Φ.siteWeight x)).sum ^ 2 -
      (l.map fun i ↦ Φ.siteWeight x i ^ 2).sum) := by
  classical
  induction l with
  | nil => simp
  | cons i l ih =>
    have hnd := (List.nodup_cons.mp hl).2
    rw [commSum_cons, ← List.sum_toFinset _ hnd]
    refine (add_le_add (Finset.sum_le_sum (fun j _ ↦ Φ.pair_le hL i j)) (ih hnd)).trans_eq ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, List.sum_toFinset _ hnd, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons]
    ring

variable [Fintype κ] {b : ℝ}
  (hbudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖Φ.term i‖ ≤ b)

include hbudget in
/-- A per-site norm bound controls the commutator sum linearly in the active volume. -/
theorem commSum_le_card_mul_sq {L : Finset V} (hL : ∀ i, Φ.term i ≠ 0 → T i ⊆ L)
    {l : List κ} (hl : l.Nodup) : commSum Φ.term l ≤ L.card * b ^ 2 := by
  classical
  refine (Φ.commSum_le_sum_siteWeight hL hl).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← List.sum_toFinset _ hl, ← List.sum_toFinset _ hl]
  refine (sub_le_self _ (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ Φ.siteWeight_nonneg x i) ?_ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ ↦ Φ.siteWeight_nonneg x i)).trans ?_
  simpa only [Finset.sum_filter, siteWeight] using hbudget x

include hbudget in
/-- The total commutator norm of a localized element against all terms
depends only on its support and the incident norm at a site. -/
theorem sum_norm_commutator_le {S : Finset V} {C : 𝔸} (hC : C ∈ 𝓡 S) :
    ∑ i, ‖C * Φ.term i - Φ.term i * C‖ ≤ 2 * ‖C‖ * (b * S.card) := by
  have h := Finset.sum_filter_not_disjoint_le T (fun i ↦ norm_nonneg (Φ.term i)) hbudget S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * ‖C‖ by positivity))
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hd : Disjoint (T i) S
  · rw [ite_eq_right (not_not.mpr hd), (IsLocalNet.commute_of_disjoint hd.symm hC (Φ.mem i)).eq,
      sub_self, norm_zero, mul_zero]
  · rw [ite_eq_left hd, norm_sub_rev]
    exact norm_commutator_le _ _

include hbudget in
private theorem outer_comm_le {S : Finset V} {C : 𝔸} (hC : C ∈ 𝓡 S)
    {i : κ} {l : List κ} (hl : (i :: l).Nodup) :
    ‖C * Φ.term i - Φ.term i * C‖ + 2 * ‖C * gen Φ.term l - gen Φ.term l * C‖ ≤
      4 * ‖C‖ * (b * S.card) := by
  classical
  obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
  have h := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (i :: l).toFinset) (fun _ _ _ ↦ norm_nonneg _)).trans
      (Φ.sum_norm_commutator_le hbudget hC)
  rw [List.toFinset_cons, Finset.sum_insert (by simpa using hi)] at h
  rw [gen, ← List.sum_toFinset _ hl', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h' := norm_sum_le l.toFinset (fun j ↦ C * Φ.term j - Φ.term j * C)
  linarith only [h, h', norm_nonneg (C * Φ.term i - Φ.term i * C)]

variable [SubringClass B 𝔸] (v : ℕ) (hv : ∀ i, (T i).card ≤ v) (hb : 0 ≤ b)

include hbudget hv hb in
private theorem strangDefect_le_local {i : κ} {l : List κ} (hl : (i :: l).Nodup) :
    strangDefect (Φ.term i) (gen Φ.term l) ≤
      4 * b * ((2 * v - 1 : ℕ) : ℝ) *
        (l.map fun j ↦ ‖Φ.term i * Φ.term j - Φ.term j * Φ.term i‖).sum := by
  classical
  let C (j : κ) := Φ.term i * Φ.term j - Φ.term j * Φ.term i
  have hnd := (List.nodup_cons.mp hl).2
  have hcomm : Φ.term i * gen Φ.term l - gen Φ.term l * Φ.term i = ∑ j ∈ l.toFinset, C j := by
    rw [gen, ← List.sum_toFinset _ hnd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsum (A : 𝔸) :
      ‖(∑ j ∈ l.toFinset, C j) * A - A * (∑ j ∈ l.toFinset, C j)‖ ≤
        ∑ j ∈ l.toFinset, ‖C j * A - A * C j‖ := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  unfold strangDefect
  rw [hcomm, ← List.sum_toFinset _ hnd]
  refine (add_le_add (hsum _) (mul_le_mul_of_nonneg_left (hsum _)
    (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change _ ≤ 4 * b * ((2 * v - 1 : ℕ) : ℝ) * ‖C j‖
  by_cases hd : Disjoint (T i) (T j)
  · have h0 : C j = 0 := sub_eq_zero.mpr (IsLocalNet.commute_of_disjoint hd (Φ.mem i) (Φ.mem j)).eq
    simp [h0]
  have hi := IsLocalNet.mono (Finset.subset_union_left (s₂ := T j)) (Φ.mem i)
  have hj := IsLocalNet.mono (Finset.subset_union_right (s₁ := T i)) (Φ.mem j)
  have hC : C j ∈ 𝓡 (T i ∪ T j) := sub_mem (mul_mem hi hj) (mul_mem hj hi)
  have hcard : (T i ∪ T j).card ≤ 2 * v - 1 := by
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hd
    have := Finset.card_pos.mpr (show (T i ∩ T j).Nonempty from ⟨x, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩)
    have := Finset.card_union_add_card_inter (T i) (T j)
    have := hv i
    have := hv j
    omega
  refine (Φ.outer_comm_le hbudget hC hl).trans ?_
  calc
    _ ≤ 4 * ‖C j‖ * (b * ((2 * v - 1 : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

include hbudget hv hb in
/-- A nonzero pair commutator has support on at most `2v-1` sites. Only terms
meeting this union contribute to the double commutator. -/
theorem nestedCommSum_le_mul_commSum {l : List κ} (hl : l.Nodup) :
    nestedCommSum Φ.term l ≤ 4 * b * ((2 * v - 1 : ℕ) : ℝ) * commSum Φ.term l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [nestedCommSum_cons, commSum_cons, mul_add]
    exact add_le_add (Φ.strangDefect_le_local hbudget v hv hb hl)
      (ih (List.nodup_cons.mp hl).2)

include hbudget hv hb in
/-- Linear volume growth of the double commutator sum under a per-site budget. -/
theorem nestedCommSum_le_card_mul_cube {L : Finset V} (hL : ∀ i, Φ.term i ≠ 0 → T i ⊆ L)
    {l : List κ} (hl : l.Nodup) :
    nestedCommSum Φ.term l ≤ 4 * ((2 * v - 1 : ℕ) : ℝ) * L.card * b ^ 3 := by
  refine (Φ.nestedCommSum_le_mul_commSum hbudget v hv hb hl).trans ?_
  exact (mul_le_mul_of_nonneg_left (Φ.commSum_le_card_mul_sq hbudget hL hl)
    (by positivity)).trans_eq (by ring)

end Counting

section Evolution

variable {V κ d : Type*} [DecidableEq V] [Fintype κ] [Fintype d] [DecidableEq d]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix d d ℂ)} [IsLocalNet 𝓡]
  {T : κ → Finset V} (Φ : LocalInteraction 𝓡 T) (hΦ : ∀ i, (Φ.term i).IsHermitian)
  {b : ℝ} (hbudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖Φ.term i‖ ≤ b)
  {L : Finset V} (hL : ∀ i, Φ.term i ≠ 0 → T i ⊆ L)
  {l : List κ} (hl : l.Perm Finset.univ.toList)

include hΦ hbudget hL hl

/-- The first-order simulation error is at most `|L| b² t² / (2n)`. -/
theorem norm_lieEvolution_sub_le_card (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖lieEvolution Φ.term l t n - hermitianUnitaryPath Φ.hamiltonian (-t)‖ ≤
      L.card * b ^ 2 * t ^ 2 / (2 * n) := by
  rw [hamiltonian, ← gen_eq_sum _ hl]
  refine (norm_lieEvolution_sub_le hΦ l t hn).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (Φ.commSum_le_card_mul_sq hbudget hL (hl.nodup_iff.mpr (Finset.nodup_toList _)))
    (by positivity)).trans_eq (by ring)

/-- **Extensive Strang error.** At fixed time, support size and per-site budget,
the coefficient of `1/n²` grows at most linearly with the number of active sites. -/
theorem norm_strangEvolution_sub_le_card (v : ℕ) (hv : ∀ i, (T i).card ≤ v)
    (hb : 0 ≤ b) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖strangEvolution Φ.term l t n - hermitianUnitaryPath Φ.hamiltonian (-t)‖ ≤
      ((2 * v - 1 : ℕ) : ℝ) * L.card * b ^ 3 * |t| ^ 3 / (6 * n ^ 2) := by
  rw [hamiltonian, ← gen_eq_sum _ hl]
  refine (norm_strangEvolution_sub_le_nested hΦ l t hn).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (Φ.nestedCommSum_le_card_mul_cube hbudget v hv hb hL (hl.nodup_iff.mpr (Finset.nodup_toList _)))
    (by positivity)).trans_eq (by ring)

end Evolution

end ManyBody.LocalInteraction
