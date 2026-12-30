/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DiameterTail
public import QICLean.ManyBody.Sites.Lattice.IncidentCount
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated strength from microscopic data

A bounded sum of norms on each support allows repeated interaction
labels. The arity bound need only hold below the cutoff. On a
rectangular torus, arity at most `k+1` costs the power `d*k` of the
cutoff, uniformly in all the periods.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {G : SimpleGraph V} {a a' : ι → ℝ} {b M : ℝ} {K v k : ℕ} {x : V} {f g : ℕ → ℝ}

/-- Sum the weights only over the labels with the specified support. -/
def HasSupportBudget (T : ι → Finset V) (a : ι → ℝ) (b : ℝ) : Prop :=
  ∀ Z, ∑ i with T i = Z, a i ≤ b

theorem HasSupportBudget.of_injective (hT : Function.Injective T) (hb : 0 ≤ b)
    (ha : ∀ i, a i ≤ b) : HasSupportBudget T a b := by
  intro Z
  by_cases h : ∃ i, T i = Z
  · obtain ⟨i, rfl⟩ := h
    classical
    have hF : univ.filter (fun u ↦ T u = T i) = {i} := by ext; simp [hT.eq_iff]
    rw [hF, sum_singleton]
    exact ha i
  · simp [not_exists.mp h, hb]

theorem HasSupportBudget.sum_le (h : HasSupportBudget T a b) (ha : ∀ i, 0 ≤ a i)
    {F : Finset ι} {B : Finset V} (hx : x ∈ B) (hv : B.card ≤ v)
    (hF : ∀ i ∈ F, T i ⊆ B ∧ x ∈ T i ∧ (T i).card ≤ k) (hb : 0 ≤ b) :
    ∑ i ∈ F, a i ≤ v.incidentCount k * b := by
  rw [← incidentBudget_const]
  refine sum_le_incidentBudget hx hv hF (fun _ ↦ hb) fun Z _ ↦ ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ F))
    (fun i _ _ ↦ ha i)).trans (h Z)

omit [DecidableEq V] in
theorem subset_graphBall_of_supportDiameter_lt [Fintype V] {S : Finset V} (hx : x ∈ S)
    (h : supportDiameter G S < (K : ℕ∞)) : S ⊆ graphBall G x (K - 1) := by
  cases K with
  | zero => simp at h
  | succ K =>
    rw [Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top K)] at h
    exact subset_graphBall_of_supportDiameter_le hx h

/-- If every retained support through the site has at most `k` points,
each label in the site sum costs at most `k` copies of its weight. -/
theorem truncatedStrength_le_of_sum (ha : ∀ i, 0 ≤ a i)
    (hk : ∀ i, x ∈ T i → supportDiameter G (T i) < (K : ℕ∞) → (T i).card ≤ k)
    (hM : ∑ i with x ∈ T i ∧ supportDiameter G (T i) < (K : ℕ∞), a i ≤ M) :
    truncatedStrength G T a K x ≤ k * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg k))
  rw [mul_comm, sum_mul]
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (ha i)
  exact (mem_filter.mp hi).2.elim (hk i)

variable [Fintype V]

theorem HasSupportBudget.truncatedStrength_le (h : HasSupportBudget T a b)
    (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b) (hv : (graphBall G x (K - 1)).card ≤ v)
    (hk : ∀ i, x ∈ T i → supportDiameter G (T i) < (K : ℕ∞) → (T i).card ≤ k) :
    truncatedStrength G T a K x ≤ k * (v.incidentCount k * (b : ℝ)) := by
  refine truncatedStrength_le_of_sum ha hk (h.sum_le (x := x) ha
    (show x ∈ graphBall G x (K - 1) from mem_graphBall.mpr (by simp)) hv ?_ hb)
  intro i hi
  obtain ⟨hx, hd⟩ := (mem_filter.mp hi).2
  exact ⟨subset_graphBall_of_supportDiameter_lt hx hd, hx, hk i hx hd⟩

/-- Control of the aggregate long-range tail per site and the
maximal short-range strength. No constraint is made at cutoff zero. -/
structure HasAveragedBound (G : SimpleGraph V) (T : ι → Finset V)
    (a : ι → ℝ) (f g : ℕ → ℝ) : Prop where
  tail : ∀ K : ℕ, 0 < K → diameterTail G T a K ≤ Fintype.card V * f K
  strength : ∀ K : ℕ, 0 < K → ∀ x, truncatedStrength G T a K x ≤ g K

theorem HasAveragedBound.mono (h : HasAveragedBound G T a f g) (ha : ∀ i, a' i ≤ a i)
    {f' g' : ℕ → ℝ} (hf : ∀ K, 0 < K → f K ≤ f' K) (hg : ∀ K, 0 < K → g K ≤ g' K) :
    HasAveragedBound G T a' f' g' where
  tail K hK := (diameterTail_mono ha).trans ((h.tail K hK).trans
    (mul_le_mul_of_nonneg_left (hf K hK) (Nat.cast_nonneg _)))
  strength K hK x :=
    (truncatedStrength_mono ha x).trans ((h.strength K hK x).trans (hg K hK))

namespace rectangularTorusGraph

variable {d : ℕ} {L : Fin d → ℕ} [∀ i, NeZero (L i)]
  {T : ι → Finset (∀ i, ZMod (L i))} {x : ∀ i, ZMod (L i)}

theorem card_graphBall_pred_le (x : ∀ i, ZMod (L i)) (hK : 0 < K) :
    (graphBall (rectangularTorusGraph L) x (K - 1)).card ≤ (2 * K) ^ d :=
  (card_graphBall_le x _).trans (Nat.pow_le_pow_left (by omega) _)

/-- No arity hypothesis is needed under an unweighted site sum bound. -/
theorem truncatedStrength_le_of_site (ha : ∀ i, 0 ≤ a i) (hK : 0 < K)
    (hM : ∑ i with x ∈ T i ∧ supportDiameter (rectangularTorusGraph L) (T i) < (K : ℕ∞),
      a i ≤ M) :
    truncatedStrength (rectangularTorusGraph L) T a K x ≤ (2 * (K : ℝ)) ^ d * M := by
  have h := truncatedStrength_le_of_sum ha (k := (2 * K) ^ d) (fun i hx hd ↦
    (card_le_card (subset_graphBall_of_supportDiameter_lt hx hd)).trans
      (card_graphBall_pred_le x hK)) hM
  push_cast at h
  exact h

/-- Polynomial growth for bounded arity and a budget per support. -/
theorem truncatedStrength_le_of_arity (h : HasSupportBudget T a b)
    (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b) (hK : 0 < K)
    (hk : ∀ i, x ∈ T i → supportDiameter (rectangularTorusGraph L) (T i) < (K : ℕ∞) →
      (T i).card ≤ k + 1) :
    truncatedStrength (rectangularTorusGraph L) T a K x ≤
      ((k : ℝ) + 1) * b * (2 * (K : ℝ)) ^ (d * k) := by
  have hv : 1 ≤ (2 * K) ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine (h.truncatedStrength_le ha hb (card_graphBall_pred_le x hK) hk).trans ?_
  have hc : (↑(Nat.incidentCount ((2 * K) ^ d) (k + 1)) : ℝ) ≤ (2 * (K : ℝ)) ^ (d * k) := by
    rw [pow_mul]
    exact_mod_cast Nat.incidentCount_le_pow_arity hv k
  rw [Nat.cast_add, Nat.cast_one, mul_assoc _ b, mul_comm b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hb) (by positivity)

end rectangularTorusGraph

end ManyBody
