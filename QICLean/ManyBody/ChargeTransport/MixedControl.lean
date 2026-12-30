/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.MixedModes
public import QICLean.Analysis.Real.MixedPower
public import QICLean.Analysis.Optimization.ProfileSeminorm

/-!
# Heterogeneous response bounds

The cost of each direction is the root of a separate power
objective. All directions use the same incidence constraints,
but their optimal packings need not agree.
-/

@[expose] public section

open Matrix GaussianFilter Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
  {B : Matrix (Config X) (Config X) ℂ} {m : ℝ} {c : V → ℂ} {k : ℕ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

theorem mixedModes_one (q : V → Op) (hk : 0 < k) (f : Fin k → V → ℝ) :
    mixedModes q k f 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k with
  | zero =>
    rw [mixedModes_succ, mixedModes_zero]
    change _ * (1 : Op) - 1 * _ = 0
    rw [mul_one, one_mul, sub_self]
  | succ k ih => rw [mixedModes_succ, ih, map_zero]

namespace IsOnSiteObservable

variable (hq : IsOnSiteObservable q)
  (hB : B ∈ supportedOperators X S) (hc : Commute B (regionCharge q Finset.univ))
  (hm : ∀ x, ‖q x - c x • 1‖ ≤ m)

include hq hB hc hm in
/-- Independent median centering in every slot. -/
theorem norm_mixedModes_le (hm₀ : 0 ≤ m) (f : Fin k → V → ℝ) :
    ‖mixedModes q k f B‖ ≤ ‖B‖ * (2 * m) ^ k * ∏ j, S.medianCost (f j) := by
  induction k with
  | zero => simp [mixedModes_zero]
  | succ k ih =>
    let g (j : Fin k) := f j.succ
    obtain ⟨hs, ht⟩ := hq.mixedModes_mem hB hc g
    have hu := hq.norm_commutator_pow_le_median hs ht hm (f 0) 0 one_pos
    rw [pow_one, pow_one, zero_smul, sub_zero] at hu
    rw [mixedModes_succ, Fin.prod_univ_succ, pow_succ]
    refine hu.trans ((mul_le_mul_of_nonneg_left (ih g)
      (mul_nonneg (show 0 ≤ 2 * m by positivity) (medianCost_nonneg _ _))).trans_eq ?_)
    unfold g
    ring

variable [Fintype ι] {b : V → ℝ} {w : ι → ℝ}

include hq hm in
/-- Sum of separately centered costs. Only the full Hamiltonian
is assumed to conserve the total charge. -/
theorem norm_mixedModes_hamiltonian_le
    (h : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm₀ : 0 ≤ m) (hk : 0 < k) (z : ι → ℂ) (f : Fin k → V → ℝ) :
    ‖mixedModes q k f Φ.hamiltonian‖ ≤ (2 * m) ^ k *
      ∑ i, ‖Φ.term i - z i • 1‖ * ∏ j, (T i).medianCost (f j) := by
  let Ψ := Φ.symmetrize {Φ.hamiltonian}
  have he : Ψ.hamiltonian = Φ.hamiltonian := Φ.hamiltonian_symmetrize _ rfl
  rw [← he, LocalInteraction.hamiltonian, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hu := hq.norm_mixedModes_le (sub_mem (Ψ.mem i)
    (SMulMemClass.smul_mem (z i) (one_mem _)))
    ((hq.commute_symmetrize_singleton h i).sub_left ((Commute.one_left _).smul_left _))
    hm hm₀ f
  rw [map_sub, map_smul, mixedModes_one _ hk, smul_zero, sub_zero] at hu
  refine hu.trans ?_
  rw [mul_comm _ ((2 * m) ^ k), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Φ.norm_symmetrize_sub_scalar_le _ i _) (prod_nonneg fun _ _ ↦ medianCost_nonneg _ _))
    (by positivity)

include hq hm in
/-- Product bound with arbitrary independent estimates of the
directional power sums. No factor grows with the number of terms. -/
theorem norm_mixedModes_le_product
    (h : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm₀ : 0 ≤ m) (hk : 0 < k) (z : ι → ℂ) (f : Fin k → V → ℝ)
    {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hu : ∀ j, Incidence.powerSum T (fun i ↦ ‖Φ.term i - z i • 1‖) k (f j) ≤ r j ^ k) :
    ‖mixedModes q k f Φ.hamiltonian‖ ≤ (2 * m) ^ k * ∏ j, r j := by
  refine (hq.norm_mixedModes_hamiltonian_le hm h hm₀ hk z f).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.weighted_holder_power univ (fun _ _ ↦ norm_nonneg _) (by simp) hk
    (fun _ _ _ _ ↦ medianCost_nonneg _ _) (fun j _ ↦ hr j) (fun j _ ↦ hu j)

end IsOnSiteObservable

end ManyBody
