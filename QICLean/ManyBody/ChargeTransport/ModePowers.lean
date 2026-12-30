/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Mode
public import QICLean.Spectral.Eigenvalue.CommutatorPowers
public import QICLean.Analysis.Real.MedianCost

/-!
# Charge-mode commutators to arbitrary order

Center each local profile by a freely chosen constant. The entire
derivation orbit only sees this centered part. On a real profile
the median is optimal for the estimate by absolute deviations.
A single symmetry of the Hamiltonian suffices for the extensive bound.
-/

@[expose] public section

open Matrix GaussianFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {S Γ D : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T} {i : ι}
  {m : ℝ} {c : V → ℂ} {z : ι → ℂ} {w : ι → ℝ} {B : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ
variable {k : ℕ} {b : ℝ}

/-- Choosing the median is allowed even on an empty support. -/
theorem exists_localMode_median (hm : ∀ x, ‖q x - c x • 1‖ ≤ m)
    (S : Finset V) (f : V → ℝ) :
    ∃ a : ℝ, ‖localMode q S (fun x ↦ f x) c a‖ ≤ m * S.medianCost f := by
  obtain ⟨a, _, h⟩ := S.exists_medianReversal f
  refine ⟨a, (norm_localMode_le (r := fun _ ↦ m) hm _ _ _).trans_eq ?_⟩
  rw [h.medianCost_eq, mul_comm, Finset.sum_mul]
  simp only [modeCost, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

namespace IsOnSiteObservable

/-- Local centering is an exact identity for every power of the derivation. -/
theorem commutator_pow_eq_local
    (hq : IsOnSiteObservable q) (hB : B ∈ supportedOperators X S)
    (hc : Commute B (regionCharge q Finset.univ))
    (f c : V → ℂ) (a : ℂ) (k : ℕ) :
    (commutatorCLM (chargeMode q f) ^ k) B =
      (commutatorCLM (localMode q S f c a) ^ k) B :=
  commutatorCLM_pow_eq_of_sub_commute (hq.commute_chargeMode_localMode S f f c a)
    (hq.commute_mode_sub_local hB hc f c a) k

/-- Both the observable and the local field may be centered. -/
theorem norm_commutator_pow_le
    (hq : IsOnSiteObservable q) (hB : B ∈ supportedOperators X S)
    (hc : Commute B (regionCharge q Finset.univ))
    (f : V → ℂ) (a t : ℂ) (hL : ‖localMode q S f c a‖ ≤ b) (hk : 0 < k) :
    ‖(commutatorCLM (chargeMode q f) ^ k) B‖ ≤ (2 * b) ^ k * ‖B - t • 1‖ := by
  rw [hq.commutator_pow_eq_local hB hc f c a,
    ← commutatorCLM_pow_sub B ((Commute.one_right _).smul_right t) hk]
  refine (norm_commutatorCLM_pow_le _ _ _).trans ?_
  gcongr

/-- Sharp real-profile coefficient at each order for uniform site radii. -/
theorem norm_commutator_pow_le_median
    (hq : IsOnSiteObservable q) (hB : B ∈ supportedOperators X S)
    (hc : Commute B (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (f : V → ℝ) (t : ℂ) (hk : 0 < k) :
    ‖(commutatorCLM (chargeMode q (fun x ↦ f x)) ^ k) B‖ ≤
      (2 * m * S.medianCost f) ^ k * ‖B - t • 1‖ := by
  obtain ⟨a, ha⟩ := exists_localMode_median hm S f
  rw [mul_assoc]
  exact hq.norm_commutator_pow_le hB hc _ _ _ ha hk

variable [Fintype ι]

/-- A globally conserved mode has an extensive bound at all positive
orders, with only the local oscillations raised to the corresponding power. -/
theorem norm_hamiltonian_commutator_pow_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (f : V → ℂ) (a z : ι → ℂ) {r : ι → ℝ}
    (hb : ∀ i, ‖localMode q (T i) f c (a i)‖ ≤ r i) (hk : 0 < k) :
    ‖(commutatorCLM (chargeMode q f) ^ k) Φ.hamiltonian‖ ≤
      ∑ i, (2 * r i) ^ k * ‖Φ.term i - z i • 1‖ := by
  let Ψ := Φ.symmetrize {Φ.hamiltonian}
  have he : Ψ.hamiltonian = Φ.hamiltonian := Φ.hamiltonian_symmetrize _ rfl
  rw [← he, LocalInteraction.hamiltonian, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (hq.norm_commutator_pow_le (Ψ.mem i) (hq.commute_symmetrize_singleton hc i)
    f (a i) (z i) (hb i) hk).trans ?_
  have hi := (norm_nonneg _).trans (hb i)
  exact mul_le_mul_of_nonneg_left (Φ.norm_symmetrize_sub_scalar_le _ i _) (by positivity)

theorem norm_hamiltonian_commutator_pow_le_median
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (f : V → ℝ) (z : ι → ℂ) (hk : 0 < k) :
    ‖(commutatorCLM (chargeMode q (fun x ↦ f x)) ^ k) Φ.hamiltonian‖ ≤
      ∑ i, (2 * m * (T i).medianCost f) ^ k * ‖Φ.term i - z i • 1‖ := by
  choose a ha using fun i ↦ exists_localMode_median hm (T i) f
  simpa only [mul_assoc] using
    hq.norm_hamiltonian_commutator_pow_le hc _ (fun i ↦ a i) z ha hk

end IsOnSiteObservable

end ManyBody
