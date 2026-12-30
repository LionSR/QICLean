/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseSeminorm

/-!
# A compact domain for the full Hamiltonian optimization

Conserving the total number can be imposed separately on every
term without changing any derivative of the Hamiltonian. Terms
on empty supports may be set to zero at positive order. This gives
a bounded domain even if a site budget cannot see every term.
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

/-- Compact representatives. The redundant norm cutoff affects only
the unconstrained scalar terms on empty supports. -/
def responseDomain (T : ι → Finset V) (b : V → ℝ) : Set (ι → Op) :=
  {A | ‖A‖ ≤ ‖b‖ ∧ (∀ i, A i ∈ supportedOperators Spins (T i)) ∧
    (∀ i, (A i).IsHermitian) ∧
    (∀ i, Commute (A i) (regionCharge occupation Finset.univ)) ∧
    ∀ x, ∑ i with x ∈ T i, ‖A i‖ ≤ b x}

theorem responseDomain_nonempty (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x) :
    (responseDomain T b).Nonempty :=
  ⟨0, by simp, fun _ ↦ zero_mem _, fun _ ↦ isHermitian_zero,
    fun _ ↦ Commute.zero_left _, fun x ↦ by simpa using hb x⟩

theorem isCompact_responseDomain (T : ι → Finset V) (b : V → ℝ) :
    IsCompact (responseDomain T b) := by
  let := FiniteDimensional.proper ℂ (ι → Op)
  refine (isCompact_closedBall (0 : ι → Op) ‖b‖).of_isClosed_subset ?_
    (fun A h ↦ Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.1))
  simp only [responseDomain, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_iInter fun i ↦ ?_).inter ((isClosed_iInter fun i ↦ ?_).inter
      ((isClosed_iInter fun i ↦ ?_).inter (isClosed_iInter fun x ↦ ?_))))
  · exact (supportedOperators Spins (T i)).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
      |>.preimage (continuous_apply i)
  · exact isClosed_eq (continuous_apply i).star (continuous_apply i)
  · exact isClosed_eq ((continuous_apply i).mul continuous_const)
      (continuous_const.mul (continuous_apply i))
  · exact isClosed_le (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm)
      continuous_const

/-- An arbitrary feasible Hamiltonian can use one representative at
all fields and all positive orders, with no additional budget. -/
theorem exists_responseDomain (hh : ∀ i, (Φ.term i).IsHermitian)
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hw : Packing T b (fun i ↦ ‖Φ.term i‖)) :
    ∃ A ∈ responseDomain T b, ∀ (f : V → ℝ) (k : ℕ), 0 < k →
      (commutatorCLM (field f) ^ k) (∑ i, A i) =
        (commutatorCLM (field f) ^ k) Φ.hamiltonian := by
  classical
  let Ψ := Φ.symmetrize {Φ.hamiltonian}
  let A (i) : Op := if (T i).Nonempty then Ψ.term i else 0
  have hq (i) : Commute (Ψ.term i) (regionCharge occupation Finset.univ) :=
    onSite.observable.commute_symmetrize_singleton hc i
  have hn (i) : ‖A i‖ ≤ ‖Φ.term i‖ := by
    unfold A
    split
    · exact Φ.norm_symmetrize_le _ i
    simp
  have hm : ‖A‖ ≤ ‖b‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rcases (T i).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [A, he]
    exact (hn i).trans ((single_le_sum (fun j _ ↦ norm_nonneg (Φ.term j))
      (mem_filter.mpr ⟨mem_univ i, hx⟩)).trans ((hw.2 x).trans
        ((le_abs_self _).trans (norm_le_pi_norm b x))))
  refine ⟨A, ⟨hm, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun x ↦ (sum_le_sum fun i _ ↦ hn i).trans (hw.2 x)⟩, fun f k hk ↦ ?_⟩
  · unfold A
    split
    · exact Ψ.mem i
    exact zero_mem _
  · unfold A
    split
    · exact Φ.isHermitian_symmetrize _ (hh i)
    exact isHermitian_zero
  · unfold A
    split
    · exact hq i
    exact Commute.zero_left _
  have he : Ψ.hamiltonian = Φ.hamiltonian := Φ.hamiltonian_symmetrize _ rfl
  rw [← he, LocalInteraction.hamiltonian, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold A
  split
  · rfl
  next hn =>
    have hz : (T i).medianCost f = 0 :=
      (medianCost_eq_zero_iff _ _).mpr ⟨0, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
    rw [map_zero, eq_comm, ← norm_le_zero_iff]
    simpa only [hz, zero_pow hk.ne', zero_mul] using
      norm_field_commutator_pow_le (Ψ.mem i) (hq i) f k

/-- Exact compact image at every positive order. -/
theorem hamiltonianResponses_eq_image (T : ι → Finset V) (b f : V → ℝ) (hk : 0 < k) :
    hamiltonianResponses T b f k IsHermitian =
      (fun A ↦ ‖(commutatorCLM (field f) ^ k) (∑ i, A i)‖) '' responseDomain T b := by
  ext r
  constructor
  · rintro ⟨Φ, hh, hc, hw, rfl⟩
    obtain ⟨A, ha, he⟩ := exists_responseDomain hh hc hw
    exact ⟨A, ha, congrArg norm (he f k hk)⟩
  rintro ⟨A, ⟨_, hs, hh, hc, hw⟩, rfl⟩
  let Φ : Interaction Spins T := ⟨A, hs⟩
  exact ⟨Φ, hh, (Φ.commute_hamiltonian fun i ↦ (hc i).symm).symm,
    ⟨fun _ ↦ norm_nonneg _, hw⟩, rfl⟩

end ManyBody.Wire
