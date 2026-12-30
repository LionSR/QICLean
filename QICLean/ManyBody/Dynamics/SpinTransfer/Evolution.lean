/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Couplings
public import QICLean.ManyBody.Dynamics.SpinTransfer.Localization
import Mathlib.Tactic.FieldSimp

/-!
# Perfect operator transport at linear time

A chain of length `n+1` with incident budget one transports the spin
at the origin to a full string at time `π(n+1)/4`. At every intermediate
time the optimal localization error is the square root of a binomial
tail. A single spin at the first gap witnesses this exact error.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Ising

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

open Real

/-- Physical time at unit incident budget for rotation parameter `t`. -/
noncomputable def time (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) / 2 * t

theorem time_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ time n t := by
  unfold time
  positivity

theorem time_add (n : ℕ) (s t : ℝ) : time n (s + t) = time n s + time n t :=
  mul_add _ _ _

/-- The static Hamiltonian of the unit-budget spin chain. -/
noncomputable def hamiltonian (n : ℕ) := (chain (weights n)).hamiltonian

theorem hermitian (n : ℕ) : (hamiltonian n).IsHermitian :=
  Interaction.isHermitian_hamiltonian (isHermitian_chain _)

private theorem hamiltonian_eq (n : ℕ) :
    hamiltonian n = (((((n : ℝ) + 1) / 2)⁻¹ : ℝ) : ℂ) •
      generator stringOp (fun i : Fin n ↦ spinWeight n i) := by
  rw [hamiltonian, hamiltonian_chain, Complex.coe_smul, generator, generator, Finset.smul_sum]
  simp only [weights, smul_smul]

/-- Exact Heisenberg evolution at all signed times. -/
theorem evolution (n : ℕ) (t : ℝ) :
    heisenbergEvolution (hamiltonian n) (time n t) (spinFlip 0) =
      packet (stringOp (n := n)) t := by
  rw [hamiltonian_eq, heisenbergEvolution_smul, time, inv_mul_cancel_left₀ (by positivity),
    ← stringOp_zero, rotate (clifford n)]

theorem evolution_packet (n : ℕ) (s t : ℝ) :
    heisenbergEvolution (hamiltonian n) (time n t) (packet stringOp s) =
      packet stringOp (s + t) := by
  rw [← evolution, ← heisenbergEvolution_time_add, ← time_add, add_comm t, evolution]

/-- Exact end-to-end transfer in time linear in the length. -/
theorem perfect (n : ℕ) :
    heisenbergEvolution (hamiltonian n) (π * (n + 1) / 4) (spinFlip 0) =
      stringOp (Fin.last n) := by
  rw [show π * (n + 1) / 4 = time n (π / 2) by unfold time; ring, evolution, packet_pi_div_two]

/-- Binomial upper tail for the right endpoint of the string. -/
noncomputable def tailMass (k : Site) (t : ℝ) : ℝ :=
  ∑ j ∈ Ici k, amplitude n j t ^ 2

theorem norm_commutator (k : Site) (t : ℝ) :
    let A := heisenbergEvolution (hamiltonian n) (time n t) (spinFlip 0)
    ‖A * detector k - detector k * A‖ = 2 * √(tailMass k t) := by
  dsimp only
  rw [evolution, packet, norm_sum_detector (fun j : Site ↦ amplitude n j t), tailMass,
    ← norm_tailOp_sq (fun j : Site ↦ amplitude n j t), Real.sqrt_sq (norm_nonneg _)]

/-- Exact optimal error for every approximation set, given its first
missing site `k`. The minimum is attained by a sum of shorter strings. -/
theorem optimal_error {D : Finset Site} {k : Site} (hi : Iio k ⊆ D) (hk : k ∉ D) (t : ℝ) :
    let A := heisenbergEvolution (hamiltonian n) (time n t) (spinFlip 0)
    IsLeast {r : ℝ | ∃ B ∈ supportedOperators Spins D, ‖A - B‖ = r} (√(tailMass k t)) := by
  let a (j : Site) := amplitude n j t
  dsimp only
  rw [evolution, tailMass, ← norm_tailOp_sq a, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨⟨prefixOp a k, supportedOperators_mono hi (prefixOp_mem _ _), ?_⟩, ?_⟩
  · rw [packet, ← prefixOp_add_tailOp a k, add_sub_cancel_left]
  rintro _ ⟨B, hB, rfl⟩
  exact tailOp_le_error a k hk hB

/-- The signal saturates the unitary bound at the opposite end. -/
theorem end_commutator (n : ℕ) (t : ℝ) :
    let A := heisenbergEvolution (hamiltonian n) (time n t) (spinFlip 0)
    ‖A * detector (Fin.last n) - detector (Fin.last n) * A‖ = 2 * |sin t| ^ n := by
  dsimp only
  rw [norm_commutator]
  have he : Ici (Fin.last n) = {Fin.last n} := by
    ext j
    simp only [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
    omega
  simp [tailMass, he, amplitude, Real.sqrt_sq_eq_abs]

/-- At perfect transfer time every approximation that omits even one
site has operator norm error at least one. -/
theorem perfect_error {D : Finset Site} (hD : D ≠ univ)
    {B : Matrix Ω Ω ℂ} (hB : B ∈ supportedOperators Spins D) :
    1 ≤ ‖heisenbergEvolution (hamiltonian n) (π * (n + 1) / 4) (spinFlip 0) - B‖ := by
  obtain ⟨k, hk⟩ := not_forall.mp (mt eq_univ_of_forall hD)
  let a (j : Site) := amplitude n j (π / 2)
  have h := tailOp_le_error a k hk hB
  change ‖tailOp a k‖ ≤ ‖packet stringOp (π / 2) - B‖ at h
  have he : ‖tailOp a k‖ = 1 := by
    have hm : Fin.last n ∈ Ici k := mem_Ici.mpr (Fin.le_last _)
    simp [tailOp, a, hm, (clifford n).norm]
  rw [he, packet_pi_div_two] at h
  rw [perfect]
  exact h

end ManyBody.SpinTransfer
