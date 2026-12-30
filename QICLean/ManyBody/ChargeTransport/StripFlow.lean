/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ConnectedTransport
public import QICLean.ManyBody.Dynamics.Propagation.Cut
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator

/-!
# Continuous charge-conserving drives

Use the same initial value problem for a full drive and its
restrictions. Comparing the three currents before integration
allows a single term budget across both boundaries.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] {ι : Type*} {T : ι → Finset V} {i : ι}
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {m b : ℝ}

variable [Fintype ι] {Φ : ℝ → Interaction X T}
  {U Y Z : ℝ → Matrix (Config X) (Config X) ℂ} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A continuous drive preserving the total charge term by term. -/
structure IsChargeDrive (Φ : ℝ → Interaction X T) (q : V → Op) (U : ℝ → Op) : Prop where
  charge : IsOnSiteCharge q
  hermitian : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ s).term k).IsHermitian
  continuous : ∀ k, ContinuousOn (fun s ↦ (Φ s).term k) (Icc 0 1)
  conserves : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, Commute ((Φ s).term k) (regionCharge q Finset.univ)
  zero : U 0 = 1
  deriv : ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt U (Complex.I • ((Φ s).hamiltonian * U s)) (Icc 0 1) s

/-- Flow of the terms contained in a specified region. -/
structure IsRegionalFlow (Φ : ℝ → Interaction X T) (D : Finset V) (Y : ℝ → Op) : Prop where
  zero : Y 0 = 1
  deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
    (Complex.I • (((Φ s).restrict fun k ↦ T k ⊆ D).hamiltonian * Y s)) (Icc 0 1) s

/-- The change of the charge of `Γ` under `M`. -/
noncomputable def chargeIncrement (q : V → Op) (Γ : Finset V) (M : Op) : Op :=
  Mᴴ * regionCharge q Γ * M - regionCharge q Γ

/-- Sum of the currents of the terms retained in `D`. -/
noncomputable def regionalCurrent (Ψ : Interaction X T) (q : V → Op) (Γ D : Finset V) : Op :=
  ∑ i with T i ⊆ D, chargeCurrent Ψ (regionCharge q) Γ i

theorem IsChargeDrive.unitary (hΦ : IsChargeDrive Φ q U) (ht : t ∈ Icc (0 : ℝ) 1) :
    U t ∈ unitaryGroup (Config X) ℂ :=
  MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
    (G := fun s ↦ (Φ s).hamiltonian)
    (fun _ hs ↦ Interaction.isHermitian_hamiltonian (hΦ.hermitian _ hs))
    hΦ.zero hΦ.deriv ht

theorem IsChargeDrive.exists_regionalFlow (hΦ : IsChargeDrive Φ q U) (D : Finset V) :
    ∃ Y : ℝ → Op, IsRegionalFlow Φ D Y := by
  let p (k : ι) := T k ⊆ D
  obtain ⟨Y, hY, hY', -⟩ := MatrixEvolution.exists_unitary_solution_Icc
    (G := fun s ↦ ((Φ s).restrict p).hamiltonian) zero_le_one
    (LocalInteraction.continuousOn_hamiltonian (Φ := fun s ↦ (Φ s).restrict p)
      (Interaction.continuousOn_restrict_term hΦ.continuous p))
    (fun _ hs ↦ Interaction.isHermitian_hamiltonian fun k ↦
      LocalInteraction.isHermitian_restrict_term (hΦ.hermitian _ hs k))
  exact ⟨Y, hY, hY'⟩

theorem IsRegionalFlow.unitary (hY : IsRegionalFlow Φ D Y) (hΦ : IsChargeDrive Φ q U)
    (ht : t ∈ Icc (0 : ℝ) 1) : Y t ∈ unitaryGroup (Config X) ℂ :=
  MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
    (G := fun s ↦ ((Φ s).restrict fun k ↦ T k ⊆ D).hamiltonian)
    (fun _ hs ↦ Interaction.isHermitian_hamiltonian fun k ↦
      LocalInteraction.isHermitian_restrict_term (hΦ.hermitian _ hs k))
    hY.zero hY.deriv ht

theorem IsRegionalFlow.mem (hY : IsRegionalFlow Φ D Y) (hΦ : IsChargeDrive Φ q U)
    (ht : t ∈ Icc (0 : ℝ) 1) : Y t ∈ supportedOperators X D := by
  let p (k : ι) := T k ⊆ D
  exact MatrixEvolution.mem_of_hasDerivWithinAt_Icc (supportedOperators X D).toSubalgebra
    (G := fun s ↦ ((Φ s).restrict p).hamiltonian)
    (LocalInteraction.continuousOn_hamiltonian (Φ := fun s ↦ (Φ s).restrict p)
      (Interaction.continuousOn_restrict_term hΦ.continuous p))
    (fun s _ ↦ hamiltonian_restrict_mem_supportedOperators (Φ s) D) hY.zero hY.deriv ht

theorem IsRegionalFlow.deriv_charge (hY : IsRegionalFlow Φ D Y) (hΦ : IsChargeDrive Φ q U)
    (Γ : Finset V) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ (Y s)ᴴ * regionCharge q Γ * Y s)
      ((Y t)ᴴ * regionalCurrent (Φ t) q Γ D * Y t) (Icc 0 1) t := by
  refine (hasDerivWithinAt_propagator_regionCharge
    ((Φ t).restrict fun k ↦ T k ⊆ D)
    (fun k ↦ LocalInteraction.isHermitian_restrict_term (hΦ.hermitian t ht k))
    q Γ (hY.deriv t ht)).congr_deriv ?_
  rw [sum_chargeCurrent, regionalCurrent, sum_chargeCurrent_restrict]

/-- Integrate the combined error. The two boundary regions need
not be disjoint for this comparison. -/
theorem IsChargeDrive.norm_increment_sub_le
    (hΦ : IsChargeDrive Φ q U) (hY : IsRegionalFlow Φ D Y) (hZ : IsRegionalFlow Φ E Z)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(U s)ᴴ * (∑ i, chargeCurrent (Φ s) (regionCharge q) Γ i) * U s -
        (Y s)ᴴ * regionalCurrent (Φ s) q Γ D * Y s -
        (Z s)ᴴ * regionalCurrent (Φ s) q Γ E * Z s‖ ≤ f s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chargeIncrement q Γ (U t) - chargeIncrement q Γ (Y t) - chargeIncrement q Γ (Z t)‖ ≤
      ∫ s in (0 : ℝ)..t, f s := by
  have hint := norm_sub_le_integral_of_hasDerivWithinAt_Icc
    (fun s hs ↦ ((hasDerivWithinAt_propagator_regionCharge (Φ s) (hΦ.hermitian s hs)
      q Γ (hΦ.deriv s hs)).sub (hY.deriv_charge hΦ Γ hs)).sub
        (hZ.deriv_charge hΦ Γ hs)) hf h ht
  refine le_of_eq_of_le (congrArg norm ?_) hint
  simp only [Pi.sub_apply, chargeIncrement, hΦ.zero, hY.zero, hZ.zero, conjTranspose_one,
    one_mul, mul_one]
  abel

end ManyBody
