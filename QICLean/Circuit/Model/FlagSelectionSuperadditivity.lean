/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.DistillationNonadditivity
public import QICLean.Channel.Entanglement.FiniteCopyDistillability
public import QICLean.Channel.Entanglement.Separable
public import QICLean.Circuit.Model.Distillation
import QICLean.Circuit.Model.FlagSelectionDistillation
import QICLean.Channel.Entanglement.TwoQubitDistillability
import QICLean.Circuit.Model.DistillationNonadditivity
import QICLean.Circuit.Model.DistillationRateEquivalence

/-!
# Superadditivity and nonconvexity from the flag-01 rate transfer

The rate transfer of `QICLean.Circuit.Model.FlagSelectionDistillation` discharges the
achievable-rate hypothesis of
`QuantumCircuit.sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable`.

## Main results

* `QuantumCircuit.isAchievableDistillationRate_flaggedHalf_omegaProj_two` —
  concrete unconditional instance showing `flaggedHalf (omegaProj 2) (omegaProj 2)`
  achieves rate `1 / 8` under `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.exists_ppt_flagSelection_superadditive_and_nonconvex_of_npt_undistillable`
  — discharges the achievable-rate hypothesis of
  `QuantumCircuit.sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable`
  and derives strict nonconvexity on `flagLeft`, `flagRight`, and `flaggedHalf`
  across all protocol classes `IsBipartiteFiniteRoundLOCC ≤ P ≤ IsSeparableTPChannelClosure`.
-/

@[expose] public section

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

/-- Concrete unconditional flag-01 instance: `flaggedHalf (omegaProj 2) (omegaProj 2)` achieves
rate `1 / 8` under `IsBipartiteFiniteRoundLOCC` via the two-copy flag-01 extraction circuit. -/
theorem isAchievableDistillationRate_flaggedHalf_omegaProj_two :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      (flaggedHalf (Matrix.omegaProj 2) (Matrix.omegaProj 2)) (1 / 8 : ℝ≥0) := by
  have h15 : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      (bipartiteTensor (Matrix.omegaProj 2) (Matrix.omegaProj 2)) (3 / 2 : ℝ≥0) :=
    isAchievableDistillationRate_bipartiteTensor_omegaProj_two (by norm_num)
  exact isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor
    (Matrix.trace_omegaProj (d := 2) (by decide))
    (Matrix.trace_omegaProj (d := 2) (by decide))
    (by norm_num) h15

/-- **Discharging `sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable` and
`flaggedHalf` nonconvexity via the two-copy flag-01 LOCC protocol.**
Given any NPT finite-copy undistillable density matrix `ρ` and any `N > 0`, there exist a PPT
entangled partner `σ` and a strictly positive rate `r > 0` achievable on
`bipartiteTensor (bipartiteCopies N ρ) σ` under `IsBipartiteFiniteRoundLOCC` (hence under every
`P ≥ IsBipartiteFiniteRoundLOCC`). Feeding this rate into
`sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable` yields strict superadditivity,
while the flag-01 extraction rate-transfer theorem yields `r / 16 > 0` achievable on
`flaggedHalf (bipartiteCopies N ρ) σ` even though `flagLeft (bipartiteCopies N ρ)` and
`flagRight σ` both have zero distillable entanglement across all `LOCC_ℕ ≤ P ≤ cl(SEP)`. -/
theorem exists_ppt_flagSelection_superadditive_and_nonconvex_of_npt_undistillable
    {dA dB N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hnppt : ¬ Matrix.IsPPT ρ) (hundist : IsFiniteCopyUndistillable ρ) :
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) (r : ℝ≥0),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧ 0 < r ∧
      IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
        (bipartiteTensor (bipartiteCopies N ρ) σ) r ∧
      IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
        (flaggedHalf (bipartiteCopies N ρ) σ) (r / 16) ∧
      ∀ {P : BipartiteProtocolClass},
        ClassLe IsBipartiteFiniteRoundLOCC P →
        ClassLe P IsSeparableTPChannelClosure →
        distillableEntanglement P (bipartiteCopies N ρ) + distillableEntanglement P σ <
          distillableEntanglement P (bipartiteTensor (bipartiteCopies N ρ) σ) ∧
        distillableEntanglement P
          (flagLeft (C := Fin dC) (D := Fin dD) (bipartiteCopies N ρ)) = 0 ∧
        distillableEntanglement P
          (flagRight (A := Fin N → Fin dA) (B := Fin N → Fin dB) σ) = 0 ∧
        0 < distillableEntanglement P (flaggedHalf (bipartiteCopies N ρ) σ) := by
  obtain ⟨dC, dD, σ, hσpsd, hσtr, hσppt, hσent, hAll⟩ :=
    exists_ppt_entangled_distillableEntanglement_superadditive_of_npt_undistillable
      hN hρ hρtr hnppt hundist
  have hLOCC_pos :
      0 < distillableEntanglement IsBipartiteFiniteRoundLOCC
        (bipartiteTensor (bipartiteCopies N ρ) σ) :=
    (hAll (fun h ↦ h) (fun h ↦ classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
      (classLe_isBipartiteFiniteRoundLOCC_isBipartiteLOCCClosure h))).2.2.1
  obtain ⟨r, hrpos, hr_ach⟩ := distillableEntanglement_pos_iff.mp hLOCC_pos
  have hρN_psd : (bipartiteCopies N ρ).PosSemidef := bipartiteCopies_posSemidef N hρ
  have hρN_tr : (bipartiteCopies N ρ).trace = 1 := trace_bipartiteCopies_eq_one N hρtr
  have hflag_ach :
      IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
        (flaggedHalf (bipartiteCopies N ρ) σ) (r / 16) := by
    refine isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor
      hρN_tr hσtr ?_ hr_ach
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    push_cast; linarith
  refine ⟨dC, dD, σ, r, hσpsd, hσtr, hσppt, hσent, hrpos, hr_ach, hflag_ach, fun {P} hlo hhi ↦ ?_⟩
  have h0_ρN : distillableEntanglement P (bipartiteCopies N ρ) = 0 := (hAll hlo hhi).1
  have h0_σ : distillableEntanglement P σ = 0 := (hAll hlo hhi).2.1
  have hach_P : IsAchievableDistillationRate P (bipartiteTensor (bipartiteCopies N ρ) σ) r := by
    obtain ⟨Λ, hΛP, hΛerr⟩ := hr_ach
    exact ⟨Λ, hΛP.mono fun _ h ↦ hlo h, hΛerr⟩
  have hsuper :=
    sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable h0_ρN h0_σ hrpos hach_P
  have h0_left :
      distillableEntanglement P
        (flagLeft (C := Fin dC) (D := Fin dD) (bipartiteCopies N ρ)) = 0 :=
    distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi
      (flagLeft_posSemidef hρN_psd) (by rw [trace_flagLeft, hρN_tr])
      (isFiniteCopyUndistillable_flagLeft hρN_psd
        (isFiniteCopyUndistillable_bipartiteCopies N hρ hundist))
  have h0_right :
      distillableEntanglement P
        (flagRight (A := Fin N → Fin dA) (B := Fin N → Fin dB) σ) = 0 :=
    distillableEntanglement_eq_zero_of_partialTransposeLeft_posSemidef hhi
      (flagRight_posSemidef hσpsd) (by rw [trace_flagRight, hσtr])
      (partialTransposeLeft_flagRight_posSemidef hσppt)
  have hflag_pos : 0 < distillableEntanglement P (flaggedHalf (bipartiteCopies N ρ) σ) := by
    have hr16 : (0 : ℝ≥0) < r / 16 := div_pos hrpos (by norm_num)
    have hach_flag_P :
        IsAchievableDistillationRate P (flaggedHalf (bipartiteCopies N ρ) σ) (r / 16) := by
      obtain ⟨Λ, hΛP, hΛerr⟩ := hflag_ach
      exact ⟨Λ, hΛP.mono fun _ h ↦ hlo h, hΛerr⟩
    exact distillableEntanglement_pos_iff.mpr ⟨r / 16, hr16, hach_flag_P⟩
  exact ⟨hsuper, h0_left, h0_right, hflag_pos⟩

end QuantumCircuit
