/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.PulseSequence
public import QICLean.ManyBody.ChargeTransport.Wire.Average
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth exchange drive

Distribute the speed of each edge over its distinct support labels.
Each active term is positive, conserves charge, and has the stated
least support. Restricting to the strip deletes precisely the two
bridge generators at every time.
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.Wire

variable {d L n m w : ℕ} [NeZero L]
variable {β : ℝ → Edge n → ℝ} {M : ℝ}

/-- The driving interaction with `m` mask bits per edge. -/
noncomputable def drive (d L m : ℕ) [NeZero L] (β : ℝ → Edge n → ℝ) (s : ℝ) :
    Interaction (fun _ : Site d L ↦ Bool) (sites (n := n) (m := m) d L) where
  term i := (β s i.1 / (2 : ℝ) ^ m) • basic d L i
  mem i := by
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (tagged_mem _ _ _)

theorem drive_smooth (hβ : IsWordSchedule (Operator d L) (word n) β M) (i : Label n m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (drive d L m β s).term i) :=
  ((hβ.smooth _).div_const _).smul contDiff_const

theorem drive_pos (hβ : IsWordSchedule (Operator d L) (word n) β M) (s : ℝ) (i : Label n m) :
    ((drive d L m β s).term i).PosSemidef :=
  (tagged_pos _ _ _).smul (div_nonneg (hβ.nonneg s _) (by positivity))

theorem drive_conserves (d L : ℕ) [NeZero L] (β : ℝ → Edge n → ℝ)
    (s : ℝ) (i : Label n m) :
    Commute ((drive d L m β s).term i) (regionCharge occupation univ) :=
  (tagged_conserves _ _ _).smul_left _

theorem drive_support (hL : 8 * (2 * n + 1) ≤ L) (s : ℝ) (i : Label n m)
    (h : (drive d L m β s).term i ≠ 0) : ((drive d L m β s).term i).opSupport = sites d L i := by
  have hn : β s i.1 / (2 : ℝ) ^ m ≠ 0 := fun he ↦ h (by simp [drive, he])
  have hpos := edge_pos i.1
  exact opSupport_tagged hn (axis_ne d hL _ _ hpos.1 hpos.2.1) _

theorem norm_drive_le (hβ : IsWordSchedule (Operator d L) (word n) β M) (s : ℝ) (i : Label n m) :
    ‖(drive d L m β s).term i‖ ≤ β s i.1 / (2 : ℝ) ^ m * (π * (4 * (m + 2 : ℝ) + 1)) := by
  have hn := div_nonneg (hβ.nonneg s i.1) (by positivity : 0 ≤ (2 : ℝ) ^ m)
  rw [drive, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (norm_basic_le d L i) hn

theorem sum_norm_drive_le (hβ : IsWordSchedule (Operator d L) (word n) β M) (m : ℕ) (s : ℝ) :
    ∑ i, ‖(drive d L m β s).term i‖ ≤ M * (π * (4 * (m + 2 : ℝ) + 1)) := by
  refine (sum_le_sum fun i _ ↦ norm_drive_le hβ s i).trans ?_
  rw [← sum_mul, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hβ.le s)) (by positivity)
  simp [sum_const, Fintype.card_finset, nsmul_eq_mul, mul_div_cancel₀]

theorem drive_hamiltonian (d L m : ℕ) [NeZero L] (β : ℝ → Edge n → ℝ) (s : ℝ) :
    (drive d L m β s).hamiltonian = ∑ e, β s e • avg d L m e := by
  rw [LocalInteraction.hamiltonian, Fintype.sum_prod_type]
  simp only [drive, avg, div_eq_mul_inv, mul_smul, smul_sum]

theorem drive_near (d m : ℕ) (hw : 2 * n + 1 ≤ w) (hw' : w ≤ 2 * n + 2) (hL : 8 * w ≤ L)
    (β : ℝ → Edge n → ℝ) (s : ℝ) :
    ((drive d L m β s).restrict fun i ↦ sites d L i ⊆ torusStrip 0 0 w).hamiltonian =
      ∑ e, β s e • (if kept e then avg d L m e else 0) := by
  rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.partialHamiltonian, sum_filter,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases he : kept e <;>
    simp [sites_subset_iff d hw hw' hL, he, drive, avg, div_eq_mul_inv, mul_smul, smul_sum]

theorem drive_far (d m : ℕ) (hw : 2 * n + 1 ≤ w) (hL : 8 * w ≤ L)
    {c : ZMod L} (hc : (c - ↑(L / 2)).valMinAbs.natAbs ≤ 1) (β : ℝ → Edge n → ℝ) (s : ℝ) :
    ((drive d L m β s).restrict fun i ↦ sites d L i ⊆ torusStrip 0 c w).hamiltonian = 0 := by
  rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.partialHamiltonian, sum_filter]
  simp [sites_not_subset_far d hw hL hc]

end ManyBody.Wire
