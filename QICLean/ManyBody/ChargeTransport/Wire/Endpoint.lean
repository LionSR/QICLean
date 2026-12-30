/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Drive

/-!
# A closed charge-conserving drive with a nonzero strip error

The full endpoint is exactly the identity. Its far restriction is
stationary and its near restriction exchanges the two spins straddling
the cut, producing a unit error.
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.Wire

variable {d L n m w : ℕ} [NeZero L]
variable {β : ℝ → Edge n → ℝ} {M : ℝ}

private theorem evolve (hβ : IsWordSchedule (Operator d L) (word n) β M)
    (A : Edge n → Operator d L) (p : Edge n → Equiv.Perm (Site d L))
    (h : ∀ e, exp (Complex.I • A e) = sitePermOp (α := Bool) (p e)) :
    ∃ U : ℝ → Operator d L, U 0 = 1 ∧
      (∀ s, HasDerivAt U (Complex.I • ((∑ e, β s e • A e) * U s)) s) ∧
      U 1 = sitePermOp ((word n).map p).prod := by
  obtain ⟨U, hU, hU', h₁⟩ := hβ.realizes fun i ↦ Complex.I • A i
  refine ⟨U, hU, fun s ↦ (hU' s).congr_deriv ?_, h₁.trans ?_⟩
  · simp only [← smul_mul_assoc, smul_sum, smul_comm Complex.I]
  · rw [← list_prod_map_sitePermOp, List.map_map]
    simp only [h, Function.comp_def]

/-- **Exact failure of the strip decomposition.** The drive conserves
charge locally, is smooth, and returns to the identity at unit time. -/
theorem endpoints (hβ : IsWordSchedule (Operator d L) (word n) β M)
    (hw : 2 * n + 1 ≤ w) (hw' : w ≤ 2 * n + 2) (hL : 8 * w ≤ L)
    {c : ZMod L} (hc : (c - ↑(L / 2)).valMinAbs.natAbs ≤ 1) (hm : m ≤ 2 * n) :
    ∃ U Y Z : ℝ → Operator d L, IsChargeDrive (drive d L m β) occupation U ∧
      IsRegionalFlow (drive d L m β) (torusStrip 0 0 w) Y ∧
      IsRegionalFlow (drive d L m β) (torusStrip 0 c w) Z ∧
      U 1 = 1 ∧ Z 1 = 1 ∧
      Y 1 = sitePermOp (Equiv.swap (axis d L n 0) (axis d L n 1)) ∧
      ‖chargeIncrement occupation (halfTorus 0) (U 1) -
        chargeIncrement occupation (halfTorus 0) (Y 1) -
        chargeIncrement occupation (halfTorus 0) (Z 1)‖ = 1 := by
  have hl : 8 * (2 * n + 1) ≤ L := by omega
  let a := axis d L n
  obtain ⟨U, hU, hU', h₁⟩ := evolve hβ (avg d L m) (gate a) (exp_avg d hl hm)
  obtain ⟨Y, hY, hY', h₂⟩ := evolve hβ (fun e ↦ if kept e then avg d L m e else 0)
    (fun e ↦ if kept e then gate a e else 1) (fun e ↦ by
      by_cases h : kept e <;> simp [h, exp_avg d hl hm, a, sitePermOp_one])
  rw [prod_gate a (axis_ne d hl), sitePermOp_one] at h₁
  rw [prod_kept a (axis_ne d hl)] at h₂
  refine ⟨U, Y, fun _ ↦ 1, ⟨onSite, fun s _ i ↦ (drive_pos hβ s i).isHermitian,
      fun i ↦ (drive_smooth hβ i).continuous.continuousOn,
      fun s _ i ↦ drive_conserves d L β s i, hU, fun s _ ↦ ?_⟩,
    ⟨hY, fun s _ ↦ ?_⟩, ⟨rfl, fun s _ ↦ ?_⟩, h₁, rfl, h₂, ?_⟩
  · rw [drive_hamiltonian]
    exact (hU' s).hasDerivWithinAt
  · rw [drive_near d m hw hw' hL]
    exact (hY' s).hasDerivWithinAt
  · rw [drive_far d m hw hL hc, zero_mul, smul_zero]
    exact hasDerivWithinAt_const _ _ _
  · have h : chargeIncrement (occupation (V := Site d L)) (halfTorus 0) 1 = 0 := by
      simp [chargeIncrement]
    simp only [h₁, h₂, h, sub_zero, zero_sub, norm_neg]
    exact norm_increment_swap (axis_zero_mem d hl) (axis_one_notMem d hl)

end ManyBody.Wire
