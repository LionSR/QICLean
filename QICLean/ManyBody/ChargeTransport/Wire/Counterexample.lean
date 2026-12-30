/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Endpoint
public import QICLean.ManyBody.ChargeTransport.Wire.Scaling
import Mathlib.Data.Nat.Log

/-!
# Exponential volume tails do not suffice for strip transport

In the notation of Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, the condition in `cor: u connected` permits the
strength incident to a single site to grow too quickly with the
cutoff. Here even individual couplings tend to zero, but the
difference in `prop:Nu if connected to 1` has norm one.

This concerns the averaged extension, not the finite-range
proposition, the index theorem, or a drive with a uniform
Lieb--Robinson bound. See `docs/paper-gaps/bbdf_averaged_tail.tex`.
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.Wire

variable {d L w : ℕ} [NeZero L]

/-- A counterexample with prescribed strip width, far-strip center
and exact decomposition error. `d` counts dimensions beyond the first two.
All time and size estimates use the same exponential profile. -/
def HasLoop (d L : ℕ) [NeZero L] (w : ℕ) (c : ZMod L) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset (Site d L))
      (Φ : ℝ → Interaction (fun _ : Site d L ↦ Bool) T) (U Y Z : ℝ → Operator d L),
    Function.Injective T ∧
    (∀ s i, (Φ s).term i ≠ 0 → ((Φ s).term i).opSupport = T i) ∧
    (∀ s i, ((Φ s).term i).PosSemidef) ∧
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (Φ s).term i)) ∧
    (∀ s i, ‖(Φ s).term i‖ ≤ profile 0) ∧
    (∀ s R x, truncatedStrength (torusGraph (d + 2) L) T (fun i ↦ ‖(Φ s).term i‖) R x ≤
      (2 : ℝ) ^ R * cap 0 * (R + 4 : ℝ)) ∧
    (∀ s R, diameterTail (torusGraph (d + 2) L) T (fun i ↦ ‖(Φ s).term i‖) R ≤
      (L : ℝ) ^ (d + 2) * profile R) ∧
    (1 ≤ d → ∃ a : ι → ℝ, (∀ s i, ‖(Φ s).term i‖ ≤ a i) ∧
      ∀ R, diameterTail (torusGraph (d + 2) L) T a R ≤ (L : ℝ) ^ (d + 2) * profile R) ∧
    IsChargeDrive Φ occupation U ∧
    IsRegionalFlow Φ (torusStrip 0 0 w) Y ∧ IsRegionalFlow Φ (torusStrip 0 c w) Z ∧
    U 1 = 1 ∧ Z 1 = 1 ∧
    ‖chargeIncrement occupation (halfTorus 0) (U 1) -
      chargeIncrement occupation (halfTorus 0) (Y 1) -
      chargeIncrement occupation (halfTorus 0) (Z 1)‖ = ε

/-- **A unit error for every sufficiently wide strip.** This includes
both the `L/8` strips and the narrower `L/12` flow regions. -/
theorem hasLoop (d : ℕ) (hw : 3 ≤ w) (hL : 8 * w ≤ L)
    {c : ZMod L} (hc : (c - ↑(L / 2)).valMinAbs.natAbs ≤ 1) : HasLoop d L w c 1 := by
  let n := (w - 1) / 2
  let r := Nat.log 2 n
  have hn : 0 < n := by unfold n; omega
  have hw₁ : 2 * n + 1 ≤ w := by unfold n; omega
  have hw₂ : w ≤ 2 * n + 2 := by unfold n; omega
  have hL' : 8 * (2 * n + 1) ≤ L := by omega
  have hm : 2 * r ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.log_le_self _ _)
  have hlo : 2 ^ r ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hhi : n ≤ 2 ^ (r + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hword : word n ≠ [] := by
    rw [← List.length_pos_iff, length_word]
    omega
  have hs : ((word n).length : ℝ) < 16 * n := by
    rw [length_word]
    exact_mod_cast (show 4 * n + 4 < 16 * n by omega)
  obtain ⟨β, hβ⟩ := (exists_word_schedule_iff (Operator d L) hword).mpr hs
  obtain ⟨U, Y, Z, hU, hY, hZ, hfull, hfar, -, herr⟩ := endpoints hβ hw₁ hw₂ hL hc hm
  refine ⟨Label n (2 * r), inferInstance, sites d L, drive d L (2 * r) β, U, Y, Z,
    sites_injective d hL' hm, drive_support hL', drive_pos hβ, drive_smooth hβ,
    fun s i ↦ (norm_term_le_cap hβ hhi s i).trans (cap_le_profile (by omega)),
    truncated_drive_le hβ hL' hlo hhi, tail_drive_le hβ hL' hlo hhi,
    fun hd ↦ ⟨fun _ ↦ cap r, norm_term_le_cap hβ hhi, tail_cap_le hd hL' hlo⟩,
    hU, hY, hZ, hfull, hfar, herr⟩

/-- The flow regions centered at `0` and `L/2-1` of arXiv:1810.07351. -/
theorem paper_strips (d : ℕ) (hL : 36 ≤ L) :
    HasLoop d L (L / 12) (((L / 2 : ℕ) : ZMod L) - 1) 1 := by
  apply hasLoop d (by omega) (by omega)
  rw [sub_right_comm, sub_self, zero_sub, ZMod.natAbs_valMinAbs_neg]
  have h : (1 : ZMod L).valMinAbs = 1 := by
    simpa using ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
  rw [h]
  decide

/-- The same obstruction with both strips centered at the conventions
of the torus index theorem. -/
theorem index_strips (d : ℕ) (hL : 24 ≤ L) :
    HasLoop d L (L / 8) ((L / 2 : ℕ) : ZMod L) 1 :=
  hasLoop d (by omega) (by omega) (by simp)

/-- **No vanishing uniform estimate**, even on the subsequence of
even sizes with integral `L/12`. -/
theorem no_vanishing_bound (d : ℕ) {f : ℕ → ℝ}
    (h : Filter.Tendsto f Filter.atTop (nhds 0)) (N : ℕ) :
    ∃ (L : ℕ) (_ : NeZero L), N ≤ L ∧ Even L ∧ 12 ∣ L ∧
      ∃ ε, HasLoop d L (L / 12) (((L / 2 : ℕ) : ZMod L) - 1) ε ∧ f L < ε := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  let k := M + N + 3
  have hk : 36 ≤ 12 * k := by unfold k; omega
  let : NeZero (12 * k) := ⟨by omega⟩
  exact ⟨12 * k, inferInstance, by unfold k; omega, ⟨6 * k, by omega⟩, dvd_mul_right _ _,
    1, paper_strips d hk, hM _ (by unfold k; omega)⟩

end ManyBody.Wire
