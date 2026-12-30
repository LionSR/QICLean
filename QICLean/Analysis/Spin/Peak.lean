/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.TiltedGrowth
public import QICLean.Analysis.Spin.CubicGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficients at the peak of the tilted packet

At the maximizing site the growth estimate is sharp up to the
logarithm of the volume. Evaluating this same coefficient with a
second tilt localizes the maximizer.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Vec" => Fin (n + 1) → ℝ

variable {s t T : ℝ}

/-- A maximizer of the tilted absolute amplitude. -/
noncomputable def peak (n : ℕ) (s T : ℝ) : Fin (n + 1) :=
  (exists_max_image univ (fun j : Fin (n + 1) ↦ |edgeAmplitude T j| * exp (s * j.val))
    univ_nonempty).choose

theorem le_peak (s T : ℝ) (j : Site) :
    |edgeAmplitude T j| * exp (s * j.val) ≤
      |edgeAmplitude T (peak n s T)| * exp (s * (peak n s T).val) :=
  (exists_max_image univ (fun j : Site ↦ |edgeAmplitude T j| * exp (s * j.val))
    univ_nonempty).choose_spec.2 j (mem_univ _)

/-- Loss in the exponent due to the finite chain. -/
noncomputable def volumeLog (n : ℕ) : ℝ := log (4 * (n + 1 : ℝ))

theorem peak_lower (hs : 0 ≤ s) (hT : 1 ≤ T) (hn : horizon s * T ≤ n) :
    exp (excess s * T - s * ((peak n s T).val - 2 * T) - volumeLog n) ≤
      |edgeAmplitude T (peak n s T)| := by
  obtain ⟨j, hj⟩ := exists_tilted_edgeAmplitude hs hT hn
  rw [← mul_le_mul_iff_left₀ (exp_pos (s * (peak n s T).val))]
  refine le_trans ?_ (le_peak s T j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (exp_pos _).le)
  rw [← exp_add, ← exp_add, volumeLog, excess]
  apply le_of_eq
  congr 1
  ring

theorem edgeAmplitude_upper (hs : 0 ≤ s) (hT : 0 ≤ T) (j : Site) :
    |edgeAmplitude T j| ≤ exp (excess s * T - s * (j.val - 2 * T)) := by
  refine (abs_edgeAmplitude_le hs T j).trans_eq ?_
  rw [abs_of_nonneg hT, excess]
  congr 1
  ring

/-- Two tilted bounds give a secant inequality for the same site,
including the finite-volume correction. -/
theorem peak_secant (hs : 0 ≤ s) (hT : 1 ≤ T) (hn : horizon s * T ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (r - s) * ((peak n s T).val - 2 * T) ≤ (excess r - excess s) * T + volumeLog n := by
  have he := exp_le_exp.mp ((peak_lower hs hT hn).trans
    (edgeAmplitude_upper hr (zero_le_one.trans hT) _))
  linarith

end SpinRotation
