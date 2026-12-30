/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ThreeCycles
public import QICLean.Analysis.Real.TrialCycles

/-!
# Exact low-order constants

Small rational trial pairs settle the ordering of the candidates.
Orders seven and eight illustrate why sharp odd rounding matters.
The mean-length estimate alone overestimates the eleven-site ring
and would select the wrong size in both cases.
-/

@[expose] public section

open Real

namespace ManyBody.Wire

theorem worstExcess_two : worstExcess 2 = 2 / 13 := by
  rw [worstExcess_eq (show CycleBracket 1 1 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 5 / 4) (v := 3 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

theorem worstExcess_three : worstExcess 3 = 4 / 35 := by
  rw [worstExcess_eq (show CycleBracket 2 1 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 5 / 4) (v := 3 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

theorem worstExcess_four : worstExcess 4 = 8 / 97 := by
  rw [worstExcess_eq (show CycleBracket 3 1 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 9 / 7) (v := 10 / 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

/-- At order five the maximizing ring has seven sites.
The width of the certified interval is `10⁻¹²`. -/
theorem worstExcess_five :
    worstExcess 5 = cycleLoss 3 5 ∧
      0.062528350313 ≤ worstExcess 5 ∧ worstExcess 5 ≤ 0.062528350314 := by
  rw [worstExcess_eq (show CycleBracket 4 1 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_middle (u := 12846019871 / 10000000000) (v := 7153980129 / 5000000000)
    (m := 1) (k := 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

theorem worstExcess_six : worstExcess 6 = 1024 / 19721 := by
  rw [worstExcess_eq (show CycleBracket 5 1 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 9 / 7) (v := 10 / 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

theorem worstExcess_seven : worstExcess 7 = 4096 / 94509 := by
  rw [worstExcess_eq (show CycleBracket 6 2 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 361 / 306) (v := 251 / 204) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

theorem worstExcess_eight : worstExcess 8 = 279936 / 7444417 := by
  rw [worstExcess_eq (show CycleBracket 7 2 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 85 / 72) (v := 59 / 48) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

theorem worstExcess_nine : worstExcess 9 = 1679616 / 50431303 := by
  rw [worstExcess_eq (show CycleBracket 8 3 by constructor <;> norm_num [cycleSlope])]
  refine threeCycleValue_eq_of_trial (u := 17 / 15) (v := 52 / 45) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [cycleExcess, trialLoss, max_def, min_def]

/-- The previous mean-length bound strictly overshoots the true
maximum, even after optimizing over all graph sizes. -/
theorem eleven_cycle_strict :
    worstExcess 7 < cycleExcess 5 7 ∧ worstExcess 8 < cycleExcess 5 8 := by
  rw [worstExcess_seven, worstExcess_eight]
  norm_num [cycleExcess]

end ManyBody.Wire
