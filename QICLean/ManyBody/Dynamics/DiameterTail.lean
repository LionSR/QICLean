/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.SupportDiameter

/-!
# Short and long parts of an interaction

A diameter tail is a global sum. A truncated strength, even at
the same cutoff, is a bound through one site. The distinction is
important when interaction strength is concentrated in a small region.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V ι : Type*} [Fintype ι] {G : SimpleGraph V} {T : ι → Finset V}
  {a b : ι → ℝ} {R S : ℕ}

/-- Sum of the weights of terms with diameter at least `R`. -/
noncomputable def diameterTail (G : SimpleGraph V) (T : ι → Finset V)
    (a : ι → ℝ) (R : ℕ) : ℝ := ∑ i with (R : ℕ∞) ≤ supportDiameter G (T i), a i

theorem diameterTail_mono (h : ∀ i, a i ≤ b i) :
    diameterTail G T a R ≤ diameterTail G T b R := sum_le_sum fun i _ ↦ h i

theorem diameterTail_antitone (ha : ∀ i, 0 ≤ a i) :
    Antitone (diameterTail G T a) := by
  intro r s hrs
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ ha i)
  exact fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (Nat.cast_le.mpr hrs).trans (mem_filter.mp hi).2⟩

theorem diameterTail_le_sum (ha : ∀ i, 0 ≤ a i) :
    diameterTail G T a R ≤ ∑ i, a i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ ha i

theorem diameterTail_eq_zero (h : ∀ i, supportDiameter G (T i) < (R : ℕ∞)) :
    diameterTail G T a R = 0 := by
  exact sum_eq_zero fun i hi ↦ ((h i).not_ge (mem_filter.mp hi).2).elim

variable [DecidableEq V]

/-- Local strength below the cutoff, charging once per site
of a term so that it also controls propagation. -/
noncomputable def truncatedStrength (G : SimpleGraph V) (T : ι → Finset V)
    (a : ι → ℝ) (R : ℕ) (x : V) : ℝ :=
  ∑ i with x ∈ T i ∧ supportDiameter G (T i) < (R : ℕ∞), a i * (T i).card

theorem truncatedStrength_mono (h : ∀ i, a i ≤ b i) (x : V) :
    truncatedStrength G T a R x ≤ truncatedStrength G T b R x :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg _)

end ManyBody
