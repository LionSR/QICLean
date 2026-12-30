/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators

/-!
# Laplace transforms of positive atomic measures with bounded support

Represent a function by a finite sum of real nonnegative weights times
exponentials. Multiplication adds the two time radii. This simple closure
property will control all paths of a two-state transfer matrix at once.
-/

@[expose] public section

open Finset

namespace Telegraph

/-- A positive sum of exponentials with times in `[-T,T]`. -/
def IsLaplaceSum (T : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w t : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, |t i| ≤ T) ∧
    ∀ z, F z = ∑ i, (w i : ℂ) * Complex.exp (z * t i)

namespace IsLaplaceSum

variable {T S w t : ℝ} {F G : ℂ → ℂ}

theorem atom (hw : 0 ≤ w) (ht : |t| ≤ T) :
    IsLaplaceSum T (fun z ↦ (w : ℂ) * Complex.exp (z * t)) :=
  ⟨Unit, inferInstance, fun _ ↦ w, fun _ ↦ t, fun _ ↦ hw, fun _ ↦ ht, by simp⟩

theorem const (hw : 0 ≤ w) (hT : 0 ≤ T) : IsLaplaceSum T (fun _ ↦ (w : ℂ)) := by
  simpa using atom hw (show |(0 : ℝ)| ≤ T by simpa)

theorem mono (hF : IsLaplaceSum T F) (h : T ≤ S) : IsLaplaceSum S F := by
  obtain ⟨ι, hι, a, r, ha, hr, he⟩ := hF
  exact ⟨ι, hι, a, r, ha, fun i ↦ (hr i).trans h, he⟩

theorem add (hF : IsLaplaceSum T F) (hG : IsLaplaceSum T G) :
    IsLaplaceSum T (fun z ↦ F z + G z) := by
  obtain ⟨ι, hι, a, r, ha, hr, he⟩ := hF
  obtain ⟨κ, hκ, b, s, hb, hs, hf⟩ := hG
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim r s, ?_, ?_, ?_⟩
  · rintro (i|j)
    exacts [ha i, hb j]
  · rintro (i|j)
    exacts [hr i, hs j]
  intro z
  dsimp only
  rw [he z, hf z, Fintype.sum_sum_type]
  rfl

theorem mul (hF : IsLaplaceSum T F) (hG : IsLaplaceSum S G) :
    IsLaplaceSum (T + S) (fun z ↦ F z * G z) := by
  obtain ⟨ι, hι, a, r, ha, hr, he⟩ := hF
  obtain ⟨κ, hκ, b, s, hb, hs, hf⟩ := hG
  refine ⟨ι × κ, inferInstance, fun i ↦ a i.1 * b i.2, fun i ↦ r i.1 + s i.2,
    fun i ↦ mul_nonneg (ha _) (hb _),
    fun i ↦ (abs_add_le _ _).trans (add_le_add (hr _) (hs _)), ?_⟩
  intro z
  dsimp only
  rw [he z, hf z, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

end IsLaplaceSum

end Telegraph
