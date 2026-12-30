/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LatticeLocalization
public import QICLean.ManyBody.Dynamics.DecayFunction.Stretched

/-!
# Summability is necessary for uniform single-site localization

There is no monotonicity or convolution assumption. If the radial sum
diverges then a finite star can spend the full site budget arbitrarily
far from its centre. This includes the critical inverse power.
-/

@[expose] public section

open Matrix Real IntegerLattice Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {F : ℕ∞ → ℝ} {b t p : ℝ} {d : ℕ}

theorem latticeCapacity_of_summable (hs : Summable (shellWeight d (fun r ↦ F ↑r)))
    (b : ℝ) (l : ℕ) :
    latticeCapacity d l F b = min (b * F 0) (b * exteriorMass d (fun r ↦ F ↑r) l) := by
  rw [latticeCapacity, ite_eq_left hs]

theorem latticeCapacity_of_not_summable (hs : ¬ Summable (shellWeight d (fun r ↦ F ↑r)))
    (b : ℝ) (l : ℕ) : latticeCapacity d l F b = b * F 0 := by
  rw [latticeCapacity, ite_eq_right hs]

/-- For positive site budget and nonzero time, vanishing of the optimal error
is equivalent to summability of radial shell weights. -/
theorem tendsto_localizationModulus_latticeCapacity_iff (hb : 0 < b * F 0) (ht : t ≠ 0) :
    Tendsto (fun l ↦ localizationModulus t (latticeCapacity d l F b)) atTop (𝓝 0) ↔
      Summable (shellWeight d (fun r ↦ F ↑r)) := by
  constructor
  · intro h
    by_contra hs
    simp_rw [latticeCapacity_of_not_summable hs] at h
    have hpos : 0 < localizationModulus t (b * F 0) := by
      have := abs_pos.mpr ht
      exact sin_pos_of_pos_of_lt_pi (lt_min (by positivity) (by positivity))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self pi_pos))
    exact hpos.ne (tendsto_nhds_unique h tendsto_const_nhds)
  · intro hs
    have h₀ : Tendsto (exteriorMass d (fun r ↦ F ↑r)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sum_nat_add _)
    have h₁ := (tendsto_const_nhds (x := b * F 0)).min (h₀.const_mul b)
    have h₂ := (continuous_sin.tendsto _).comp
      (((h₁.mul_const |t|).const_mul 2).min (tendsto_const_nhds (x := π / 2)))
    simp_rw [latticeCapacity_of_summable hs]
    simpa only [Function.comp_def, localizationModulus, mul_zero, min_eq_right hb.le,
      zero_mul, min_eq_left (half_pos pi_pos).le, sin_zero] using h₂

/-- Failure of uniform localization is already witnessed by individual finite stars.
The required size of the surrounding box is independent of time. -/
theorem Ising.exists_star_of_not_summable (hF : ∀ r, 0 ≤ F r) (hb : 0 ≤ b)
    (hs : ¬ Summable (shellWeight d (fun r ↦ F ↑r))) (l : ℕ) :
    ∃ R, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V),
      (∀ r ≤ R, (graphBall G x r).card = Nat.delannoy d r) →
      ∀ t : ℝ, ∃ J : V → ℝ,
        HasDecayBound G (fun y : ↥((graphBall G x l)ᶜ) ↦ {x, y.val})
          (fun y ↦ ‖(Ising.starInteraction x (graphBall G x l)ᶜ J).term y‖) F b ∧
        ∀ B ∈ supportedOperators (fun _ : V ↦ Bool) (graphBall G x l),
          localizationModulus t (b * F 0) ≤
            ‖heisenbergEvolution (Ising.starInteraction x (graphBall G x l)ᶜ J).hamiltonian t
              (Ising.spinFlip x) - B‖ := by
  obtain ⟨n, hn⟩ := exists_shellCapacity_eq_of_not_summable hF hb hs l
  refine ⟨n + l, fun G x hcard t ↦ Ising.exists_star_error_ge
    (mem_graphBall.mpr (by simp)) hF hb (mul_nonneg hb (hF _)) ?_ t⟩
  exact hn.ge.trans (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (sum_shellWeight_le_exterior hF l n hcard) hb))

/-- At zero exponential rate the kernel is the normalized inverse power. -/
theorem stretchedDecayFunction_zero_eq_inversePower (α p : ℝ) :
    (fun r : ℕ ↦ stretchedDecayFunction 0 α p r) = inversePower p := by
  funext r
  simp [inversePower]

@[simp] theorem stretchedDecayFunction_zero_zero (α p : ℝ) :
    stretchedDecayFunction 0 α p 0 = 1 := by
  simp [stretchedDecayFunction]

/-- At and below the dimension the exact uniform error never decreases with radius. -/
theorem latticeCapacity_inversePower_of_le (hp : p ≤ d + 1) (l : ℕ) (b α : ℝ) :
    latticeCapacity (d + 1) l (stretchedDecayFunction 0 α p) b = b := by
  have hs : ¬ Summable (shellWeight (d + 1) (fun r : ℕ ↦ stretchedDecayFunction 0 α p r)) := by
    rw [stretchedDecayFunction_zero_eq_inversePower, summable_shellWeight_inversePower_iff]
    exact not_lt.mpr hp
  rw [latticeCapacity_of_not_summable hs, stretchedDecayFunction_zero_zero, mul_one]

/-- Exact threshold for convergence of the optimal power-law error. -/
theorem tendsto_lattice_error_inversePower_iff (hb : 0 < b) (ht : t ≠ 0) (p α : ℝ) (d : ℕ) :
    Tendsto (fun l ↦ localizationModulus t
      (latticeCapacity (d + 1) l (stretchedDecayFunction 0 α p) b)) atTop (𝓝 0) ↔
        (d : ℝ) + 1 < p := by
  rw [tendsto_localizationModulus_latticeCapacity_iff (by simpa using hb) ht,
    stretchedDecayFunction_zero_eq_inversePower, summable_shellWeight_inversePower_iff]

end ManyBody
