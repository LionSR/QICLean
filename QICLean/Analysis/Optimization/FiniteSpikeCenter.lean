/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Absolute-sum centers of finite coordinate spikes

A family of vectors has a common value on every coordinate except one,
where it has a fixed increment. At prescribed center mass, a constant
center minimizes the maximum absolute-sum distance. The averaging
argument allows signed vertices and signed centers.
-/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section

namespace FiniteSpike

variable {d : ℕ}

/-- The vertex with baseline `b` and increment `s` at coordinate `i`. -/
def vertex (b s : ℝ) (i j : Fin d) : ℝ :=
  if j = i then b + s else b

/-- The absolute-sum radius at the constant center of prescribed mass. -/
def radius (d : ℕ) (b s t : ℝ) : ℝ :=
  |b + s - t / d| + ((d : ℝ) - 1) * |b - t / d|

private theorem sum_const_except [NeZero d] (i : Fin d) (x y : ℝ) :
    (∑ j, if j = i then x else y) = x + ((d : ℝ) - 1) * y := by
  rw [← sum_erase_add univ (fun j => if j = i then x else y) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, if j = i then x else y) =
      ∑ _j ∈ univ.erase i, y :=
    sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [h, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))),
    Nat.cast_one, add_comm]
  simp

/-- Every coordinate spike has the same total mass. -/
theorem sum_vertex [NeZero d] (b s : ℝ) (i : Fin d) :
    (∑ j, vertex b s i j) = (d : ℝ) * b + s := by
  simp only [vertex]
  rw [sum_const_except]
  ring

/-- Each spike is at the same distance from the constant center. -/
theorem sum_abs_vertex_sub_uniform [NeZero d] (b s t : ℝ) (i : Fin d) :
    (∑ j, |vertex b s i j - t / (d : ℝ)|) = radius d b s t := by
  simp only [vertex, apply_ite (fun x : ℝ => |x - t / (d : ℝ)|)]
  exact sum_const_except i _ _

private theorem abs_center_mean_le_sum [NeZero d] (p : Fin d → ℝ) (x t : ℝ)
    (ht : ∑ j, p j = t) :
    (d : ℝ) * |x - t / (d : ℝ)| ≤ ∑ j, |x - p j| := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  calc
    _ = |(d : ℝ) * (x - t / (d : ℝ))| := by rw [abs_mul, abs_of_nonneg hd.le]
    _ = |∑ j, (x - p j)| := by
      rw [sum_sub_distrib, ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      field_simp [hd.ne']
    _ ≤ _ := abs_sum_le_sum_abs _ _

/-- No vector of the prescribed mass can beat the radius of the
constant center. No nonnegativity constraints are needed. -/
theorem radius_le_of_bounds [NeZero d] (b s t : ℝ) {p : Fin d → ℝ}
    (ht : ∑ j, p j = t) {C : ℝ} (hC : ∀ i, ∑ j, |vertex b s i j - p j| ≤ C) :
    radius d b s t ≤ C := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
  have hs := sum_le_sum (s := (univ : Finset (Fin d))) fun i _ => hC i
  rw [sum_comm] at hs
  have hrow (j : Fin d) :
      (∑ i, |vertex b s i j - p j|) =
        |b + s - p j| + ((d : ℝ) - 1) * |b - p j| := by
    simp only [vertex, apply_ite (fun x : ℝ => |x - p j|)]
    simp_rw [eq_comm (a := j)]
    exact sum_const_except j _ _
  simp_rw [hrow] at hs
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hh := abs_center_mean_le_sum p (b + s) t ht
  have hb := mul_le_mul_of_nonneg_left (abs_center_mean_le_sum p b t ht) (sub_nonneg.mpr hd1)
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    (d : ℝ) * radius d b s t =
        d * |b + s - t / (d : ℝ)| + (d - 1) * (d * |b - t / (d : ℝ)|) := by
      unfold radius
      ring
    _ ≤ (d : ℝ) * C := (add_le_add hh hb).trans hs

/-- The exact minimax absolute-sum radius for a prescribed mass. -/
theorem isLeast_radius [NeZero d] (b s t : ℝ) :
    IsLeast {C : ℝ | ∃ p : Fin d → ℝ, (∑ j, p j = t) ∧
      ∀ i, ∑ j, |vertex b s i j - p j| ≤ C} (radius d b s t) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  constructor
  · refine ⟨fun _ => t / (d : ℝ), ?_, fun i => (sum_abs_vertex_sub_uniform b s t i).le⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd]
  · rintro C ⟨p, ht, hC⟩
    exact radius_le_of_bounds b s t ht hC

/-- In dimension at least two, every mass has radius at least the
absolute increment. At mass `d * b`, this lower bound is attained. -/
theorem abs_increment_le_radius (hd : 2 ≤ d) (b s t : ℝ) :
    |s| ≤ radius d b s t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc
    |s| = |(b + s - t / (d : ℝ)) - (b - t / (d : ℝ))| := by congr 1; ring
    _ ≤ |b + s - t / (d : ℝ)| + |b - t / (d : ℝ)| := abs_sub _ _
    _ ≤ radius d b s t := by
      unfold radius
      gcongr
      nlinarith [abs_nonneg (b - t / (d : ℝ))]

/-- The center at the baseline has radius equal to the absolute increment. -/
theorem radius_baseline [NeZero d] (b s : ℝ) :
    radius d b s ((d : ℝ) * b) = |s| := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h : (d : ℝ) * b / d = b := by field_simp
  rw [radius, h, add_sub_cancel_left, sub_self, abs_zero, mul_zero, add_zero]

end FiniteSpike
