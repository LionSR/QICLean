/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# The one-particle mode on the finite regular rooted tree

Vertices are finite words, and deleting the last letter gives the parent. The kernel of
the weighted incidence map consists exactly of scalar multiples of the mode whose value
at depth `d` is `a ^ d`.

The mathematical construction is the one-particle mode in
`docs/paper-gaps/hastings05_tree_basis_counterexample.tex`, Section 2. This file treats
the scalar recurrence and level sum, not the incidence spectral gap or the hard-core
Hamiltonian.
-/

@[expose] public section

open scoped BigOperators

namespace ManyBody.HardCore.RootedTree

/-- The complete rooted `b`-ary tree of depth at most `L`, as words with their length. -/
abbrev Site (b L : ℕ) :=
  Σ d : Fin (L + 1), Fin d.val → Fin b

/-- The nonroot vertices, indexed by their parent's depth and their own word. -/
abbrev Edge (b L : ℕ) :=
  Σ d : Fin L, Fin (d.val + 1) → Fin b

variable {b L : ℕ}

/-- The empty word is the root. -/
def root : Site b L :=
  ⟨0, Fin.elim0⟩

/-- The child endpoint of an edge is the word at the next depth. -/
def child (e : Edge b L) : Site b L :=
  ⟨e.1.succ, e.2⟩

/-- The parent endpoint is the prefix obtained by removing the last letter. -/
def parent (e : Edge b L) : Site b L :=
  ⟨e.1.castSucc, Fin.init e.2⟩

/-- Every level has one site for each word of its length. -/
theorem sum_depth {R : Type*} [AddCommMonoid R] (g : Fin (L + 1) → R) :
    (∑ v : Site b L, g v.1) = ∑ d : Fin (L + 1), b ^ d.val • g d := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  simp

variable {R : Type*} [CommRing R]

/-- The unnormalized one-particle mode. -/
def mode (a : R) (v : Site b L) : R :=
  a ^ v.1.val

/-- The difference of the child value and the scaled parent value on each edge. -/
def incidence (a : R) (f : Site b L → R) (e : Edge b L) : R :=
  f (child e) - a * f (parent e)

/-- The depth profile is `1` at the root. -/
@[simp] theorem mode_root (a : R) : mode a (root : Site b L) = 1 := by
  simp [mode, root]

/-- The depth profile solves the parent-to-child recurrence. -/
theorem mode_child (a : R) (e : Edge b L) : mode a (child e) = a * mode a (parent e) := by
  simp [mode, child, parent, pow_succ']

/-- A function satisfying the weighted edge recurrence is determined by its root value. -/
theorem eq_mode_mul_of_incidence_eq_zero (a : R) (f : Site b L → R)
    (h : ∀ e, incidence a f e = 0) (v : Site b L) : f v = mode a v * f root := by
  rcases v with ⟨d, w⟩
  have aux : ∀ (n : ℕ) (hn : n < L + 1) (w : Fin n → Fin b),
      f ⟨⟨n, hn⟩, w⟩ = a ^ n * f root := by
    intro n
    induction n with
    | zero =>
        intro hn w
        have hw : w = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst w
        simp [root]
    | succ n ih =>
        intro hn w
        let e : Edge b L := ⟨⟨n, by omega⟩, w⟩
        have he := sub_eq_zero.mp (h e)
        change f ⟨⟨n + 1, hn⟩, w⟩ = a * f (parent e) at he
        have hp : f (parent e) = a ^ n * f root :=
          ih (by omega) (Fin.init w)
        rw [he, hp, pow_succ']
        ring
  exact aux d.val d.isLt w

/-- The kernel of the difference map consists precisely of multiples of the depth profile. -/
theorem incidence_eq_zero_iff (a : R) (f : Site b L → R) :
    (∀ e, incidence a f e = 0) ↔ ∃ c : R, ∀ v, f v = mode a v * c := by
  constructor
  · intro h
    exact ⟨f root, eq_mode_mul_of_incidence_eq_zero a f h⟩
  · rintro ⟨c, hc⟩ e
    rw [incidence, hc (child e), hc (parent e), mode_child]
    ring

/-- The matrix of the weighted difference map in the vertex and edge bases. -/
def incidenceMatrix (a : R) : Matrix (Edge b L) (Site b L) R := by
  classical
  exact fun e v ↦ (if v = child e then 1 else 0) - (if v = parent e then a else 0)

/-- The matrix acts by the scalar parent-to-child recurrence. -/
theorem incidenceMatrix_mulVec (a : R) (f : Site b L → R) :
    (incidenceMatrix a).mulVec f = incidence a f := by
  classical
  funext e
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix, incidence, sub_mul,
    Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A vertex vector lies in the incidence kernel exactly when it is a depth profile. -/
theorem incidenceMatrix_mulVec_eq_zero_iff (a : R) (f : Site b L → R) :
    (incidenceMatrix a).mulVec f = 0 ↔ ∃ c : R, ∀ v, f v = mode a v * c := by
  rw [incidenceMatrix_mulVec]
  rw [funext_iff]
  exact incidence_eq_zero_iff a f

/-- The squared profile has geometric total weight, by taking the sum level by level. -/
theorem sum_mode_sq (a : ℝ) :
    (∑ v : Site b L, mode a v ^ 2) = ∑ d : Fin (L + 1), ((b : ℝ) * a ^ 2) ^ d.val := by
  change (∑ v : Site b L, (a ^ v.1.val) ^ 2) = _
  rw [sum_depth (b := b) (fun d : Fin (L + 1) ↦ (a ^ d.val) ^ 2)]
  apply Finset.sum_congr rfl
  intro d _
  rw [nsmul_eq_mul, Nat.cast_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [mul_comm d.val 2]

/-- The total squared weight is at least the contribution from the root. -/
theorem one_le_sum_mode_sq (a : ℝ) : 1 ≤ ∑ v : Site b L, mode a v ^ 2 := by
  classical
  calc
    1 = mode a (root : Site b L) ^ 2 := by simp
    _ ≤ ∑ v : Site b L, mode a v ^ 2 :=
      Finset.single_le_sum (fun v _ ↦ sq_nonneg (mode a v)) (Finset.mem_univ root)

/-- Below the geometric-series threshold, the total weight is at most its infinite sum. -/
theorem sum_mode_sq_le (a : ℝ) (ha : (b : ℝ) * a ^ 2 < 1) :
    (∑ v : Site b L, mode a v ^ 2) ≤ (1 - (b : ℝ) * a ^ 2)⁻¹ := by
  rw [sum_mode_sq, Fin.sum_univ_eq_sum_range]
  rw [← one_div, le_div_iff₀ (sub_pos.mpr ha)]
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg b) (sq_nonneg a)) _)

/-- For the parameters of the Hastings example, the total weight is at most `64/63`. -/
theorem hastings_sum_mode_sq_le :
    (∑ v : Site 256 L, mode (1 / 128 : ℝ) v ^ 2) ≤ 64 / 63 := by
  calc
    _ ≤ (1 - (256 : ℝ) * (1 / 128) ^ 2)⁻¹ := sum_mode_sq_le _ (by norm_num)
    _ = _ := by norm_num

/-- The real unit mode for the Hastings branching number and edge weight. -/
noncomputable def hastingsMode (v : Site 256 L) : ℝ :=
  (Real.sqrt (∑ u : Site 256 L, mode (1 / 128 : ℝ) u ^ 2))⁻¹ * mode (1 / 128) v

/-- Normalization does not change the weighted incidence kernel. -/
theorem incidenceMatrix_mulVec_hastingsMode :
    (incidenceMatrix (1 / 128 : ℝ)).mulVec (hastingsMode (L := L)) = 0 := by
  refine (incidenceMatrix_mulVec_eq_zero_iff _ _).mpr
    ⟨(Real.sqrt (∑ v : Site 256 L, mode (1 / 128 : ℝ) v ^ 2))⁻¹, ?_⟩
  intro v
  exact mul_comm _ _

/-- The squared coordinates of the real unit mode sum to one. -/
theorem sum_hastingsMode_sq : (∑ v : Site 256 L, hastingsMode v ^ 2) = 1 := by
  let S := ∑ v : Site 256 L, mode (1 / 128 : ℝ) v ^ 2
  have hS : 0 < S := zero_lt_one.trans_le (one_le_sum_mode_sq _)
  simp only [hastingsMode, mul_pow, ← Finset.mul_sum, inv_pow]
  change (Real.sqrt S ^ 2)⁻¹ * S = 1
  rw [Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']

/-- At least `63/64` of the squared mass of the unit mode lies at the root. -/
theorem hastingsMode_root_sq_ge :
    63 / 64 ≤ hastingsMode (root : Site 256 L) ^ 2 := by
  let S := ∑ v : Site 256 L, mode (1 / 128 : ℝ) v ^ 2
  have hS : 0 < S := zero_lt_one.trans_le (one_le_sum_mode_sq _)
  have hSle : S ≤ 64 / 63 := hastings_sum_mode_sq_le
  simp only [hastingsMode, mode_root, mul_one, inv_pow]
  change 63 / 64 ≤ (Real.sqrt S ^ 2)⁻¹
  rw [Real.sq_sqrt hS.le, ← one_div, le_div_iff₀ hS]
  calc (63 / 64 : ℝ) * S ≤ (63 / 64) * (64 / 63) :=
        mul_le_mul_of_nonneg_left hSle (by norm_num)
    _ = 1 := by norm_num

/-- The remaining squared mass is at most `1/64`. -/
theorem hastingsMode_tail_sq_le :
    (∑ v ∈ (Finset.univ.erase (root : Site 256 L)), hastingsMode v ^ 2) ≤ 1 / 64 := by
  classical
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Site 256 L)))
    (fun v ↦ hastingsMode v ^ 2) (Finset.mem_univ root)
  rw [sum_hastingsMode_sq] at h
  have hroot := hastingsMode_root_sq_ge (L := L)
  linarith

end ManyBody.HardCore.RootedTree
