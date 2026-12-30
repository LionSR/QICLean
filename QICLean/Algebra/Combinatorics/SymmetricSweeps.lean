/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Fusing repeated symmetric sweeps

One sweep through a list and its reversal repeats the last letter. Two
successive sweeps also repeat the first letter where they meet. Merge each
such run into a single power. For any nonempty list, `n` positive sweeps
of `m` letters then use `2n(m - 1) + 1` powers, including when `m = 1`.
The identities hold in any monoid, in particular for layers of a circuit.
-/

@[expose] public section

namespace List

variable {ι M : Type*}

/-- One pass in both directions, with the innermost letter squared. -/
def symmetricPass : List ι → List (ι × ℕ)
  | [] => []
  | [i] => [(i, 2)]
  | i :: j :: l => (i, 1) :: (symmetricPass (j :: l) ++ [(i, 1)])

/-- Forward and backward passes with adjacent endpoint powers combined.
A pair `(i,k)` instructs the user to apply the `k`-th power of factor `i`. -/
def symmetricSweeps : List ι → ℕ → List (ι × ℕ)
  | _, 0 => []
  | [], _ + 1 => []
  | [i], n + 1 => [(i, 2 * (n + 1))]
  | i :: j :: l, n + 1 =>
    let inner := symmetricPass (j :: l)
    (i, 1) :: ((replicate n (inner ++ [(i, 2)])).flatten ++ inner ++ [(i, 1)])

private theorem cost_symmetricPass (F : ι → ℕ) (l : List ι) :
    ((symmetricPass l).map fun p ↦ F p.1).sum + (l.map F).getLastD 0 =
      2 * (l.map F).sum := by
  induction l with
  | nil => simp [symmetricPass]
  | cons i l ih =>
    cases l with
    | nil => simp [symmetricPass, two_mul]
    | cons j l =>
      simp only [symmetricPass, map_cons, getLastD_cons, map_append, sum_cons, sum_append,
        map_nil, sum_nil] at *
      omega

/-- **Exact cost of a fused schedule.** In comparison with `2n` full passes
the last letter is saved `n` times and the first letter `n-1` times. -/
theorem sum_map_symmetricSweeps (l : List ι) (n : ℕ) (F : ι → ℕ) :
    ((l.symmetricSweeps n).map fun p ↦ F p.1).sum +
      n * (l.map F).getLastD 0 + (n - 1) * (l.map F).headD 0 = 2 * n * (l.map F).sum := by
  cases n with
  | zero => simp [symmetricSweeps]
  | succ n =>
    cases l with
    | nil => simp [symmetricSweeps]
    | cons i l =>
      cases l with
      | nil => simp [symmetricSweeps]; ring
      | cons j l =>
        have h := cost_symmetricPass F (j :: l)
        simp only [symmetricSweeps, map_cons, sum_cons, map_append, sum_append, map_nil, sum_nil,
          getLastD_cons, headD_cons, Nat.add_sub_cancel, map_flatten, map_replicate,
          sum_flatten, sum_replicate, Nat.nsmul_eq_mul] at *
        have h' := congrArg (fun a ↦ (n + 1) * a) h
        ring_nf at h' ⊢
        omega

/-- A nonempty list of `m` letters needs just `2n(m - 1) + 1` layers. -/
theorem length_symmetricSweeps {l : List ι} (hl : l ≠ []) {n : ℕ} (hn : 0 < n) :
    (l.symmetricSweeps n).length = 2 * n * (l.length - 1) + 1 := by
  have h := sum_map_symmetricSweeps l n (fun _ ↦ 1)
  have hlast : (l.map fun _ ↦ 1).getLastD 0 = 1 := by
    rw [getLastD_eq_getLast?, getLast?_map, getLast?_eq_some_getLast hl]
    rfl
  have hfirst : (l.map fun _ ↦ 1).headD 0 = 1 := by cases l <;> simp_all
  rw [hlast, hfirst] at h
  simp only [map_const', sum_replicate, Nat.nsmul_eq_mul, mul_one] at h
  have hpos : 0 < l.length := length_pos_iff.mpr hl
  have hnl : 2 * n ≤ 2 * n * l.length := Nat.le_mul_of_pos_right _ hpos
  rw [Nat.mul_sub, mul_one]
  omega

section Product

variable [Monoid M] (U : ι → M)

private theorem prod_symmetricPass (l : List ι) :
    ((symmetricPass l).map fun p ↦ U p.1 ^ p.2).reverse.prod =
      (l.map U).prod * (l.map U).reverse.prod := by
  induction l with
  | nil => simp [symmetricPass]
  | cons i l ih =>
    cases l with
    | nil => simp [symmetricPass, sq]
    | cons j l =>
      simp only [symmetricPass, map_cons, map_append, map_nil, reverse_cons, reverse_append,
        reverse_nil, nil_append, prod_append, prod_cons, prod_nil, mul_one, pow_one, mul_assoc] at *
      rw [ih]; simp only [mul_assoc]

private theorem sandwich_pow (a b : M) (n : ℕ) :
    (a * b * a) ^ (n + 1) = a * b * (a ^ 2 * b) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ _ (n + 1), ih, pow_succ _ n, sq]; simp only [mul_assoc]

/-- **Fused symmetric product.** The head of the list acts first. The fusion
identity requires no commutativity between distinct factors. -/
theorem reverse_prod_map_symmetricSweeps (l : List ι) (n : ℕ) :
    ((l.symmetricSweeps n).map fun p ↦ U p.1 ^ p.2).reverse.prod =
      ((l.map U).prod * (l.map U).reverse.prod) ^ n := by
  cases n with
  | zero => simp [symmetricSweeps]
  | succ n =>
    cases l with
    | nil => simp [symmetricSweeps]
    | cons i l =>
      cases l with
      | nil => simp [symmetricSweeps, pow_mul, sq]
      | cons j l =>
        rw [symmetricSweeps]
        dsimp only
        simp only [map_cons, map_append, map_nil, map_flatten, map_replicate, reverse_cons,
          reverse_append, reverse_flatten, reverse_replicate, reverse_nil, nil_append, prod_flatten,
          prod_replicate, prod_append, prod_cons, prod_nil, mul_one, pow_one]
        rw [prod_symmetricPass U (j :: l)]
        simpa only [map_cons, reverse_cons, prod_append, prod_cons, prod_nil, mul_one, mul_assoc]
          using (sandwich_pow (U i) (((j :: l).map U).prod * ((j :: l).map U).reverse.prod) n).symm

end Product

end List
