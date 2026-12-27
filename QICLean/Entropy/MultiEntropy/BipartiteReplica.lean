/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.BinaryElimination
public import QICLean.Entropy.MultiEntropy.GraphStateReplica
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Binary replica equations of a bipartite graph state

Sum the signs over the left side of the graph first. For each left vertex and copy this imposes
one binary equation on the right side. An edge joining parties `a,b` contributes the sum of the
two variables at copies shifted by `a` and by `b`. This calculation works in characteristic two,
where a four-cycle does not diagonalize. The copies are numbered in base `n`.

The argument uses the graph-state Gauss sum (see arXiv:2610.27080v1, (5)–(7),
and arXiv:2610.26814v1, §2.3). The bipartite hypothesis lets us sum over one color
class for every positive integral replica index, including even indices.
-/

@[expose] public section

open Finset Matrix

namespace MultiEntropy.Bipartite

open BinaryElimination

variable {l r m : ℕ}

/-- The replica lattice with the last party as reference. -/
abbrev Copy (n m : ℕ) := Fin m → ZMod n

/-- Add one to a base-`n` digit. The reference party has no digit. -/
def shift (n m a t : ℕ) : ℕ :=
  if a < m then
    let u := n ^ a
    let b := t / u % n
    t - b * u + (b + 1) % n * u
  else t

variable {n : ℕ} [NeZero n]

/-- Number a copy by its base-`n` digits. -/
def copyNumber : Copy n m ≃ Fin (n ^ m) :=
  ((Equiv.refl (Fin m)).arrowCongr (ZMod.finEquiv n).symm.toEquiv).trans finFunctionFinEquiv

private theorem copyNumber_apply (ρ : Copy n m) :
    (copyNumber ρ).val = ∑ i, (ρ i).val * n ^ i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem digit (t : Fin (n ^ m)) (i : Fin m) :
    (copyNumber.symm t i).val = t.val / n ^ i.val % n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem shift_eq (a : Fin (m + 1)) (ρ : Copy n m) :
    shift n m a (copyNumber ρ) =
      (copyNumber (ρ + partyShift n a)).val := by
  have hd (i : Fin m) : (copyNumber ρ).val / n ^ i.val % n = (ρ i).val :=
    by rw [← digit (copyNumber ρ) i, Equiv.symm_apply_apply]
  unfold shift
  split
  next h =>
    let i : Fin m := ⟨a, h⟩
    dsimp only
    rw [hd i, copyNumber_apply, copyNumber_apply,
      ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j : Fin m ↦
        ((ρ + partyShift n a) j).val * n ^ j.val) (mem_univ i)]
    change (ρ i).val * n ^ i.val + _ - (ρ i).val * n ^ i.val + _ = _
    rw [Nat.add_sub_cancel_left, add_comm]
    congr 1
    · simp [partyShift, show i.castSucc = a from rfl, ZMod.val_add, i,
        ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hn : a ≠ j.castSucc := fun e ↦
        (mem_erase.mp hj).1 (Fin.ext (congrArg (fun t : Fin (m + 1) ↦ t.val) e.symm))
      simp [partyShift, hn]
  next h =>
    have hz : partyShift n a = 0 := by
      ext j
      have hn : a ≠ j.castSucc := fun e ↦ h (by rw [e]; exact j.isLt)
      simp [partyShift, hn]
    rw [hz, add_zero]

/-- Column of the variable at the right vertex `j` in copy `ρ`. -/
def column (j : Fin r) (ρ : Copy n m) : Fin (r * n ^ m) :=
  finProdFinEquiv (j, copyNumber ρ)

/-- The row mask of one right variable at a shifted copy. -/
def bit (n m j a t : ℕ) : ℕ := 1 <<< (shift n m a t + n ^ m * j)

private theorem bit_eq (j : Fin r) (a : Fin (m + 1)) (ρ : Copy n m) :
    bit n m j a (copyNumber ρ) = 2 ^ (column j (ρ + partyShift n a)).val := by
  rw [bit, shift_eq, Nat.one_shiftLeft]; rfl

/-- Binary sum of the contributions of a finite family of edges. -/
def pack : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 ^^^ pack (fun i ↦ f i.succ)

private theorem eval_pack {N : ℕ} (f : Fin r → ℕ) (x : Fin N → ZMod 2) :
    eval (pack f) x = ∑ j, eval (f j) x := by
  induction r with
  | zero => simp [pack]
  | succ k ih => rw [pack, eval_xor, ih, Fin.sum_univ_succ]

private theorem pack_lt {N : ℕ} (f : Fin r → ℕ) (h : ∀ i, f i < 2 ^ N) : pack f < 2 ^ N := by
  induction r with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    rw [pack]
    exact Nat.xor_lt_two_pow (h 0) (ih _ fun i ↦ h i.succ)

variable (E : Fin l → Fin r → Bool) (a : Fin l → Fin (m + 1)) (b : Fin r → Fin (m + 1))

/-- The mask of one equation, at left vertex `i` and copy number `t`. -/
def row (n : ℕ) (i : Fin l) (t : ℕ) : ℕ :=
  pack fun j ↦ if E i j then bit n m j (a i) t ^^^ bit n m j (b j) t else 0

/-- All equations, one per left vertex and copy. -/
def rows (n : ℕ) : List ℕ :=
  (List.finRange l).flatMap fun i ↦ (List.range (n ^ m)).map (row E a b n i)

private theorem mem_rows (w : ℕ) :
    w ∈ rows E a b n ↔ ∃ i : Fin l, ∃ ρ : Copy n m, row E a b n i (copyNumber ρ) = w := by
  simp only [rows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_range]
  refine exists_congr fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨copyNumber.symm ⟨t, ht⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
  · rintro ⟨ρ, rfl⟩
    exact ⟨_, (copyNumber ρ).isLt, rfl⟩

private theorem rows_lt (w : ℕ) (hw : w ∈ rows E a b n) : w < 2 ^ (r * n ^ m) := by
  obtain ⟨i, ρ, rfl⟩ := (mem_rows (n := n) E a b w).mp hw
  refine pack_lt _ fun j ↦ ?_
  split
  · rw [bit_eq, bit_eq]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) (Fin.isLt _))
      (Nat.pow_lt_pow_right (by decide) (Fin.isLt _))
  · exact Nat.two_pow_pos _

private theorem eval_row (x : Fin (r * n ^ m) → ZMod 2) (i : Fin l) (ρ : Copy n m) :
    eval (row E a b n i (copyNumber ρ)) x =
      ∑ j, if E i j then x (column j (ρ + partyShift n (a i))) +
        x (column j (ρ + partyShift n (b j))) else 0 := by
  rw [row, eval_pack]
  refine sum_congr rfl fun j _ ↦ ?_
  split <;> simp only [eval_xor, bit_eq, eval_bit, eval_zero]

variable {V : Type*} (e : Fin l ⊕ Fin r ≃ V)

/-- Cross edges of a bipartite graph. -/
def edge : Fin l ⊕ Fin r → Fin l ⊕ Fin r → Bool
  | .inl i, .inr j | .inr j, .inl i => E i j
  | _, _ => false

/-- The bipartite graph on a given labelled vertex set. -/
def graph : SimpleGraph V where
  Adj u v := edge E (e.symm u) (e.symm v)
  symm := ⟨by
    intro x y
    cases e.symm x <;> cases e.symm y <;> simp [edge]⟩
  loopless := ⟨by intro x; cases e.symm x <;> simp [edge]⟩

instance : DecidableRel (graph E e).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (edge E (e.symm x) (e.symm y) = true))

variable [Fintype V] [LinearOrder V]

private theorem phase (x : V → ZMod 2) :
    graphPhase (graph E e) x =
      ∑ i, ∑ j, if E i j then x (e (.inl i)) * x (e (.inr j)) else 0 := by
  have hs (f : V → ZMod 2) :
      ∑ v, f v = ∑ i, f (e (.inl i)) + ∑ j, f (e (.inr j)) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hadj (u v) : (graph E e).Adj (e u) (e v) ↔ edge E u v := by
    simp [graph]
  unfold graphPhase
  simp only [hs, hadj]
  simp only [edge, Bool.false_eq_true, and_false, ite_false, sum_const_zero, zero_add, add_zero]
  rw [sum_comm (s := (univ : Finset (Fin r))), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hn : e (.inl i) ≠ e (.inr j) := e.injective.ne (by simp)
  rcases lt_or_gt_of_ne hn with h | h <;> simp [h, h.not_gt, mul_comm]

/-- Index the right variables by column, and translate each left variable by its party shift. -/
private def assignments :
    ((Fin (r * n ^ m) → ZMod 2) × (Fin l × Copy n m → ZMod 2)) ≃ (Copy n m → V → ZMod 2) :=
  let right := ((Equiv.prodCongr (Equiv.refl (Fin r)) (copyNumber :
    Copy n m ≃ Fin (n ^ m))).trans finProdFinEquiv).symm.arrowCongr (Equiv.refl (ZMod 2))
  let left : Equiv.Perm (Fin l × Copy n m) :=
    { toFun := fun p ↦ (p.1, p.2 + partyShift n (a p.1))
      invFun := fun p ↦ (p.1, p.2 - partyShift n (a p.1))
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr (left.arrowCongr (Equiv.refl _)) right).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (((Equiv.sumProdDistrib _ _ _).symm.trans
      ((Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodComm _ _))).arrowCongr
        (Equiv.refl _)).trans (Equiv.curry _ _ _)

omit [Fintype V] [LinearOrder V] in
private theorem assignments_left (x : Fin (r * n ^ m) → ZMod 2)
    (y : Fin l × Copy n m → ZMod 2) (ρ : Copy n m) (i : Fin l) :
    assignments a e (x, y) ρ (e (.inl i)) = y (i, ρ - partyShift n (a i)) := by
  change Sum.elim (fun t : Fin l × Copy n m ↦ y (t.1, t.2 - partyShift n (a t.1)))
    (fun t : Fin r × Copy n m ↦ x (column t.1 t.2))
    (Equiv.sumProdDistrib _ _ _ (e.symm (e (.inl i)), ρ)) = _
  rw [Equiv.symm_apply_apply]; rfl

omit [Fintype V] [LinearOrder V] in
private theorem assignments_right (x : Fin (r * n ^ m) → ZMod 2)
    (y : Fin l × Copy n m → ZMod 2) (ρ : Copy n m) (j : Fin r) :
    assignments a e (x, y) ρ (e (.inr j)) = x (column j ρ) := by
  change Sum.elim (fun t : Fin l × Copy n m ↦ y (t.1, t.2 - partyShift n (a t.1)))
    (fun t : Fin r × Copy n m ↦ x (column t.1 t.2))
    (Equiv.sumProdDistrib _ _ _ (e.symm (e (.inr j)), ρ)) = _
  rw [Equiv.symm_apply_apply]; rfl

private def constraints (x : Fin (r * n ^ m) → ZMod 2) (z : Fin l × Copy n m) : ZMod 2 :=
  eval (row E a b n z.1 (copyNumber z.2)) x

private theorem sum_phase (p : V → Fin (m + 1))
    (ha : ∀ i, p (e (.inl i)) = a i) (hb : ∀ j, p (e (.inr j)) = b j)
    (x : Fin (r * n ^ m) → ZMod 2) (y : Fin l × Copy n m → ZMod 2) :
    (∑ ρ, (graphPhase (graph E e) (assignments a e (x, y) ρ) +
      graphPhase (graph E e) (fun v ↦ assignments a e (x, y) (ρ + partyShift n (p v)) v))) =
      constraints E a b x ⬝ᵥ y := by
  simp only [phase, assignments_left, assignments_right, ha, hb, add_sub_cancel_right,
    dotProduct, Fintype.sum_prod_type, constraints, eval_row]
  simp only [← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [sum_add_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight (partyShift n (a i)))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun ρ _ ↦ sum_congr rfl fun j _ ↦ ?_
  split <;> ring

private theorem constraints_zero (x : Fin (r * n ^ m) → ZMod 2) :
    constraints E a b x = 0 ↔ x ∈ solutions _ (rows E a b n) := by
  simp only [funext_iff, Prod.forall, constraints, Pi.zero_apply, mem_solutions, mem_rows]
  exact ⟨fun h w hw ↦ by obtain ⟨i, ρ, rfl⟩ := hw; exact h i ρ,
    fun h i ρ ↦ h _ ⟨i, ρ, rfl⟩⟩

private theorem sum_constraints (n : ℕ) [NeZero n] :
    ∑ x, ∑ y, bitSign (constraints (n := n) E a b x ⬝ᵥ y) =
      (solutions (r * n ^ m) (rows E a b n)).card * (2 : ℂ) ^ (l * n ^ m) := by
  classical
  simp only [sum_bitSign_dotProduct, constraints_zero, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, Copy, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- Pivot count for the bilinear replica equations at partition `p`. -/
noncomputable def replicaRank (n : ℕ) (p : V → Fin (m + 1)) : ℕ :=
  BinaryElimination.rank (r * n ^ m)
    (rows E (fun i ↦ p (e (.inl i))) (fun j ↦ p (e (.inr j))) n)

/-- At any positive integer index the bipartite graph contraction is positive, with one factor of
`1/2` for every independent binary equation. -/
theorem replicaContraction_eq_pow (n : ℕ) [NeZero n] (p : V → Fin (m + 1)) :
    replicaContraction n (graphState (graph E e)) p = (1 / 2 : ℂ) ^ replicaRank E e n p := by
  let a := fun i ↦ p (e (.inl i))
  let b := fun j ↦ p (e (.inr j))
  rw [replicaRank, replicaContraction_graphState, ← (assignments a e).sum_comp,
    Fintype.sum_prod_type]
  simp only [sum_phase E a b e p (fun _ ↦ rfl) (fun _ ↦ rfl), sum_constraints]
  have hv : Fintype.card V = l + r := by
    rw [← Fintype.card_congr e, Fintype.card_sum]; simp
  have hc : ((solutions (r * n ^ m) (rows E a b n)).card : ℂ) *
      2 ^ BinaryElimination.rank (r * n ^ m) (rows E a b n) = 2 ^ (r * n ^ m) := by
    exact_mod_cast count_mul_pow_rank (rows E a b n) (rows_lt E a b)
  rw [hv, add_mul, one_div, inv_pow, inv_pow, pow_add, inv_mul_eq_iff_eq_mul₀
    (by positivity), ← div_eq_mul_inv, eq_div_iff (by positivity)]
  rw [mul_right_comm, hc, mul_comm]

/-- The Rényi multi-entropy in terms of the rank of the binary equations. -/
theorem multiEntropy_eq_rank (n : ℕ) [NeZero n] (p : V → Fin (m + 1)) :
    multiEntropy n (graphState (graph E e)) p =
      (replicaRank E e n p : ℝ) *
        (Real.log 2 / (((n : ℝ) - 1) * (n : ℝ) ^ ((m : ℤ) - 1))) := by
  rw [multiEntropy, replicaContraction_eq_pow E e n p,
    replicaContraction_one_graphState]
  have hr (k : ℕ) : ((1 / 2 : ℂ) ^ k).re = (1 / 2 : ℝ) ^ k := by
    rw [show (1 / 2 : ℂ) ^ k = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hr, Complex.one_re, one_pow, div_one, Real.log_pow, one_div (2 : ℝ), Real.log_inv]
  rw [show (1 : ℝ) - n = -(n - 1 : ℝ) by ring, div_neg, div_mul_eq_div_div]
  ring

end MultiEntropy.Bipartite
