/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Area-weighted two-coloured Motzkin words

A word in the letters `0`, `(ᶜ` and `)ᶜ`, with a colour `c` out of two, is read from left to
right with a stack of open brackets. The word is a coloured Motzkin word when every closing
bracket has the colour of the bracket it closes and the stack is empty at both ends. The amplitude
`amp s w` of a word `w` read from the stack `s` is `2 ^ A`, where `A` is the sum of the heights of
the stack before each letter, when `w` empties the stack, and `0` otherwise. For `s` empty, `A` is
the area below the Motzkin path, and `amp [] ` is the ground state of the area-weighted Motzkin
chain at deformation parameter `t = 2`.

Two facts are proved here.

* The amplitudes are the only solution, up to a factor, of the local relations of the chain
  (`Motzkin.IsZeroMode.eq_amp`): moving an opening bracket to the left or a closing bracket to the
  right over a `0`, or creating a matched pair, doubles the amplitude, a mismatched pair has
  amplitude zero, and so has a word that starts with a closing or ends with an opening bracket.
* Cut a Motzkin word of length `2 n` in the middle. The squared amplitudes of the words with a
  given stack at the cut add up to at most the fraction `2⁻ⁿ` of all squared amplitudes
  (`Motzkin.two_pow_mul_blockMass_le`). This mass depends only on the height of the stack and
  increases with it, and there are `2ⁿ` stacks of the largest height `n`.

## References

* S. Bravyi, L. Caha, R. Movassagh, D. Nagaj and P. W. Shor, *Criticality without frustration for
  quantum spin-1 chains*, arXiv:1203.5801: the uncoloured chain.
* R. Movassagh and P. W. Shor, *Power law violation of the area law in quantum spin chains*,
  arXiv:1408.1657: the coloured chain.
* Z. Zhang, A. Ahmadain and I. Klich, *Quantum phase transition from bounded to extensive
  entanglement entropy in a frustration-free spin chain*, arXiv:1606.07795, Theorem 1 (`Main
  model`), equation `cgs`: the area-weighted ground state, and Theorem `linearEntropy`: its
  extensive entropy. The estimate below is a shorter argument for `t = 2` and two colours, with
  the constant `log 2` per site and no correction.
-/

@[expose] public section

namespace Motzkin

/-- The letters of a two-coloured Motzkin word: `0`, an opening bracket `(ᶜ` and a closing bracket
`)ᶜ`. arXiv:1606.07795, Section `sec:model`, with `s = 2` colours. -/
inductive Letter
  /-- The flat step `0`. -/
  | flat
  /-- The opening bracket of colour `c`, a step up. -/
  | up (c : Bool)
  /-- The closing bracket of colour `c`, a step down. -/
  | down (c : Bool)
  deriving DecidableEq, Fintype

open Letter

/-- The stack of open brackets, innermost first, after one more letter; `none` when a closing
bracket meets the empty stack or a bracket of the other colour. -/
def step : List Bool → Letter → Option (List Bool)
  | s, flat => some s
  | s, up c => some (c :: s)
  | [], down _ => none
  | c' :: s, down c => if c' = c then some s else none

/-- The stack after reading a word from the stack `s`. -/
def run : List Bool → List Letter → Option (List Bool)
  | s, [] => some s
  | s, a :: w => (step s a).elim none fun t ↦ run t w

/-- The amplitude `2 ^ A` of a word that empties the stack `s`, with `A` the sum of the heights of
the stack before each letter, and `0` for the other words. -/
def amp : List Bool → List Letter → ℝ
  | s, [] => if s = [] then 1 else 0
  | s, a :: w => 2 ^ s.length * (step s a).elim 0 fun t ↦ amp t w

/-- The weight `2 ^ A` of a word that can be read from the stack `s`, whatever stack it leaves. -/
def pre : List Bool → List Letter → ℝ
  | _, [] => 1
  | s, a :: w => 2 ^ s.length * (step s a).elim 0 fun t ↦ pre t w

/-! ### The local relations -/

/-- The eight local relations: a kind and a colour. The kinds are `(ᶜ0 ↔ 0(ᶜ`, `0)ᶜ ↔ )ᶜ0`,
`(ᶜ)ᶜ ↔ 00`, and the mismatched pair `(ᶜ)ᵈ` with `d ≠ c`. -/
abbrev Move := Fin 4 × Bool

/-- The pair of letters with the larger area. -/
def Move.hi : Move → Letter × Letter
  | (0, c) => (up c, flat)
  | (1, c) => (flat, down c)
  | (2, c) => (up c, down c)
  | (3, c) => (up c, down !c)

/-- The pair of letters with the smaller area. -/
def Move.lo : Move → Letter × Letter
  | (0, c) => (flat, up c)
  | (1, c) => (down c, flat)
  | (2, _) => (flat, flat)
  | (3, _) => (flat, flat)

/-- The ratio of the two amplitudes: `2` for the moves and `0` for the mismatched pair. -/
def Move.coef : Move → ℝ
  | (3, _) => 0
  | _ => 2

/-- The relations satisfied by the coefficients of a zero mode of the chain on `N` sites, as a
function of words. arXiv:1606.07795, equation `cHam`, with `t = 2`. -/
structure IsZeroMode (N : ℕ) (g : List Letter → ℂ) : Prop where
  /-- The relation of each move at each bond. -/
  move : ∀ (a b : List Letter) (μ : Move), a.length + 2 + b.length = N →
    g (a ++ μ.hi.1 :: μ.hi.2 :: b) = μ.coef * g (a ++ μ.lo.1 :: μ.lo.2 :: b)
  /-- No word starts with a closing bracket. -/
  left : ∀ (c : Bool) (b : List Letter), b.length + 1 = N → g (down c :: b) = 0
  /-- No word ends with an opening bracket. -/
  right : ∀ (c : Bool) (a : List Letter), a.length + 1 = N → g (a ++ [up c]) = 0

/-- The amplitudes satisfy the relation of every move, from every stack. -/
theorem amp_move (μ : Move) (b : List Letter) (s : List Bool) (a : List Letter) :
    amp s (a ++ μ.hi.1 :: μ.hi.2 :: b) = μ.coef * amp s (a ++ μ.lo.1 :: μ.lo.2 :: b) := by
  induction a generalizing s with
  | nil =>
    obtain ⟨k, c⟩ := μ
    fin_cases k
    · simp [amp, step, Move.hi, Move.lo, Move.coef]; ring
    · cases s with
      | nil => simp [amp, step, Move.hi, Move.lo, Move.coef]
      | cons d s =>
        by_cases h : d = c <;> simp [amp, step, Move.hi, Move.lo, Move.coef, h]
        ring
    · simp [amp, step, Move.hi, Move.lo, Move.coef]; ring
    · simp [amp, step, Move.hi, Move.lo, Move.coef]
  | cons x a ih =>
    simp only [List.cons_append, amp]
    cases step s x with
    | none => simp
    | some t => simp only [Option.elim_some, ih]; ring

/-- The amplitude of a word ending with an opening bracket is zero. -/
theorem amp_append_up (c : Bool) (s : List Bool) (a : List Letter) :
    amp s (a ++ [up c]) = 0 := by
  induction a generalizing s with
  | nil => simp [amp, step]
  | cons x a ih =>
    simp only [List.cons_append, amp]
    cases step s x with
    | none => simp
    | some t => simp [ih]

/-- The word `0 … 0` has amplitude one. -/
theorem amp_replicate_flat (N : ℕ) : amp [] (List.replicate N flat) = 1 := by
  induction N with
  | zero => simp [amp]
  | succ N ih => simp [List.replicate_succ, amp, step, ih]

/-- The amplitudes of the Motzkin words, times a constant, satisfy the local relations. -/
theorem isZeroMode_amp (N : ℕ) (z : ℂ) : IsZeroMode N fun w ↦ z * amp [] w where
  move a b μ _ := by rw [amp_move]; push_cast; ring
  left c b _ := by simp [amp, step]
  right c a _ := by simp [amp_append_up]

namespace IsZeroMode

variable {N : ℕ} {g : List Letter → ℂ}

/-- An opening bracket slides over a run of `0`s. -/
private theorem slide_up (hg : IsZeroMode N g) (c : Bool) (b : List Letter) (k : ℕ)
    (a : List Letter) (h : a.length + 1 + k + b.length = N) :
    g (a ++ up c :: (List.replicate k flat ++ b)) = 0 ↔
      g (a ++ (List.replicate k flat ++ up c :: b)) = 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 := hg.move a (List.replicate k flat ++ b) (0, c) (by simp; omega)
    have h2 := ih (a ++ [flat]) (by simp; omega)
    simp only [Move.hi, Move.lo, Move.coef] at h1
    simp only [List.append_assoc, List.singleton_append] at h2
    simp only [List.replicate_succ, List.cons_append]
    rw [h1, ← h2]
    simp

/-- A closing bracket slides over a run of `0`s. -/
private theorem slide_down (hg : IsZeroMode N g) (c : Bool) (b : List Letter) (k : ℕ)
    (a : List Letter) (h : a.length + 1 + k + b.length = N) :
    g (a ++ (List.replicate k flat ++ down c :: b)) = 0 ↔
      g (a ++ down c :: (List.replicate k flat ++ b)) = 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 := hg.move a (List.replicate k flat ++ b) (1, c) (by simp; omega)
    have h2 := ih (a ++ [flat]) (by simp; omega)
    simp only [Move.hi, Move.lo, Move.coef] at h1
    simp only [List.append_assoc, List.singleton_append] at h2
    simp only [List.replicate_succ, List.cons_append]
    rw [h2, h1]
    simp

/-- A solution of the local relations that vanishes on `0 … 0` vanishes on the words made of
opening brackets, a run of `0`s and an arbitrary rest: each letter of the rest is moved to the
left in turn. -/
private theorem eq_zero_of_flat (hg : IsZeroMode N g) (h0 : g (List.replicate N flat) = 0)
    (r : List Letter) (k : ℕ) (s : List Bool) (h : s.length + k + r.length = N) :
    g (s.map up ++ (List.replicate k flat ++ r)) = 0 := by
  induction r generalizing k s with
  | nil =>
    rcases List.eq_nil_or_concat s with rfl | ⟨s, c, rfl⟩
    · obtain rfl : k = N := by simpa using h
      simpa using h0
    · have h1 := (hg.slide_up c [] k (s.map up) (by simp at h ⊢; omega)).mpr (by
        rw [← List.append_assoc]
        exact hg.right c _ (by simp at h ⊢; omega))
      simpa using h1
  | cons x r ih =>
    cases x with
    | flat =>
      have h1 := ih (k + 1) s (by simp at h ⊢; omega)
      simpa [List.replicate_succ'] using h1
    | up c =>
      rw [← hg.slide_up c r k (s.map up) (by simp at h ⊢; omega)]
      simpa using ih k (s ++ [c]) (by simp at h ⊢; omega)
    | down c =>
      rw [hg.slide_down c r k (s.map up) (by simp at h ⊢; omega)]
      rcases List.eq_nil_or_concat s with rfl | ⟨s, d, rfl⟩
      · exact hg.left c _ (by simp at h ⊢; omega)
      · have hl : (s.map up).length + 2 + (List.replicate k flat ++ r).length = N := by
          simp at h ⊢; omega
        by_cases hd : c = d
        · subst hd
          have h1 := hg.move (s.map up) (List.replicate k flat ++ r) (2, c) hl
          have h2 := ih (k + 2) s (by simp at h ⊢; omega)
          simp only [Move.hi, Move.lo, Move.coef] at h1
          simp only [List.replicate_succ, List.cons_append] at h2
          simp [h1, h2]
        · have h1 := hg.move (s.map up) (List.replicate k flat ++ r) (3, d) hl
          have hc : (!d) = c := by cases c <;> cases d <;> simp_all
          simp only [Move.hi, Move.lo, Move.coef, hc] at h1
          simp [h1]

/-- **Uniqueness of the zero mode.** Every solution of the local relations on the words of length
`N` is a multiple of the area-weighted Motzkin amplitudes. arXiv:1606.07795, Theorem
`Main model`. -/
theorem eq_amp (hg : IsZeroMode N g) (w : List Letter) (hw : w.length = N) :
    g w = g (List.replicate N flat) * amp [] w := by
  have ha := isZeroMode_amp N (g (List.replicate N flat))
  have hd : IsZeroMode N fun w ↦ g w - g (List.replicate N flat) * amp [] w := by
    refine ⟨fun a b μ h ↦ ?_, fun c b h ↦ ?_, fun c a h ↦ ?_⟩
    · rw [hg.move a b μ h, ha.move a b μ h]; ring
    · rw [hg.left c b h, ha.left c b h, sub_zero]
    · rw [hg.right c a h, ha.right c a h, sub_zero]
  have h1 := hd.eq_zero_of_flat (by simp [amp_replicate_flat]) w 0 [] (by simpa using hw)
  exact sub_eq_zero.mp (by simpa using h1)

end IsZeroMode

/-! ### The cut -/

/-- The amplitude of a word is the weight of its first part times the amplitude of its second
part, read from the stack left by the first. -/
theorem amp_append (s : List Bool) (u v : List Letter) :
    amp s (u ++ v) = pre s u * (run s u).elim 0 fun t ↦ amp t v := by
  induction u generalizing s with
  | nil => simp [pre, run]
  | cons a u ih =>
    simp only [List.cons_append, amp, pre, run]
    cases step s a with
    | none => simp
    | some t => simp [ih, mul_assoc]

/-- The letter that leads from one stack to another determines the first from the second. -/
private theorem step_injective {s s' t : List Bool} {a : Letter} (h : step s a = some t)
    (h' : step s' a = some t) : s = s' := by
  cases a with
  | flat => simp_all [step]
  | up c => simp only [step, Option.some.injEq] at h h'; simpa using h.trans h'.symm
  | down c =>
    cases s with
    | nil => simp [step] at h
    | cons d s =>
      cases s' with
      | nil => simp [step] at h'
      | cons d' s' =>
        simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
        rw [h.1, h.2, h'.1, h'.2]

/-- A word empties at most one stack. -/
theorem stack_unique {v : List Letter} {s s' : List Bool} (h : amp s v ≠ 0)
    (h' : amp s' v ≠ 0) : s = s' := by
  induction v generalizing s s' with
  | nil =>
    simp only [amp, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h h'
    rw [h, h']
  | cons a v ih =>
    simp only [amp] at h h'
    cases hs : step s a with
    | none => simp [hs] at h
    | some t =>
      cases hs' : step s' a with
      | none => simp [hs'] at h'
      | some t' =>
        simp only [hs, hs', Option.elim_some] at h h'
        obtain rfl := ih (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')
        exact step_injective hs hs'

/-- The stacks left by the first parts of two words with nonzero amplitudes and equal second
parts agree. -/
theorem run_eq_of_amp_append_ne_zero {u u' v : List Letter} (h : amp [] (u ++ v) ≠ 0)
    (h' : amp [] (u' ++ v) ≠ 0) : run [] u = run [] u' := by
  rw [amp_append] at h h'
  cases hs : run [] u with
  | none => simp [hs] at h
  | some t =>
    cases hs' : run [] u' with
    | none => simp [hs'] at h'
    | some t' =>
      simp only [hs, hs', Option.elim_some] at h h'
      rw [stack_unique (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')]

/-! ### The mass of a stack height -/

/-- The sum of the squared amplitudes of the words of length `n` that empty a given stack of
height `m`. It satisfies the recursion of arXiv:1606.07795, equation `recurrel`, in the
normalization of `amp`. -/
def mass : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => 4 ^ m * (mass n m + 2 * mass n (m + 1) + if m = 0 then 0 else mass n (m - 1))

theorem mass_nonneg (n m : ℕ) : 0 ≤ mass n m := by
  induction n generalizing m with
  | zero => unfold mass; split_ifs <;> simp
  | succ n ih =>
    unfold mass
    have := ih m; have := ih (m + 1); have := ih (m - 1)
    split_ifs <;> positivity

theorem mass_eq_zero {n m : ℕ} (h : n < m) : mass n m = 0 := by
  induction n generalizing m with
  | zero => simp [mass, Nat.ne_of_gt h]
  | succ n ih => simp [mass, ih (show n < m by omega), ih (show n < m + 1 by omega),
      ih (show n < m - 1 by omega)]

/-- The mass at least doubles with the height, up to the largest height `n`. -/
theorem two_mul_mass_le {n m : ℕ} (h : m < n) : 2 * mass n m ≤ mass n (m + 1) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    have h0 := mass_nonneg n m
    have h1 := mass_nonneg n (m + 1)
    have h2 := mass_nonneg n (m + 1 + 1)
    have hp : (0 : ℝ) < 4 ^ m := by positivity
    have h3 : (if m = 0 then 0 else mass n (m - 1)) ≤ mass n m := by
      split_ifs with hm
      · exact h0
      · have := ih (show m - 1 < n by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        linarith [mass_nonneg n (m - 1)]
    simp only [mass, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      pow_succ]
    nlinarith

/-- The squared mass at a height, weighted by `4⁻ᵐ`, increases with the height. -/
theorem mass_sq_div_mono {n m : ℕ} (h : m ≤ n) :
    mass n m ^ 2 / 4 ^ m ≤ mass n n ^ 2 / 4 ^ n := by
  induction h using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih =>
    refine le_trans ?_ ih
    have h1 := two_mul_mass_le hk
    have h0 := mass_nonneg n k
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have h2 : 4 * mass n k ^ 2 ≤ mass n (k + 1) ^ 2 := by nlinarith
    calc mass n k ^ 2 * (4 ^ k * 4) = 4 * mass n k ^ 2 * 4 ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- A sum over the letters that can be read from a stack. -/
private theorem sum_step (s : List Bool) (f : List Bool → ℝ) :
    ∑ a, (step s a).elim 0 f = f s + (f (true :: s) + f (false :: s)) +
      (match s with | [] => 0 | _ :: t => f t) := by
  have hu : (Finset.univ : Finset Letter) =
      {flat, up true, up false, down true, down false} := by decide
  rw [hu]
  cases s with
  | nil => simp [step]
  | cons d s => cases d <;> simp [step] <;> ring

/-- The squared amplitudes of the words of length `n` that empty the stack `s`. -/
theorem sum_amp_sq (n : ℕ) (s : List Bool) :
    ∑ v : Fin n → Letter, amp s (List.ofFn v) ^ 2 = mass n s.length := by
  induction n generalizing s with
  | zero => cases s <;> simp [amp, mass]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ ↦ Letter).sum_comp, Fintype.sum_prod_type]
    have h (a : Letter) : ∑ v : Fin n → Letter,
        amp s (List.ofFn (Fin.consEquiv (fun _ ↦ Letter) (a, v))) ^ 2 =
          4 ^ s.length * (step s a).elim 0 fun t ↦ mass n t.length := by
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        amp, mul_pow]
      rw [← Finset.mul_sum]
      cases step s a with
      | none => simp
      | some t =>
        simp only [Option.elim_some, ih]
        congr 1
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
    simp only [h, ← Finset.mul_sum, sum_step, mass]
    cases s <;> simp <;> ring

/-- Reading one more letter. -/
private theorem run_append (s : List Bool) (u : List Letter) (a : Letter) :
    run s (u ++ [a]) = (run s u).elim none fun t ↦ step t a := by
  induction u generalizing s with
  | nil => simp only [List.nil_append, run, Option.elim_some]; cases step s a <;> rfl
  | cons b u ih =>
    simp only [List.cons_append, run]
    cases step s b with
    | none => rfl
    | some t => simp [ih]

private theorem pre_append (s : List Bool) (u : List Letter) (a : Letter) {t : List Bool}
    (h : run s u = some t) (ha : step t a ≠ none) :
    pre s (u ++ [a]) = pre s u * 2 ^ t.length := by
  induction u generalizing s with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst h
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp ha
    simp [pre, ht]
  | cons b u ih =>
    simp only [run] at h
    simp only [List.cons_append, pre]
    cases hs : step s b with
    | none => simp [hs] at h
    | some r =>
      simp only [hs, Option.elim_some] at h ⊢
      rw [ih r h, mul_assoc]

/-- The squared weights of the words of length `n` that build the stack `s` from the empty
one. -/
def leftMass (n : ℕ) (s : List Bool) : ℝ :=
  ∑ u : Fin n → Letter, if run [] (List.ofFn u) = some s then pre [] (List.ofFn u) ^ 2 else 0

private theorem leftMass_succ (n : ℕ) (s : List Bool) :
    leftMass (n + 1) s = 4 ^ s.length * leftMass n s +
      4 ^ (s.length + 1) * (leftMass n (true :: s) + leftMass n (false :: s)) +
        (match s with | [] => 0 | _ :: t => 4 ^ t.length * leftMass n t) := by
  have hsq (t : List Bool) (x : ℝ) : (x * 2 ^ t.length) ^ 2 = 4 ^ t.length * x ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm t.length, pow_mul]; norm_num; ring
  have key (a : Letter) (t : List Bool) (ht : ∀ r, step r a = some s ↔ r = t) :
      ∑ u : Fin n → Letter, (if run [] (List.ofFn u ++ [a]) = some s then
        pre [] (List.ofFn u ++ [a]) ^ 2 else 0) = 4 ^ t.length * leftMass n t := by
    rw [leftMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [run_append]
    cases hr : run [] (List.ofFn u) with
    | none => simp
    | some r =>
      simp only [Option.elim_some, ht, Option.some.injEq]
      split_ifs with h
      · subst h
        rw [pre_append _ _ _ hr (by rw [(ht r).mpr rfl]; simp), hsq]
      · simp
  have key0 (a : Letter) (ht : ∀ r, step r a ≠ some s) :
      ∑ u : Fin n → Letter, (if run [] (List.ofFn u ++ [a]) = some s then
        pre [] (List.ofFn u ++ [a]) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right ?_
    rw [run_append]
    cases run [] (List.ofFn u) with
    | none => simp
    | some r => exact ht r
  have hdown (c : Bool) (r : List Bool) : step r (down c) = some s ↔ r = c :: s := by
    cases r with
    | nil => simp [step]
    | cons d r => simp [step]
  rw [leftMass, ← (Fin.snocEquiv fun _ ↦ Letter).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append]
  have hu : (Finset.univ : Finset Letter) =
      {flat, up true, up false, down true, down false} := by decide
  rw [hu]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, up.injEq, down.injEq,
    Bool.true_eq_false, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [key flat s (by simp [step]), key (down true) _ (hdown true),
    key (down false) _ (hdown false)]
  cases s with
  | nil => rw [key0 (up true) (by simp [step]), key0 (up false) (by simp [step])]; simp; ring
  | cons d s =>
    cases d
    · rw [key0 (up true) (by simp [step]), key (up false) s (by simp [step])]; simp; ring
    · rw [key0 (up false) (by simp [step]), key (up true) s (by simp [step])]; simp; ring

/-- The mass of the first half is the mass of the second, up to the weight of the height at the
cut. -/
theorem leftMass_eq (n : ℕ) (s : List Bool) :
    4 ^ s.length * leftMass n s = mass n s.length := by
  induction n generalizing s with
  | zero => cases s <;> simp [leftMass, run, pre, mass]
  | succ n ih =>
    have h1 := ih s
    have h2 := ih (true :: s)
    have h3 := ih (false :: s)
    rw [List.length_cons] at h2 h3
    rw [leftMass_succ, mul_add, mul_add, h1, mul_add, h2, h3]
    cases s with
    | nil => simp [mass]; ring
    | cons d s => simp only [ih s, mass, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ite_false, Nat.add_sub_cancel]; ring

/-- The sum of the squared amplitudes of the words of length `2 n` whose stack at the cut is `s`. -/
def blockMass (n : ℕ) (s : List Bool) : ℝ :=
  ∑ u : Fin n → Letter, ∑ v : Fin n → Letter,
    if run [] (List.ofFn u) = some s then amp [] (List.ofFn u ++ List.ofFn v) ^ 2 else 0

theorem blockMass_eq (n : ℕ) (s : List Bool) :
    blockMass n s = mass n s.length ^ 2 / 4 ^ s.length := by
  have h : blockMass n s = leftMass n s * mass n s.length := by
    rw [blockMass, leftMass, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hs
    · simp only [amp_append, hs, Option.elim_some, mul_pow, ← Finset.mul_sum, sum_amp_sq]
    · simp
  have hp : (4 : ℝ) ^ s.length ≠ 0 := by positivity
  rw [h, ← leftMass_eq, eq_div_iff hp]
  ring

/-- The sum of the squared amplitudes of the words of length `2 n`. -/
def totalMass (n : ℕ) : ℝ :=
  ∑ u : Fin n → Letter, ∑ v : Fin n → Letter, amp [] (List.ofFn u ++ List.ofFn v) ^ 2

/-- **Every stack carries a small mass.** Each stack at the cut carries at most the fraction `2⁻ⁿ`
of the squared norm of the area-weighted Motzkin state of length `2 n`. This replaces the
asymptotic estimate of arXiv:1606.07795, Theorem `linearEntropy`. -/
theorem two_pow_mul_blockMass_le (n : ℕ) (s : List Bool) :
    2 ^ n * blockMass n s ≤ totalMass n := by
  have hmax : blockMass n s ≤ mass n n ^ 2 / 4 ^ n := by
    rw [blockMass_eq]
    rcases le_or_gt s.length n with h | h
    · exact mass_sq_div_mono h
    · rw [mass_eq_zero h, zero_pow two_ne_zero, zero_div]; positivity
  have hsum : ∑ x : Fin n → Bool, blockMass n (List.ofFn x) ≤ totalMass n := by
    simp only [blockMass, totalMass]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases h : ∃ x : Fin n → Bool, run [] (List.ofFn u) = some (List.ofFn x)
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x (fun y _ hy ↦ ite_eq_right fun hy' ↦ hy ?_) (by simp),
        ite_eq_left hx]
      exact List.ofFn_injective (Option.some.inj (hy'.symm.trans hx))
    · push Not at h
      simp only [h, ite_false, Finset.sum_const_zero]
      exact sq_nonneg _
  simp only [blockMass_eq, List.length_ofFn, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hsum
  exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans hsum

end Motzkin
