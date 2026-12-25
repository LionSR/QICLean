/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Motzkin words cut at two places

A word is read as `u₁ v u₂`. If the stack after `u₁` is higher than the stack after `v` by at
least `k`, then `v` closes the top `k` brackets of the first stack, so `v` alone determines their
colours. If it is lower by at least `k`, then `v` opens the top `k` brackets of the second stack.
The heights are bounded by the lengths of `u₁` and `u₂`, and the squared amplitude at height `m`
increases with `m`. In a word whose two outer parts have different lengths, the middle part is
therefore correlated with the outer parts through many colours, outside an event of small weight.

## Main results

* `Motzkin.take_eq_of_run`, `Motzkin.take_run_eq` — the colours determined by the middle part.
* `Motzkin.sum_stackAt_length_lt_le` — small heights at a position have small weight.
* `Motzkin.sum_stackAt_take_le` — given top `k` colours have weight at most `2⁻ᵏ`.
-/

@[expose] public section

namespace Motzkin

open Letter

/-! ### Colours determined by the middle part -/

/-- A word that lowers the stack by at least `k` determines the top `k` colours at its start. -/
theorem take_eq_of_run {v : List Letter} {s t s' t' : List Bool} {k : ℕ} (hs : run s v = some s')
    (ht : run t v = some t') (h : s'.length + k ≤ s.length) (h' : t'.length + k ≤ t.length) :
    s.take k = t.take k := by
  induction v generalizing s t k with
  | nil =>
    simp only [run, Option.some.injEq] at hs ht
    subst hs ht
    obtain rfl : k = 0 := by omega
    simp
  | cons a v ih =>
    cases a with
    | flat => exact ih hs ht h h'
    | up c =>
      have := ih (k := k + 1) (s := c :: s) (t := c :: t) hs ht (by simp; omega) (by simp; omega)
      simpa using this
    | down c =>
      cases s with
      | nil => simp [run, step] at hs
      | cons d s =>
        cases t with
        | nil => simp [run, step] at ht
        | cons e t =>
          simp only [run, step] at hs ht
          split_ifs at hs ht with hd he
          · subst hd he
            cases k with
            | zero => simp
            | succ k =>
              rw [List.take_succ_cons, List.take_succ_cons]
              exact congrArg _ (ih hs ht (by simp at h; omega) (by simp at h'; omega))
          all_goals simp at hs ht

/-- A word that raises the stack by at least `k` determines the top `k` colours at its end. -/
theorem take_run_eq {v : List Letter} {s t s' t' : List Bool} {k : ℕ} (hs : run s v = some s')
    (ht : run t v = some t') (h : s.length + k ≤ s'.length) (h' : t.length + k ≤ t'.length) :
    s'.take k = t'.take k := by
  induction v using List.reverseRecOn generalizing s' t' k with
  | nil =>
    simp only [run, Option.some.injEq] at hs ht
    subst hs ht
    obtain rfl : k = 0 := by omega
    simp
  | append_singleton v a ih =>
    rw [run_append] at hs ht
    cases hs1 : run s v with
    | none => simp [hs1] at hs
    | some s1 =>
      cases ht1 : run t v with
      | none => simp [ht1] at ht
      | some t1 =>
        simp only [hs1, ht1, Option.elim_some] at hs ht
        cases a with
        | flat =>
          simp only [step, Option.some.injEq] at hs ht
          subst hs ht
          exact ih hs1 ht1 h h'
        | up c =>
          simp only [step, Option.some.injEq] at hs ht
          subst hs ht
          cases k with
          | zero => simp
          | succ k =>
            rw [List.take_succ_cons, List.take_succ_cons]
            exact congrArg _ (ih hs1 ht1 (by simp at h; omega) (by simp at h'; omega))
        | down c =>
          cases s1 with
          | nil => simp [step] at hs
          | cons d s1 =>
            cases t1 with
            | nil => simp [step] at ht
            | cons e t1 =>
              simp only [step] at hs ht
              split_ifs at hs ht with hd he
              · simp only [Option.some.injEq] at hs ht
                subst hs ht
                have := ih (k := k + 1) hs1 ht1 (by simp; omega) (by simp; omega)
                simp only [List.take_succ_cons, List.cons.injEq] at this
                exact this.2

/-- A word empties only stacks that are at most as high as the word is long. -/
theorem length_le_of_amp_ne_zero {v : List Letter} {s : List Bool} (h : amp s v ≠ 0) :
    s.length ≤ v.length := by
  induction v generalizing s with
  | nil => simp only [amp] at h; split_ifs at h with hs <;> simp_all
  | cons a v ih =>
    simp only [amp] at h
    cases hs : step s a with
    | none => simp [hs] at h
    | some t =>
      simp only [hs, Option.elim_some] at h
      have h1 := ih (right_ne_zero_of_mul h)
      have h2 : s.length ≤ t.length + 1 := by
        cases a with
        | flat => simp only [step, Option.some.injEq] at hs; subst hs; omega
        | up c => simp only [step, Option.some.injEq] at hs; subst hs; simp; omega
        | down c =>
          cases s with
          | nil => simp
          | cons d s =>
            simp only [step] at hs
            split_ifs at hs
            · simp only [Option.some.injEq] at hs; subst hs; simp
      simp only [List.length_cons]
      omega

/-- The stack built from the empty one is at most as high as the word is long. -/
theorem length_le_of_run {u : List Letter} {s t : List Bool} (h : run s u = some t) :
    t.length ≤ s.length + u.length := by
  induction u generalizing s with
  | nil => simp only [run, Option.some.injEq] at h; subst h; simp
  | cons a u ih =>
    simp only [run] at h
    cases hs : step s a with
    | none => simp [hs] at h
    | some r =>
      simp only [hs, Option.elim_some] at h
      have h1 := ih h
      have h2 : r.length ≤ s.length + 1 := by
        cases a with
        | flat => simp only [step, Option.some.injEq] at hs; subst hs; omega
        | up c => simp only [step, Option.some.injEq] at hs; subst hs; simp
        | down c =>
          cases s with
          | nil => simp [step] at hs
          | cons d s =>
            simp only [step] at hs
            split_ifs at hs
            simp only [Option.some.injEq] at hs; subst hs; simp; omega
      simp only [List.length_cons]
      omega

/-! ### Weights at one position -/

/-- The squared amplitude of the words of length `a + b` whose stack after `a` letters is a given
stack of height `m`. -/
noncomputable def cutMass (a b m : ℕ) : ℝ := mass a m * mass b m / 4 ^ m

theorem cutMass_nonneg (a b m : ℕ) : 0 ≤ cutMass a b m :=
  div_nonneg (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (by positivity)

theorem cutMass_mono {a b m m' : ℕ} (h : m ≤ m') (ha : m' ≤ a) (hb : m' ≤ b) :
    cutMass a b m ≤ cutMass a b m' := by
  induction m', h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have h1 := two_mul_mass_le (show k < a by omega)
    have h2 := two_mul_mass_le (show k < b by omega)
    have h3 := mass_nonneg a k
    have h4 := mass_nonneg b k
    rw [cutMass, cutMass, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have h5 : 2 * mass a k * (2 * mass b k) ≤ mass a (k + 1) * mass b (k + 1) :=
      mul_le_mul h1 h2 (by positivity) (mass_nonneg _ _)
    calc mass a k * mass b k * (4 ^ k * 4) = 2 * mass a k * (2 * mass b k) * 4 ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

/-- The squared amplitudes of the words whose stack after `a` letters is `s`. -/
theorem sum_run_eq_cutMass (a b : ℕ) (s : List Bool) :
    ∑ u : Fin a → Letter, ∑ v : Fin b → Letter,
      (if run [] (List.ofFn u) = some s then amp [] (List.ofFn u ++ List.ofFn v) ^ 2 else 0) =
      cutMass a b s.length := by
  have h : ∑ u : Fin a → Letter, ∑ v : Fin b → Letter,
      (if run [] (List.ofFn u) = some s then amp [] (List.ofFn u ++ List.ofFn v) ^ 2 else 0) =
      leftMass a s * mass b s.length := by
    rw [leftMass, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hs
    · simp only [amp_append, hs, Option.elim_some, mul_pow, ← Finset.mul_sum, sum_amp_sq]
    · simp
  have hp : (4 : ℝ) ^ s.length ≠ 0 := by positivity
  rw [h, cutMass, ← leftMass_eq a, eq_div_iff hp]
  ring

/-- The stack of a word after its first `a` letters. -/
def stackAt {N : ℕ} (a : ℕ) (w : Fin N → Letter) : Option (List Bool) :=
  run [] ((List.ofFn w).take a)

/-- The sum of the squared amplitudes of the words of length `N`. -/
def wordMass (N : ℕ) : ℝ := ∑ w : Fin N → Letter, amp [] (List.ofFn w) ^ 2

theorem wordMass_nonneg (N : ℕ) : 0 ≤ wordMass N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A sum of squared amplitudes sorted by the stack after `a` letters: the weight of a set `Q` of
stacks is the sum of `cutMass` over the stacks in `Q`, up to the largest height. -/
theorem sum_stackAt_eq {N a b : ℕ} (hN : N = a + b) (Q : List Bool → Prop) [DecidablePred Q] :
    ∑ w : Fin N → Letter, (if ∃ s, stackAt a w = some s ∧ Q s then
      amp [] (List.ofFn w) ^ 2 else 0) =
      ∑ m ∈ Finset.range (min a b + 1), ∑ x : Fin m → Bool,
        if Q (List.ofFn x) then cutMass a b m else 0 := by
  classical
  subst hN
  have hstack (u : Fin a → Letter) (v : Fin b → Letter) :
      stackAt a (Fin.append u v) = run [] (List.ofFn u) := by
    rw [stackAt, List.ofFn_fin_append, List.take_left' (by simp)]
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  have hterm (u : Fin a → Letter) (v : Fin b → Letter) :
      (if ∃ s, stackAt a (Fin.appendEquiv a b (u, v)) = some s ∧ Q s then
        amp [] (List.ofFn (Fin.appendEquiv a b (u, v))) ^ 2 else 0) =
      if ∃ s, run [] (List.ofFn u) = some s ∧ Q s then
        amp [] (List.ofFn u ++ List.ofFn v) ^ 2 else 0 := by
    change (if ∃ s, stackAt a (Fin.append u v) = some s ∧ Q s then
        amp [] (List.ofFn (Fin.append u v)) ^ 2 else 0) = _
    rw [hstack, List.ofFn_fin_append]
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hterm u v]
  have hc (m : ℕ) (x : Fin m → Bool) : (if Q (List.ofFn x) then cutMass a b m else 0) =
      ∑ u : Fin a → Letter, ∑ v : Fin b → Letter, if Q (List.ofFn x) then
        (if run [] (List.ofFn u) = some (List.ofFn x) then
          amp [] (List.ofFn u ++ List.ofFn v) ^ 2 else 0) else 0 := by
    split_ifs
    · rw [sum_run_eq_cutMass, List.length_ofFn]
    · simp
  rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ hc m x]
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans
    Finset.sum_comm).symm
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans
    Finset.sum_comm).symm
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases hs : run [] (List.ofFn u) with
  | none => simp
  | some s =>
    by_cases h0 : amp [] (List.ofFn u ++ List.ofFn v) = 0
    · simp [h0]
    have hm : s.length ∈ Finset.range (min a b + 1) := by
      have h1 := length_le_of_run hs
      rw [amp_append, hs] at h0
      have h2 := length_le_of_amp_ne_zero (right_ne_zero_of_mul h0)
      simp only [List.length_nil, List.length_ofFn, zero_add] at h1 h2
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single_of_mem s.length hm]
    · rw [Finset.sum_eq_single fun i : Fin s.length ↦ s[i]]
      · have : List.ofFn (fun i : Fin s.length ↦ s[i]) = s := List.ofFn_getElem
        simp [this]
      · intro x _ hx
        have : s ≠ List.ofFn x := by
          intro h
          apply hx
          funext i
          have hi : i.val < (List.ofFn x).length := by simp
          have h2 : (List.ofFn x)[i.val]'hi = s[i.val] := by simp only [← h]
          simpa using h2.symm ▸ (List.getElem_ofFn hi).symm
        simp [this]
      · simp
    · intro m _ hm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have : s ≠ List.ofFn x := fun h ↦ hm (by rw [h, List.length_ofFn])
      simp [this]

/-- The total weight sorted by heights. -/
theorem wordMass_eq {N a b : ℕ} (hN : N = a + b) :
    wordMass N = ∑ m ∈ Finset.range (min a b + 1), 2 ^ m * cutMass a b m := by
  have h := sum_stackAt_eq hN fun _ ↦ True
  simp only [and_true, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [← h, wordMass]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hs
  · rfl
  · have hnone : run [] ((List.ofFn w).take a) = none := by
      rcases h1 : run [] ((List.ofFn w).take a) with _ | s
      · rfl
      · exact absurd ⟨s, h1, trivial⟩ hs
    rw [← List.take_append_drop a (List.ofFn w), amp_append, hnone]
    simp

/-- **Small heights are rare.** The words whose stack after `a` letters is lower than `h` carry at
most the fraction `2 ^ h / 2 ^ M` of the weight, where `M = min a b` is the largest height. -/
theorem sum_stackAt_length_lt_le {N a b h : ℕ} (hN : N = a + b) (hh : h ≤ min a b) :
    2 ^ (min a b - h) * ∑ w : Fin N → Letter, (if ∃ s, stackAt a w = some s ∧ s.length < h then
      amp [] (List.ofFn w) ^ 2 else 0) ≤ wordMass N := by
  set M := min a b with hM
  have hsum : ∑ w : Fin N → Letter, (if ∃ s, stackAt a w = some s ∧ s.length < h then
      amp [] (List.ofFn w) ^ 2 else 0) ≤ 2 ^ h * cutMass a b M := by
    rw [sum_stackAt_eq hN]
    simp only [List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    calc ∑ m ∈ (Finset.range (M + 1)).filter (· < h), 2 ^ m * cutMass a b m
        ≤ ∑ m ∈ Finset.range h, (2 : ℝ) ^ m * cutMass a b M := by
          have hr : (Finset.range (M + 1)).filter (· < h) = Finset.range h := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hr]
          refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (cutMass_mono (by rw [Finset.mem_range] at hm; omega) (min_le_left _ _)
              (min_le_right _ _)) (by positivity)
      _ = (2 ^ h - 1) * cutMass a b M := by
          rw [← Finset.sum_mul]
          congr 1
          clear hh
          induction h with
          | zero => simp
          | succ h ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (cutMass_nonneg _ _ _)
  calc _ ≤ 2 ^ (M - h) * (2 ^ h * cutMass a b M) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 ^ M * cutMass a b M := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hh]
    _ ≤ wordMass N := by
        rw [wordMass_eq hN]
        exact Finset.single_le_sum (f := fun m ↦ (2 : ℝ) ^ m * cutMass a b m)
          (fun m _ ↦ mul_nonneg (by positivity) (cutMass_nonneg _ _ _))
          (Finset.mem_range.mpr (Nat.lt_succ_self M))

/-- **Colours are uniform.** The words whose stack after `a` letters has at least `k` brackets, the
top `k` with given colours, carry at most the fraction `2⁻ᵏ` of the weight. -/
theorem sum_stackAt_take_le {N a b k : ℕ} (hN : N = a + b) (c : List Bool) :
    2 ^ k * ∑ w : Fin N → Letter, (if ∃ s, stackAt a w = some s ∧ k ≤ s.length ∧ s.take k = c then
      amp [] (List.ofFn w) ^ 2 else 0) ≤ wordMass N := by
  classical
  rw [sum_stackAt_eq hN, wordMass_eq hN, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (cutMass_nonneg _ _ _)
  rcases lt_or_ge m k with hm | hm
  · rw [Finset.filter_false_of_mem (by simp; omega)]
    simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hcard : (Finset.univ.filter fun x : Fin (k + r) → Bool ↦
        k ≤ (List.ofFn x).length ∧ (List.ofFn x).take k = c).card ≤ 2 ^ r := by
      have h1 : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
      rw [← h1]
      refine Finset.card_le_card_of_injOn (fun x i ↦ x (Fin.natAdd k i)) (by simp) ?_
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have h2 := hx.2.trans hy.2.symm
      funext i
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ congrFun hxy i) i
      have h3 := congrArg (fun l : List Bool ↦ l[i.val]?) h2
      have h4 : i.val < k + r := by omega
      simp only [List.getElem?_take, i.isLt, ite_true, List.getElem?_ofFn, h4, dite_true,
        Option.some.injEq] at h3
      exact h3
    calc (2 : ℝ) ^ k * _ ≤ 2 ^ k * 2 ^ r :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      _ = 2 ^ (k + r) := (pow_add _ _ _).symm

end Motzkin
