/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.OffCentre
public import QICLean.ManyBody.Hamiltonian.Motzkin.RingLayers

/-!
# A Motzkin word on a ring cut by an interval

A Motzkin word on a ring of `N` sites, read from the site `z`, is cut into three parts of lengths
`a`, `b`, `c`, such that the middle part covers one side of a bipartition of the ring and the
outer parts the other side. If `a` and `c` differ by at least `2 k`, then `k` colours are shared
between the two sides, except on words of weight at most `2⁻ᵏ`.

## Main results

* `Motzkin.cutColours_eq_of_middle`, `Motzkin.cutColours_eq_of_outer` — the shared colours are
  determined by either side.
* `Motzkin.sum_notHigh_le`, `Motzkin.sum_cutColours_le` — the weights of the exceptional words and
  of the words with given shared colours.
-/

@[expose] public section

namespace Motzkin

open Letter

variable {N : ℕ}

theorem run_append_word (s : List Bool) (u v : List Letter) :
    run s (u ++ v) = (run s u).elim none fun t ↦ run t v := by
  induction u generalizing s with
  | nil => simp [run]
  | cons a u ih =>
    simp only [List.cons_append, run]
    cases step s a with
    | none => rfl
    | some t => simp [ih]

/-- The stacks at the two cuts of a word with nonzero amplitude. -/
theorem exists_stacks {w : Fin N → Letter} (hw : amp [] (List.ofFn w) ≠ 0) (a b : ℕ) :
    ∃ s s', stackAt a w = some s ∧ stackAt (a + b) w = some s' ∧
      run s (((List.ofFn w).drop a).take b) = some s' ∧
      amp s' ((List.ofFn w).drop (a + b)) ≠ 0 := by
  have h1 : (List.ofFn w).take (a + b) =
      (List.ofFn w).take a ++ ((List.ofFn w).drop a).take b := by
    rw [List.take_add]
  have h2 := hw
  rw [← List.take_append_drop (a + b) (List.ofFn w), amp_append] at h2
  cases hs' : run [] ((List.ofFn w).take (a + b)) with
  | none => simp [hs'] at h2
  | some s' =>
    have h3 := hs'
    rw [h1, run_append_word] at h3
    cases hs : run [] ((List.ofFn w).take a) with
    | none => simp [hs] at h3
    | some s =>
      rw [hs, Option.elim_some] at h3
      rw [hs', Option.elim_some] at h2
      exact ⟨s, s', hs, hs', h3, right_ne_zero_of_mul h2⟩

/-- The position at which the shared colours are read: after the first part when it is the longer
of the outer parts, and before the last part otherwise. -/
def cutPosition (dir : Bool) (a b : ℕ) : ℕ := if dir then a else a + b

/-- The height above which the middle part determines the top `k` colours. -/
def cutHeight (dir : Bool) (a c k : ℕ) : ℕ := if dir then c + k else a + k

/-- The word is high at the cut. -/
def IsHigh (dir : Bool) (a b c k : ℕ) (w : Fin N → Letter) : Prop :=
  ∃ s, stackAt (cutPosition dir a b) w = some s ∧ cutHeight dir a c k ≤ s.length

/-- The top `k` colours at the cut. -/
def cutColours (dir : Bool) (a b k : ℕ) (w : Fin N → Letter) : Option (List Bool) :=
  (stackAt (cutPosition dir a b) w).map (List.take k)

/-- The middle part determines the shared colours, also for words cut at different places. -/
theorem cutColours_eq_of_middle (dir : Bool) {a b c a' c' k : ℕ} (hN : N = a + b + c)
    (hN' : N = a' + b + c') {w w' : Fin N → Letter} (hw : amp [] (List.ofFn w) ≠ 0)
    (hw' : amp [] (List.ofFn w') ≠ 0) (h : IsHigh dir a b c k w) (h' : IsHigh dir a' b c' k w')
    (hmid : ((List.ofFn w).drop a).take b = ((List.ofFn w').drop a').take b) :
    cutColours dir a b k w = cutColours dir a' b k w' := by
  obtain ⟨s, s1, hs, hs1, hr, hz⟩ := exists_stacks hw a b
  obtain ⟨t, t1, ht, ht1, hr', hz'⟩ := exists_stacks hw' a' b
  rw [← hmid] at hr'
  have hl := length_le_of_amp_ne_zero hz
  have hl' := length_le_of_amp_ne_zero hz'
  have hb := length_le_of_run hs
  have hb' := length_le_of_run ht
  simp only [List.length_drop, List.length_ofFn, List.length_take, List.length_nil] at hl hl' hb hb'
  obtain ⟨r, hr1, hr2⟩ := h
  obtain ⟨r', hr1', hr2'⟩ := h'
  cases dir with
  | true =>
    simp only [cutPosition, cutHeight, cutColours, ite_true] at *
    obtain rfl : s = r := Option.some.inj (hs.symm.trans hr1)
    obtain rfl : t = r' := Option.some.inj (ht.symm.trans hr1')
    rw [hs, ht, Option.map_some, Option.map_some,
      take_eq_of_run hr hr' (by omega) (by omega)]
  | false =>
    simp only [cutPosition, cutHeight, cutColours, Bool.false_eq_true, ite_false] at *
    obtain rfl : s1 = r := Option.some.inj (hs1.symm.trans hr1)
    obtain rfl : t1 = r' := Option.some.inj (ht1.symm.trans hr1')
    rw [hs1, ht1, Option.map_some, Option.map_some,
      take_run_eq hr hr' (by omega) (by omega)]

/-- The outer parts determine the shared colours. -/
theorem cutColours_eq_of_outer (dir : Bool) {a b k : ℕ} {w w' : Fin N → Letter}
    (hw : amp [] (List.ofFn w) ≠ 0) (hw' : amp [] (List.ofFn w') ≠ 0)
    (h1 : (List.ofFn w).take a = (List.ofFn w').take a)
    (h2 : (List.ofFn w).drop (a + b) = (List.ofFn w').drop (a + b)) :
    cutColours dir a b k w = cutColours dir a b k w' := by
  obtain ⟨s, s1, hs, hs1, hr, hz⟩ := exists_stacks hw a b
  obtain ⟨t, t1, ht, ht1, hr', hz'⟩ := exists_stacks hw' a b
  cases dir with
  | true => simp only [cutColours, cutPosition, ite_true, stackAt, h1]
  | false =>
    simp only [cutColours, cutPosition, Bool.false_eq_true, ite_false]
    rw [← h2] at hz'
    rw [hs1, ht1, stack_unique hz hz']

/-- The condition on the lengths: the outer parts differ by at least `2 k`, in the direction
`dir`, and the middle part has at least `2 k` letters. -/
def CutLengths (dir : Bool) (a b c k : ℕ) : Prop :=
  2 * k ≤ b ∧ if dir then c + 2 * k ≤ a else a + 2 * k ≤ c

open Classical in
/-- The words that are not high at the cut carry little weight. -/
theorem sum_notHigh_le (dir : Bool) {a b c k : ℕ} (hN : N = a + b + c)
    (h : CutLengths dir a b c k) :
    2 ^ k * ∑ w : Fin N → Letter, (if ¬ IsHigh dir a b c k w then
      amp [] (List.ofFn w) ^ 2 else 0) ≤ wordMass N := by
  obtain ⟨hb, h⟩ := h
  -- the split of the length at the position of the cut
  obtain ⟨a₁, b₁, hN₁, hpos, hh, hk⟩ : ∃ a₁ b₁, N = a₁ + b₁ ∧ cutPosition dir a b = a₁ ∧
      cutHeight dir a c k ≤ min a₁ b₁ ∧ k ≤ min a₁ b₁ - cutHeight dir a c k := by
    cases dir with
    | true =>
      simp only [ite_true] at h
      exact ⟨a, b + c, by omega, rfl, by simp only [cutHeight, ite_true]; omega,
        by simp only [cutHeight, ite_true]; omega⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      exact ⟨a + b, c, by omega, rfl,
        by simp only [cutHeight, Bool.false_eq_true, ite_false]; omega,
        by simp only [cutHeight, Bool.false_eq_true, ite_false]; omega⟩
  refine le_trans ?_ (sum_stackAt_length_lt_le hN₁ hh)
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) (Finset.sum_le_sum fun w _ ↦ ?_)
    (Finset.sum_nonneg fun w _ ↦ by split_ifs <;> positivity) (by positivity)
  split_ifs with h1 h2 h2
  · positivity
  · rfl
  · rfl
  · by_cases h0 : amp [] (List.ofFn w) = 0
    · rw [h0]; norm_num
    · refine absurd ?_ h2
      have hstack : ∃ s, stackAt a₁ w = some s := by
        obtain ⟨s, s', hs, hs', -, -⟩ := exists_stacks h0 a b
        rw [← hpos]
        cases dir with
        | true => exact ⟨s, hs⟩
        | false => exact ⟨s', hs'⟩
      obtain ⟨s, hs⟩ := hstack
      refine ⟨s, hs, ?_⟩
      by_contra h3
      exact h1 ⟨s, by rw [hpos]; exact hs, by omega⟩

open Classical in
/-- The high words with given shared colours carry little weight. -/
theorem sum_cutColours_le (dir : Bool) {a b c k : ℕ} (hN : N = a + b + c)
    (s : Option (List Bool)) :
    2 ^ k * ∑ w : Fin N → Letter, (if IsHigh dir a b c k w ∧ cutColours dir a b k w = s then
      amp [] (List.ofFn w) ^ 2 else 0) ≤ wordMass N := by
  obtain ⟨a₁, b₁, hN₁, hpos⟩ : ∃ a₁ b₁, N = a₁ + b₁ ∧ cutPosition dir a b = a₁ := by
    cases dir with
    | true => exact ⟨a, b + c, by omega, rfl⟩
    | false => exact ⟨a + b, c, by omega, rfl⟩
  cases s with
  | none =>
    rw [Finset.sum_eq_zero, mul_zero]
    · exact wordMass_nonneg N
    · intro w _
      refine ite_eq_right ?_
      rintro ⟨⟨s, hs, -⟩, h⟩
      simp [cutColours, hs] at h
  | some s =>
    refine le_trans ?_ (sum_stackAt_take_le (k := k) hN₁ s)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
    split_ifs with h1 h2 h2
    · rfl
    · refine absurd ?_ h2
      obtain ⟨⟨r, hr, hl⟩, h⟩ := h1
      refine ⟨r, by rw [← hpos]; exact hr, ?_, ?_⟩
      · refine le_trans ?_ hl
        cases dir <;> simp [cutHeight]
      · simpa [cutColours, hr] using h
    · positivity
    · rfl

end Motzkin
