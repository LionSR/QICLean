/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Logic.Function.Iterate
public import QICLean.Kraus.Wielandt.Shitov.WordLanguage
import Mathlib.Algebra.Order.Algebra

/-!
# Periodic continuations of persistent words

Suppose every word can be extended on the right, and a block of `h`
letters determines the next letter. Repeated extension then follows a
map on the finite set of length-`h` words. The first repeat in an orbit
bounds the sum of the lengths of the transient and of the period.

Adapted from TNLean, `TNLean/Wielandt/Shitov/Periodicity.lean`, at commit
`314cfa264f6e8cb7ec1cc4d99526c266e83267fd` (Apache-2.0).
-/

@[expose] public section

namespace Wielandt.WordLanguage

open Function

variable {ι : Type*} {L : Set (List ι)}

/-- The concatenation of `m` copies of a word. -/
def repeatWord (w : List ι) (m : ℕ) : List ι :=
  (List.replicate m w).flatten

/-- Zero repetitions of a word give the empty word. -/
@[simp] theorem repeatWord_zero (w : List ι) : repeatWord w 0 = [] := rfl

/-- One additional repetition prepends a copy of the word. -/
theorem repeatWord_succ (w : List ι) (m : ℕ) :
    repeatWord w (m + 1) = w ++ repeatWord w m := rfl

/-- The length of `m` repetitions of a word is `m` times its length. -/
@[simp] theorem length_repeatWord (w : List ι) (m : ℕ) :
    (repeatWord w m).length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih => rw [repeatWord_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

variable {h : ℕ}

private noncomputable def nextLetter
    (hext : ∀ w ∈ L, ∃ a : ι, w ++ [a] ∈ L) (s : wordsAt L h) : ι :=
  (hext s.val s.property.2).choose

private theorem append_nextLetter_mem
    (hext : ∀ w ∈ L, ∃ a : ι, w ++ [a] ∈ L) (s : wordsAt L h) :
    s.val ++ [nextLetter hext s] ∈ L :=
  (hext s.val s.property.2).choose_spec

private noncomputable def nextState (hL : FactorClosed L)
    (hext : ∀ w ∈ L, ∃ a : ι, w ++ [a] ∈ L) (s : wordsAt L h) : wordsAt L h :=
  ⟨(s.val ++ [nextLetter hext s]).drop 1,
    ⟨by simp [s.property.1], hL.drop (append_nextLetter_mem hext s) 1⟩⟩

private def output {σ : Type*} (f : σ → σ) (a : σ → ι) : ℕ → σ → List ι
  | 0, _ => []
  | n + 1, s => a s :: output f a n (f s)

private theorem length_output {σ : Type*} (f : σ → σ) (a : σ → ι) (n : ℕ) (s : σ) :
    (output f a n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [output, ih]

private theorem output_add {σ : Type*} (f : σ → σ) (a : σ → ι)
    (m n : ℕ) (s : σ) :
    output f a (m + n) s = output f a m s ++ output f a n (f^[m] s) := by
  induction m generalizing s with
  | zero => simp [output]
  | succ m ih => simp [Nat.succ_add, output, iterate_succ_apply, ih]

private theorem output_period {σ : Type*} (f : σ → σ) (a : σ → ι)
    (r : ℕ) (s : σ) (hs : f^[r] s = s) (m : ℕ) :
    output f a (r * m) s = repeatWord (output f a r s) m := by
  induction m with
  | zero => simp [output]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (r * m) r, output_add, hs, ih, repeatWord_succ]

private theorem agrees_nextLetter (hL : FactorClosed L) (hs : Steady L h (h + 1))
    (hext : ∀ w ∈ L, ∃ a : ι, w ++ [a] ∈ L) (s : wordsAt L h)
    (u : List ι) {a : ι} (hu : u ++ s.val ++ [a] ∈ L) :
    a = nextLetter hext s := by
  have ha : s.val ++ [a] ∈ L := by
    have hh := hL.drop hu u.length
    simpa [List.append_assoc] using hh
  have hlen (b : ι) : (s.val ++ [b]).length = h + 1 := by simp [s.property.1]
  have heq := steady_iff.mp hs (s.val ++ [a]) ⟨hlen a, ha⟩
    (s.val ++ [nextLetter hext s]) ⟨hlen _, append_nextLetter_mem hext s⟩
  have htake (b : ι) : (s.val ++ [b]).take h = s.val := by
    calc
      _ = (s.val ++ [b]).take s.val.length :=
          congrArg (fun n => (s.val ++ [b]).take n) s.prop.1.symm
      _ = s.val := List.take_append_length
  have hh := heq ((htake a).trans (htake _).symm)
  rw [List.take_of_length_le (hlen a).le, List.take_of_length_le (hlen _).le] at hh
  simpa using hh

private theorem append_output_mem (hL : FactorClosed L) (hs : Steady L h (h + 1))
    (hext : ∀ w ∈ L, ∃ a : ι, w ++ [a] ∈ L)
    (n : ℕ) (u : List ι) (s : wordsAt L h) (hu : u ++ s.val ∈ L) :
    u ++ s.val ++ output (nextState hL hext) (nextLetter hext) n s ∈ L := by
  induction n generalizing u s with
  | zero => simpa [output] using hu
  | succ n ih =>
    obtain ⟨a, ha⟩ := hext (u ++ s.val) hu
    have heq := agrees_nextLetter hL hs hext s u ha
    rw [heq] at ha
    let v := s.val ++ [nextLetter hext s]
    let u' := u ++ v.take 1
    have hu' : u' ++ (nextState hL hext s).val ∈ L := by
      change (u ++ v.take 1) ++ v.drop 1 ∈ L
      rw [List.append_assoc, List.take_append_drop]
      simpa only [v, ← List.append_assoc] using ha
    have hh := ih u' (nextState hL hext s) hu'
    change (u ++ v.take 1) ++ v.drop 1 ++
      output (nextState hL hext) (nextLetter hext) n (nextState hL hext s) ∈ L at hh
    rw [show (u ++ v.take 1) ++ v.drop 1 = u ++ v by
      rw [List.append_assoc, List.take_append_drop]] at hh
    simpa only [v, output, List.append_assoc, List.singleton_append] using hh

private theorem exists_repeat_iterate {σ : Type*} [Finite σ] (f : σ → σ) (s : σ) :
    ∃ t r : ℕ, 0 < r ∧ t + r ≤ Nat.card σ ∧ f^[r] (f^[t] s) = f^[t] s := by
  let g (i : Fin (Nat.card σ + 1)) := f^[i.val] s
  have hn : ¬ Function.Injective g := by
    intro hg
    have hc := Nat.card_le_card_of_injective g hg
    simp at hc
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hn
  suffices ∀ i j : Fin (Nat.card σ + 1), i < j → g i = g j →
      ∃ t r : ℕ, 0 < r ∧ t + r ≤ Nat.card σ ∧ f^[r] (f^[t] s) = f^[t] s by
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h heq
    · exact this j i h heq.symm
  intro i j hij h
  refine ⟨i.val, j.val - i.val, by exact Nat.sub_pos_of_lt hij, by omega, ?_⟩
  rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega]
  exact h.symm

/-- A deterministic language closed under factors has an indefinitely
repeatable continuation at each head. The transient and period together
have length at most the number of length-`h` words. -/
theorem exists_periodic_continuation (hL : FactorClosed L) (hs : Steady L h (h + 1))
    (hext : ∀ w ∈ L, ∃ a : ι, w ++ [a] ∈ L) [Finite (wordsAt L h)] (s : wordsAt L h) :
    ∃ u ρ : List ι, u.take h = s.val ∧ h ≤ u.length ∧ 0 < ρ.length ∧
      u.length + ρ.length ≤ h + Nat.card (wordsAt L h) ∧
      ∀ m : ℕ, u ++ repeatWord ρ m ∈ L := by
  let f : wordsAt L h → wordsAt L h := nextState hL hext
  let a : wordsAt L h → ι := nextLetter hext
  obtain ⟨t, r, hr, htr, heq⟩ := exists_repeat_iterate f s
  refine ⟨s.val ++ output f a t s, output f a r (f^[t] s), ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ = (s.val ++ output f a t s).take s.val.length :=
        congrArg (fun n => (s.val ++ output f a t s).take n) s.property.1.symm
      _ = s.val := List.take_append_length
  · simp [s.property.1]
  · simpa [length_output] using hr
  · simpa only [List.length_append, s.prop.1, length_output, Nat.add_assoc, Nat.add_le_add_iff_left]
      using htr
  · intro m
    have hm := append_output_mem hL hs hext (t + r * m) [] s (by simpa using s.property.2)
    simpa only [List.nil_append, f, a, output_add, output_period _ _ _ _ heq, List.append_assoc]
      using hm

end Wielandt.WordLanguage
