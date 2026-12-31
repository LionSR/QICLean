/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting identities for subsets of the cube

Subsets of the eight vertices `j = j₀ + 2 j₁ + 4 j₂` of the cube `{0,1}³` are encoded by the
natural numbers `m < 256` whose binary digits mark their elements. Four vertices form a plane if
their bitwise sum vanishes; a set of vertices is independent if it lies in a set of four vertices
that is not a plane.

For a subset `m` let `excess m` be `1`, `6` or `21` if `m` has six, seven or eight elements and `0`
otherwise. This file verifies two finite facts, by evaluation in the kernel.

* `CubeCertificate.balance` is an inclusion–exclusion identity: the indicator of the empty set is a
  signed sum over the independent sets `K ⊆ m`, plus the number of planes contained in `m`, minus
  the number of pairs of a plane in `m` and a further vertex of `m`, plus `excess m`.
* `CubeCertificate.excess_bound`: for each of thirty orderings of the vertices, `excess m` is
  at most a signed count of the four-element sets contained in `m` that are obtained greedily from
  the ordering with at most two vertices deleted, with equality if `m` contains, with any three
  vertices of a plane, the vertex of that plane that is largest in the ordering.

They are the combinatorial part of the bound on the stabilizer purity for Schmidt spectra with
steps at the ranks `2^n - 2^k`.
-/

@[expose] public section

namespace CubeCertificate

/-- The set `K` is contained in the set `m`. -/
def has (m K : ℕ) : Bool := Nat.beq (Nat.land m K) K

/-- The number of sets in a list that are contained in `m`. -/
def count (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | K :: r => bif has m K then Nat.succ (count m r) else count m r

/-- The number of elements of `m`. -/
def card (m : ℕ) : ℕ := count m [1, 2, 4, 8, 16, 32, 64, 128]

/-- The value `∑ (-1)^{|K|}` over the sets `K ⊆ m` with at least six elements. -/
def excess (m : ℕ) : ℕ :=
  match card m with
  | 6 => 1
  | 7 => 6
  | 8 => 21
  | _ => 0

/-! ### Greedy sets -/

/-- The first element of a list different from `e`, as a set. -/
def firstNe (e : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: r => bif Nat.beq d e then firstNe e r else Nat.pow 2 d

/-- The first three elements of a list with the first further one outside their plane. -/
def greedy : List ℕ → ℕ
  | a :: b :: c :: r =>
    Nat.pow 2 a + Nat.pow 2 b + Nat.pow 2 c + firstNe (Nat.xor (Nat.xor a b) c) r
  | _ => 0

/-- The lists obtained by deleting one element. -/
def deleteOne : List ℕ → List (List ℕ)
  | [] => []
  | a :: r => r :: (deleteOne r).map (a :: ·)

/-- The lists obtained by deleting two elements. -/
def deleteTwo : List ℕ → List (List ℕ)
  | [] => []
  | a :: r => deleteOne r ++ (deleteTwo r).map (a :: ·)

/-- The greedy sets counted with a positive sign. -/
def greedyPos (ρ : List ℕ) : List ℕ := greedy ρ :: (deleteTwo ρ).map greedy

/-- The greedy sets counted with a negative sign. -/
def greedyNeg (ρ : List ℕ) : List ℕ := (deleteOne ρ).map greedy

/-! ### Sets closed under the largest element of a plane -/

/-- The planes through `a`, `b` and a later vertex `c` whose fourth vertex is later than `c`, as the
pairs of the set `{a, b, c}` and the fourth vertex. -/
def planesThrough₂ (a b : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | c :: r =>
    (bif r.any (Nat.beq (Nat.xor (Nat.xor a b) c)) then
      [(Nat.pow 2 a + Nat.pow 2 b + Nat.pow 2 c, Nat.pow 2 (Nat.xor (Nat.xor a b) c))] else []) ++
      planesThrough₂ a b r

/-- The planes whose first vertex in the ordering is `a`. -/
def planesThrough (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: r => planesThrough₂ a b r ++ planesThrough a r

/-- The planes, as pairs of their first three vertices and the last one in the ordering. -/
def orderedPlanes : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: r => planesThrough a r ++ orderedPlanes r

/-- The set `m` contains the second member of a pair if it contains the first one. -/
def closed (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: r => (bif has m q.1 then has m q.2 else true) && closed m r

/-! ### The bound on the excess -/

/-- The orderings of the vertices that begin with `0, 1, 2`, in which `4` comes before `5, 6, 7`. -/
def orders : List (List ℕ) :=
  [[5, 6, 7], [5, 7, 6], [6, 5, 7], [6, 7, 5], [7, 5, 6], [7, 6, 5]].flatMap fun p ↦
    [0, 1, 2, 3, 4].map fun i ↦ [0, 1, 2] ++ (4 :: p).insertIdx i 3

/-- The bound on the excess of `m`, with equality for closed sets. -/
def checkExcess (P N : List ℕ) (Q : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  Nat.ble (excess m + count m N) (count m P) &&
    (bif closed m Q then Nat.beq (excess m + count m N) (count m P) else true)

/-- A Boolean statement holds for all numbers below a bound. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => f m && allBelow f m

theorem of_allBelow {f : ℕ → Bool} {N : ℕ} (h : allBelow f N = true) {m : ℕ} (hm : m < N) :
    f m = true := by
  induction N with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | rfl
    · exact ih h.2 h'
    · exact h.1

theorem has_iff {m K : ℕ} : has m K = true ↔ ∀ i, K.testBit i = true → m.testBit i = true := by
  constructor
  · intro h i hi
    have := congrArg (Nat.testBit · i) (Nat.eq_of_beq_eq_true h)
    change (Nat.land m K).testBit i = K.testBit i at this
    rw [show Nat.land m K = m &&& K from rfl, Nat.testBit_and, hi, Bool.and_true] at this
    exact this
  · intro h
    have : m &&& K = K := by
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_and]
      cases hK : K.testBit i with
      | false => rw [Bool.and_false]
      | true => rw [h i hK, Bool.and_true]
    rw [has, show Nat.land m K = m &&& K from rfl, this]
    exact Nat.beq_refl K

/-! ### Fast verification helpers -/

private structure Bits8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool

private def Bits8.ofNat (m : ℕ) : Bits8 :=
  ⟨m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3,
   m.testBit 4, m.testBit 5, m.testBit 6, m.testBit 7⟩

private def Bits8.get (x : Bits8) : ℕ → Bool
  | 0 => x.b0 | 1 => x.b1 | 2 => x.b2 | 3 => x.b3
  | 4 => x.b4 | 5 => x.b5 | 6 => x.b6 | _ => x.b7

private theorem Bits8.get_ofNat (m : ℕ) : ∀ {i : ℕ}, i < 8 → (Bits8.ofNat m).get i = m.testBit i
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

private def Bits8.card (x : Bits8) : ℕ :=
  (bif x.b0 then 1 else 0) + (bif x.b1 then 1 else 0) +
  (bif x.b2 then 1 else 0) + (bif x.b3 then 1 else 0) +
  (bif x.b4 then 1 else 0) + (bif x.b5 then 1 else 0) +
  (bif x.b6 then 1 else 0) + (bif x.b7 then 1 else 0)

private def Bits8.excess (x : Bits8) : ℕ :=
  match x.card with
  | 6 => 1 | 7 => 6 | 8 => 21 | _ => 0

private def allBool (f : Bool → Bool) : Bool := f false && f true

private theorem of_allBool {f : Bool → Bool} (h : allBool f = true) (b : Bool) : f b = true := by
  rw [allBool, Bool.and_eq_true] at h
  cases b <;> [exact h.1; exact h.2]

private def Bits8.all (f : Bits8 → Bool) : Bool :=
  allBool fun b0 ↦ allBool fun b1 ↦ allBool fun b2 ↦ allBool fun b3 ↦
  allBool fun b4 ↦ allBool fun b5 ↦ allBool fun b6 ↦ allBool fun b7 ↦
    f ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

private theorem Bits8.of_all {f : Bits8 → Bool} (h : Bits8.all f = true) (x : Bits8) :
    f x = true := by
  cases x with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
    exact of_allBool (of_allBool (of_allBool (of_allBool
      (of_allBool (of_allBool (of_allBool (of_allBool h b0) b1) b2) b3) b4) b5) b6) b7

private def insInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: r => bif Nat.ble x y then x :: y :: r else y :: insInsert x r

private def insSort : List ℕ → List ℕ
  | [] => []
  | x :: r => insInsert x (insSort r)

private theorem count_cons (m x : ℕ) (l : List ℕ) :
    count m (x :: l) = (bif has m x then 1 else 0) + count m l := by
  rw [count]; cases has m x <;> simp [Nat.add_comm]

private theorem count_insInsert (m x : ℕ) : ∀ l : List ℕ,
    count m (insInsert x l) = count m (x :: l)
  | [] => rfl
  | y :: r => by
    rw [insInsert]
    cases Nat.ble x y
    · simp only [Bool.cond_false, count_cons, count_insInsert m x r, Nat.add_left_comm]
    · rfl

private theorem count_insSort (m : ℕ) : ∀ l : List ℕ, count m (insSort l) = count m l
  | [] => rfl
  | x :: r => by rw [insSort, count_insInsert, count_cons, count_insSort m r, ← count_cons]

private theorem count_eq_of_insSort_eq {l₁ l₂ : List ℕ} (h : insSort l₁ = insSort l₂) (m : ℕ) :
    count m l₁ = count m l₂ := by
  rw [← count_insSort, h, count_insSort]

private theorem count_append (m : ℕ) : ∀ l₁ l₂ : List ℕ,
    count m (l₁ ++ l₂) = count m l₁ + count m l₂
  | [], _ => by simp [count]
  | x :: r, l₂ => by
    simp only [List.cons_append, count_cons, count_append m r l₂, Nat.add_assoc]

private theorem count_replicate (m K : ℕ) : ∀ w : ℕ,
    count m (List.replicate w K) = bif has m K then w else 0
  | 0 => by cases has m K <;> rfl
  | w + 1 => by
    rw [List.replicate_succ, count_cons, count_replicate m K w]
    cases has m K <;> simp [Nat.add_comm]

private theorem has_pow_two (m i : ℕ) : has m (2 ^ i) = m.testBit i := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [has_iff]
  constructor
  · intro h; exact h i (by simp)
  · intro h k hk
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
    exact hk ▸ h

/-- Adding `2 ^ i` to a number below `2 ^ i` sets its bit `i` and keeps the others. -/
theorem _root_.Nat.testBit_add_two_pow_of_lt {k i : ℕ} (hk : k < 2 ^ i) (j : ℕ) :
    (k + 2 ^ i).testBit j = (k.testBit j || decide (i = j)) := by
  rw [Nat.add_comm, show 2 ^ i = 2 ^ i * 1 from (Nat.mul_one _).symm,
    Nat.testBit_two_pow_mul_add 1 hk j]
  split_ifs with hji
  · have : i ≠ j := by omega
    simp [this]
  · have hk0 : k.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
    rw [hk0, Bool.false_or]
    by_cases h : i = j
    · subst h; simp
    · have h1 : (1 : ℕ) < 2 ^ (j - i) := Nat.one_lt_two_pow (by omega)
      simp [h, Nat.testBit_lt_two_pow h1]

private theorem has_add_pow_of_lt (m : ℕ) {k i : ℕ} (hk : k < 2 ^ i) :
    has m (k + 2 ^ i) = (has m k && m.testBit i) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [Bool.and_eq_true, has_iff, has_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ h j (by rw [Nat.testBit_add_two_pow_of_lt hk, hj, Bool.true_or]),
      h i (by rw [Nat.testBit_add_two_pow_of_lt hk]; simp)⟩
  · rintro ⟨hk', hi⟩ j hj
    rw [Nat.testBit_add_two_pow_of_lt hk, Bool.or_eq_true, decide_eq_true_eq] at hj
    rcases hj with hj | rfl
    · exact hk' j hj
    · exact hi

private theorem card_eq_bits8 (m : ℕ) : card m = (Bits8.ofNat m).card := by
  have h0 : has m 1 = m.testBit 0 := has_pow_two m 0
  have h1 : has m 2 = m.testBit 1 := has_pow_two m 1
  have h2 : has m 4 = m.testBit 2 := has_pow_two m 2
  have h3 : has m 8 = m.testBit 3 := has_pow_two m 3
  have h4 : has m 16 = m.testBit 4 := has_pow_two m 4
  have h5 : has m 32 = m.testBit 5 := has_pow_two m 5
  have h6 : has m 64 = m.testBit 6 := has_pow_two m 6
  have h7 : has m 128 = m.testBit 7 := has_pow_two m 7
  rw [card]
  repeat rw [count_cons]
  rw [count, Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, Bits8.card, Bits8.ofNat]
  dsimp only
  omega

private theorem excess_eq_bits8 (m : ℕ) : excess m = (Bits8.ofNat m).excess := by
  rw [excess, Bits8.excess, card_eq_bits8]

private def bCount4 (x : Bits8) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b, c, d, w) :: r =>
    bif x.get a && x.get b && x.get c && x.get d then w + bCount4 x r else bCount4 x r

private def bClosed (x : Bits8) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a, b, c, e) :: r =>
    (bif x.get a && x.get b && x.get c then x.get e else true) && bClosed x r

private def bCheckOne (x : Bits8) (e : ℕ) (D : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (Q : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let c := bCount4 x D
  if Nat.beq e c then true else Nat.ble e c && !bClosed x Q

private def expand4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (a, b, c, d, w) :: r => List.replicate w (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) ++ expand4 r

private def planes4 : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b, c, e) :: r => (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e) :: planes4 r

private def validD (D : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  D.all fun (a, b, c, d, _) ↦
    Nat.blt a b && Nat.blt b c && Nat.blt c d && Nat.blt d 8

private def validQ (Q : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  Q.all fun (a, b, c, e) ↦
    Nat.blt a b && Nat.blt b c && Nat.blt c 8 && Nat.blt e 8

private theorem has_sum3 (m : ℕ) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 8) :
    has m (2 ^ a + 2 ^ b + 2 ^ c) =
      ((Bits8.ofNat m).get a && (Bits8.ofNat m).get b && (Bits8.ofNat m).get c) := by
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
  have h2 : 2 ^ a + 2 ^ b < 2 ^ c := by
    have hbc' : 2 ^ b + 2 ^ b ≤ 2 ^ c := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) hbc
    omega
  rw [has_add_pow_of_lt m h2, has_add_pow_of_lt m h1, has_pow_two,
    Bits8.get_ofNat m (by omega), Bits8.get_ofNat m (by omega), Bits8.get_ofNat m hc]

private theorem has_sum4 (m : ℕ) {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < 8) :
    has m (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) =
      ((Bits8.ofNat m).get a && (Bits8.ofNat m).get b &&
        (Bits8.ofNat m).get c && (Bits8.ofNat m).get d) := by
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
  have h2 : 2 ^ a + 2 ^ b < 2 ^ c := by
    have : 2 ^ b + 2 ^ b ≤ 2 ^ c := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) hbc
    omega
  have h3 : 2 ^ a + 2 ^ b + 2 ^ c < 2 ^ d := by
    have : 2 ^ c + 2 ^ c ≤ 2 ^ d := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) hcd
    omega
  rw [has_add_pow_of_lt m h3, has_sum3 m hab hbc (by omega), Bits8.get_ofNat m hd]

private theorem count_expand4 (m : ℕ) : ∀ {D : List (ℕ × ℕ × ℕ × ℕ × ℕ)}, validD D = true →
    count m (expand4 D) = bCount4 (Bits8.ofNat m) D
  | [], _ => rfl
  | (a, b, c, d, w) :: r, hv => by
    simp only [validD, List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hv
    obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hd⟩, hr⟩ := hv
    rw [expand4, count_append, count_replicate, count_expand4 m hr, bCount4,
      has_sum4 m hab hbc hcd hd]
    cases (Bits8.ofNat m).get a && (Bits8.ofNat m).get b &&
      (Bits8.ofNat m).get c && (Bits8.ofNat m).get d <;> simp

private theorem closed_planes4 (m : ℕ) : ∀ {Q : List (ℕ × ℕ × ℕ × ℕ)}, validQ Q = true →
    closed m (planes4 Q) = bClosed (Bits8.ofNat m) Q
  | [], _ => rfl
  | (a, b, c, e) :: r, hv => by
    simp only [validQ, List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hv
    obtain ⟨⟨⟨⟨hab, hbc⟩, hc⟩, he⟩, hr⟩ := hv
    rw [planes4, closed, closed_planes4 m hr, bClosed, has_sum3 m hab hbc hc, has_pow_two,
      Bits8.get_ofNat m he]

private def ordersTable4a :
    List (List (ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)) := [
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,2), (0,1,3,5,1), (0,2,3,5,1),
      (1,2,3,5,1), (0,2,4,5,1), (1,2,4,5,1), (0,3,4,5,1), (1,3,4,5,1), (0,1,2,6,1), (0,1,4,6,1),
      (2,3,4,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,5,7), (2,3,4,5), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,2), (0,1,3,5,1), (0,2,3,5,1),
      (1,2,3,5,1), (0,2,4,5,1), (1,2,4,5,1), (0,3,4,5,1), (1,3,4,5,1), (0,1,2,6,1), (0,1,4,6,1),
      (2,3,4,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,5,7), (2,3,4,5), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,1), (1,2,3,4,1), (0,1,2,5,2), (0,1,3,5,1), (0,2,3,5,1),
      (1,2,3,5,1), (0,2,4,5,2), (1,2,4,5,2), (0,3,4,5,1), (1,3,4,5,1), (0,1,2,6,1), (0,1,4,6,1),
      (2,4,5,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,5,7), (2,4,5,3), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (0,2,3,4,1), (0,1,2,5,2), (1,2,3,5,1), (0,2,4,5,2), (1,2,4,5,2),
      (0,1,2,6,1), (0,1,4,6,2), (1,2,4,6,1), (0,1,5,6,1), (0,2,5,6,1), (0,4,5,6,1), (1,4,5,6,1),
      (2,4,5,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,5,6,3), (1,2,4,7),
      (1,2,5,6), (1,4,6,3), (1,3,5,7), (2,4,5,3), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,2,5,2), (0,2,4,5,2), (1,2,4,5,2), (0,1,2,6,1), (0,1,4,6,2), (1,2,4,6,1),
      (0,1,5,6,1), (0,2,5,6,1), (0,4,5,6,1), (1,4,5,6,1), (2,4,5,6,1), (0,1,4,7,1), (0,2,4,7,1),
      (1,2,5,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,4,7,3), (0,5,6,3), (1,2,4,7),
      (1,2,5,6), (1,4,6,3), (1,5,7,3), (2,4,5,3), (2,6,7,3), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,2), (0,1,3,5,1), (0,2,3,5,1),
      (1,2,3,5,1), (0,2,4,5,1), (1,2,4,5,1), (0,3,4,5,1), (1,3,4,5,1), (0,1,2,7,1), (0,1,4,7,1),
      (2,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,5,7), (2,3,4,5), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,2), (0,1,3,5,1), (0,2,3,5,1),
      (1,2,3,5,1), (0,2,4,5,1), (1,2,4,5,1), (0,3,4,5,1), (1,3,4,5,1), (0,1,2,7,1), (0,1,4,7,1),
      (2,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,5,7), (2,3,4,5), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,1), (1,2,3,4,1), (0,1,2,5,2), (0,1,3,5,1), (0,2,3,5,1),
      (1,2,3,5,1), (0,2,4,5,2), (1,2,4,5,2), (0,3,4,5,1), (1,3,4,5,1), (0,1,2,7,1), (0,1,4,7,1),
      (2,4,5,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,5,7), (2,4,5,3), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (1,2,3,4,1), (0,1,2,5,2), (0,2,3,5,1), (0,2,4,5,2), (1,2,4,5,2),
      (0,1,2,7,1), (0,1,4,7,2), (0,2,4,7,1), (0,1,5,7,1), (1,2,5,7,1), (0,4,5,7,1), (1,4,5,7,1),
      (2,4,5,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,5,7), (0,4,7,3), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,5,7,3), (2,4,5,3), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,2,5,2), (0,2,4,5,2), (1,2,4,5,2), (0,1,4,6,1), (1,2,4,6,1), (0,2,5,6,1),
      (0,1,2,7,1), (0,1,4,7,2), (0,2,4,7,1), (0,1,5,7,1), (1,2,5,7,1), (0,4,5,7,1), (1,4,5,7,1),
      (2,4,5,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,5,7), (0,4,7,3), (0,5,6,3), (1,2,4,7),
      (1,2,5,6), (1,4,6,3), (1,5,7,3), (2,4,5,3), (2,6,7,3), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,1), (0,2,4,5,1), (1,3,4,5,1),
      (0,1,2,6,2), (0,1,3,6,1), (0,2,3,6,1), (1,2,3,6,1), (0,1,4,6,1), (1,2,4,6,1), (0,3,4,6,1),
      (2,3,4,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,5,7), (2,3,4,5), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,1), (0,2,4,5,1), (1,3,4,5,1),
      (0,1,2,6,2), (0,1,3,6,1), (0,2,3,6,1), (1,2,3,6,1), (0,1,4,6,1), (1,2,4,6,1), (0,3,4,6,1),
      (2,3,4,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,5,7), (2,3,4,5), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (0,2,3,4,2), (1,2,3,4,1), (0,1,2,5,1), (0,2,4,5,1), (0,1,2,6,2),
      (0,1,3,6,1), (0,2,3,6,1), (1,2,3,6,1), (0,1,4,6,2), (1,2,4,6,2), (0,3,4,6,1), (2,3,4,6,1),
      (1,4,5,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,3,5,7), (2,3,4,5), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (0,2,3,4,1), (0,1,2,5,1), (0,2,4,5,2), (1,2,4,5,1), (0,1,2,6,2),
      (1,2,3,6,1), (0,1,4,6,2), (1,2,4,6,2), (0,1,5,6,1), (0,2,5,6,1), (0,4,5,6,1), (1,4,5,6,1),
      (2,4,5,6,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,3,4,7), (0,5,6,3), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,3,5,7), (2,4,5,3), (2,3,6,7), (4,5,6,7)]),
  ([
      (0,1,2,4,3), (0,1,2,5,1), (0,2,4,5,2), (1,2,4,5,1), (0,1,2,6,2), (0,1,4,6,2), (1,2,4,6,2),
      (0,1,5,6,1), (0,2,5,6,1), (0,4,5,6,1), (1,4,5,6,1), (2,4,5,6,1), (0,1,4,7,1), (0,2,4,7,1),
      (1,2,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,5,7), (0,4,7,3), (0,5,6,3), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,5,7,3), (2,4,5,3), (2,6,7,3), (4,5,6,7)])
]

private def ordersTable4b :
    List (List (ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)) := [
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,6,2), (0,1,3,6,1), (0,2,3,6,1),
      (1,2,3,6,1), (0,1,4,6,1), (1,2,4,6,1), (0,3,4,6,1), (2,3,4,6,1), (0,1,2,7,1), (0,2,4,7,1),
      (1,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,6,7), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,6,2), (0,1,3,6,1), (0,2,3,6,1),
      (1,2,3,6,1), (0,1,4,6,1), (1,2,4,6,1), (0,3,4,6,1), (2,3,4,6,1), (0,1,2,7,1), (0,2,4,7,1),
      (1,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,6,7), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (0,2,3,4,2), (1,2,3,4,1), (0,1,2,6,2), (0,1,3,6,1), (0,2,3,6,1),
      (1,2,3,6,1), (0,1,4,6,2), (1,2,4,6,2), (0,3,4,6,1), (2,3,4,6,1), (0,1,2,7,1), (0,2,4,7,1),
      (1,4,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,3,7,5), (2,3,4,5), (2,3,6,7), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,2,3,4,1), (1,2,3,4,1), (0,1,2,6,2), (0,1,3,6,1), (0,1,4,6,2), (1,2,4,6,2),
      (0,1,2,7,1), (0,1,4,7,1), (0,2,4,7,2), (0,2,6,7,1), (1,2,6,7,1), (0,4,6,7,1), (1,4,6,7,1),
      (2,4,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,3,7,5), (2,3,4,5), (2,6,7,3), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,2,4,5,1), (1,2,4,5,1), (0,1,2,6,2), (0,1,4,6,2), (1,2,4,6,2), (0,1,5,6,1),
      (0,1,2,7,1), (0,1,4,7,1), (0,2,4,7,2), (0,2,6,7,1), (1,2,6,7,1), (0,4,6,7,1), (1,4,6,7,1),
      (2,4,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,6,7), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,5,6,3), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,5,7,3), (2,4,5,3), (2,6,7,3), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,1), (1,2,4,5,1), (0,3,4,5,1),
      (0,1,2,7,2), (0,1,3,7,1), (0,2,3,7,1), (1,2,3,7,1), (0,1,4,7,1), (0,2,4,7,1), (1,3,4,7,1),
      (2,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,5,1), (1,2,4,5,1), (0,3,4,5,1),
      (0,1,2,7,2), (0,1,3,7,1), (0,2,3,7,1), (1,2,3,7,1), (0,1,4,7,1), (0,2,4,7,1), (1,3,4,7,1),
      (2,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (0,2,3,4,1), (1,2,3,4,2), (0,1,2,5,1), (1,2,4,5,1), (0,1,2,7,2),
      (0,1,3,7,1), (0,2,3,7,1), (1,2,3,7,1), (0,1,4,7,2), (0,2,4,7,2), (1,3,4,7,1), (2,3,4,7,1),
      (0,4,5,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (1,2,3,4,1), (0,1,2,5,1), (0,2,4,5,1), (1,2,4,5,2), (0,1,2,7,2),
      (0,2,3,7,1), (0,1,4,7,2), (0,2,4,7,2), (0,1,5,7,1), (1,2,5,7,1), (0,4,5,7,1), (1,4,5,7,1),
      (2,4,5,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,3,5,6), (1,2,4,7),
      (1,2,5,6), (1,3,4,6), (1,5,7,3), (2,4,5,3), (2,3,7,6), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,2,5,1), (0,2,4,5,1), (1,2,4,5,2), (0,1,4,6,1), (1,2,4,6,1), (0,1,2,7,2),
      (0,1,4,7,2), (0,2,4,7,2), (0,1,5,7,1), (1,2,5,7,1), (0,4,5,7,1), (1,4,5,7,1), (2,4,5,7,1),
      (0,2,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,5,6,3), (1,2,4,7),
      (1,2,5,6), (1,4,6,3), (1,5,7,3), (2,4,5,3), (2,6,7,3), (4,5,7,6)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,6,1), (1,2,4,6,1), (0,3,4,6,1),
      (0,1,2,7,2), (0,1,3,7,1), (0,2,3,7,1), (1,2,3,7,1), (0,1,4,7,1), (0,2,4,7,1), (1,3,4,7,1),
      (2,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,7,6), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,1,3,4,2), (0,2,3,4,2), (1,2,3,4,2), (0,1,2,6,1), (1,2,4,6,1), (0,3,4,6,1),
      (0,1,2,7,2), (0,1,3,7,1), (0,2,3,7,1), (1,2,3,7,1), (0,1,4,7,1), (0,2,4,7,1), (1,3,4,7,1),
      (2,3,4,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,3,4,7), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,7,6), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,1,3,4,1), (0,2,3,4,1), (1,2,3,4,2), (0,1,2,6,1), (1,2,4,6,1), (0,1,2,7,2),
      (0,1,3,7,1), (0,2,3,7,1), (1,2,3,7,1), (0,1,4,7,2), (0,2,4,7,2), (1,3,4,7,1), (2,3,4,7,1),
      (0,4,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,3,4,6), (1,3,7,5), (2,3,4,5), (2,3,7,6), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,2,3,4,1), (1,2,3,4,1), (0,1,2,6,1), (0,1,4,6,1), (1,2,4,6,2), (0,1,2,7,2),
      (0,1,3,7,1), (0,1,4,7,2), (0,2,4,7,2), (0,2,6,7,1), (1,2,6,7,1), (0,4,6,7,1), (1,4,6,7,1),
      (2,4,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,3,6,5), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,3,7,5), (2,3,4,5), (2,6,7,3), (4,6,7,5)]),
  ([
      (0,1,2,4,3), (0,2,4,5,1), (1,2,4,5,1), (0,1,2,6,1), (0,1,4,6,1), (1,2,4,6,2), (0,1,2,7,2),
      (0,1,4,7,2), (0,2,4,7,2), (0,1,5,7,1), (0,2,6,7,1), (1,2,6,7,1), (0,4,6,7,1), (1,4,6,7,1),
      (2,4,6,7,1)],
   [
      (0,1,2,3), (0,1,4,5), (0,1,7,6), (0,2,4,6), (0,2,7,5), (0,4,7,3), (0,5,6,3), (1,2,4,7),
      (1,2,6,5), (1,4,6,3), (1,5,7,3), (2,4,5,3), (2,6,7,3), (4,6,7,5)])
]

private def ordersTable4 :
    List (List (ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)) :=
  ordersTable4a ++ ordersTable4b

private theorem check_ordersTable :
    Nat.beq orders.length ordersTable4.length &&
    (orders.zip ordersTable4).all (fun (ρ, D, Q) ↦
      validD D && validQ Q &&
      (insSort (greedyPos ρ) == insSort (greedyNeg ρ ++ expand4 D)) &&
      (orderedPlanes ρ == planes4 Q)) = true := by
  decide +kernel

private theorem check_diffTable : Bits8.all (fun x ↦
    let e := x.excess
    ordersTable4.all fun (D, Q) ↦ bCheckOne x e D Q) = true := by
  decide +kernel

/-- **The bound on the excess**, with equality for closed sets. -/
theorem excess_bound {ρ : List ℕ} (hρ : ρ ∈ orders) {m : ℕ} (_hm : m < 256) :
    excess m + count m (greedyNeg ρ) ≤ count m (greedyPos ρ) ∧
      (closed m (orderedPlanes ρ) = true →
        excess m + count m (greedyNeg ρ) = count m (greedyPos ρ)) := by
  have htbl := check_ordersTable
  rw [Bool.and_eq_true] at htbl
  have hlen : orders.length = ordersTable4.length := Nat.eq_of_beq_eq_true htbl.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
  have hmem : (orders[i], ordersTable4[i]'(hlen ▸ hi)) ∈ orders.zip ordersTable4 := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip, ← hlen, Nat.min_self]; exact hi, by simp⟩
  have hentry := List.all_eq_true.mp htbl.2 _ hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hentry
  obtain ⟨⟨⟨hvD, hvQ⟩, hsort⟩, hQ⟩ := hentry
  have hcnt : count m (greedyPos orders[i]) =
      count m (greedyNeg orders[i]) + bCount4 (Bits8.ofNat m) (ordersTable4[i]'(hlen ▸ hi)).1 := by
    rw [count_eq_of_insSort_eq hsort, count_append, count_expand4 m hvD]
  have hcl : closed m (orderedPlanes orders[i]) =
      bClosed (Bits8.ofNat m) (ordersTable4[i]'(hlen ▸ hi)).2 := by
    rw [hQ, closed_planes4 m hvQ]
  have hchk := List.all_eq_true.mp (Bits8.of_all check_diffTable (Bits8.ofNat m))
    (ordersTable4[i]'(hlen ▸ hi)) (List.getElem_mem _)
  dsimp only [bCheckOne] at hchk
  rw [hcnt, hcl, excess_eq_bits8]
  set e := (Bits8.ofNat m).excess
  set c := bCount4 (Bits8.ofNat m) (ordersTable4[i]'(hlen ▸ hi)).1
  cases hec : Nat.beq e c
  · simp only [hec, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨?_, fun hc ↦ ?_⟩
    · rw [Nat.add_comm (count m _)]
      exact Nat.add_le_add_right (Nat.le_of_ble_eq_true hchk.1) _
    · rw [hchk.2] at hc
      exact absurd hc (by decide)
  · have hEq : e = c := Nat.eq_of_beq_eq_true hec
    rw [hEq]
    exact ⟨Nat.le_of_eq (Nat.add_comm _ _), fun _ ↦ Nat.add_comm _ _⟩

/-! ### Inclusion–exclusion -/

/-- The fourteen planes, each given by three vertices, its fourth vertex and the four vertices
outside it. -/
def planes : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 2, 3, 4, 5, 6, 7), (4, 5, 6, 7, 0, 1, 2, 3), (0, 1, 4, 5, 2, 3, 6, 7),
    (2, 3, 6, 7, 0, 1, 4, 5), (0, 1, 6, 7, 2, 3, 4, 5), (2, 3, 4, 5, 0, 1, 6, 7),
    (0, 2, 4, 6, 1, 3, 5, 7), (1, 3, 5, 7, 0, 2, 4, 6), (0, 2, 5, 7, 1, 3, 4, 6),
    (1, 3, 4, 6, 0, 2, 5, 7), (0, 3, 4, 7, 1, 2, 5, 6), (1, 2, 5, 6, 0, 3, 4, 7),
    (0, 3, 5, 6, 1, 2, 4, 7), (1, 2, 4, 7, 0, 3, 5, 6)]

/-- The set of the first four vertices of a plane datum. -/
def planeSet : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → ℕ
  | (a, b, c, e, _, _, _, _) => 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val

/-- The four sets consisting of a plane and one more vertex. -/
def planeAddVertex : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → List ℕ
  | (a, b, c, e, f, g, h, i) =>
    let P := 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val
    [P + 2 ^ f.val, P + 2 ^ g.val, P + 2 ^ h.val, P + 2 ^ i.val]

/-- The planes as sets. -/
def planeSets : List ℕ := planes.map planeSet

/-- The sets of a plane and one more vertex. -/
def planeVertexSets : List ℕ := planes.flatMap planeAddVertex

/-- The sets of four vertices that are not planes. -/
def frameSets : List ℕ :=
  (List.range 256).filter fun m ↦ Nat.beq (card m) 4 && !planeSets.any (Nat.beq m)

/-- The independent sets with an even number of elements. -/
def evenSets : List ℕ :=
  ((List.range 256).filter fun m ↦ Nat.beq (card m) 0 || Nat.beq (card m) 2) ++ frameSets

/-- The independent sets with an odd number of elements. -/
def oddSets : List ℕ := (List.range 256).filter fun m ↦ Nat.beq (card m) 1 || Nat.beq (card m) 3

private def subsetsUpTo : ℕ → ℕ → List ℕ
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [0]
  | n + 1, j + 1 => subsetsUpTo n (j + 1) ++ (subsetsUpTo n j).map (· + 2 ^ n)

private def cardUpTo (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cardUpTo m n + bif m.testBit n then 1 else 0

private theorem lt_pow_of_mem_subsetsUpTo : ∀ {n j K : ℕ}, K ∈ subsetsUpTo n j → K < 2 ^ n
  | 0, 0, K, hK => by simp [subsetsUpTo] at hK; omega
  | 0, _ + 1, _, hK => by simp [subsetsUpTo] at hK
  | n + 1, 0, K, hK => by
    simp only [subsetsUpTo, List.mem_singleton] at hK
    subst hK
    exact Nat.two_pow_pos (n + 1)
  | n + 1, j + 1, K, hK => by
    simp only [subsetsUpTo, List.mem_append, List.mem_map] at hK
    rcases hK with hK | ⟨K', hK', rfl⟩
    · exact Nat.lt_trans (lt_pow_of_mem_subsetsUpTo hK)
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
    · have hlt := lt_pow_of_mem_subsetsUpTo hK'
      rw [Nat.pow_succ]; omega

private theorem count_map_add_pow (m n : ℕ) : ∀ {l : List ℕ}, (∀ K ∈ l, K < 2 ^ n) →
    count m (l.map (· + 2 ^ n)) = bif m.testBit n then count m l else 0
  | [], _ => by cases m.testBit n <;> rfl
  | K :: r, hlt => by
    rw [List.map_cons, count_cons, count_cons,
      count_map_add_pow m n fun K' hK' ↦ hlt K' (List.mem_cons_of_mem K hK'),
      has_add_pow_of_lt m (hlt K List.mem_cons_self)]
    cases m.testBit n <;> cases has m K <;> simp

private theorem count_subsetsUpTo (m : ℕ) : ∀ n j : ℕ,
    count m (subsetsUpTo n j) = Nat.choose (cardUpTo m n) j
  | 0, 0 => by simp [subsetsUpTo, count, has, cardUpTo]
  | 0, j + 1 => by simp [subsetsUpTo, count, cardUpTo]
  | n + 1, 0 => by simp [subsetsUpTo, count, has]
  | n + 1, j + 1 => by
    rw [subsetsUpTo, count_append, count_map_add_pow m n fun _ hK ↦ lt_pow_of_mem_subsetsUpTo hK,
      count_subsetsUpTo m n (j + 1), count_subsetsUpTo m n j, cardUpTo]
    cases m.testBit n
    · simp
    · simp only [Bool.cond_true]
      rw [Nat.choose_succ_succ, Nat.add_comm]

private theorem card_eq_cardUpTo (m : ℕ) : card m = cardUpTo m 8 := by
  rw [card_eq_bits8]
  simp only [cardUpTo, Bits8.card, Bits8.ofNat]
  omega

private theorem cardUpTo_le (m : ℕ) : ∀ n : ℕ, cardUpTo m n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have := cardUpTo_le m n
    rw [cardUpTo]
    cases m.testBit n <;> simp <;> omega

private theorem eq_zero_iff_card_eq_zero {m : ℕ} (hm : m < 256) : m = 0 ↔ card m = 0 := by
  rw [card_eq_bits8, Bits8.card, Bits8.ofNat]
  constructor
  · rintro rfl; rfl
  · intro h
    have hbit (i : ℕ) : m.testBit i = false := by
      by_cases hi : i < 8
      · have : ∀ k < 8, m.testBit k = false := by
          intro k hk
          match k, hk with
          | 0, _ => cases h0 : m.testBit 0 <;> simp_all
          | 1, _ => cases h1 : m.testBit 1 <;> simp_all
          | 2, _ => cases h2 : m.testBit 2 <;> simp_all
          | 3, _ => cases h3 : m.testBit 3 <;> simp_all
          | 4, _ => cases h4 : m.testBit 4 <;> simp_all
          | 5, _ => cases h5 : m.testBit 5 <;> simp_all
          | 6, _ => cases h6 : m.testBit 6 <;> simp_all
          | 7, _ => cases h7 : m.testBit 7 <;> simp_all
        exact this i hi
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
          (show 256 ≤ 2 ^ i from Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt hi)))
    exact Nat.eq_of_testBit_eq fun i ↦ by rw [hbit i, Nat.zero_testBit]

private theorem check_balance_sets :
    insSort oddSets = insSort (subsetsUpTo 8 1 ++ subsetsUpTo 8 3) ∧
    insSort (evenSets ++ planeSets) =
      insSort (subsetsUpTo 8 0 ++ subsetsUpTo 8 2 ++ subsetsUpTo 8 4) ∧
    insSort planeVertexSets = insSort (subsetsUpTo 8 5) := by
  decide +kernel

/-- **Inclusion–exclusion** for the indicator of the empty set. -/
theorem balance {m : ℕ} (hm : m < 256) :
    (if m = 0 then 1 else 0) + count m oddSets + count m planeVertexSets =
      count m evenSets + count m planeSets + excess m := by
  obtain ⟨hodd, heven, hpv⟩ := check_balance_sets
  rw [count_eq_of_insSort_eq hodd, count_eq_of_insSort_eq hpv, ← count_append,
    count_eq_of_insSort_eq heven]
  simp only [count_append, count_subsetsUpTo, ← card_eq_cardUpTo, excess]
  have hz : (if m = 0 then 1 else 0) = if card m = 0 then 1 else 0 :=
    if_congr (eq_zero_iff_card_eq_zero hm) rfl rfl
  rw [hz]
  have hc : card m ≤ 8 := card_eq_cardUpTo m ▸ cardUpTo_le m 8
  generalize card m = c at hc
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

/-! ### Membership in the lists -/

theorem mem_planesThrough₂ {a b : ℕ} {q : ℕ × ℕ} : ∀ {r : List ℕ}, q ∈ planesThrough₂ a b r →
    ∃ c e, [c, e].Sublist r ∧ e = a ^^^ b ^^^ c ∧ q = (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e)
  | [], h => absurd h (List.not_mem_nil)
  | c :: r, h => by
    rw [planesThrough₂, List.mem_append] at h
    rcases h with h | h
    · cases hc : r.any (Nat.beq (Nat.xor (Nat.xor a b) c)) with
      | false => rw [hc, Bool.cond_false] at h; exact absurd h (List.not_mem_nil)
      | true =>
        rw [hc, Bool.cond_true, List.mem_singleton] at h
        obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hc
        have hee' := Nat.eq_of_beq_eq_true hee
        refine ⟨c, e, List.Sublist.cons_cons c (List.singleton_sublist.mpr he), hee'.symm, ?_⟩
        rw [h, ← hee']
        rfl
    · obtain ⟨c', e, hs, h1, h2⟩ := mem_planesThrough₂ h
      exact ⟨c', e, hs.cons c, h1, h2⟩

theorem mem_planesThrough {a : ℕ} {q : ℕ × ℕ} : ∀ {r : List ℕ}, q ∈ planesThrough a r →
    ∃ b c e, [b, c, e].Sublist r ∧ e = a ^^^ b ^^^ c ∧ q = (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e)
  | [], h => absurd h (List.not_mem_nil)
  | b :: r, h => by
    rw [planesThrough, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨c, e, hs, h1, h2⟩ := mem_planesThrough₂ h
      exact ⟨b, c, e, hs.cons_cons b, h1, h2⟩
    · obtain ⟨b', c, e, hs, h1, h2⟩ := mem_planesThrough h
      exact ⟨b', c, e, hs.cons b, h1, h2⟩

/-- An ordered plane consists of four vertices `a, b, c, e` in the given order with
`e = a ^^^ b ^^^ c`. -/
theorem mem_orderedPlanes {q : ℕ × ℕ} : ∀ {r : List ℕ}, q ∈ orderedPlanes r →
    ∃ a b c e, [a, b, c, e].Sublist r ∧ e = a ^^^ b ^^^ c ∧ q = (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e)
  | [], h => absurd h (List.not_mem_nil)
  | a :: r, h => by
    rw [orderedPlanes, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b, c, e, hs, h1, h2⟩ := mem_planesThrough h
      exact ⟨a, b, c, e, hs.cons_cons a, h1, h2⟩
    · obtain ⟨a', b, c, e, hs, h1, h2⟩ := mem_orderedPlanes h
      exact ⟨a', b, c, e, hs.cons a, h1, h2⟩

theorem closed_iff {m : ℕ} : ∀ {Q : List (ℕ × ℕ)},
    closed m Q = true ↔ ∀ q ∈ Q, has m q.1 = true → has m q.2 = true
  | [] => by simp [closed]
  | q :: r => by
    rw [closed, Bool.and_eq_true, closed_iff, List.forall_mem_cons]
    refine and_congr_left fun _ ↦ ?_
    cases has m q.1 <;> simp

private def frameSetsVal : List ℕ := [
    23, 27, 29, 30, 39, 43, 45, 46, 53, 54, 57, 58, 71, 75, 77, 78, 83, 86, 89, 92, 99, 101,
    106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 154, 156, 163, 166, 169, 172,
    177, 178, 180, 184, 197, 198, 201, 202, 209, 210, 212, 216, 225, 226, 228, 232]

private def evenSetsVal : List ℕ := [
    0, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130,
    132, 136, 144, 160, 192, 23, 27, 29, 30, 39, 43, 45, 46, 53, 54, 57, 58, 71, 75, 77, 78, 83,
    86, 89, 92, 99, 101, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 154, 156,
    163, 166, 169, 172, 177, 178, 180, 184, 197, 198, 201, 202, 209, 210, 212, 216, 225, 226,
    228, 232]

private def oddSetsVal : List ℕ := [
    1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 32, 35, 37, 38, 41, 42, 44, 49, 50,
    52, 56, 64, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 128, 131, 133,
    134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208,
    224]

private theorem sets_val_eq :
    frameSets = frameSetsVal ∧ evenSets = evenSetsVal ∧ oddSets = oddSetsVal := by
  decide +kernel

private theorem check_greedy : (orders.all fun ρ ↦
    (greedyPos ρ ++ greedyNeg ρ).all fun K ↦ frameSets.any (Nat.beq K)) = true := by
  rw [sets_val_eq.1]
  decide +kernel

private theorem mem_of_any_beq {K : ℕ} {l : List ℕ} (h : l.any (Nat.beq K) = true) : K ∈ l := by
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
  rwa [Nat.eq_of_beq_eq_true he]

theorem greedy_mem_frameSets {ρ : List ℕ} (hρ : ρ ∈ orders) {K : ℕ}
    (hK : K ∈ greedyPos ρ ∨ K ∈ greedyNeg ρ) : K ∈ frameSets :=
  mem_of_any_beq (List.all_eq_true.mp (List.all_eq_true.mp check_greedy ρ hρ) K
    (List.mem_append.mpr hK))

private theorem check_independent :
    ((evenSets ++ oddSets).all fun K ↦ frameSets.any fun F ↦ has F K) = true := by
  rw [sets_val_eq.1, sets_val_eq.2.1, sets_val_eq.2.2]
  decide +kernel

theorem exists_frameSet {K : ℕ} (hK : K ∈ evenSets ∨ K ∈ oddSets) :
    ∃ F ∈ frameSets, has F K = true :=
  List.any_eq_true.mp (List.all_eq_true.mp check_independent K (List.mem_append.mpr hK))

theorem mem_frameSets {F : ℕ} (hF : F ∈ frameSets) :
    F < 256 ∧ card F = 4 ∧ F ∉ planeSets := by
  rw [frameSets, List.mem_filter, List.mem_range, Bool.and_eq_true] at hF
  refine ⟨hF.1, Nat.eq_of_beq_eq_true hF.2.1, fun h ↦ ?_⟩
  have := hF.2.2
  rw [List.any_eq_true.mpr ⟨F, h, Nat.beq_refl F⟩] at this
  exact absurd this (by decide)

end CubeCertificate
