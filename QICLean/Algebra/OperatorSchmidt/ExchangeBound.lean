/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Exchange
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# A logarithmic-squared overhead for changing local dimensions

For `m ≥ n > 0`, there is a permutation exchanging local dimensions
with at most `m / n + 20 * (Nat.log 2 n + 1)^2` product terms.

A single division of the longer side into two pieces suffices before
applying the Euclidean algorithm to each. For a random residue `x` modulo
`n`, a partial quotient of size at least `K` would force some `u * x` to
have nonzero distance at most `n / (K * u)` from a multiple of `n`.
For each dyadic range of `u` this excludes at most `2 * n / K` residues.

For the stronger logarithmic bound for square tilings by more general
cuts, see Kenyon, *Tiling a rectangle with the fewest squares* (1996),
arXiv:math/9411215. The present elementary bound will suffice even when
the dimensions are exponential in a block length.
-/

@[expose] public section

namespace Matrix.Exchange

open Finset
variable {m n k u b x : ℕ}

private def small (n u l : ℕ) : Finset ℕ :=
  (range n).filter fun x ↦ 0 < u * x % n ∧ u * x % n ≤ l

/-- Nonzero residues are spaced by the size of the kernel. -/
private theorem card_small (hn : 0 < n) (u l : ℕ) : (small n u l).card ≤ l := by
  let g := n.gcd u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hd : g ∣ n := Nat.gcd_dvd_left _ _
  have he : n / g * g = n := Nat.div_mul_cancel hd
  have hp : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn hd) hg
  have hq {x : ℕ} (hx : x ∈ small n u l) : x / (n / g) < g := by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm, he]
    exact mem_range.mp (mem_filter.mp hx).1
  have hr (x : ℕ) : g ∣ u * x % n :=
    (Nat.dvd_mod_iff hd).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  conv_rhs => rw [← card_range l]
  apply card_le_card_of_injOn (fun x ↦ (u * x % n / g - 1) * g + x / (n / g))
  · intro x hx
    obtain ⟨ha, hb⟩ := (mem_filter.mp hx).2
    have hh := Nat.div_pos (Nat.le_of_dvd ha (hr x)) hg
    apply mem_range.mpr
    calc
      _ < (u * x % n / g - 1) * g + g := Nat.add_lt_add_left (hq hx) _
      _ = u * x % n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hh, Nat.div_mul_cancel (hr x)]
      _ ≤ l := hb
  · intro x hx y hy h
    have hq' : x / (n / g) = y / (n / g) := by
      have ht := congrArg (· % g) h
      simpa only [Nat.mul_add_mod_of_lt (hq hx), Nat.mul_add_mod_of_lt (hq hy)] using ht
    have huv : u * x ≡ u * y [MOD n] := by
      have ht := Nat.eq_of_mul_eq_mul_right hg (Nat.add_right_cancel (h.trans
        (congrArg (_ + ·) hq'.symm)))
      have hx' := Nat.div_pos (Nat.le_of_dvd (mem_filter.mp hx).2.1 (hr x)) hg
      have hy' := Nat.div_pos (Nat.le_of_dvd (mem_filter.mp hy).2.1 (hr y)) hg
      have hdiv : u * x % n / g = u * y % n / g := by omega
      exact (Nat.div_mul_cancel (hr x)).symm.trans
        ((congrArg (· * g) hdiv).trans (Nat.div_mul_cancel (hr y)))
    exact Nat.ext_div_modEq hq' (huv.cancel_left_div_gcd hn)

private def band (n k i : ℕ) : Finset ℕ :=
  (Ico (2 ^ i) (2 ^ i * 2)).biUnion fun u ↦ small n u (n / (k * 2 ^ i))

private theorem card_band (hn : 0 < n) (k i : ℕ) : k * (band n k i).card ≤ n := by
  calc
    _ ≤ k * ∑ u ∈ Ico (2 ^ i) (2 ^ i * 2), (small n u (n / (k * 2 ^ i))).card :=
      Nat.mul_le_mul_left k card_biUnion_le
    _ ≤ k * ∑ _u ∈ Ico (2 ^ i) (2 ^ i * 2), n / (k * 2 ^ i) :=
      Nat.mul_le_mul_left k (sum_le_sum fun u _ ↦ card_small hn u _)
    _ = k * 2 ^ i * (n / (k * 2 ^ i)) := by
      simp [sum_const, Nat.card_Ico, mul_two, mul_assoc]
    _ ≤ n := Nat.mul_div_le _ _

private def bad (n k : ℕ) : Finset ℕ :=
  (range (Nat.log 2 n + 1)).biUnion (band n k)

private theorem card_bad (hn : 0 < n) (k : ℕ) :
    k * (bad n k).card ≤ (Nat.log 2 n + 1) * n := by
  calc
    _ ≤ k * ∑ i ∈ range (Nat.log 2 n + 1), (band n k i).card :=
      Nat.mul_le_mul_left k card_biUnion_le
    _ = ∑ i ∈ range (Nat.log 2 n + 1), k * (band n k i).card := mul_sum _ _ _
    _ ≤ ∑ _i ∈ range (Nat.log 2 n + 1), n := sum_le_sum fun i _ ↦ card_band hn k i
    _ = _ := by simp

private theorem excluded (hk : 0 < k) (hx : x < n) (hu : 0 < u) (hun : u ≤ n)
    (hb : 0 < b) (hbn : b < n) (he : u * x ≡ b [MOD n])
    (hle : k * u * b ≤ n) : x ∈ bad n k := by
  let i := Nat.log 2 u
  have hlo : 2 ^ i ≤ u := Nat.pow_log_le_self _ hu.ne'
  have hhi : u < 2 ^ i * 2 := by
    simpa [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  have hi : i ≤ Nat.log 2 n := Nat.log_mono_right hun
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), mem_biUnion.mpr
    ⟨u, mem_Ico.mpr ⟨hlo, hhi⟩, mem_filter.mpr ⟨mem_range.mpr hx, ?_⟩⟩⟩
  have he' : u * x % n = b := Eq.trans he (Nat.mod_eq_of_lt hbn)
  rw [he']
  refine ⟨hb, ?_⟩
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
  exact (Nat.mul_le_mul_right b (Nat.mul_le_mul_left k hlo)).trans hle


private def reflect (n m : ℕ) (t : Finset ℕ) :=
  (range n).filter fun x ↦ (m - x) % n ∈ t

private theorem card_reflect (hm : n ≤ m) (t : Finset ℕ) :
    (reflect n m t).card ≤ t.card := by
  apply card_le_card_of_injOn (fun x ↦ (m - x) % n) (fun _ hx ↦ (mem_filter.mp hx).2)
  intro x hx y hy he
  have hx' := mem_range.mp (mem_filter.mp hx).1
  have hy' := mem_range.mp (mem_filter.mp hy).1
  have h : m - x ≡ m - y [MOD n] := he
  have eq : m - x + x ≡ m - y + y [MOD n] := by
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  exact (h.add_left_cancel eq).eq_of_lt_of_lt hx' hy'

private def eitherSign (n k : ℕ) := bad n k ∪ reflect n n (bad n k)

private theorem exists_split (hn : 0 < n) (hm : n ≤ m) (hk : k = 5 * (Nat.log 2 n + 1)) :
    ∃ x < n, x ∉ eitherSign n k ∧ (m - x) % n ∉ eitherSign n k := by
  let t := eitherSign n k
  have ht : t.card ≤ 2 * (bad n k).card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_reflect le_rfl _) _)
  have hu : (t ∪ reflect n m t).card ≤ 4 * (bad n k).card := by
    have h := (card_union_le t (reflect n m t)).trans
      (Nat.add_le_add_left (card_reflect hm t) _)
    omega
  by_contra! h
  have hs : range n ⊆ t ∪ reflect n m t := by
    intro x hx
    by_cases hx' : x ∈ t
    · exact mem_union_left _ hx'
    exact mem_union_right _ (mem_filter.mpr ⟨hx, h x (mem_range.mp hx) hx'⟩)
  have hle := (card_le_card hs).trans hu
  rw [card_range] at hle
  have hb : (Nat.log 2 n + 1) * (5 * (bad n k).card) ≤ (Nat.log 2 n + 1) * n := by
    rw [← mul_assoc, mul_comm _ 5, ← hk]
    exact card_bad hn k
  have := Nat.le_of_mul_le_mul_left hb (by omega)
  omega


private theorem remainder_congr {a v y : ℕ} (hz : x + y ≡ 0 [MOD n])
    (hu : u * x ≡ b [MOD n]) (hv : v * y ≡ a [MOD n]) :
    (u * (a / b) + v) * y ≡ a % b [MOD n] := by
  apply Nat.ModEq.add_right_cancel' (a / b * b)
  calc
    _ ≡ (u * (a / b) + v) * y + a / b * (u * x) [MOD n] :=
      Nat.ModEq.rfl.add (hu.symm.mul_left _)
    _ = v * y + (u * (a / b)) * (x + y) := by ring
    _ ≡ a + (u * (a / b)) * 0 [MOD n] := hv.add (hz.mul_left _)
    _ = a % b + a / b * b := by rw [Nat.mod_add_div', mul_zero, add_zero]

private theorem euclid (hk : 0 < k) (j : ℕ) {a b u v x y : ℕ}
    (hx : x < n) (hy : y < n) (gx : x ∉ bad n k) (gy : y ∉ bad n k)
    (hz : x + y ≡ 0 [MOD n]) (hu : u * x ≡ b [MOD n]) (hv : v * y ≡ a [MOD n])
    (hbal : u * a + v * b = n) (hup : 0 < u)
    (hab : b ≤ a) (hbn : b < n) (hj : a * b < 2 ^ j) :
    Exchange a b (j * k) := by
  induction j generalizing a b u v x y with
  | zero =>
    have hb : b = 0 := by
      by_contra! h
      have := Nat.mul_pos (show 0 < a by omega) (Nat.pos_of_ne_zero h)
      omega
    subst b
    exact (zero_left _).symm.mono (Nat.zero_le _)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact (zero_left _).symm.mono (Nat.zero_le _)
    have hq : 0 < a / b := Nat.div_pos hab hb
    have hrem := Nat.mod_lt a hb
    have hu' : u ≤ n :=
      (Nat.le_mul_of_pos_right u (hb.trans_le hab)).trans (by omega)
    have hqk : a / b ≤ k := by
      by_contra! h
      apply gx
      apply excluded hk hx hup hu' hb hbn hu
      calc
        k * u * b = u * (k * b) := by ring
        _ ≤ u * a := Nat.mul_le_mul_left u
          ((Nat.mul_le_mul_right b h.le).trans (Nat.div_mul_le_self _ _))
        _ ≤ n := by omega
    have hhal : b * (a % b) < 2 ^ j := by
      have ht := Nat.mod_add_div' a b
      have ht' := Nat.le_mul_of_pos_left b hq
      have hle := Nat.mul_le_mul_left b (show a % b + a % b ≤ a by omega)
      rw [mul_add, mul_comm b a] at hle
      rw [pow_succ] at hj
      omega
    have hnext : (u * (a / b) + v) * b + u * (a % b) = n := by
      calc
        _ = u * (a % b + a / b * b) + v * b := by ring
        _ = n := by rw [Nat.mod_add_div', hbal]
    have step := ih hy hx gy gx (by rwa [add_comm]) (remainder_congr hz hu hv) hu hnext
      (by positivity) hrem.le (hrem.trans hbn) hhal
    have h := step.symm.add_left (strip (a / b) b)
    rw [Nat.mod_add_div'] at h
    exact h.mono (by rw [Nat.succ_mul]; omega)

private theorem good_cost (hn : 0 < n) (hk : 0 < k) (hx : x < n)
    (hg : x ∉ eitherSign n k) : Exchange x n (2 * (Nat.log 2 n + 1) * k) := by
  let y := (n - x) % n
  have hy : y < n := Nat.mod_lt _ hn
  have hxy : x + y ≡ 0 [MOD n] := by
    have he := (Nat.mod_modEq (n - x) n).add_left x
    rw [Nat.add_sub_of_le hx.le] at he
    exact he.trans Nat.modulus_modEq_zero
  have gx : x ∉ bad n k := fun h ↦ hg (mem_union_left _ h)
  have gy : y ∉ bad n k := fun h ↦ hg (mem_union_right _
    (mem_filter.mpr ⟨mem_range.mpr hx, h⟩))
  have hj : n * x < 2 ^ (2 * (Nat.log 2 n + 1)) := by
    rw [mul_comm 2 (Nat.log 2 n + 1), pow_mul, sq]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact Nat.mul_lt_mul_of_lt_of_le h (hx.trans h).le (by positivity)
  exact (euclid hk _ hx hy gx gy hxy (u := 1) (v := 0) (by rw [one_mul])
    (by simpa using (Nat.modulus_modEq_zero (n := n)).symm)
    (by simp) (by decide) hx.le hx hj).symm

/-- One initial split and two Euclidean dissections exchange dimensions
`m ≥ n` with an additive cost at most `20 * (⌊log₂ n⌋ + 1)²`. -/
theorem log_bound (hn : 0 < n) (hm : n ≤ m) :
    Exchange m n (m / n + 20 * (Nat.log 2 n + 1) ^ 2) := by
  let k := 5 * (Nat.log 2 n + 1)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨x, hx, gx, gy⟩ := exists_split hn hm (k := k) rfl
  have left := good_cost hn hk hx gx
  have right := good_cost hn hk (Nat.mod_lt _ hn) gy
  have h := left.add_left (right.add_left (strip ((m - x) / n) n))
  rw [Nat.mod_add_div', Nat.add_sub_of_le (hx.le.trans hm)] at h
  apply h.mono
  calc
    _ = (m - x) / n + 20 * (Nat.log 2 n + 1) ^ 2 := by unfold k; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _


private theorem linear_le_pow {a b : ℕ} (hab : a < b) (i : ℕ) :
    (i + 1) * a ^ i ≤ b ^ (i + 1) := by
  induction i with
  | zero => simpa using (show 1 ≤ b by omega)
  | succ i ih =>
    calc
      _ = (i + 1) * a ^ i * a + a ^ (i + 1) := by ring
      _ ≤ b ^ (i + 1) * a + b ^ (i + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left hab.le _)
      _ = b ^ (i + 1) * (a + 1) := by ring
      _ ≤ _ := by rw [pow_succ b (i + 1)]; exact Nat.mul_le_mul_left _ hab

/-- An explicit integral estimate for absorbing quadratic costs in a
strict exponential margin. -/
theorem quadratic_le_pow {a b C j : ℕ} (hab : a < b) (hj : 27 * C * b ^ 3 ≤ j) :
    C * (j + 1) ^ 2 * a ^ j ≤ b ^ j := by
  let i := j / 3
  have hj' : j + 1 ≤ 3 * (i + 1) := by unfold i; omega
  have hc : 9 * C * b ^ 3 ≤ i + 1 := by
    unfold i
    rw [show 27 * C * b ^ 3 = 3 * (9 * C * b ^ 3) by ring] at hj
    omega
  have hi : 3 * i ≤ j := by unfold i; omega
  have hp : (i + 1) ^ 3 * a ^ (3 * i) ≤ b ^ (3 * i) * b ^ 3 := by
    have hl := Nat.pow_le_pow_left (linear_le_pow hab i) 3
    rwa [mul_pow, ← pow_mul, ← pow_mul, add_mul, one_mul, pow_add, mul_comm i 3] at hl
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b ^ 3 from pow_pos (by omega) _)
  calc
    _ ≤ C * (3 * (i + 1)) ^ 2 * a ^ j * b ^ 3 := by gcongr
    _ = (9 * C * b ^ 3) * (i + 1) ^ 2 * a ^ (3 * i) * a ^ (j - 3 * i) := by
      rw [mul_assoc _ (a ^ (3 * i)), ← pow_add, Nat.add_sub_of_le hi]
      ring
    _ ≤ (i + 1) ^ 3 * a ^ (3 * i) * a ^ (j - 3 * i) := by
      rw [show (i + 1) ^ 3 = (i + 1) * (i + 1) ^ 2 by ring]
      gcongr
    _ ≤ b ^ (3 * i) * b ^ 3 * b ^ (j - 3 * i) :=
      Nat.mul_le_mul hp (Nat.pow_le_pow_left hab.le _)
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hi]

/-- Whenever the ratio fits strictly, all sufficiently large blocks fit
*exactly*. There is no truncation of either local alphabet. The polynomial
threshold is a sufficient condition only. -/
theorem pow_of_lt {d j : ℕ} (hn : 0 < n) (hm : n ≤ m) (hd : m < d * n)
    (hj : 27 * (1 + 20 * (Nat.log 2 n + 1) ^ 2) * (d * n) ^ 3 ≤ j) :
    Exchange (m ^ j) (n ^ j) (d ^ j) := by
  have hjp : 0 < j := lt_of_lt_of_le (by have := Nat.zero_lt_of_lt hd; positivity) hj
  have hl : Nat.log 2 (n ^ j) + 1 ≤ (Nat.log 2 n + 1) * (j + 1) := by
    have hh := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) hjp.ne'
    rw [← pow_mul] at hh
    have hi := Nat.log_lt_of_lt_pow (show n ^ j ≠ 0 by positivity) hh
    exact (Nat.succ_le_of_lt hi).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  apply (log_bound (pow_pos hn j) (Nat.pow_le_pow_left hm j)).mono
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn j)
  calc
    _ = m ^ j / n ^ j * n ^ j + 20 * (Nat.log 2 (n ^ j) + 1) ^ 2 * n ^ j := by
      rw [add_mul]
    _ ≤ m ^ j + 20 * ((Nat.log 2 n + 1) * (j + 1)) ^ 2 * m ^ j :=
      Nat.add_le_add (Nat.div_mul_le_self _ _)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
          (Nat.pow_le_pow_left hm _))
    _ ≤ (j + 1) ^ 2 * m ^ j + 20 * ((Nat.log 2 n + 1) * (j + 1)) ^ 2 * m ^ j :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ = (1 + 20 * (Nat.log 2 n + 1) ^ 2) * (j + 1) ^ 2 * m ^ j := by ring
    _ ≤ (d * n) ^ j := quadratic_le_pow hd hj
    _ = _ := mul_pow _ _ _

end Matrix.Exchange
