/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.Scaling
public import QICLean.Algebra.DimensionFlow.OrderedRegisters
import Mathlib.Order.Filter.Finite

/-!
# Splitting a common multiplier

Use a multiple of every flow denominator and keep a strictly positive
remainder. Each active edge exchanges its backward register against
the matching factor of the forward letter in the divisible part.
The remainder uses a direct exchange. Both cases use a single joint
bond alphabet, and the full map is an order isomorphism.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace DimensionFlow

variable {E : Type} {T : Finset E} {p q d : E → ℕ+} {k : ℕ+}

/-- Dimensions of a direct sum supported by the edge budgets. -/
structure Partition (T : Finset E) (d p q : E → ℕ+) (k : ℕ+) where
  K : ℕ+
  R : ℕ+
  L : E → ℕ+
  parts : k = K + R
  group : ∀ i, K = q i * L i
  active : ∀ i ∈ T, p i * (L i + R * q i) ≤ k * d i
  resting : ∀ i ∉ T, p i * q i ≤ k * d i

private theorem decompose_mul {P k : ℕ+} (h : P < k) :
    ∃ K R : ℕ+, k = K + R ∧ P ∣ K ∧ R ≤ P := by
  let m : ℕ+ := ⟨(k.val - 1) / P.val, Nat.div_pos (Nat.le_pred_of_lt h) P.pos⟩
  let r : ℕ+ := ⟨(k.val - 1) % P.val + 1, Nat.succ_pos _⟩
  refine ⟨P * m, r, PNat.eq ?_, dvd_mul_right _ _, Nat.mod_lt _ P.pos⟩
  change k.val = P.val * ((k.val - 1) / P.val) + ((k.val - 1) % P.val + 1)
  rw [← Nat.add_assoc, Nat.div_add_mod, Nat.sub_add_cancel k.pos]

private theorem active_cost {p q d K R L : ℕ+} (hc : p < d * q ∨ p = d ∧ q = 1)
    (hk : k = K + R) (hg : K = q * L) (hm : p * R * q ^ 2 ≤ k) :
    p * (L + R * q) ≤ k * d := by
  rcases hc with hp | ⟨rfl, rfl⟩
  · apply (mul_le_mul_iff_right q).mp
    calc
      _ = p * K + p * R * q ^ 2 := by
        rw [hg, mul_add, add_mul, pow_two]
        congr 1 <;> ac_rfl
      _ ≤ p * k + k := by
        have hK : K ≤ k := by rw [hk]; exact Nat.le_add_right _ _
        exact add_le_add (mul_le_mul_right hK _) hm
      _ = (p + 1) * k := by rw [add_mul, one_mul]
      _ ≤ d * q * k := mul_le_mul_left (show p + 1 ≤ d * q from Nat.succ_le_of_lt hp) _
      _ = _ := by ac_rfl
  simp [hk, hg, mul_comm]

/-- Explicit sufficient size. There is no divisibility condition on `k`. -/
theorem FitsLeading.partition [Fintype E] (hc : FitsLeading T d p q)
    (hk : (∏ i, q i) < k) (hm : ∀ i, p i * (∏ j, q j) * q i ^ 2 ≤ k) :
    ∃ s : Partition T d p q k, (∏ i, q i) ∣ s.K := by
  obtain ⟨K, R, hsum, hdiv, hR⟩ := decompose_mul hk
  have hq (i) : q i ∣ K := (dvd_prod_of_mem q (mem_univ i)).trans hdiv
  choose L hL using hq
  refine ⟨⟨K, R, L, hsum, hL, fun i hi ↦ active_cost (hc i hi) hsum (hL i) ?_,
    fun i _ ↦ ?_⟩, hdiv⟩
  · exact (mul_le_mul_left (mul_le_mul_right hR _) _).trans (hm i)
  calc
    _ ≤ p i * (∏ j, q j) * q i ^ 2 := mul_le_mul' (le_mul_of_one_le_right' one_le)
      (le_self_pow (one_le : 1 ≤ q i) (by decide : (2 : ℕ) ≠ 0))
    _ ≤ k := hm i
    _ ≤ k * d i := le_mul_of_one_le_right' one_le

theorem FitsLeading.eventually_partition [Fintype E] (hc : FitsLeading T d p q) :
    ∀ᶠ k : ℕ+ in atTop, ∃ s : Partition T d p q k, (∏ i, q i) ∣ s.K := by
  filter_upwards [eventually_above (∏ i, q i),
    eventually_all.mpr (fun i ↦ eventually_ge_atTop (p i * (∏ j, q j) * q i ^ 2))]
    with k hk hi using hc.partition hk hi

/-- The two sectors of a letter are incomparable. -/
abbrev Letter (K R : ℕ+) := Register K ⊕ Register R

namespace Letter

variable {K R : ℕ+}

def sector : Letter K R → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

def low : Bool → Letter K R
  | false => .inl ⊥
  | true => .inr ⊥

theorem sector_low (i : Bool) : sector (low i : Letter K R) = i := by cases i <;> rfl

theorem low_le (c : Letter K R) : low (sector c) ≤ c := by
  cases c with
  | inl x => exact Sum.inl_le_inl_iff.mpr bot_le
  | inr x => exact Sum.inr_le_inr_iff.mpr bot_le

end Letter

namespace Letter

variable {K R L q : ℕ+} (w : Register K ≃o Register q × Register L)

/-- Take one factor out of the large summand in exchange for a
backward register. The other summand passes through unchanged. -/
def move : Register q × Letter K R → Register q × Letter K R
  | (x, .inl y) => ((w y).1, .inl (w.symm (x, (w y).2)))
  | (x, .inr y) => (x, .inr y)

theorem move_involutive : Function.Involutive (move (R := R) w) := by
  rintro ⟨x, y | y⟩
  · simp [move]
  rfl

theorem move_monotone : Monotone (move (R := R) w) := by
  rintro ⟨x, y | y⟩ ⟨x', y' | y'⟩ ⟨hx, hy⟩
  · have hw := w.monotone (Sum.inl_le_inl_iff.mp hy)
    exact ⟨hw.1, Sum.inl_le_inl_iff.mpr (w.symm.monotone ⟨hx, hw.2⟩)⟩
  · exact (Sum.not_inl_le_inr hy).elim
  · exact (Sum.not_inr_le_inl hy).elim
  exact ⟨hx, hy⟩

theorem sector_move (x : Register q) (y : Letter K R) :
    sector (move w (x, y)).2 = sector y := by cases y <;> rfl

/-- The small label on a bond. In the first summand the two endpoints
supply the two values of the removed factor locally. -/
abbrev Label (L R q : ℕ+) := Register L ⊕ Register R × Register q

/-- The same test applies at either end of an active edge. -/
def Accepts (x : Register q) (y : Letter K R) : Label L R q → Prop
  | .inl z => y = .inl (w.symm (x, z))
  | .inr z => y = .inr z.1 ∧ x = z.2

/-- Exactly the graph of the exchange, using one shared label. -/
theorem accepts_iff (x x' : Register q) (y y' : Letter K R) :
    (∃ z, Accepts w x' y z ∧ Accepts w x y' z) ↔ move w (x, y) = (x', y') := by
  constructor
  · rintro ⟨z | ⟨z, t⟩, h⟩
    · simp only [Accepts] at h
      rcases h with ⟨rfl, rfl⟩
      simp [move]
    simp only [Accepts] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  cases y with
  | inl y =>
    simp only [move, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨.inl (w y).2, by simp [Accepts], rfl⟩
  | inr y =>
    simp only [move, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨.inr (y, x), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Letter

namespace Partition

variable (s : Partition T d p q k)

/-- An ordered splitting for each edge, using the same large summand. -/
def divide (i : E) : Register s.K ≃o Register (q i) × Register (s.L i) := by
  rw [s.group i]
  exact Register.mul _ _

/-- The full label space used on an active edge. -/
abbrev ActiveLabel (i : E) := Register (p i) × Letter.Label (s.L i) s.R (q i)

theorem card_activeLabel (i : E) (hi : i ∈ T) :
    Fintype.card (s.ActiveLabel i) ≤ (scale d k i).val := by
  simp only [ActiveLabel, Letter.Label, Fintype.card_prod, Fintype.card_sum, Register.card]
  exact s.active i hi

end Partition

end DimensionFlow
