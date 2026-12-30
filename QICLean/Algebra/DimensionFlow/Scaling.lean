/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Cuts
public import QICLean.Algebra.DimensionFlow.UnitFlow
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Linarith

/-!
# Separating the multiplier from the constant dimensions

Consider local dimensions `A v * k ^ a v` and `B v * k ^ b v`, and
edge dimensions `k * d e`. From feasibility at one sufficiently large
integer recover an integral unit flow for the exponents and positive
rational flows for the constants. Along every active edge `e` the
constant ratio is at most `d e`, with denominator one in case of
equality. These two flows are independent of the future multiplier.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace DimensionFlow

variable {V E : Type} [DecidableEq V] [Fintype E] {G H : E → V × V}
  {A B : V → ℕ+} {a b : V → ℕ} {p q d : E → ℕ+} {T : Finset E}

/-- Total factors placed at the vertices by a pair of edge profiles. -/
def traffic (H : E → V × V) (p q : E → ℕ+) : V → ℕ+ :=
  ∏ e, pair (H e) (p e) (q e)

/-- Multiplicative conservation for ratios `p e / q e` along directed edges,
expressed without division. -/
def Balanced (H : E → V × V) (A B : V → ℕ+) (p q : E → ℕ+) : Prop :=
  A * traffic H q p = B * traffic H p q

theorem traffic_mul (H : E → V × V) (p q p' q' : E → ℕ+) :
    traffic H (p * p') (q * q') = traffic H p q * traffic H p' q' := by
  rw [traffic, traffic, traffic, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ by
    simp only [pair, Pi.mul_apply, Pi.mulSingle_mul]
    rw [mul_mul_mul_comm]

@[simp] theorem traffic_one (H : E → V × V) : traffic H 1 1 = 1 := by
  simp [traffic, pair]

/-- Local form of the balance relation. -/
theorem traffic_fibres (H : E → V × V) (p q : E → ℕ+) (v : V) :
    traffic H p q v =
      (∏ e : Fibre (fun i ↦ (H i).1) v, p e.val) *
       ∏ e : Fibre (fun i ↦ (H i).2) v, q e.val := by
  have hh (f : E → V) (w : E → ℕ+) :
      (∏ i, (Pi.mulSingle (f i) (w i) : V → ℕ+) v) = ∏ i : Fibre f v, w i.val := by
    rw [← prod_subtype (univ.filter fun i ↦ f i = v) (fun _ ↦ by simp), prod_filter]
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hi : f i = v
    · simp [hi]
    simp [hi, Ne.symm hi]
  simp only [traffic, Finset.prod_apply, pair, Pi.mul_apply, prod_mul_distrib, hh]

theorem Orients.cut_eq (h : Orients G H) (d : E → ℕ+) (S : Finset V) :
    cut H d S = cut G d S := by
  apply prod_congr rfl
  intro e _
  rcases h e with he | he <;> simp [he, iff_comm]

theorem Orients.feasible [Fintype V] (h : Orients G H) (hf : Feasible G d A B) :
    Feasible H d A B := by
  refine ⟨hf.total, fun S ↦ ?_⟩
  rw [h.cut_eq]
  exact hf.bound S

section
variable [DecidableEq E]

@[simp] theorem traffic_single (H : E → V × V) (e : E) (x y : ℕ+) :
    traffic H (Pi.mulSingle e x) (Pi.mulSingle e y) = pair (H e) x y := by
  unfold traffic
  rw [prod_eq_single_of_mem e (mem_univ _), Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  intro i _ hi
  simp [hi, pair]

private theorem Balanced.restore {e : E} {x y : ℕ+}
    (h : Balanced H (A * pair (H e) y x) (B * pair (H e) x y) p q) :
    Balanced H A B (Pi.mulSingle e x * p) (Pi.mulSingle e y * q) := by
  simpa only [Balanced, traffic_mul, traffic_single, mul_assoc] using h

variable [Fintype V]

omit [DecidableEq E] in
private theorem find_flow (n : ℕ) (hn : edgeCount d ≤ n) (h : Feasible G d A B) :
    ∃ p q : E → ℕ+, p ≤ q * d ∧ q ≤ p * d ∧ Balanced G A B p q := by
  classical
  induction n using Nat.strong_induction_on generalizing d A B with
  | ind n ih =>
  by_cases he : ∃ e, 1 < d e
  · obtain ⟨e, he⟩ := he
    obtain ⟨x, y, hx, hy, _, hf⟩ := h.remove_edge e
    have hlt : edgeCount (remove d e) < edgeCount d := by
      apply card_lt_card
      refine ⟨?_, ?_⟩
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (remove_le d e i)⟩
      intro hs
      have hh := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ e, he⟩))).2
      simp [remove] at hh
    obtain ⟨p, q, hp, hq, hb⟩ := ih _ (hlt.trans_le hn) le_rfl hf
    have restore {p q : E → ℕ+} {x y : ℕ+} (hp : p ≤ q * remove d e) (hx : x ≤ y * d e) :
        Pi.mulSingle e x * p ≤ Pi.mulSingle e y * q * d := by
      intro i
      by_cases hi : i = e
      · have hpe : p e ≤ q e := by simpa [remove] using hp e
        simp only [hi, Pi.mul_apply, Pi.mulSingle_eq_same]
        rw [mul_right_comm y]
        exact mul_le_mul' hx hpe
      simpa [remove, hi] using hp i
    exact ⟨_, _, restore hp hx, restore hq hy, hb.restore⟩
  have hd : d = 1 := funext fun e ↦
    le_antisymm (le_of_not_gt fun hv ↦ he ⟨e, hv⟩) one_le
  subst d
  have hab : A = B := by
    funext v
    exact le_antisymm (by simpa using h.bound {v}) (by simpa using h.symm.bound {v})
  exact ⟨1, 1, by simp, by simp, by simp [Balanced, hab]⟩

end

/-- Every feasible instance admits exact rational flows within the
two-sided capacities. -/
theorem Feasible.flow [Fintype V] (h : Feasible G d A B) :
    ∃ p q : E → ℕ+, p ≤ q * d ∧ q ≤ p * d ∧ Balanced G A B p q := by
  exact find_flow _ le_rfl h

/-- Multiply every budget by the same integer. -/
def scale (d : E → ℕ+) (k : ℕ+) (e : E) : ℕ+ := k * d e

/-- A constant register and some number of copies of the common alphabet. -/
def profile (A : V → ℕ+) (a : V → ℕ) (k : ℕ+) (v : V) : ℕ+ := A v * k ^ a v

/-- Size of a cut when each edge has unit weight. -/
def crossCount (G : E → V × V) (S : Finset V) : ℕ :=
  ∑ e, if (G e).1 ∈ S ↔ (G e).2 ∈ S then 0 else 1

omit [Fintype E] [DecidableEq V] in
theorem prod_profile (A : V → ℕ+) (a : V → ℕ) (k : ℕ+) (S : Finset V) :
    ∏ v ∈ S, profile A a k v = (∏ v ∈ S, A v) * k ^ (∑ v ∈ S, a v) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_mul_distrib

theorem cut_scale (G : E → V × V) (d : E → ℕ+) (k : ℕ+) (S : Finset V) :
    cut G (scale d k) S = cut G d S * k ^ crossCount G S := by
  rw [crossCount, ← prod_pow_eq_pow_sum, cut, cut, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  split <;> simp [scale, mul_comm]

theorem crossCount_eq (G : E → V × V) (S : Finset V) :
    (crossCount G S : ℤ) = ∑ e, slices (G e) S := by
  simp [crossCount, slices]

/-- A bound at a sufficiently large base forces the degree inequality. -/
theorem degree_le {c d k : ℕ+} {i j : ℕ} (hk : d < k)
    (h : c * k ^ i ≤ d * k ^ j) : i ≤ j := by
  by_contra! hn
  have h' : k * k ^ j ≤ c * k ^ i := by
    rw [mul_comm k, ← pow_succ]
    exact (pow_le_pow_right (one_le : 1 ≤ k) hn).trans (le_mul_of_one_le_left' one_le)
  exact hk.not_ge ((mul_le_mul_iff_right _).mp (h'.trans h))

theorem eventually_above (c : ℕ+) : ∀ᶠ k : ℕ+ in atTop, c < k :=
  (eventually_ge_atTop (c + 1)).mono fun _ hk ↦
    (show c < c + 1 from Nat.lt_succ_self _).trans_le hk

/-- An upper bound for the leading exponent of every cut follows by
examining the monomials separately. -/
theorem unitFlow_of_eventually [Fintype V]
    (hf : ∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k) (profile A a k) (profile B b k)) :
    ∃ H T, Orients G H ∧ UnitFlow H T (excess a b) := by
  have ht : ∑ v, excess a b v = 0 := by
    obtain ⟨k, h, hu, hv⟩ := (hf.and ((eventually_above (∏ v, A v)).and
      (eventually_above (∏ v, B v)))).exists
    have htot := h.total
    rw [prod_profile, prod_profile] at htot
    have he := le_antisymm (degree_le hv htot.le) (degree_le hu htot.ge)
    simp [excess, sum_sub_distrib, ← Nat.cast_sum, he]
  have hc (S : Finset V) : ∑ v ∈ S, excess a b v ≤ ∑ e, slices (G e) S := by
    obtain ⟨k, h, hk⟩ := (hf.and (eventually_above ((∏ v ∈ S, B v) * cut G d S))).exists
    have hh := h.bound S
    rw [prod_profile, prod_profile, cut_scale, mul_mul_mul_comm (∏ v ∈ S, B v),
      ← pow_add] at hh
    have hi := degree_le hk hh
    rw [← crossCount_eq]
    simp only [excess, sum_sub_distrib, ← Nat.cast_sum]
    omega
  obtain ⟨H, T, ho, _, hu⟩ := UnitFlow.exists_of_cuts G univ (excess a b) ht hc
  exact ⟨H, T, ho, hu⟩

section

variable [DecidableEq E]

private def loadUnits (T : Finset E) (k : ℕ+) (i : E) : ℕ+ := if i ∈ T then k else 1

private theorem traffic_units (H : E → V × V) (T : Finset E) (k : ℕ+) (v : V) :
    traffic H (loadUnits T k) 1 v = k ^ Fintype.card (Fibre (tail H T) v) ∧
      traffic H 1 (loadUnits T k) v = k ^ Fintype.card (Fibre (head H T) v) := by
  have aux (f : E → V) :
      (∏ i, (Pi.mulSingle (f i) (loadUnits T k i) : V → ℕ+) v) =
        k ^ Fintype.card (Fibre (fun i : T ↦ f i.val) v) := by
    calc
      _ = ∏ i ∈ T, if f i = v then k else 1 := by
        conv_rhs => rw [← univ_inter T, ← filter_mem_eq_inter]
        rw [prod_filter]
        apply prod_congr rfl
        intro i _
        by_cases hi : f i = v
        · simp [hi, loadUnits]
        simp [hi, Ne.symm hi]
      _ = ∏ i : T, if f i.val = v then k else 1 := prod_subtype T (fun _ ↦ Iff.rfl) _
      _ = ∏ _ : Fibre (fun i : T ↦ f i.val) v, k := by
        rw [← prod_filter]
        exact prod_subtype _ (fun _ ↦ by simp) (fun _ ↦ k)
      _ = _ := by simp
  simp only [traffic, pair, Pi.one_apply, Pi.mulSingle_one, mul_one, one_mul, Finset.prod_apply]
  exact ⟨aux (fun i ↦ (H i).1), aux (fun i ↦ (H i).2)⟩

private theorem Balanced.unscale {k : ℕ+} (hu : UnitFlow H T (excess a b))
    (h : Balanced H (profile A a k) (profile B b k) p q) :
    Balanced H A B p (q * loadUnits T k) := by
  have hl := traffic_mul H q p (loadUnits T k) 1
  have hr := traffic_mul H p q 1 (loadUnits T k)
  rw [mul_one] at hl hr
  unfold Balanced
  rw [hl, hr]
  funext v
  have hcon := congrFun h v
  have hc := Fintype.card_congr (hu.pairing v)
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  obtain ⟨hs, ht⟩ := traffic_units H T k v
  simp only [Pi.mul_apply, hs, ht] at *
  apply (mul_left_cancel (a := k ^ a v))
  calc
    _ = profile A a k v * traffic H q p v * k ^ Fintype.card (Fibre (tail H T) v) := by
      unfold profile
      ac_rfl
    _ = profile B b k v * traffic H p q v * k ^ Fintype.card (Fibre (tail H T) v) := by
      rw [hcon]
    _ = B v * traffic H p q v * k ^ (b v + Fintype.card (Fibre (tail H T) v)) := by
      rw [pow_add, profile]
      ac_rfl
    _ = _ := by
      rw [← hc, pow_add]
      ac_rfl

end

private theorem Balanced.cancel {z : E → ℕ+} (h : Balanced H A B (p * z) (q * z)) :
    Balanced H A B p q := by
  simp only [Balanced, traffic_mul, ← mul_assoc] at h
  exact mul_right_cancel h

/-- For a capacity saturated by the leading term the denominator is one.
All unused edges have bounded loads, with no extra condition. -/
def FitsLeading (T : Finset E) (d p q : E → ℕ+) : Prop :=
  ∀ e ∈ T, p e < d e * q e ∨ (p e = d e ∧ q e = 1)

private theorem Balanced.normalize (h : Balanced H A B p q)
    (hcap : ∀ e ∈ T, p e ≤ d e * q e) :
    ∃ p' q', Balanced H A B p' q' ∧ FitsLeading T d p' q' := by
  let p' := fun e ↦ if p e = d e * q e then d e else p e
  let q' := fun e ↦ if p e = d e * q e then 1 else q e
  let z := fun e ↦ if p e = d e * q e then q e else 1
  have hp : p' * z = p := by
    funext e
    by_cases he : p e = d e * q e <;> simp [p', z, he]
  have hq : q' * z = q := by
    funext e
    by_cases he : p e = d e * q e <;> simp [q', z, he]
  refine ⟨p', q', Balanced.cancel (z := z) (by rw [hp, hq]; exact h), fun e he ↦ ?_⟩
  rcases (hcap e he).eq_or_lt with hi | hi
  · exact .inr (by simp [p', q', hi])
  exact .inl (by simpa [p', q', hi.ne] using hi)

/-- Separate constant dimensions from the factors of a common multiplier.
The two flows have fixed dimensions, independent of the future multiplier. -/
theorem exists_scaled_flow [Fintype V]
    (hf : ∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k) (profile A a k) (profile B b k)) :
    ∃ H T p q, Orients G H ∧ UnitFlow H T (excess a b) ∧
      Balanced H A B p q ∧ FitsLeading T d p q := by
  classical
  obtain ⟨H, T, ho, hu⟩ := unitFlow_of_eventually hf
  obtain ⟨k, hk⟩ := hf.exists
  obtain ⟨p, q, hp, _, hb⟩ := (ho.feasible hk).flow
  have hcap (e : E) (he : e ∈ T) : p e ≤ d e * (q * loadUnits T k) e := by
    simpa only [Pi.mul_apply, scale, loadUnits, ite_eq_left he, mul_assoc, mul_comm,
      mul_left_comm] using hp e
  obtain ⟨p', q', hb', hc⟩ := (hb.unscale hu).normalize hcap
  exact ⟨H, T, p', q', ho, hu, hb', hc⟩

end DimensionFlow
