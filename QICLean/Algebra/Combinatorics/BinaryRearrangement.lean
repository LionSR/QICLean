/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.ZMod
public import QICLean.Algebra.Combinatorics.ZModTwo
public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rearrangement on bit strings

The bit strings `x : Fin n → ZMod 2` are read as binary integers `∑ i, x i * 2 ^ i`. For a finite
system of linear forms `L j` over `ZMod 2` in finitely many variables `x k`, consider the sum

`∑ x, ∏ j, f j (∑ k, L j k • x k)`

for nonnegative functions `f j` on bit strings. We prove that it does not decrease when every `f j`
is replaced by its rearrangement that is decreasing in the binary order. It is the analogue
for the group `(ZMod 2)^n` of the rearrangement inequality of Brascamp, Lieb and Luttinger, and it
holds for every system of forms and for different functions `f j`.

The proof sorts all functions simultaneously on the pairs `{x, x + e}`, where `e` is a nonzero bit
string and `i` its highest nonzero bit, so that the larger value is at the string whose `i`-th bit
vanishes. On each pair the sum is the case of one bit, where a function is `a + b (-1)^x` with
`a ≥ 0`; expanding the product, only the products of the numbers `b` over dependent sets of forms
survive, and sorting replaces `b` by `|b|`. A function sorted on all these pairs is decreasing in
the binary order.

## Main definitions

* `BinaryRearrangement.binaryIndex` — a bit string as a binary integer.
* `BinaryRearrangement.IsBinaryDecreasing` — a function decreasing in the binary order.
* `BinaryRearrangement.linearFormSum` — the sum of products over a system of linear forms.

## Main results

* `BinaryRearrangement.linearFormSum_le_of_isBinaryDecreasing` — the rearrangement inequality.
* `BinaryRearrangement.exists_perm_isBinaryDecreasing`,
  `BinaryRearrangement.eq_of_isBinaryDecreasing` — the decreasing rearrangement exists and is
  unique.
-/

@[expose] public section

namespace BinaryRearrangement

variable {n : ℕ} {J κ : Type*} [Fintype J] [Fintype κ] [DecidableEq κ]

/-- The bit string `x` read as the binary integer `∑ i, x i * 2 ^ i`. -/
def binaryIndex : (Fin n → ZMod 2) ≃ Fin (2 ^ n) := finFunctionFinEquiv

/-- The function `f` on bit strings is decreasing in the binary order. -/
def IsBinaryDecreasing (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  ∀ x y, binaryIndex x ≤ binaryIndex y → f y ≤ f x

/-- The sum `∑ x, ∏ j, f j (L j x)` over the values `x k` of the variables, where `L j` is the
linear form `∑ k, L j k • x k`. -/
def linearFormSum (L : J → κ → ZMod 2) (f : J → (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ x : κ → Fin n → ZMod 2, ∏ j, f j (∑ k, L j k • x k)

/-! ### The binary order -/

theorem testBit_binaryIndex (x : Fin n → ZMod 2) (i : Fin n) :
    (binaryIndex x : ℕ).testBit i = decide (x i = 1) := by
  have h : x i = (binaryIndex.symm (binaryIndex x)) i := by rw [Equiv.symm_apply_apply]
  have h2 : ((x i : ZMod 2) : Fin 2).val = (binaryIndex x : ℕ) / 2 ^ (i : ℕ) % 2 := by
    conv_lhs => rw [h]
    rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h2]
  rcases ZMod.eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

theorem testBit_binaryIndex_of_le (x : Fin n → ZMod 2) {i : ℕ} (hi : n ≤ i) :
    (binaryIndex x : ℕ).testBit i = false :=
  Nat.testBit_lt_two_pow ((binaryIndex x).isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hi))

/-- A bit string is below another one when they agree above the bit `i`, where the first is `0` and
the second is `1`. -/
theorem binaryIndex_lt {x y : Fin n → ZMod 2} (i : Fin n) (hx : x i = 0) (hy : y i = 1)
    (h : ∀ k, i < k → x k = y k) : binaryIndex x < binaryIndex y := by
  refine Nat.lt_of_testBit i ?_ ?_ fun j hj ↦ ?_
  · rw [testBit_binaryIndex, hx]; decide
  · rw [testBit_binaryIndex, hy]; decide
  · rcases lt_or_ge j n with hjn | hjn
    · have := h ⟨j, hjn⟩ hj
      simpa using (testBit_binaryIndex x ⟨j, hjn⟩).trans
        ((congrArg (fun b ↦ decide (b = 1)) this).trans (testBit_binaryIndex y ⟨j, hjn⟩).symm)
    · rw [testBit_binaryIndex_of_le x hjn, testBit_binaryIndex_of_le y hjn]

/-- If `x` is below `y`, then at the highest bit where they differ `x` is `0` and `y` is `1`. -/
theorem exists_highest_bit_of_lt {x y : Fin n → ZMod 2} (h : binaryIndex x < binaryIndex y) :
    ∃ i, x i = 0 ∧ y i = 1 ∧ ∀ k, i < k → x k = y k := by
  classical
  have hne : (Finset.univ.filter fun i ↦ x i ≠ y i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun hxy : x = y ↦ (h.ne (congrArg _ hxy)))
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ id hne
  have hi' : x i ≠ y i := by simpa using hi
  have habove (k : Fin n) (hk : i < k) : x k = y k := by
    by_contra hxy
    exact absurd (hmax k (by simpa using hxy)) (not_le.mpr hk)
  rcases ZMod.eq_zero_or_one (x i) with hx | hx <;> rcases ZMod.eq_zero_or_one (y i) with hy | hy
  · exact absurd (hx.trans hy.symm) hi'
  · exact ⟨i, hx, hy, habove⟩
  · exact absurd (binaryIndex_lt i hy hx fun k hk ↦ (habove k hk).symm) h.asymm
  · exact absurd (hx.trans hy.symm) hi'

/-- **The decreasing rearrangement exists.** -/
theorem exists_perm_isBinaryDecreasing (f : (Fin n → ZMod 2) → ℝ) :
    ∃ σ : Equiv.Perm (Fin n → ZMod 2), IsBinaryDecreasing (f ∘ σ) := by
  let g : Fin (2 ^ n) → ℝ := fun k ↦ -f (binaryIndex.symm k)
  refine ⟨(binaryIndex.trans (Tuple.sort g)).trans binaryIndex.symm, fun x y hxy ↦ ?_⟩
  have := Tuple.monotone_sort g hxy
  simpa [g] using this

/-- **The decreasing rearrangement is unique.** -/
theorem eq_of_isBinaryDecreasing {f g : (Fin n → ZMod 2) → ℝ} (hf : IsBinaryDecreasing f)
    (hg : IsBinaryDecreasing g) (σ : Equiv.Perm (Fin n → ZMod 2)) (h : g = f ∘ σ) : g = f := by
  let F : Fin (2 ^ n) → ℝ := fun k ↦ f (binaryIndex.symm k)
  let τ : Equiv.Perm (Fin (2 ^ n)) := (binaryIndex.symm.trans σ).trans binaryIndex
  have h1 : Antitone (F ∘ (1 : Equiv.Perm (Fin (2 ^ n)))) := fun a b hab ↦
    hf _ _ (by simpa using hab)
  have h2 : Antitone (F ∘ τ) := fun a b hab ↦ by
    have := hg (binaryIndex.symm a) (binaryIndex.symm b) (by simpa using hab)
    simpa [F, τ, h] using this
  have h3 := Tuple.unique_antitone h2 h1
  funext x
  have := congrFun h3 (binaryIndex x)
  simpa [F, τ, h] using this

/-! ### Sorting on the pairs of a translation -/

/-- The real sign `(-1)^x` of a bit. -/
private def sgn (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;> rcases ZMod.eq_zero_or_one y with rfl | rfl <;>
    simp [sgn, show (1 + 1 : ZMod 2) = 0 from rfl]

private theorem sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sgn_add, ih]

private theorem add_add_self (x e : Fin n → ZMod 2) : x + e + e = x := by
  rw [add_assoc, ZModModule.add_self, add_zero]

/-- The function `f` sorted on every pair `{x, x + e}`: the larger value is at the string whose
`i`-th bit vanishes. -/
noncomputable def pairSort (e : Fin n → ZMod 2) (i : Fin n) (f : (Fin n → ZMod 2) → ℝ) :
    (Fin n → ZMod 2) → ℝ :=
  fun x ↦ if x i = 0 then max (f x) (f (x + e)) else min (f x) (f (x + e))

private noncomputable def mean (e : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : ℝ := (f x + f (x + e)) / 2

private noncomputable def diff (e : Fin n → ZMod 2) (i : Fin n) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : ℝ := sgn (x i) * (f x - f (x + e)) / 2

private theorem eq_mean_add_diff (e : Fin n → ZMod 2) (i : Fin n) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : f x = mean e f x + diff e i f x * sgn (x i) := by
  have : sgn (x i) * sgn (x i) = 1 := by unfold sgn; split_ifs <;> norm_num
  unfold mean diff
  linear_combination (-(f x - f (x + e)) / 2) * this

private theorem pairSort_eq (e : Fin n → ZMod 2) (i : Fin n) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : pairSort e i f x = mean e f x + |diff e i f x| * sgn (x i) := by
  unfold pairSort mean diff sgn
  have habs : |f x - f (x + e)| = max (f x) (f (x + e)) - min (f x) (f (x + e)) :=
    (max_sub_min_eq_abs' _ _).symm
  have hadd := max_add_min (f x) (f (x + e))
  split_ifs with h
  · rw [one_mul, abs_div, habs, abs_two]; linarith
  · rw [neg_one_mul, abs_div, abs_neg, habs, abs_two]; linarith

private theorem mean_add (e : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) :
    mean e f (x + e) = mean e f x := by
  unfold mean; rw [add_add_self, add_comm]

private theorem diff_add {e : Fin n → ZMod 2} {i : Fin n} (he : e i = 1)
    (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : diff e i f (x + e) = diff e i f x := by
  unfold diff
  rw [add_add_self, Pi.add_apply, he, sgn_add, show sgn 1 = -1 by simp [sgn]]
  ring

private theorem smul_cases (e : Fin n → ZMod 2) (g : (Fin n → ZMod 2) → ℝ)
    (hg : ∀ x, g (x + e) = g x) (c : ZMod 2) (x : Fin n → ZMod 2) : g (x + c • e) = g x := by
  rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp [hg]

/-- The sum of a product that is invariant under the translation of every variable, against the
sign of a linear form, vanishes unless the form is zero. Hence it increases with the product. -/
private theorem sum_mul_sgn_le {e : Fin n → ZMod 2} {i : Fin n} (he : e i = 1)
    (ℓ : κ → ZMod 2) (G H : (κ → Fin n → ZMod 2) → ℝ) (hGH : ∀ x, G x ≤ H x)
    (hG : ∀ x k, G (x + Pi.single k e) = G x) (hH : ∀ x k, H (x + Pi.single k e) = H x) :
    ∑ x, G x * sgn ((∑ k, ℓ k • x k) i) ≤ ∑ x, H x * sgn ((∑ k, ℓ k • x k) i) := by
  by_cases hℓ : ℓ = 0
  · refine Finset.sum_le_sum fun x _ ↦ ?_
    simpa [hℓ, sgn] using hGH x
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hℓ
    have hk1 : ℓ k = 1 := (ZMod.eq_zero_or_one (ℓ k)).resolve_left hk
    have key (F : (κ → Fin n → ZMod 2) → ℝ) (hF : ∀ x k, F (x + Pi.single k e) = F x) :
        ∑ x, F x * sgn ((∑ k, ℓ k • x k) i) = 0 := by
      have h1 : ∑ x, F x * sgn ((∑ k, ℓ k • x k) i) = ∑ x, -(F x * sgn ((∑ k, ℓ k • x k) i)) := by
        rw [← Equiv.sum_comp (Equiv.addRight (Pi.single k e : κ → Fin n → ZMod 2))]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have : (∑ k', ℓ k' • (x + Pi.single k e : κ → Fin n → ZMod 2) k') =
            (∑ k', ℓ k' • x k') + e := by
          simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
          simp [hk1]
        rw [Equiv.coe_addRight, hF, this, Pi.add_apply, he, sgn_add,
          show sgn 1 = -1 by simp [sgn]]
        ring
      rw [Finset.sum_neg_distrib] at h1
      linarith
    rw [key G hG, key H hH]

/-- **Sorting on pairs does not decrease a sum over linear forms.** -/
theorem linearFormSum_le_pairSort (L : J → κ → ZMod 2) {f : J → (Fin n → ZMod 2) → ℝ}
    (hf : ∀ j x, 0 ≤ f j x) {e : Fin n → ZMod 2} {i : Fin n} (he : e i = 1) :
    linearFormSum L f ≤ linearFormSum L fun j ↦ pairSort e i (f j) := by
  classical
  have expand (b : J → (Fin n → ZMod 2) → ℝ) :
      ∑ x : κ → Fin n → ZMod 2, ∏ j, (mean e (f j) (∑ k, L j k • x k) +
        b j (∑ k, L j k • x k) * sgn ((∑ k, L j k • x k) i)) =
      ∑ s : Finset J, ∑ x : κ → Fin n → ZMod 2,
        ((∏ j ∈ s, mean e (f j) (∑ k, L j k • x k)) * ∏ j ∈ sᶜ, b j (∑ k, L j k • x k)) *
          sgn ((∑ k, (∑ j ∈ sᶜ, L j k) • x k) i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have : (∑ k, (∑ j ∈ sᶜ, L j k) • x k) = ∑ j ∈ sᶜ, ∑ k, L j k • x k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul]
    rw [this, Finset.sum_apply, sgn_sum, Finset.prod_mul_distrib, mul_assoc]
  have h1 : linearFormSum L f = ∑ x : κ → Fin n → ZMod 2, ∏ j, (mean e (f j) (∑ k, L j k • x k) +
      diff e i (f j) (∑ k, L j k • x k) * sgn ((∑ k, L j k • x k) i)) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun j _ ↦ eq_mean_add_diff e i _ _
  have h2 : linearFormSum L (fun j ↦ pairSort e i (f j)) =
      ∑ x : κ → Fin n → ZMod 2, ∏ j, (mean e (f j) (∑ k, L j k • x k) +
        |diff e i (f j) (∑ k, L j k • x k)| * sgn ((∑ k, L j k • x k) i)) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun j _ ↦ pairSort_eq e i _ _
  have shift (j : J) (x : κ → Fin n → ZMod 2) (k : κ) :
      ∑ k', L j k' • (x + Pi.single k e : κ → Fin n → ZMod 2) k' =
        (∑ k', L j k' • x k') + L j k • e := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have hmean (j : J) (x : Fin n → ZMod 2) : 0 ≤ mean e (f j) x :=
    div_nonneg (add_nonneg (hf _ _) (hf _ _)) (by norm_num)
  rw [h1, h2, expand fun j ↦ diff e i (f j), expand fun j x ↦ |diff e i (f j) x|]
  refine Finset.sum_le_sum fun s _ ↦ sum_mul_sgn_le he _ _ _ (fun x ↦ ?_) (fun x k ↦ ?_) ?_
  · refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ ↦ hmean j _)
    rw [← Finset.abs_prod]
    exact le_abs_self _
  · simp only [shift, smul_cases e _ (mean_add e _), smul_cases e _ (diff_add he _)]
  · intro x k
    simp only [shift, smul_cases e _ (mean_add e _), smul_cases e _ (diff_add he _)]

/-- The permutation that sorts `f` on the pairs `{x, x + e}`. -/
private noncomputable def swapPerm {e : Fin n → ZMod 2} {i : Fin n} (he : e i = 1)
    (f : (Fin n → ZMod 2) → ℝ) : Equiv.Perm (Fin n → ZMod 2) :=
  Function.Involutive.toPerm
    (fun x ↦ if pairSort e i f x = f x then x else x + e) fun x ↦ by
    have hx : pairSort e i f (x + e) + pairSort e i f x = f (x + e) + f x := by
      have h1 := pairSort_eq e i f x
      have h2 := pairSort_eq e i f (x + e)
      rw [mean_add, diff_add he, Pi.add_apply, he, sgn_add, show sgn 1 = -1 by simp [sgn]] at h2
      rw [h1, h2]; unfold mean; ring
    by_cases h : pairSort e i f x = f x
    · simp [h]
    · have h' : pairSort e i f (x + e) ≠ f (x + e) := fun h' ↦ h (by linarith)
      simp [h, h', add_add_self]

private theorem comp_swapPerm {e : Fin n → ZMod 2} {i : Fin n} (he : e i = 1)
    (f : (Fin n → ZMod 2) → ℝ) : f ∘ swapPerm he f = pairSort e i f := by
  funext x
  change f (if pairSort e i f x = f x then x else x + e) = _
  split_ifs with h
  · exact h.symm
  · unfold pairSort at h ⊢
    split_ifs at h ⊢
    · rcases max_choice (f x) (f (x + e)) with h1 | h1
      · exact absurd h1 h
      · exact h1.symm
    · rcases min_choice (f x) (f (x + e)) with h1 | h1
      · exact absurd h1 h
      · exact h1.symm

/-- Sorting on pairs lowers the first moment of the binary index, strictly when a pair was out of
order. -/
private theorem moment_pairSort {e : Fin n → ZMod 2} {i : Fin n} (he : e i = 1)
    (htop : ∀ k, i < k → e k = 0) (f : (Fin n → ZMod 2) → ℝ) :
    ∑ x, (binaryIndex x : ℝ) * pairSort e i f x ≤ ∑ x, (binaryIndex x : ℝ) * f x ∧
      ((∃ x, x i = 0 ∧ f x < f (x + e)) →
        ∑ x, (binaryIndex x : ℝ) * pairSort e i f x < ∑ x, (binaryIndex x : ℝ) * f x) := by
  have double (g : (Fin n → ZMod 2) → ℝ) : ∑ x, (binaryIndex x : ℝ) * g x =
      (∑ x, ((binaryIndex x : ℝ) * g x + (binaryIndex (x + e) : ℝ) * g (x + e))) / 2 := by
    have h : ∑ x, (binaryIndex (x + e) : ℝ) * g (x + e) = ∑ x, (binaryIndex x : ℝ) * g x :=
      Equiv.sum_comp (Equiv.addRight e) fun x ↦ (binaryIndex x : ℝ) * g x
    rw [Finset.sum_add_distrib, h]
    ring
  have hlt (x : Fin n → ZMod 2) (hx : x i = 0) :
      (binaryIndex x : ℝ) < (binaryIndex (x + e) : ℝ) := by
    have := binaryIndex_lt (x := x) (y := x + e) i hx (by simp [hx, he])
      fun k hk ↦ by simp [htop k hk]
    exact_mod_cast this
  have term0 (x : Fin n → ZMod 2) (hx : x i = 0) :
      (binaryIndex x : ℝ) * pairSort e i f x +
        (binaryIndex (x + e) : ℝ) * pairSort e i f (x + e) =
      (binaryIndex x : ℝ) * f x + (binaryIndex (x + e) : ℝ) * f (x + e) -
        ((binaryIndex (x + e) : ℝ) - binaryIndex x) * (max (f x) (f (x + e)) - f x) := by
    have hx' : (x + e) i ≠ 0 := by simp [hx, he]
    unfold pairSort
    rw [ite_eq_left hx, ite_eq_right hx', add_add_self, min_comm]
    linear_combination (binaryIndex (x + e) : ℝ) * max_add_min (f x) (f (x + e))
  have term (x : Fin n → ZMod 2) :
      (binaryIndex x : ℝ) * pairSort e i f x +
        (binaryIndex (x + e) : ℝ) * pairSort e i f (x + e) ≤
      (binaryIndex x : ℝ) * f x + (binaryIndex (x + e) : ℝ) * f (x + e) := by
    have main (x : Fin n → ZMod 2) (hx : x i = 0) :
        (binaryIndex x : ℝ) * pairSort e i f x +
          (binaryIndex (x + e) : ℝ) * pairSort e i f (x + e) ≤
        (binaryIndex x : ℝ) * f x + (binaryIndex (x + e) : ℝ) * f (x + e) := by
      rw [term0 x hx, sub_le_self_iff]
      exact mul_nonneg (sub_nonneg.mpr (hlt x hx).le) (sub_nonneg.mpr (le_max_left _ _))
    rcases ZMod.eq_zero_or_one (x i) with hx | hx
    · exact main x hx
    · have := main (x + e) (by rw [Pi.add_apply, hx, he]; rfl)
      rw [add_add_self] at this
      linarith
  refine ⟨?_, fun ⟨x, hx, hfx⟩ ↦ ?_⟩
  · rw [double, double f]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ term x) (by norm_num)
  · rw [double, double f]
    refine div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun x _ ↦ term x) ⟨x, Finset.mem_univ x, ?_⟩) (by norm_num)
    rw [term0 x hx, sub_lt_self_iff, max_eq_right hfx.le]
    exact mul_pos (sub_pos.mpr (hlt x hx)) (sub_pos.mpr hfx)

/-! ### The rearrangement inequality -/

/-- **Rearrangement inequality on bit strings.** For every finite system of linear forms over
`ZMod 2` and all nonnegative functions `f j`, the sum `∑ x, ∏ j, f j (L j x)` is at most the same
sum for the rearrangements `g j = f j ∘ σ j` that are decreasing in the binary order. -/
theorem linearFormSum_le_of_isBinaryDecreasing (L : J → κ → ZMod 2)
    {f g : J → (Fin n → ZMod 2) → ℝ} (hf : ∀ j x, 0 ≤ f j x)
    (σ : J → Equiv.Perm (Fin n → ZMod 2)) (hg : ∀ j, g j = f j ∘ σ j)
    (hdec : ∀ j, IsBinaryDecreasing (g j)) : linearFormSum L f ≤ linearFormSum L g := by
  classical
  let S : Finset (J → Equiv.Perm (Fin n → ZMod 2)) :=
    Finset.univ.filter fun τ ↦ linearFormSum L f ≤ linearFormSum L fun j ↦ f j ∘ τ j
  have hS : S.Nonempty := ⟨fun _ ↦ 1, by simp [S, Function.comp_def]⟩
  obtain ⟨τ, hτ, hmin⟩ := Finset.exists_min_image S
    (fun τ ↦ ∑ j, ∑ x, (binaryIndex x : ℝ) * (f j ∘ τ j) x) hS
  have hτ' : linearFormSum L f ≤ linearFormSum L fun j ↦ f j ∘ τ j := by simpa [S] using hτ
  have hsorted (j : J) : IsBinaryDecreasing (f j ∘ τ j) := by
    by_contra hcon
    unfold IsBinaryDecreasing at hcon
    push Not at hcon
    obtain ⟨x, y, hxy, hlt⟩ := hcon
    have hxy' : binaryIndex x < binaryIndex y :=
      lt_of_le_of_ne hxy fun h ↦ hlt.ne (by rw [binaryIndex.injective h])
    obtain ⟨i, hx, hy, habove⟩ := exists_highest_bit_of_lt hxy'
    have he : (x + y) i = 1 := by simp [hx, hy]
    have htop (k : Fin n) (hk : i < k) : (x + y) k = 0 := by
      rw [Pi.add_apply, habove k hk]; exact CharTwo.add_self_eq_zero _
    have hye : x + (x + y) = y := by rw [← add_assoc, ZModModule.add_self, zero_add]
    let ρ : J → Equiv.Perm (Fin n → ZMod 2) := fun j ↦ (swapPerm he (f j ∘ τ j)).trans (τ j)
    have hρ (j : J) : f j ∘ ρ j = pairSort (x + y) i (f j ∘ τ j) := by
      rw [← comp_swapPerm he]; rfl
    have hmem : ρ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [hρ]
      exact hτ'.trans (linearFormSum_le_pairSort L (fun j x ↦ hf j _) he)
    refine absurd (hmin ρ hmem) (not_le.mpr ?_)
    simp only [hρ]
    exact Finset.sum_lt_sum (fun j _ ↦ (moment_pairSort he htop _).1)
      ⟨j, Finset.mem_univ j, (moment_pairSort he htop _).2 ⟨x, hx, by rwa [hye]⟩⟩
  have hfinal (j : J) : g j = f j ∘ τ j :=
    eq_of_isBinaryDecreasing (hsorted j) (hdec j) ((σ j).trans (τ j).symm) (by
      rw [hg j]; funext x; simp)
  rw [show g = fun j ↦ f j ∘ τ j from funext hfinal]
  exact hτ'

end BinaryRearrangement
