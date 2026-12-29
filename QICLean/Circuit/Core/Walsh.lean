/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.BitQueries
public import Mathlib.Data.Finset.SymmDiff

/-!
# Weighted Walsh expansion for bit-dependent operators

On bounded sets of records the expansion is exact. Absolute coefficient
norms with the geometric weight z^|S| control both the size of a linear
combination of unitaries and its tail after a query cutoff. Products
obey a dimension-independent bound for all z ≥ 1.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator symmDiff

namespace QuantumCircuit.Oracle

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {S T D : Finset ι} {z r : ℝ}

local notation "Op" => Matrix α α ℂ
local notation "Input" => (ι → Bool)

variable {A B : (ι → Bool) → Matrix α α ℂ}

omit [Fintype ι] in
/-- Sign characters multiply by symmetric difference of the addresses. -/
theorem parity_symmDiff (S T : Finset ι) (b : Input) :
    parityOn (S ∆ T) b = parityOn S b * parityOn T b := by
  have hs (S T : Finset ι) :
      parityOn S b = parityOn (S \ T) b * parityOn (S ∩ T) b := by
    rw [parityOn, parityOn, parityOn, ← Finset.prod_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  have ht : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ he he' ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp he').1
  have he : parityOn (S ∆ T) b = parityOn (S \ T) b * parityOn (T \ S) b :=
    Finset.prod_union ht
  rw [he, hs S T, hs T S, Finset.inter_comm T S, mul_mul_mul_comm, parity_mul_self, mul_one]

private theorem sum_signs (b c : Input) :
    ∑ S, parityOn S b * parityOn S c =
      if c = b then (Fintype.card Input : ℂ) else 0 := by
  by_cases h : c = b
  · subst c
    simp [parity_mul_self, Fintype.card_finset]
  rw [ite_eq_right h]
  simp only [parityOn, ← Finset.prod_mul_distrib, ← Finset.powerset_univ (α := ι),
    ← Finset.prod_one_add]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  cases hc : c i <;> cases hb : b i <;> simp_all

/-- Walsh coefficient, normalized by the size of the Boolean cube. -/
noncomputable def walsh (A : Input → Op) (S : Finset ι) : Op :=
  (Fintype.card Input : ℂ)⁻¹ • ∑ b, parityOn S b • A b

/-- Inversion on the whole Boolean cube. -/
theorem walsh_inversion (A : Input → Op) (b : Input) :
    ∑ S, parityOn S b • walsh A S = A b := by
  have hd : (Fintype.card Input : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he (S : Finset ι) : parityOn S b • walsh A S =
      (Fintype.card Input : ℂ)⁻¹ • ∑ c, (parityOn S b * parityOn S c) • A c := by
    rw [walsh, smul_comm]
    simp only [Finset.smul_sum, smul_smul]
  simp only [he, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_signs, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, inv_smul_smul₀ hd]

/-- A term depending on a prescribed set of bits has no coefficient
involving any address outside it. -/
theorem walsh_eq_zero (h : ∀ b c, (∀ i ∈ D, b i = c i) → A b = A c) (hs : ¬ S ⊆ D) :
    walsh A S = 0 := by
  ext i j
  simp only [walsh, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply, smul_eq_mul]
  rw [sum_parity_of_depends (f := fun b ↦ A b i j)
    (fun b c he ↦ congrArg (fun B : Op ↦ B i j) (h b c he)) hs, mul_zero]

/-- Walsh coefficients of sums. -/
theorem walsh_sum {β : Type*} (I : Finset β) (F : β → Input → Op) (S : Finset ι) :
    walsh (fun b ↦ ∑ i ∈ I, F i b) S = ∑ i ∈ I, walsh (F i) S := by
  simp only [walsh, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- The expansion respects subtraction. -/
theorem walsh_sub (A B : Input → Op) (S : Finset ι) :
    walsh (fun b ↦ A b - B b) S = walsh A S - walsh B S := by
  simp only [walsh, smul_sub, Finset.sum_sub_distrib]

/-- The expansion respects scaling. -/
theorem walsh_smul (A : Input → Op) (c : ℂ) (S : Finset ι) :
    walsh (fun b ↦ c • A b) S = c • walsh A S := by
  rw [walsh, walsh, smul_comm c]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Boolean convolution, preserving the order of the matrix factors. -/
theorem walsh_mul (A B : Input → Op) (S : Finset ι) :
    walsh (fun b ↦ A b * B b) S = ∑ T, walsh A T * walsh B (T ∆ S) := by
  have he : (fun b ↦ A b * B b) =
      (fun b ↦ ∑ T, (parityOn T b • walsh A T) * B b) := by
    funext b
    rw [← Matrix.sum_mul, walsh_inversion]
  rw [he, walsh_sum _ (fun T b ↦ (parityOn T b • walsh A T) * B b)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  conv_rhs =>
    arg 2
    rw [walsh]
  rw [Matrix.mul_smul, Matrix.mul_sum]
  rw [walsh]
  simp only [parity_symmDiff, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (parityOn S _) (parityOn T _)]

/-- Geometric weight per queried address. -/
noncomputable def mass (z : ℝ) (A : Input → Op) : ℝ :=
  ∑ S, z ^ S.card * ‖walsh A S‖

/-- Every coefficient is bounded by the uniform norm. -/
theorem norm_walsh_le (h : ∀ b, ‖A b‖ ≤ r) (S : Finset ι) :
    ‖walsh A S‖ ≤ r := by
  have hd : 0 < (Fintype.card Input : ℝ) := by positivity
  rw [walsh, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hd]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ r)
      (f := fun b ↦ ‖parityOn S b • A b‖) fun b _ ↦ by
        rw [norm_smul, norm_parity, one_mul]; exact h b)

/-- Bound the absolute mass from above by the uniform norm and the
number of bits on which the function depends. -/
theorem mass_le_of_depends (hz : 1 ≤ z) (h : ∀ b, ‖A b‖ ≤ r)
    (hd : ∀ b c, (∀ i ∈ D, b i = c i) → A b = A c) :
    mass z A ≤ (2 * z) ^ D.card * r := by
  unfold mass
  rw [← Finset.sum_subset (Finset.subset_univ D.powerset) (by
    intro S _ hs
    rw [walsh_eq_zero hd (mt Finset.mem_powerset.mpr hs), norm_zero, mul_zero])]
  calc
    _ ≤ ∑ _ ∈ D.powerset, z ^ D.card * r := by
      refine Finset.sum_le_sum fun S hS ↦ mul_le_mul ?_ (norm_walsh_le h S)
        (norm_nonneg _) (by positivity)
      exact pow_le_pow_right₀ hz (Finset.card_le_card (Finset.mem_powerset.mp hS))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
        mul_pow, mul_assoc]

/-- Constant families carry just their norm. -/
theorem mass_const_le (hz : 1 ≤ z) (A : Op) (ι : Type) [Fintype ι] [DecidableEq ι] :
    mass z (fun _ : ι → Bool ↦ A) ≤ ‖A‖ := by
  simpa using mass_le_of_depends (D := (∅ : Finset ι)) (A := fun _ ↦ A)
    hz (fun _ ↦ le_rfl) (fun _ _ _ ↦ rfl)

/-- The absolute mass controls the norm pointwise. -/
theorem norm_le_mass (hz : 1 ≤ z) (A : Input → Op) (b : Input) :
    ‖A b‖ ≤ mass z A := by
  conv_lhs => rw [← walsh_inversion A b]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [norm_smul, norm_parity]
  exact mul_le_mul_of_nonneg_right (one_le_pow₀ hz) (norm_nonneg _)

theorem mass_nonneg (hz : 1 ≤ z) (A : Input → Op) : 0 ≤ mass z A :=
  (norm_nonneg _).trans (norm_le_mass hz A (fun _ ↦ false))

theorem mass_sub_le (hz : 1 ≤ z) (A B : Input → Op) :
    mass z (fun b ↦ A b - B b) ≤ mass z A + mass z B := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [walsh_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

theorem mass_smul (z : ℝ) (c : ℂ) (A : Input → Op) :
    mass z (fun b ↦ c • A b) = ‖c‖ * mass z A := by
  simp only [mass, walsh_smul, norm_smul, Finset.mul_sum, mul_left_comm _ ‖c‖]

theorem mass_sum_le {β : Type*} (hz : 1 ≤ z) (I : Finset β) (F : β → Input → Op) :
    mass z (fun b ↦ ∑ i ∈ I, F i b) ≤ ∑ i ∈ I, mass z (F i) := by
  unfold mass
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [walsh_sum _ _ _, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- Multiplication costs at most the product of the two masses.
The exponent only pays for addresses appearing an odd number of times. -/
theorem mass_mul_le (hz : 1 ≤ z) (A B : Input → Op) :
    mass z (fun b ↦ A b * B b) ≤ mass z A * mass z B := by
  let a (S : Finset ι) := z ^ S.card * ‖walsh A S‖
  let g (S : Finset ι) := z ^ S.card * ‖walsh B S‖
  have h (S T : Finset ι) : z ^ S.card * ‖walsh A T * walsh B (T ∆ S)‖ ≤
      a T * g (T ∆ S) := by
    have hc : S.card ≤ T.card + (T ∆ S).card := by
      simpa using (Finset.card_le_card (Finset.symmDiff_subset_union
        (s := T) (t := T ∆ S))).trans (Finset.card_union_le _ _)
    dsimp only [a,g]
    rw [mul_mul_mul_comm, ← pow_add]
    exact mul_le_mul (pow_le_pow_right₀ hz hc) (norm_mul_le _ _) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ S, ∑ T, a T * g (T ∆ S) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [walsh_mul]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ z ^ S.card)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun T _ ↦ h S T
    _ = _ := by
      rw [Finset.sum_comm]
      unfold mass
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have ht : Function.Involutive (fun S ↦ T ∆ S) := symmDiff_symmDiff_cancel_left T
      rw [← Finset.mul_sum]
      exact congrArg (fun y ↦ a T * y) (Equiv.sum_comp (ht.toPerm _) g)

/-- A unitary family with small weighted mass admits a linear combination
of sign characters with absolute coefficient sum at most two. -/
theorem walsh_cost (hz : 1 ≤ z) (ha : mass z A ≤ z) (hu : ∀ b, ‖A b‖ ≤ 1) :
    ∑ S, ‖walsh A S‖ ≤ 2 := by
  let R := (Finset.univ : Finset (Finset ι)).erase ∅
  have hb : z * ∑ S ∈ R, ‖walsh A S‖ ≤ z := by
    apply le_trans _ ha
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun S hs ↦
      mul_le_mul_of_nonneg_right (le_self_pow₀ hz (Finset.card_ne_zero.mpr
        (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hs).1))) (norm_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)), show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add (norm_walsh_le hu ∅) ((mul_le_mul_iff_right₀ (by linarith : 0 < z)).mp
    (by rwa [mul_one]))

/-- Truncation at degree n in operator norm, uniformly over the input. -/
theorem walsh_tail (hz : 1 ≤ z) (A : Input → Op) (n : ℕ) (b : Input) :
    ‖(∑ S with S.card ≤ n, parityOn S b • walsh A S) - A b‖ ≤ mass z A / z ^ (n + 1) := by
  let I := Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ n)
  let f := fun S ↦ parityOn S b • walsh A S
  have he : (∑ S ∈ I, f S) - A b = -∑ S ∈ Iᶜ, f S := by
    rw [← walsh_inversion A b, ← show (∑ i ∈ I, f i) + ∑ i ∈ Iᶜ, f i = ∑ i, parityOn i b • walsh A i
      from Finset.sum_add_sum_compl I f, sub_add_cancel_left]
  rw [he, norm_neg, le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ z ^ (n + 1))).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun S ↦ z ^ S.card * ‖walsh A S‖)
      (Finset.subset_univ _) (by intros; positivity))
  have hc : n < S.card := by simpa [I] using hS
  dsimp only [f]
  rw [norm_smul, norm_parity, one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hc) (norm_nonneg _)

end QuantumCircuit.Oracle
