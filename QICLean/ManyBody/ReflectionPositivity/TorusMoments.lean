/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CentralBinomialBounds
public import QICLean.ManyBody.ReflectionPositivity.MeanCosine
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Even moments of the mean of the cosines

For `d ≥ 3` and `2i < ℓ`, the average of `u(k)^{2i}` over the wave vectors `k` of the torus
`(ℤ/ℓ)^d`, where `u(k) = d⁻¹ ∑ⱼ cos kⱼ`, is at most its value in three dimensions, which is
`qᵢ rᵢ` with the probabilities of `QICLean.Analysis.Real.CentralBinomialBounds`. It is the return
probability after `2i` steps of the simple random walk. In dimension two the average is `qᵢ²`.

## Main results

* `ManyBody.sum_meanCos_pow_le`, `ManyBody.sum_meanCos_pow_two`
-/

@[expose] public section

open Real (centralProb trinomialProb)

namespace ManyBody

variable {ℓ : ℕ} [NeZero ℓ]

/-- `cos(2πa/ℓ)` for a residue `a` modulo `ℓ`. -/
private noncomputable def cosZ (a : ZMod ℓ) : ℝ := (ZMod.stdAddChar a).re

/-- The moments of the cosine. -/
private theorem sum_cosZ_pow {n : ℕ} (hn : n < ℓ) :
    ∑ a : ZMod ℓ, cosZ a ^ n = if Even n then (ℓ : ℝ) * centralProb (n / 2) else 0 := by
  have hcos : ∀ a : ZMod ℓ, (cosZ a : ℂ) = (ZMod.stdAddChar a + ZMod.stdAddChar (-a)) / 2 := by
    intro a
    rw [cosZ, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj, Complex.re_eq_add_conj]
  have hterm : ∀ a : ZMod ℓ, ((cosZ a ^ n : ℝ) : ℂ) = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℂ) / 2 ^ n * ZMod.stdAddChar (a * ((j : ZMod ℓ) - ((n - j : ℕ) : ZMod ℓ))) := by
    intro a
    rw [Complex.ofReal_pow, hcos, div_pow, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
      show j • a + (n - j) • -a = a * ((j : ZMod ℓ) - ((n - j : ℕ) : ZMod ℓ)) by
        rw [nsmul_eq_mul, nsmul_eq_mul]; ring]
    ring
  have hzero : ∀ j ∈ Finset.range (n + 1),
      ((j : ZMod ℓ) - ((n - j : ℕ) : ZMod ℓ) = 0 ↔ 2 * j = n) := by
    intro j hj
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsum : ((∑ a : ZMod ℓ, cosZ a ^ n : ℝ) : ℂ) = ∑ j ∈ Finset.range (n + 1),
      (if 2 * j = n then (n.choose j : ℂ) / 2 ^ n * ℓ else 0) := by
    rw [Complex.ofReal_sum]
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar ℓ),
      if_congr (hzero j hj) rfl rfl, ZMod.card]
    split_ifs <;> simp
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h.two_dvd
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (by omega))
      (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim), ite_eq_left rfl] at hsum
    rw [Nat.mul_div_cancel_left _ two_pos, ← Complex.ofReal_inj, hsum, centralProb,
      Nat.centralBinom, pow_mul]
    push_cast
    norm_num
    ring
  · rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right fun hj ↦ h ⟨j, by omega⟩)] at hsum
    exact_mod_cast hsum

private theorem sum_range_even {f : ℕ → ℝ} {i : ℕ} (h : ∀ b ≤ 2 * i, ¬Even b → f b = 0) :
    ∑ b ∈ Finset.range (2 * i + 1), f b = ∑ a ∈ Finset.range (i + 1), f (2 * a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih fun b hb ↦ h b (by omega), Finset.sum_range_succ _ (i + 1),
      h (2 * i + 1) (by omega) (by simp), add_zero]
    rfl

private theorem choose_mul_centralProb {i a : ℕ} (ha : a ≤ i) :
    ((2 * i).choose (2 * a) : ℝ) * (centralProb a * centralProb (i - a)) =
      centralProb i * (i.choose a : ℝ) ^ 2 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hcb : ∀ n : ℕ, (n.centralBinom : ℝ) * (n.factorial : ℝ) ^ 2 = (2 * n).factorial := by
    intro n
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, mul_assoc, ← sq] at h
    exact_mod_cast h
  have h1 := hcb a
  have h2 := hcb b
  have h3 := hcb (a + b)
  have h4 : ((2 * (a + b)).choose (2 * a) : ℝ) * (2 * a).factorial * (2 * b).factorial =
      (2 * (a + b)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * a ≤ 2 * (a + b) by omega)
    rw [show 2 * (a + b) - 2 * a = 2 * b by omega] at h
    exact_mod_cast h
  have h5 : ((a + b).choose a : ℝ) * a.factorial * b.factorial = (a + b).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  rw [Nat.add_sub_cancel_left, centralProb, centralProb, centralProb, pow_add]
  have ha : (0 : ℝ) < a.factorial := by positivity
  have hb : (0 : ℝ) < b.factorial := by positivity
  field_simp
  refine mul_right_cancel₀ (by positivity : ((a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2) ≠ 0) ?_
  calc _ = ((2 * (a + b)).choose (2 * a) : ℝ) * (a.centralBinom * (a.factorial : ℝ) ^ 2) *
        (b.centralBinom * (b.factorial : ℝ) ^ 2) := by ring
    _ = (a + b).centralBinom * ((a + b).factorial : ℝ) ^ 2 := by rw [h1, h2, h4, h3]
    _ = _ := by rw [← h5]; ring

omit [NeZero ℓ] in
private theorem sum_add_pow {α γ : Type*} [Fintype α] [Fintype γ] (f : α → ℝ) (g : γ → ℝ) (n : ℕ) :
    ∑ x, ∑ y, (f x + g y) ^ n = ∑ b ∈ Finset.range (n + 1),
      (n.choose b : ℝ) * ((∑ x, f x ^ b) * ∑ y, g y ^ (n - b)) := by
  simp only [add_pow]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- The moments of the sum of two cosines. -/
private theorem sum_two_pow {n : ℕ} (hn : n < ℓ) :
    ∑ x : ZMod ℓ, ∑ y : ZMod ℓ, (cosZ x + cosZ y) ^ n =
      if Even n then (ℓ : ℝ) ^ 2 * (centralProb (n / 2) * (n / 2).centralBinom) else 0 := by
  rw [sum_add_pow]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h.two_dvd
    rw [Nat.mul_div_cancel_left _ two_pos, sum_range_even fun b hb hodd ↦ by
      rw [sum_cosZ_pow (by omega), ite_eq_right hodd, zero_mul, mul_zero]]
    have hterm : ∀ a ∈ Finset.range (i + 1), ((2 * i).choose (2 * a) : ℝ) *
        ((∑ x : ZMod ℓ, cosZ x ^ (2 * a)) * ∑ y : ZMod ℓ, cosZ y ^ (2 * i - 2 * a)) =
        (ℓ : ℝ) ^ 2 * centralProb i * (i.choose a : ℝ) ^ 2 := by
      intro a ha
      have ha' : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
      rw [← Nat.mul_sub, sum_cosZ_pow (by omega), sum_cosZ_pow (by omega),
        ite_eq_left (even_two_mul _), ite_eq_left (even_two_mul _),
        Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      linear_combination (ℓ : ℝ) ^ 2 * choose_mul_centralProb ha'
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.centralBinom, ← Nat.sum_range_choose_sq]
    push_cast
    ring
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb' : b ≤ n := by simpa [Nat.lt_succ_iff] using hb
    by_cases hbe : Even b
    · rw [sum_cosZ_pow (n := n - b) (by omega), ite_eq_right fun h' ↦ h (by
        rw [← Nat.sub_add_cancel hb']; exact h'.add hbe), mul_zero, mul_zero]
    · rw [sum_cosZ_pow (n := b) (by omega), ite_eq_right hbe, zero_mul, mul_zero]

/-- The even moments of the mean of three cosines. -/
private theorem sum_three_pow {i : ℕ} (hi : 2 * i < ℓ) :
    ∑ v : Fin 3 → ZMod ℓ, (1 / 3 * ∑ j, cosZ (v j)) ^ (2 * i) =
      (ℓ : ℝ) ^ 3 * (centralProb i * trinomialProb i) := by
  have h1 : ∑ v : Fin 3 → ZMod ℓ, (1 / 3 * ∑ j, cosZ (v j)) ^ (2 * i) =
      1 / 9 ^ i * ∑ x : ZMod ℓ, ∑ p : ZMod ℓ × ZMod ℓ,
        (cosZ x + (cosZ p.1 + cosZ p.2)) ^ (2 * i) := by
    rw [← (Fin.consEquiv fun _ ↦ ZMod ℓ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← (finTwoArrowEquiv (ZMod ℓ)).symm.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_pow, pow_mul (1 / 3 : ℝ), Fin.sum_univ_three]
    have e : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
    rw [e, one_div_pow, add_assoc]
    rfl
  have h2 : ∑ x : ZMod ℓ, ∑ p : ZMod ℓ × ZMod ℓ, (cosZ x + (cosZ p.1 + cosZ p.2)) ^ (2 * i) =
      ∑ b ∈ Finset.range (2 * i + 1), ((2 * i).choose b : ℝ) *
        ((∑ x : ZMod ℓ, cosZ x ^ b) *
          ∑ x : ZMod ℓ, ∑ y : ZMod ℓ, (cosZ x + cosZ y) ^ (2 * i - b)) := by
    rw [sum_add_pow cosZ fun p : ZMod ℓ × ZMod ℓ ↦ cosZ p.1 + cosZ p.2]
    simp only [Fintype.sum_prod_type]
  have hterm : ∀ a ∈ Finset.range (i + 1), ((2 * i).choose (2 * a) : ℝ) *
      ((∑ x : ZMod ℓ, cosZ x ^ (2 * a)) *
        ∑ x : ZMod ℓ, ∑ y : ZMod ℓ, (cosZ x + cosZ y) ^ (2 * i - 2 * a)) =
      (ℓ : ℝ) ^ 3 * centralProb i * ((i.choose a : ℝ) ^ 2 * (i - a).centralBinom) := by
    intro a ha
    have ha' : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
    rw [← Nat.mul_sub, sum_cosZ_pow (by omega), sum_two_pow (by omega),
      ite_eq_left (even_two_mul _), ite_eq_left (even_two_mul _),
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
    linear_combination (ℓ : ℝ) ^ 3 * (i - a).centralBinom * choose_mul_centralProb ha'
  rw [h1, h2, sum_range_even fun b hb hodd ↦ by
    rw [sum_cosZ_pow (by omega), ite_eq_right hodd, zero_mul, mul_zero],
    Finset.sum_congr rfl hterm, ← Finset.mul_sum, trinomialProb,
    ← Finset.sum_range_reflect fun b ↦ (i.choose b : ℝ) ^ 2 * (b.centralBinom : ℝ)]
  have hr : ∀ a ∈ Finset.range (i + 1), (i.choose (i + 1 - 1 - a) : ℝ) ^ 2 *
      ((i + 1 - 1 - a).centralBinom : ℝ) = (i.choose a : ℝ) ^ 2 * (i - a).centralBinom := by
    intro a ha
    have ha' : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
    rw [Nat.add_sub_cancel, Nat.choose_symm ha']
  rw [Finset.sum_congr rfl hr]
  ring

/-- The average of a function of some components over all wave vectors. -/
private theorem sum_comp_injective {d r : ℕ} {e : Fin r → Fin d} (he : Function.Injective e)
    (F : (Fin r → ZMod ℓ) → ℝ) :
    (ℓ : ℝ) ^ r * ∑ k : Torus d ℓ, F (k ∘ e) = (ℓ : ℝ) ^ d * ∑ v, F v := by
  have hshift : ∀ v : Fin r → ZMod ℓ, ∑ k : Torus d ℓ, F (k ∘ e) =
      ∑ k : Torus d ℓ, F (k ∘ e + v) := fun v ↦ by
    rw [← Equiv.sum_comp (Equiv.addRight (Function.extend e v 0 : Torus d ℓ))
      fun k : Torus d ℓ ↦ F (k ∘ e)]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg F (funext fun j ↦ ?_)
    simp [he.extend_apply]
  have hcard : ∀ r : ℕ, (Fintype.card (Fin r → ZMod ℓ) : ℝ) = (ℓ : ℝ) ^ r := fun r ↦ by
    simp [ZMod.card]
  calc _ = ∑ v : Fin r → ZMod ℓ, ∑ k : Torus d ℓ, F (k ∘ e + v) := by
        rw [Finset.sum_congr rfl fun v _ ↦ (hshift v).symm, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcard]
    _ = ∑ k : Torus d ℓ, ∑ v, F v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Equiv.sum_comp (Equiv.addLeft (k ∘ e)) F
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- In dimension two and for `2i < ℓ`, the average of `u(k)^{2i}` is `qᵢ²`. -/
theorem sum_meanCos_pow_two {i : ℕ} (hi : 2 * i < ℓ) :
    ∑ k : Torus 2 ℓ, meanCos k ^ (2 * i) = (ℓ : ℝ) ^ 2 * (centralProb i * centralProb i) := by
  have hcos : ∀ (k : Torus 2 ℓ) j, torusCos k (Pi.single j 1) = cosZ (k j) := fun k j ↦ by
    rw [torusCos, torusPhase, cosZ, Finset.sum_eq_single j
      (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, mul_one]
  have h := sum_two_pow hi
  rw [ite_eq_left (even_two_mul i), Nat.mul_div_cancel_left _ two_pos] at h
  have h4 : ∑ k : Torus 2 ℓ, meanCos k ^ (2 * i) =
      1 / 4 ^ i * ∑ x : ZMod ℓ, ∑ y : ZMod ℓ, (cosZ x + cosZ y) ^ (2 * i) := by
    rw [← Fintype.sum_prod_type' fun x y : ZMod ℓ ↦ (cosZ x + cosZ y) ^ (2 * i),
      ← Equiv.sum_comp (finTwoArrowEquiv (ZMod ℓ)).symm fun k : Torus 2 ℓ ↦ meanCos k ^ (2 * i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have e : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [meanCos, Fin.sum_univ_two, hcos, hcos, Nat.cast_ofNat, mul_pow, pow_mul (1 / 2 : ℝ), e,
      one_div_pow]
    rfl
  rw [h4, h, centralProb]
  field_simp

/-- For `d ≥ 3` and `2i < ℓ`, the average of `u(k)^{2i}` is at most `qᵢ rᵢ`. -/
theorem sum_meanCos_pow_le {d : ℕ} (hd : 3 ≤ d) {i : ℕ} (hi : 2 * i < ℓ) :
    ∑ k : Torus d ℓ, meanCos k ^ (2 * i) ≤ (ℓ : ℝ) ^ d * (centralProb i * trinomialProb i) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hcos : ∀ (k : Torus d ℓ) j, torusCos k (Pi.single j 1) = cosZ (k j) := fun k j ↦ by
    rw [torusCos, torusPhase, cosZ, Finset.sum_eq_single j
      (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, mul_one]
  -- the mean of the cosines as an average of means of three cosines
  let e : Fin d → Fin 3 → Fin d := fun j a ↦ j + Fin.castLE hd a
  have he : ∀ j, Function.Injective (e j) := fun j a b h ↦
    Fin.castLE_injective hd (add_left_cancel h)
  have hmean : ∀ k : Torus d ℓ, meanCos k =
      ∑ j : Fin d, 1 / (d : ℝ) * (1 / 3 * ∑ a, cosZ ((k ∘ e j) a)) := fun k ↦ by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have h : ∀ a : Fin 3, ∑ j, cosZ ((k ∘ e j) a) = ∑ j, cosZ (k j) := fun a ↦
      Equiv.sum_comp (Equiv.addRight (Fin.castLE hd a)) fun j ↦ cosZ (k j)
    rw [Finset.sum_congr rfl fun a _ ↦ h a, meanCos, Finset.sum_congr rfl fun j _ ↦ hcos k j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hjensen : ∀ k : Torus d ℓ, meanCos k ^ (2 * i) ≤
      ∑ j : Fin d, 1 / (d : ℝ) * (1 / 3 * ∑ a, cosZ ((k ∘ e j) a)) ^ (2 * i) := fun k ↦ by
    rw [hmean]
    refine Real.pow_arith_mean_le_arith_mean_pow_of_even _ _ _ (fun _ _ ↦ by positivity) ?_
      (even_two_mul i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmarg : ∀ j, ∑ k : Torus d ℓ, (1 / 3 * ∑ a, cosZ ((k ∘ e j) a)) ^ (2 * i) =
      (ℓ : ℝ) ^ d * (centralProb i * trinomialProb i) := fun j ↦ by
    have h := sum_comp_injective (he j)
      fun v : Fin 3 → ZMod ℓ ↦ (1 / 3 * ∑ a, cosZ (v a)) ^ (2 * i)
    rw [sum_three_pow hi] at h
    refine mul_left_cancel₀ (pow_ne_zero 3 hℓ.ne') (h.trans ?_)
    ring
  refine (Finset.sum_le_sum fun k _ ↦ hjensen k).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hmarg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end ManyBody
