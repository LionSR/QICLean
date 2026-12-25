/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerEntropy.WeylAverage

/-!
# A stabilizer code with one more dimension

Let `Y` be a finite abelian group in which every element has order at most two, `M = |Y|`, and `X
= ℤ₂ × Y`. The vectors `(|0, y⟩ + |1, y⟩) / √2`, for `y` in `Y`, span a stabilizer code of
dimension `M`. This module computes the mean stabilizer purity of the span of this code and of the
vector `(|0, 0⟩ - |1, 0⟩) / √2`, a subspace of dimension `M + 1`: `4 (M³ + 3 M² + 14 M + 6) / ((M
+ 1) (M + 2) (M + 3) (M + 4))`, `StabilizerEntropy.meanStabilizerPurity_centralPair`. For large
`M` this is close to `4 / M`, the value for a qubit code, and larger than the value `3 / (M + 3)`
for a space of dimension `M + 1` with the Weyl operators of a group of odd order.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace StabilizerEntropy

section Congruence

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- The fourth-moment trace of a matrix that is Hermitian up to a sign and a partial isometry. -/
theorem fourthMomentTrace_of_partialIsometry {A : Matrix Ω Ω ℂ} {ε : ℂ} (hε : ε * ε = 1)
    (hA : Aᴴ = ε • A) (hR : A * Aᴴ * (A * Aᴴ) = A * Aᴴ) :
    fourthMomentTrace A = (‖A.trace‖ ^ 2) ^ 2 + 6 * (‖A.trace‖ ^ 2 * (A * Aᴴ).trace.re) +
      3 * (A * Aᴴ).trace.re ^ 2 + 8 * ‖A.trace‖ ^ 2 + 6 * (A * Aᴴ).trace.re := by
  classical
  have hsq : A * A = ε • (A * Aᴴ) := by
    rw [hA, Matrix.mul_smul, smul_smul, hε, one_smul]
  have hRA : A * Aᴴ * A = A := by
    have h1 : (A * Aᴴ * A - A) * (A * Aᴴ * A - A)ᴴ = 0 := by
      have e1 : (A * Aᴴ * A - A)ᴴ = Aᴴ * (A * Aᴴ) - Aᴴ := by
        simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [e1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have e2 : A * Aᴴ * A * (Aᴴ * (A * Aᴴ)) = A * Aᴴ := by
        rw [show A * Aᴴ * A * (Aᴴ * (A * Aᴴ)) = A * Aᴴ * (A * Aᴴ) * (A * Aᴴ) by
          simp only [Matrix.mul_assoc], hR, hR]
      have e3 : A * Aᴴ * A * Aᴴ = A * Aᴴ := by rw [Matrix.mul_assoc _ A, hR]
      have e4 : A * (Aᴴ * (A * Aᴴ)) = A * Aᴴ := by rw [← Matrix.mul_assoc, hR]
      rw [e2, e3, e4]
      simp
    exact sub_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp h1)
  have h3 : A * Aᴴ * Aᴴ = Aᴴ := by
    calc A * Aᴴ * Aᴴ = A * Aᴴ * (ε • A) := by rw [← hA]
      _ = Aᴴ := by rw [Matrix.mul_smul, hRA, hA]
  have h4 : A * A * Aᴴ * Aᴴ = A * Aᴴ := by
    rw [Matrix.mul_assoc A A, Matrix.mul_assoc A, h3]
  have hn : ‖ε‖ = 1 := by
    have := congrArg norm hε
    rw [norm_mul, norm_one, ← sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have hS0 : 0 ≤ (A * Aᴴ).trace.re := by
    have := trace_conjTranspose_mul_self_re_nonneg Aᴴ
    rwa [conjTranspose_conjTranspose] at this
  have hSr : (A * Aᴴ).trace = ((A * Aᴴ).trace.re : ℂ) := by
    have h := trace_conjTranspose (A * Aᴴ)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  have hT : star A.trace = ε * A.trace := by
    rw [← trace_conjTranspose, hA, trace_smul, smul_eq_mul]
  have hTT : A.trace * star A.trace = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq : ((A * A).trace * star A.trace ^ 2).re = ‖A.trace‖ ^ 2 * (A * Aᴴ).trace.re := by
    have : (A * A).trace * star A.trace ^ 2 =
        ((‖A.trace‖ ^ 2 * (A * Aᴴ).trace.re : ℝ) : ℂ) := by
      rw [hsq, trace_smul, smul_eq_mul, Complex.ofReal_mul, ← hTT, ← hSr, sq]
      nth_rewrite 1 [hT]
      linear_combination (A * Aᴴ).trace * A.trace * star A.trace * hε
    rw [this, Complex.ofReal_re]
  rw [fourthMomentTrace, h3, h4, hR, hq, trace_conjTranspose, hTT, Complex.ofReal_re, hsq,
    trace_smul, norm_smul, hn, one_mul, hSr, Complex.norm_real, Real.norm_of_nonneg hS0,
    Complex.ofReal_re]
  ring

/-- The fourth-moment trace does not change under an isometry. -/
theorem fourthMomentTrace_isometry {X : Type*} [Fintype X] [DecidableEq Ω] {V : Matrix X Ω ℂ}
    (hV : Vᴴ * V = 1) (A : Matrix Ω Ω ℂ) :
    fourthMomentTrace (V * A * Vᴴ) = fourthMomentTrace A := by
  have hm (B C : Matrix Ω Ω ℂ) : V * B * Vᴴ * (V * C * Vᴴ) = V * (B * C) * Vᴴ := by
    rw [show V * B * Vᴴ * (V * C * Vᴴ) = V * B * (Vᴴ * V) * C * Vᴴ by
      simp only [Matrix.mul_assoc], hV, Matrix.mul_one, Matrix.mul_assoc V B C]
  have hc (B : Matrix Ω Ω ℂ) : (V * B * Vᴴ)ᴴ = V * Bᴴ * Vᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have ht (B : Matrix Ω Ω ℂ) : (V * B * Vᴴ).trace = B.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  simp only [fourthMomentTrace, hc, hm, ht]

/-- The mean stabilizer purity depends on the isometry only through the projection onto its
range. -/
theorem meanStabilizerPurity_congr {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [DecidableEq Ω] [DecidableEq Ω'] {V : Matrix X Ω ℂ} {V' : Matrix X Ω' ℂ} (hV : Vᴴ * V = 1)
    (hV' : V'ᴴ * V' = 1) (h : V * Vᴴ = V' * V'ᴴ) (a : Ω) (a' : Ω') :
    meanStabilizerPurity V a = meanStabilizerPurity V' a' := by
  have hc : Fintype.card Ω = Fintype.card Ω' := by
    have h1 := congrArg Matrix.trace h
    rw [Matrix.trace_mul_comm, hV, Matrix.trace_mul_comm, hV', trace_one, trace_one] at h1
    exact_mod_cast h1
  have hf (W : Matrix X X ℂ) :
      fourthMomentTrace (Vᴴ * W * V) = fourthMomentTrace (V'ᴴ * W * V') := by
    rw [← fourthMomentTrace_isometry hV, ← fourthMomentTrace_isometry hV']
    congr 1
    calc V * (Vᴴ * W * V) * Vᴴ = V * Vᴴ * W * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = V' * V'ᴴ * W * (V' * V'ᴴ) := by rw [h]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [meanStabilizerPurity_eq, meanStabilizerPurity_eq, hc]
  simp only [hf]

end Congruence

/-! ### The subspace -/

section CentralPair

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]

/-- The sign `(-1)^c`. -/
def signTwo (c : ZMod 2) : ℂ := if c = 0 then 1 else -1

theorem signTwo_zero : signTwo 0 = 1 := rfl

theorem signTwo_one : signTwo 1 = -1 := rfl

theorem signTwo_one_add (c : ZMod 2) : signTwo (1 + c) = -signTwo c := by
  fin_cases c
  · change signTwo 1 = -signTwo 0
    rw [signTwo_zero, signTwo_one]
  · change signTwo 0 = -signTwo 1
    rw [signTwo_zero, signTwo_one, neg_neg]

theorem signTwo_mul_self (c : ZMod 2) : signTwo c * signTwo c = 1 := by
  unfold signTwo; split_ifs <;> norm_num

theorem star_signTwo (c : ZMod 2) : star (signTwo c) = signTwo c := by
  unfold signTwo; split_ifs <;> simp

omit [Fintype Y] [DecidableEq Y] in
/-- The characters of a group of exponent two have values `1` and `-1`. -/
theorem addChar_mul_self (hY : ∀ y : Y, y + y = 0) (χ : AddChar Y ℂ) (y : Y) : χ y * χ y = 1 := by
  rw [← AddChar.map_add_eq_mul, hY, AddChar.map_zero_eq_one]

omit [Fintype Y] [DecidableEq Y] in
theorem star_addChar [Finite Y] (hY : ∀ y : Y, y + y = 0) (χ : AddChar Y ℂ) (y : Y) :
    star (χ y) = χ y := by
  have := Fintype.ofFinite Y
  have h := AddChar.map_neg_eq_conj χ y
  rw [neg_eq_of_add_eq_zero_left (hY y)] at h
  exact h.symm

/-- The isometry onto the span of `(|0, y⟩ + |1, y⟩) / √2`, for `y` in `Y`, and
`(|0, 0⟩ - |1, 0⟩) / √2`. -/
noncomputable def centralPairIsometry (Y : Type*) [AddCommGroup Y] [DecidableEq Y] :
    Matrix (ZMod 2 × Y) (Option Y) ℂ :=
  Matrix.of fun x w ↦ match w with
    | some y => if x.2 = y then ((√2 : ℝ) : ℂ)⁻¹ else 0
    | none => if x.2 = 0 then ((√2 : ℝ) : ℂ)⁻¹ * signTwo x.1 else 0

private theorem inv_sqrt_two_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The compression of a Weyl operator with `χ(1, 0) = 1`. -/
def codeBlock (χ : Y → ℂ) (s : ZMod 2) (t : Y) : Matrix (Option Y) (Option Y) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | some y', some y => if y' = y + t then χ y else 0
    | none, none => if t = 0 then signTwo s else 0
    | _, _ => 0

/-- The compression of a Weyl operator with `χ(1, 0) = -1`. -/
def flipBlock (χ : Y → ℂ) (s : ZMod 2) (t : Y) : Matrix (Option Y) (Option Y) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | some y', none => if y' = t then 1 else 0
    | none, some y => if y + t = 0 then signTwo s * χ y else 0
    | _, _ => 0

/-- The compression of a Weyl operator, with `u = χ(1, 0)`. -/
theorem compression_centralPair (s : ZMod 2) (t : Y) (χ : AddChar (ZMod 2 × Y) ℂ) :
    (centralPairIsometry Y)ᴴ * weyl ((s, t), χ) * centralPairIsometry Y =
      ((1 + χ (1, 0)) / 2) • codeBlock (fun y ↦ χ (0, y)) s t +
        ((1 - χ (1, 0)) / 2) • flipBlock (fun y ↦ χ (0, y)) s t := by
  have h1 (i j : Option Y) : ((centralPairIsometry Y)ᴴ * weyl ((s, t), χ) *
      centralPairIsometry Y) i j = ∑ c : ZMod 2, ∑ z : Y,
        star (centralPairIsometry Y (c + s, z + t) i) * χ (c, z) *
          centralPairIsometry Y (c, z) j := by
    simp only [Matrix.mul_apply, weyl, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, conjTranspose_apply, Fintype.sum_prod_type]
    rfl
  obtain ⟨u, hu⟩ : ∃ u, u = χ (1, 0) := ⟨_, rfl⟩
  have hχ (z : Y) : χ (1, z) = u * χ (0, z) := by
    rw [hu, ← AddChar.map_add_eq_mul]; simp
  have hχ0 : χ (0, 0) = 1 := AddChar.map_zero_eq_one χ
  ext i j
  rw [h1]
  have hsq : star (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by simp
  have h2 := inv_sqrt_two_mul
  have hs2 : (univ : Finset (ZMod 2)) = {0, 1} := rfl
  cases i <;> cases j <;>
    simp only [centralPairIsometry, codeBlock, flipBlock, of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, apply_ite star, star_zero, star_mul', star_signTwo, hsq]
  all_goals
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hs2, Finset.sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1), hχ, hχ0, zero_add, mul_one]
  · split_ifs
    · rw [signTwo_one_add, signTwo_zero, signTwo_one]
      linear_combination (1 + u) * signTwo s * h2
    · simp
  · split_ifs
    · rw [signTwo_one_add]
      linear_combination (1 - u) * signTwo s * χ (0, _) * h2
    · simp
  · simp only [eq_comm (a := t)]
    split_ifs
    · rw [signTwo_zero, signTwo_one]
      linear_combination (1 - u) * h2
    · simp
  · simp only [eq_comm (b := (_ : Y) + t)]
    split_ifs
    · linear_combination (1 + u) * χ (0, _) * h2
    · simp

omit [Fintype Y] [DecidableEq Y] in
private theorem eq_add_iff (hY : ∀ y : Y, y + y = 0) (x y t : Y) : x = y + t ↔ y = x + t := by
  constructor <;> rintro rfl <;> rw [add_assoc, hY, add_zero]

/-- The first block is Hermitian up to the sign `χ(t)`, and its square is a projection. -/
theorem codeBlock_spec (hY : ∀ y : Y, y + y = 0) (χ : AddChar Y ℂ) (s : ZMod 2) (t : Y) :
    (codeBlock χ s t)ᴴ = χ t • codeBlock χ s t ∧
      codeBlock χ s t * (codeBlock χ s t)ᴴ =
        diagonal fun i ↦ match i with | some _ => 1 | none => if t = 0 then 1 else 0 := by
  have hχ0 : χ 0 = 1 := AddChar.map_zero_eq_one χ
  constructor
  · ext i j
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [conjTranspose_apply, codeBlock, of_apply, Matrix.smul_apply, smul_eq_mul,
          apply_ite star, star_signTwo, star_zero]
        by_cases h : t = 0 <;> simp [h, hχ0]
      | some y => simp [codeBlock]
    | some y' =>
      cases j with
      | none => simp [codeBlock]
      | some y =>
        simp only [conjTranspose_apply, codeBlock, of_apply, Matrix.smul_apply, smul_eq_mul,
          apply_ite star, star_addChar hY, star_zero, eq_add_iff hY y y' t]
        by_cases h : y' = y + t
        · rw [ite_eq_left h, ite_eq_left h, h, AddChar.map_add_eq_mul, mul_comm]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [codeBlock, of_apply, apply_ite star, star_signTwo, star_zero, mul_zero,
          Finset.sum_const_zero, add_zero, diagonal_apply_eq]
        by_cases h : t = 0 <;> simp [h, signTwo_mul_self]
      | some y => simp [codeBlock]
    | some y' =>
      cases j with
      | none => simp [codeBlock]
      | some y =>
        simp only [codeBlock, of_apply, apply_ite star, star_addChar hY, star_zero, mul_zero,
          zero_add, eq_add_iff hY _ _ t, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, mul_ite, diagonal_apply, Option.some.injEq, add_left_inj,
          addChar_mul_self hY χ]
        exact ite_congr (propext eq_comm) (fun _ ↦ rfl) fun _ ↦ rfl

/-- The second block is Hermitian up to a sign, and its square is a projection. -/
theorem flipBlock_spec (hY : ∀ y : Y, y + y = 0) (χ : AddChar Y ℂ) (s : ZMod 2) (t : Y) :
    (flipBlock χ s t)ᴴ = (signTwo s * χ t) • flipBlock χ s t ∧
      flipBlock χ s t * (flipBlock χ s t)ᴴ =
        diagonal fun i ↦ match i with | some y => if y = t then 1 else 0 | none => 1 := by
  have h0 (y : Y) : y + t = 0 ↔ y = t := by
    rw [eq_comm, eq_add_iff hY, zero_add]
  have hσ : signTwo s * χ t * (signTwo s * χ t) = 1 := by
    linear_combination χ t * χ t * signTwo_mul_self s + addChar_mul_self hY χ t
  constructor
  · ext i j
    cases i with
    | none =>
      cases j with
      | none => simp [flipBlock]
      | some y =>
        simp only [conjTranspose_apply, flipBlock, of_apply, Matrix.smul_apply, smul_eq_mul,
          apply_ite star, star_one, star_zero, h0]
        by_cases h : y = t
        · simp [h, hσ]
        · simp [h]
    | some y' =>
      cases j with
      | none =>
        simp only [conjTranspose_apply, flipBlock, of_apply, Matrix.smul_apply, smul_eq_mul,
          apply_ite star, star_mul', star_signTwo, star_addChar hY, star_zero, h0]
        by_cases h : y' = t
        · rw [ite_eq_left h, ite_eq_left h, h, mul_one]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      | some y => simp [flipBlock]
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [flipBlock, of_apply, apply_ite star, star_mul', star_signTwo,
          star_addChar hY, star_zero, h0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, zero_add, hσ, diagonal_apply_eq]
      | some y => simp [flipBlock]
    | some y' =>
      cases j with
      | none => simp [flipBlock]
      | some y =>
        simp only [flipBlock, of_apply, apply_ite star, star_one, star_zero, mul_zero,
          Finset.sum_const_zero, add_zero, diagonal_apply, Option.some.injEq]
        by_cases h1 : y' = t
        · by_cases h2 : y = t
          · simp [h1, h2]
          · simp [h1, h2, Ne.symm h2]
        · simp [h1]

theorem centralPairIsometry_conjTranspose_mul_self :
    (centralPairIsometry Y)ᴴ * centralPairIsometry Y = 1 := by
  have h := compression_centralPair (Y := Y) 0 0 0
  have h1 : weyl (((0 : ZMod 2), (0 : Y)), (0 : AddChar (ZMod 2 × Y) ℂ)) = 1 := by
    ext x y
    simp only [weyl, of_apply, AddChar.zero_apply, Matrix.one_apply]
    rw [show y + ((0 : ZMod 2), (0 : Y)) = y from add_zero y]
  rw [h1, Matrix.mul_one] at h
  rw [h]
  ext i j
  cases i <;> cases j <;>
    simp [codeBlock, Matrix.one_apply, signTwo_zero, one_add_one_eq_two]

/-- The projection onto the subspace. -/
theorem centralPairIsometry_mul_conjTranspose (x y : ZMod 2 × Y) :
    (centralPairIsometry Y * (centralPairIsometry Y)ᴴ) x y =
      1 / 2 * ((if x.2 = y.2 then 1 else 0) +
        if x.2 = 0 ∧ y.2 = 0 then signTwo x.1 * signTwo y.1 else 0) := by
  have h2 := inv_sqrt_two_mul
  have hsq : star (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by simp
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_option, centralPairIsometry,
    of_apply, apply_ite star, star_zero, star_mul', star_signTwo, hsq, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h2]
  by_cases h3 : x.2 = 0 <;> by_cases h4 : y.2 = 0
  · simp only [h3, h4, ite_true, and_self]
    linear_combination signTwo x.1 * signTwo y.1 * h2
  · simp [h3, h4, Ne.symm h4]
  · simp [h3, h4]
  · simp only [h3, h4, ite_false, and_self, zero_add, add_zero, eq_comm (a := x.2)]
    split_ifs <;> simp

/-- The product of two signs is one if and only if the labels agree. -/
theorem signTwo_mul (c d : ZMod 2) : signTwo c * signTwo d = if c = d then 1 else -1 := by
  fin_cases c <;> fin_cases d
  · exact signTwo_mul_self 0
  · change signTwo 0 * signTwo 1 = -1
    rw [signTwo_zero, signTwo_one, one_mul]
  · change signTwo 1 * signTwo 0 = -1
    rw [signTwo_zero, signTwo_one, mul_one]
  · exact signTwo_mul_self 1

/-- The trace and the norm of the compression of every Weyl operator, and its fourth-moment trace.
The number `J` is one for the Weyl operators that act on the subspace as unitary diagonal
matrices, up to the exchange of the first two basis vectors, and zero otherwise. -/
private theorem compression_values (hY : ∀ y : Y, y + y = 0)
    (p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ) :
    let A := (centralPairIsometry Y)ᴴ * weyl p * centralPairIsometry Y
    let M : ℝ := Fintype.card Y
    let S := (A * Aᴴ).trace.re
    let q := ‖A.trace‖ ^ 2
    let δ₀ : ℝ := if p = 0 then 1 else 0
    let δ₁ : ℝ := if p = ((1, 0), 0) then 1 else 0
    fourthMomentTrace A = q ^ 2 + 6 * (q * S) + 3 * S ^ 2 + 8 * q + 6 * S ∧
      ∃ J : ℝ, q = J + δ₀ * ((M + 1) ^ 2 - 1) + δ₁ * ((M - 1) ^ 2 - 1) ∧
        q ^ 2 = J + δ₀ * ((M + 1) ^ 4 - 1) + δ₁ * ((M - 1) ^ 4 - 1) ∧
        S ^ 2 = (M + 2) * S - 2 * M + (M - 1) * J ∧ q * S = (M + 1) * q := by
  obtain ⟨⟨s, t⟩, χ⟩ := p
  intro A M S q δ₀ δ₁
  let χ' : AddChar Y ℂ := χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) Y)
  have hχ' (y : Y) : χ' y = χ (0, y) := rfl
  have hu : χ (1, 0) * χ (1, 0) = 1 := by
    rw [← AddChar.map_add_eq_mul, show ((1, 0) : ZMod 2 × Y) + (1, 0) = 0 from
      Prod.ext rfl (add_zero 0), AddChar.map_zero_eq_one]
  have hA : A = ((1 + χ (1, 0)) / 2) • codeBlock χ' s t + ((1 - χ (1, 0)) / 2) • flipBlock χ' s t :=
    compression_centralPair s t χ
  rcases mul_self_eq_one_iff.mp hu with hu | hu
  · -- the operators commuting with the code
    have hA' : A = codeBlock χ' s t := by
      rw [hA, hu]; norm_num
    obtain ⟨hh, hR⟩ := codeBlock_spec hY χ' s t
    rw [← hA'] at hh hR
    refine ⟨fourthMomentTrace_of_partialIsometry (addChar_mul_self hY χ' t) hh ?_, ?_⟩
    · rw [hR, diagonal_mul_diagonal]
      congr 1; funext i
      cases i <;> simp
    have hS : S = M + if t = 0 then 1 else 0 := by
      change (A * Aᴴ).trace.re = _
      rw [hR, trace_diagonal, Fintype.sum_option]
      by_cases h : t = 0 <;> simp [h, M, add_comm]
    by_cases ht : t = 0
    · subst ht
      have hT : A.trace = signTwo s + ∑ y, χ' y := by
        rw [hA', Matrix.trace, Fintype.sum_option]
        simp [codeBlock]
      rw [ite_eq_left rfl] at hS
      -- `χ` is trivial if and only if its restriction to `Y` is
      have hχ0 : χ = 0 ↔ χ' = 0 := by
        constructor
        · intro h
          ext y
          rw [hχ', h, AddChar.zero_apply, AddChar.zero_apply]
        · intro h
          ext ⟨c, y⟩
          have h1 : χ (0, y) = 1 := by rw [← hχ', h, AddChar.zero_apply]
          have h2 : χ (c, 0) = 1 := by
            fin_cases c
            · exact AddChar.map_zero_eq_one χ
            · exact hu
          have h3 : ((c, y) : ZMod 2 × Y) = (c, 0) + (0, y) := by simp
          rw [h3, AddChar.map_add_eq_mul, h1, h2, AddChar.zero_apply, mul_one]
      have hS4 : S ^ 2 = (M + 2) * S - 2 * M + (M - 1) * 1 := by rw [hS]; ring
      have hS5 : q * S = (M + 1) * q := by rw [hS]; ring
      rw [AddChar.sum_eq_ite] at hT
      by_cases h' : χ' = 0
      · rw [ite_eq_left h'] at hT
        have h := hχ0.mpr h'
        subst h
        by_cases hs : s = 0
        · subst hs
          have hq : q = (M + 1) ^ 2 := by
            have : A.trace = ((M + 1 : ℝ) : ℂ) := by
              rw [hT, signTwo_zero]; push_cast [M]; ring
            change ‖A.trace‖ ^ 2 = _
            rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h0 : δ₀ = 1 := ite_eq_left rfl
          have h1 : δ₁ = 0 := ite_eq_right fun h ↦
            zero_ne_one (congrArg (fun p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ ↦ p.1.1) h)
          exact ⟨1, by rw [hq, h0, h1]; ring, by rw [hq, h0, h1]; ring, hS4, hS5⟩
        · have hs' : s = 1 := by
            fin_cases s
            · exact absurd rfl hs
            · rfl
          subst hs'
          have hq : q = (M - 1) ^ 2 := by
            have : A.trace = ((M - 1 : ℝ) : ℂ) := by
              rw [hT, signTwo_one]; push_cast [M]; ring
            change ‖A.trace‖ ^ 2 = _
            rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h0 : δ₀ = 0 := ite_eq_right fun h ↦
            one_ne_zero (congrArg (fun p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ ↦ p.1.1) h)
          have h1 : δ₁ = 1 := ite_eq_left rfl
          exact ⟨1, by rw [hq, h0, h1]; ring, by rw [hq, h0, h1]; ring, hS4, hS5⟩
      · rw [ite_eq_right h', add_zero] at hT
        have hq : q = 1 := by
          change ‖A.trace‖ ^ 2 = 1
          rw [hT]
          unfold signTwo
          split_ifs <;> simp
        have hne : χ ≠ 0 := mt hχ0.mp h'
        have h0 : δ₀ = 0 := ite_eq_right fun h ↦ hne (congrArg Prod.snd h)
        have h1 : δ₁ = 0 := ite_eq_right fun h ↦ hne (congrArg Prod.snd h)
        exact ⟨1, by rw [hq, h0, h1]; ring, by rw [hq, h0, h1]; ring, hS4, hS5⟩
    · have hT : A.trace = 0 := by
        rw [hA', Matrix.trace, Fintype.sum_option]
        simp [codeBlock, ht]
      have hq : q = 0 := by simp [q, hT]
      have h0 : δ₀ = 0 := ite_eq_right fun h ↦ ht (congrArg (fun p ↦ p.1.2) h)
      have h1 : δ₁ = 0 := ite_eq_right fun h ↦ ht (congrArg (fun p ↦ p.1.2) h)
      rw [ite_eq_right ht, add_zero] at hS
      exact ⟨0, by rw [hq, h0, h1]; ring, by rw [hq, h0, h1]; ring, by rw [hS]; ring,
        by rw [hq]; ring⟩
  · -- the operators anticommuting with the code
    have hA' : A = flipBlock χ' s t := by
      rw [hA, hu]; norm_num
    obtain ⟨hh, hR⟩ := flipBlock_spec hY χ' s t
    rw [← hA'] at hh hR
    refine ⟨fourthMomentTrace_of_partialIsometry ?_ hh ?_, ?_⟩
    · linear_combination χ' t * χ' t * signTwo_mul_self s + addChar_mul_self hY χ' t
    · rw [hR, diagonal_mul_diagonal]
      congr 1; funext i
      cases i <;> simp
    have hS : S = 2 := by
      change (A * Aᴴ).trace.re = _
      rw [hR, trace_diagonal, Fintype.sum_option]
      simp
      norm_num
    have hT : A.trace = 0 := by
      rw [hA', Matrix.trace, Fintype.sum_option]
      simp [flipBlock]
    have hq : q = 0 := by simp [q, hT]
    have hne : χ ≠ 0 := fun h ↦ by
      rw [h, AddChar.zero_apply] at hu
      norm_num at hu
    have h0 : δ₀ = 0 := ite_eq_right fun h ↦ hne (congrArg Prod.snd h)
    have h1 : δ₁ = 0 := ite_eq_right fun h ↦ hne (congrArg Prod.snd h)
    exact ⟨0, by rw [hq, h0, h1]; ring, by rw [hq, h0, h1]; ring, by rw [hS]; ring,
      by rw [hq]; ring⟩

/-- **The mean stabilizer purity** of the span of the code and of the additional vector. -/
theorem meanStabilizerPurity_centralPair (hY : ∀ y : Y, y + y = 0) (a : Option Y) :
    let M : ℝ := Fintype.card Y
    meanStabilizerPurity (centralPairIsometry Y) a =
      4 * (M ^ 3 + 3 * M ^ 2 + 14 * M + 6) / ((M + 1) * (M + 2) * (M + 3) * (M + 4)) := by
  intro M
  have hM : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(0 : Y)⟩)
  have hV := centralPairIsometry_conjTranspose_mul_self (Y := Y)
  have hcX : (Fintype.card (ZMod 2 × Y) : ℝ) = 2 * M := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; rfl
  have hcΩ : (Fintype.card (Option Y) : ℝ) = M + 1 := by
    rw [Fintype.card_option]; push_cast; rfl
  have hq := sum_norm_trace_compression_sq hV
  have hS := sum_trace_compression_mul_conjTranspose hV
  rw [hcX, hcΩ] at hq hS
  choose hf J h1 h2 h3 h4 using compression_values hY
  have s0 : ∑ p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ, (if p = 0 then (1 : ℝ) else 0) = 1 := by
    simp
  have s1 : ∑ p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ,
      (if p = ((1, 0), 0) then (1 : ℝ) else 0) = 1 := by
    simp
  have sc : ∑ _p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ, (1 : ℝ) = (2 * M) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, AddChar.card_eq, nsmul_eq_mul,
      mul_one]
    push_cast
    rw [hcX, sq]
  have sJ : ∑ p, J p = 2 * M := by
    have h := hq
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p] at h
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, s0, s1] at h
    linarith
  have key (p : (ZMod 2 × Y) × AddChar (ZMod 2 × Y) ℂ) :
      fourthMomentTrace ((centralPairIsometry Y)ᴴ * weyl p * centralPairIsometry Y) =
        (3 * M - 2) * J p + (if p = 0 then 1 else 0) * ((M + 1) ^ 4 - 1) +
          (if p = ((1, 0), 0) then 1 else 0) * ((M - 1) ^ 4 - 1) +
          (6 * M + 14) * ‖((centralPairIsometry Y)ᴴ * weyl p * centralPairIsometry Y).trace‖ ^ 2 +
          (3 * M + 12) * (((centralPairIsometry Y)ᴴ * weyl p * centralPairIsometry Y) *
            ((centralPairIsometry Y)ᴴ * weyl p * centralPairIsometry Y)ᴴ).trace.re -
          6 * M * 1 := by
    rw [hf p, h2 p, h3 p, h4 p]
    ring
  rw [meanStabilizerPurity_eq, Finset.sum_congr rfl fun p _ ↦ key p]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    s0, s1, sc, sJ, hq, hS, hcX, hcΩ]
  field_simp
  ring

end CentralPair

end StabilizerEntropy
