/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerPolytope.WignerDistance

/-!
# GHZ phase states and the corner entries of the phase point operators

The entry of the phase point operator `A_α` at the constant basis vectors `1` and `0` is a product
of `n` numbers `(± 1 ± i) / 2`. With signs `ε₁`, `ε₂` the number `ε₁ Re v + ε₂ Im v` of such an
entry `v` is zero or has modulus `2^{-⌊n/2⌋}`. The GHZ vectors `(|0…0⟩ + z |1…1⟩) / √2` with
`z ∈ {1, -1, i, -i}` are stabilizer states. These facts are used for the Wigner distance of GHZ
phase states (arXiv:2603.20792, Section "n-Qubit GHZ Families").
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StabilizerPolytope

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vector `(|0…0⟩ + z |1…1⟩) / √2`. -/
noncomputable def ghzVec (V : Type*) [Fintype V] [DecidableEq V] (z : ℂ) : (V → ZMod 2) → ℂ :=
  fun τ ↦ ((√(1 / 2) : ℝ) : ℂ) * ((if τ = 0 then 1 else 0) + if τ = 1 then z else 0)

/-- The matrix with entries `1 / 2` at `(0, 0)` and `(1, 1)`, `z / 2` at `(1, 0)` and `z̄ / 2` at
`(0, 1)`. -/
noncomputable def ghzMatrix (V : Type*) [Fintype V] [DecidableEq V] (z : ℂ) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  single 0 0 (1 / 2) + single 1 1 (1 / 2) + single 1 0 (z / 2) + single 0 1 (star z / 2)

/-- The density matrix of the GHZ phase state `(|0…0⟩ + e^{iφ} |1…1⟩) / √2` (arXiv:2603.20792,
`eq:ghz_rz`). -/
noncomputable def ghzPhaseState (V : Type*) [Fintype V] [DecidableEq V] (φ : ℝ) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  vecMulVec (ghzVec V (Complex.exp (φ * Complex.I))) (star (ghzVec V (Complex.exp (φ * Complex.I))))

section Corner

/-- The Wigner function of the matrix with corner entries `z / 2`. -/
theorem wigner_ghzMatrix_sub (z z' : ℂ) (α : V → ZMod 2 × ZMod 2) :
    wigner (ghzMatrix V z) α - wigner (ghzMatrix V z') α =
      ((z - z').re * (phasePointOp α 1 0).re + (z - z').im * (phasePointOp α 1 0).im) /
        2 ^ Fintype.card V := by
  have h : phasePointOp α 0 1 = star (phasePointOp α 1 0) := by
    conv_lhs => rw [← conjTranspose_phasePointOp α]
    rfl
  simp only [wigner, ghzMatrix, add_mul, trace_add, trace_single_mul, h, ← sub_div]
  congr 1
  simp
  ring

omit [Fintype V] [DecidableEq V] in
/-- The corner entries of the phase point operators, up to the scale `2^{-⌊k/2⌋}`. -/
private theorem prod_corner_form (α : V → ZMod 2 × ZMod 2) (s : Finset V) :
    ∃ r t : ℝ, ∏ v ∈ s, phasePoint (α v).1 (α v).2 1 0 =
        (((1 / 2 : ℝ) ^ (s.card / 2) : ℝ) : ℂ) * ⟨r, t⟩ ∧
      ((s.card % 2 = 0 ∧ r * t = 0 ∧ r ^ 2 + t ^ 2 = 1) ∨
        (s.card % 2 = 1 ∧ r ^ 2 = 1 / 4 ∧ t ^ 2 = 1 / 4)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp; rfl, Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩
  | insert v s hv ih =>
    obtain ⟨r, t, h, hrt⟩ := ih
    have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℝ, phasePoint (α v).1 (α v).2 1 0 = ⟨a, b⟩ ∧
        a ^ 2 = 1 / 4 ∧ b ^ 2 = 1 / 4 := by
      rw [phasePoint_apply, ite_eq_right one_ne_zero]
      rcases hd (α v).1 with h1 | h1 <;> rcases hd (α v).2 with h2 | h2 <;> rw [h1, h2]
      · exact ⟨1 / 2, 1 / 2, by apply Complex.ext <;> simp, by norm_num, by norm_num⟩
      · exact ⟨-1 / 2, -1 / 2, by apply Complex.ext <;> simp, by norm_num, by norm_num⟩
      · exact ⟨1 / 2, -1 / 2, by apply Complex.ext <;> simp, by norm_num, by norm_num⟩
      · exact ⟨-1 / 2, 1 / 2, by apply Complex.ext <;> simp, by norm_num, by norm_num⟩
    rw [Finset.prod_insert hv, h, hab, Finset.card_insert_of_notMem hv]
    rcases hrt with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨r * a - t * b, r * b + t * a, ?_, Or.inr ⟨by omega, ?_, ?_⟩⟩
      · rw [show (s.card + 1) / 2 = s.card / 2 by omega]
        apply Complex.ext <;> simp <;> ring
      · linear_combination r ^ 2 * ha + t ^ 2 * hb + 1 / 4 * h2 - 2 * a * b * h1
      · linear_combination r ^ 2 * hb + t ^ 2 * ha + 1 / 4 * h2 + 2 * a * b * h1
    · refine ⟨2 * (r * a - t * b), 2 * (r * b + t * a), ?_, Or.inl ⟨by omega, ?_, ?_⟩⟩
      · rw [show (s.card + 1) / 2 = s.card / 2 + 1 by omega, pow_succ]
        apply Complex.ext <;> simp <;> ring
      · linear_combination 4 * a * b * (h1 - h2) + 4 * r * t * (ha - hb)
      · linear_combination 4 * (a ^ 2 + b ^ 2) * (h1 + h2) + 2 * (ha + hb)

variable {ε₁ ε₂ : ℝ}

omit [DecidableEq V] in
/-- With signs `ε₁`, `ε₂`, the number `ε₁ Re v + ε₂ Im v` for a corner entry `v` is zero or has
modulus `2^{-⌊n/2⌋}`. -/
theorem corner_sq (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1) (α : V → ZMod 2 × ZMod 2) :
    (ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im) ^ 2 =
      (1 / 2) ^ (Fintype.card V / 2) *
        |ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im| := by
  obtain ⟨r, t, h, hrt⟩ := prod_corner_form α univ
  have hv : phasePointOp α 1 0 = (((1 / 2 : ℝ) ^ (Fintype.card V / 2) : ℝ) : ℂ) * ⟨r, t⟩ := h
  have hy : (ε₁ * r + ε₂ * t) ^ 2 = 0 ∨ (ε₁ * r + ε₂ * t) ^ 2 = 1 := by
    rcases hrt with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · right
      linear_combination r ^ 2 * h₁ + t ^ 2 * h₂ + 2 * ε₁ * ε₂ * h1 + h2
    · have h3 : (2 * (ε₁ * ε₂ * r * t) - 1 / 2) * (2 * (ε₁ * ε₂ * r * t) + 1 / 2) = 0 := by
        linear_combination 4 * ε₂ ^ 2 * r ^ 2 * t ^ 2 * h₁ + 4 * r ^ 2 * t ^ 2 * h₂ +
          4 * t ^ 2 * h1 + h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · right
        linear_combination r ^ 2 * h₁ + t ^ 2 * h₂ + h1 + h2 + h4
      · left
        linear_combination r ^ 2 * h₁ + t ^ 2 * h₂ + h1 + h2 + h4
  set K : ℝ := (1 / 2) ^ (Fintype.card V / 2) with hK
  have hK0 : 0 < K := by positivity
  have he : ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im =
      K * (ε₁ * r + ε₂ * t) := by
    rw [hv, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  rw [he, abs_mul, abs_of_pos hK0]
  have hy' : (ε₁ * r + ε₂ * t) ^ 2 = |ε₁ * r + ε₂ * t| := by
    rcases hy with h1 | h1
    · rw [pow_eq_zero_iff two_ne_zero |>.mp h1]; simp
    · rw [h1]
      exact ((pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, h1])).symm
  rw [mul_pow, hy']
  ring

omit [DecidableEq V] in
theorem abs_corner_le (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1) (α : V → ZMod 2 × ZMod 2) :
    |ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im| ≤
      (1 / 2) ^ (Fintype.card V / 2) := by
  have h := corner_sq h₁ h₂ α
  set x := ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im
  rw [← sq_abs, sq] at h
  rcases eq_or_ne |x| 0 with h0 | h0
  · rw [h0]; positivity
  · exact (mul_right_cancel₀ h0 h).le

theorem sum_abs_corner [Nonempty V] (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1) :
    ∑ α : V → ZMod 2 × ZMod 2,
      |ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im| =
      2 ^ Fintype.card V * 2 ^ (Fintype.card V / 2) := by
  have e1 := sum_phasePointOp_mul (1 : V → ZMod 2) 0 0 1
  have e2 := sum_phasePointOp_mul (1 : V → ZMod 2) 0 1 0
  rw [ite_eq_left ⟨rfl, rfl⟩] at e1
  rw [ite_eq_right (by simp)] at e2
  have h (α : V → ZMod 2 × ZMod 2) : phasePointOp α 0 1 = star (phasePointOp α 1 0) := by
    conv_lhs => rw [← conjTranspose_phasePointOp α]
    rfl
  have hs : ∑ α : V → ZMod 2 × ZMod 2,
      (ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im) ^ 2 = 2 ^ Fintype.card V := by
    have e1' := congrArg Complex.re e1
    have e2' := congrArg Complex.im e2
    rw [Complex.re_sum] at e1'
    rw [Complex.im_sum, Complex.zero_im] at e2'
    have hp : ((2 : ℂ) ^ Fintype.card V).re = 2 ^ Fintype.card V := by
      rw [show (2 : ℂ) ^ Fintype.card V = (((2 : ℝ) ^ Fintype.card V : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    rw [hp] at e1'
    have hx (α : V → ZMod 2 × ZMod 2) :
        (ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im) ^ 2 =
        (phasePointOp α 1 0 * phasePointOp α 0 1).re +
          ε₁ * ε₂ * (phasePointOp α 1 0 * phasePointOp α 1 0).im := by
      simp only [h, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      linear_combination (phasePointOp α 1 0).re ^ 2 * h₁ + (phasePointOp α 1 0).im ^ 2 * h₂
    simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum, e1', e2', mul_zero, add_zero]
  simp only [corner_sq h₁ h₂, ← Finset.mul_sum] at hs
  have hK : (2 : ℝ) ^ (Fintype.card V / 2) * (1 / 2) ^ (Fintype.card V / 2) = 1 := by
    rw [← mul_pow]; norm_num
  rw [← hs]
  linear_combination (-∑ α : V → ZMod 2 × ZMod 2,
    |ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im|) * hK

end Corner

section States

theorem sum_norm_ghzVec_sq [Nonempty V] {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ τ, ‖ghzVec V z τ‖ ^ 2 = 1 := by
  have h2 : ‖((√(1 / 2) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h (τ : V → ZMod 2) : ‖ghzVec V z τ‖ ^ 2 =
      (if τ = 0 then 1 / 2 else 0) + if τ = 1 then 1 / 2 else 0 := by
    rw [ghzVec, norm_mul, mul_pow, h2]
    by_cases h0 : τ = 0
    · simp [h0]
    · by_cases h1 : τ = 1 <;> simp [h0, h1, hz]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

theorem vecMulVec_ghzVec [Nonempty V] {z : ℂ} (hz : ‖z‖ = 1) :
    vecMulVec (ghzVec V z) (star (ghzVec V z)) = ghzMatrix V z := by
  have h2 : ((√(1 / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hz]; norm_num
  ext σ τ
  have e : vecMulVec (ghzVec V z) (star (ghzVec V z)) σ τ =
      1 / 2 * (((if σ = 0 then 1 else 0) + if σ = 1 then z else 0) *
        ((if τ = 0 then 1 else 0) + if τ = 1 then star z else 0)) := by
    rw [vecMulVec_apply, Pi.star_apply, ghzVec, ghzVec, star_mul', ← h2, star_add,
      apply_ite star, apply_ite star, star_zero, star_one, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e]
  rw [ghzMatrix]
  simp only [Matrix.add_apply, single_apply]
  have h01 : (0 : V → ZMod 2) ≠ 1 := zero_ne_one
  have key (x : V → ZMod 2) : x = 0 ∨ x = 1 ∨ (x ≠ 0 ∧ x ≠ 1) := by tauto
  rcases key σ with rfl | rfl | ⟨h0, h1⟩
  · rcases key τ with rfl | rfl | ⟨k0, k1⟩
    · simp [h01.symm]
    · simp [h01, h01.symm]; ring
    · simp [h01.symm, k0, k1, k0.symm, k1.symm]
  · rcases key τ with rfl | rfl | ⟨k0, k1⟩
    · simp [h01, h01.symm]; ring
    · simp only [h01, h01.symm, ite_true, ite_false, zero_add, hzz, and_self, and_true, and_false,
        add_zero, mul_one]
    · simp [h01, k0, k1, k0.symm, k1.symm]
  · simp [h0, h1, h0.symm, h1.symm]

/-- For `z ∈ {1, -1, i, -i}` the vector `(|0…0⟩ + z |1…1⟩) / √2` is a stabilizer state. -/
theorem isStabilizerState_ghzVec [Nonempty V] {z : ℂ} (hz : z ^ 2 = 1 ∨ z ^ 2 = -1) :
    IsStabilizerState (ghzVec V z) := by
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow]; rcases hz with h | h <;> simp [h]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp this
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz1]; norm_num
  rw [isStabilizerState_iff (sum_norm_ghzVec_sq hz1)]
  intro a b
  have h11 : (1 + 1 : V → ZMod 2) = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero 1
  have hadd (σ τ : V → ZMod 2) (c : V → ZMod 2) : σ + c = τ ↔ σ = τ + c := by
    have hc : c + c = 0 := funext fun v ↦ CharTwo.add_self_eq_zero (c v)
    constructor <;> rintro rfl <;> rw [add_assoc, hc, add_zero]
  have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
  -- the expectation value is a sum of two terms
  have hmean : pauliMean (ghzVec V z) a b =
      1 / 2 * (((if a = 0 then 1 else 0) + if a = 1 then bitSign (b ⬝ᵥ 1) * z else 0) +
        star z * ((if a = 0 then bitSign (b ⬝ᵥ 1) * z else 0) + if a = 1 then 1 else 0)) := by
    have h2 : ((√(1 / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hs (σ : V → ZMod 2) : star (ghzVec V z σ) = ((√(1 / 2) : ℝ) : ℂ) *
        ((if σ = 0 then 1 else 0) + if σ = 1 then star z else 0) := by
      rw [ghzVec, star_mul', star_add, apply_ite star, apply_ite star, star_zero, star_one,
        Complex.star_def, Complex.conj_ofReal]
    have hp : pauliMean (ghzVec V z) a b =
        ∑ σ, star (ghzVec V z σ) * (pauliString a b *ᵥ ghzVec V z) σ := rfl
    rw [hp]
    simp only [hs, mul_assoc, ← Finset.mul_sum, add_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have he (σ : V → ZMod 2) : (pauliString a b *ᵥ ghzVec V z) σ = ((√(1 / 2) : ℝ) : ℂ) *
        ((if σ + a = 0 then 1 else 0) + if σ + a = 1 then bitSign (b ⬝ᵥ 1) * z else 0) := by
      rw [pauliString_mulVec, ghzVec]
      by_cases h0 : σ + a = 0
      · simp [h0]
      · by_cases h1 : σ + a = 1 <;> simp [h0, h1]
        ring
    have c1 : (1 + a = 0) ↔ a = 1 := by
      rw [add_comm, hadd, zero_add]
    have c2 : (1 + a = 1) ↔ a = 0 := add_eq_left
    rw [he, he, zero_add]
    simp only [c1, c2]
    rw [← h2, add_comm (if a = 1 then (1 : ℂ) else 0)]
    ring
  by_cases ha0 : a = 0
  · subst ha0
    rcases hd (b ⬝ᵥ 1) with hb | hb
    · left
      refine ⟨1, ?_⟩
      funext σ
      rw [pauliString_mulVec, add_zero, one_smul, ghzVec]
      by_cases h0 : σ = 0
      · simp [h0]
      · by_cases h1 : σ = 1 <;> simp [h0, h1, hb]
    · right
      rw [hmean, hb]
      simp only [ite_true, bitSign_one, zero_ne_one, ite_false]
      linear_combination (-1 / 2 : ℂ) * hzz
  · by_cases ha1 : a = 1
    · subst ha1
      by_cases hs : z ^ 2 = bitSign (b ⬝ᵥ 1)
      · left
        refine ⟨bitSign (b ⬝ᵥ 1) * z, ?_⟩
        funext σ
        have c0 : (σ + 1 = 0) ↔ σ = 1 := by rw [hadd, zero_add]
        have c1 : (σ + 1 = 1) ↔ σ = 0 := add_eq_right
        rw [pauliString_mulVec, Pi.smul_apply, smul_eq_mul]
        simp only [ghzVec, c0, c1]
        have hq := bitSign_mul_self (b ⬝ᵥ (1 : V → ZMod 2))
        by_cases h0 : σ = 0
        · subst h0
          simp
          ring
        · by_cases h1 : σ = 1
          · subst h1
            simp only [h11, dotProduct_zero, bitSign_zero, ite_true, h0, ite_false]
            linear_combination (-((√(1 / 2) : ℝ) : ℂ)) * (bitSign (b ⬝ᵥ 1) * hs + hq)
          · simp [h0, h1]
      · right
        have hs' : bitSign (b ⬝ᵥ 1) = -z ^ 2 := by
          rcases hd (b ⬝ᵥ 1) with hb | hb <;> rw [hb] at hs ⊢ <;> rcases hz with h | h
          · exact absurd h hs
          · rw [h]; simp
          · rw [h]; simp
          · exact absurd h (by simpa using hs)
        rw [hmean, hs']
        simp only [ite_true, one_ne_zero, ite_false]
        rcases hz with h | h
        · have h3 : star z = z := by linear_combination z * hzz - star z * h
          rw [h3, h]; ring
        · have h3 : star z = -z := by linear_combination -z * hzz + star z * h
          rw [h3, h]; ring
    · right
      rw [hmean]
      simp [ha0, ha1]

end States

end StabilizerPolytope
