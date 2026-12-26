/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerEntropy.CompressionBound
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The mean stabilizer purity of a subspace

For a finite abelian group `X` the Weyl operators on `ℂ^X` are `W(a, χ) |y⟩ = χ(y) |y + a⟩`, for `a`
in `X` and a character `χ`. The stabilizer purity of a unit vector `ψ` is
`|X|⁻¹ ∑ₚ |⟨ψ|W(p)|ψ⟩|⁴`, and its linear stabilizer entropy is one minus the purity. This module
bounds the mean of the purity over the uniformly distributed unit vectors of a subspace.

## Main results

* `StabilizerEntropy.meanStabilizerPurity_le`: if `|X|` is odd, the mean over the unit vectors of a
  subspace of dimension `D` is at most `3 / (D + 2)`.
* `StabilizerEntropy.norm_trace_eq_zero_or_of_meanStabilizerPurity_eq`: if the bound is
  attained, then `|tr (Π W(p))| ∈ {0, D}` for the projection `Π` onto the subspace and every
  `p`.
-/

@[expose] public section

open Matrix Finset MeasureTheory
open scoped BigOperators ComplexOrder

namespace StabilizerEntropy

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- The Weyl operator `W(a, χ) |y⟩ = χ(y) |y + a⟩`. -/
def weyl (p : X × AddChar X ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y ↦ if x = y + p.1 then p.2 y else 0

omit [Fintype X] [DecidableEq X] in
private theorem star_addChar_mul_self [Finite X] (χ : AddChar X ℂ) (y : X) :
    star (χ y) * χ y = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply]
  simp

theorem weyl_conjTranspose_mul_self (p : X × AddChar X ℂ) : (weyl p)ᴴ * weyl p = 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, weyl, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply, add_left_inj]
  by_cases h : x = y
  · subst h
    simpa using star_addChar_mul_self p.2 x
  · simp [h, Ne.symm h]

/-- Orthogonality of the characters. -/
theorem sum_star_addChar_mul (x y : X) :
    ∑ χ : AddChar X ℂ, star (χ x) * χ y = if x = y then (Fintype.card X : ℂ) else 0 := by
  have h (χ : AddChar X ℂ) : star (χ x) * χ y = χ (y - x) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm]
    rfl
  simp only [h, AddChar.sum_apply_eq_ite, sub_eq_zero, eq_comm]

theorem trace_mul_weyl (M : Matrix X X ℂ) (p : X × AddChar X ℂ) :
    (M * weyl p).trace = ∑ y, M y (y + p.1) * p.2 y := by
  simp [Matrix.trace, Matrix.mul_apply, weyl]

/-- **Parseval identity** for the Weyl operators. -/
theorem sum_norm_trace_mul_weyl_sq (M : Matrix X X ℂ) :
    ∑ p, ‖(M * weyl p).trace‖ ^ 2 = Fintype.card X * (Mᴴ * M).trace.re := by
  have hz (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h (a : X) : ∑ χ : AddChar X ℂ, ((‖(M * weyl (a, χ)).trace‖ ^ 2 : ℝ) : ℂ) =
      Fintype.card X * ∑ y, star (M y (y + a)) * M y (y + a) := by
    simp only [hz, trace_mul_weyl, star_sum, Finset.sum_mul_sum, star_mul']
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    have h1 (z : X) : ∑ χ : AddChar X ℂ,
        star (M y (y + a)) * star (χ y) * (M z (z + a) * χ z) =
        star (M y (y + a)) * M z (z + a) * if y = z then (Fintype.card X : ℂ) else 0 := by
      rw [← sum_star_addChar_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ ↦ by ring
    simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h2 : (∑ p, ‖(M * weyl p).trace‖ ^ 2 : ℝ) = ((Fintype.card X : ℂ) * (Mᴴ * M).trace) := by
    push_cast
    rw [Fintype.sum_prod_type]
    have h3 (a : X) := h a
    push_cast at h3
    simp only [h3, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ star (M y x) * M y x)]
    exact Finset.sum_congr rfl fun y _ ↦
      Equiv.sum_comp (Equiv.addLeft y) fun x ↦ star (M y x) * M y x
  have h4 := congrArg Complex.re h2
  rwa [Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h4

/-- The sum of `W M Wᴴ` over all Weyl operators. -/
theorem sum_weyl_mul_mul_conjTranspose (M : Matrix X X ℂ) :
    ∑ p, weyl p * M * (weyl p)ᴴ = ((Fintype.card X : ℂ) * M.trace) • 1 := by
  ext x y
  have h (p : X × AddChar X ℂ) : (weyl p * M * (weyl p)ᴴ) x y =
      M (x - p.1) (y - p.1) * (star (p.2 (y - p.1)) * p.2 (x - p.1)) := by
    have e (z w : X) : (z = w + p.1) = (w = z - p.1) := by
      rw [eq_sub_iff_add_eq]
      exact propext eq_comm
    simp only [Matrix.mul_apply, conjTranspose_apply, weyl, of_apply, e, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_zero, mul_ite, mul_zero]
    ring
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [h, ← Finset.mul_sum, sum_star_addChar_mul, sub_left_inj, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, ← Finset.sum_mul, mul_one]
    rw [mul_comm]
    congr 1
    exact (Equiv.subLeft x).sum_comp fun z ↦ M z z
  · simp [hxy, Ne.symm hxy]

theorem add_self_injective_of_odd {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (hY : Odd (Fintype.card Y)) : Function.Injective fun y : Y ↦ y + y := by
  intro x y h
  have h2 : 2 • (x - y) = 0 := by
    rw [two_nsmul]
    have h' : x + x = y + y := h
    calc x - y + (x - y) = x + x - (y + y) := by abel
      _ = 0 := by rw [h', sub_self]
  have h3 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have h4 := addOrderOf_dvd_card (x := x - y)
  have h5 : addOrderOf (x - y) = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hY) h3 h4
  exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h5)

/-- The square of a Weyl operator is, up to a phase, the Weyl operator of the doubled label. -/
theorem weyl_mul_self (p : X × AddChar X ℂ) :
    weyl p * weyl p = p.2 p.1 • weyl (p.1 + p.1, p.2 + p.2) := by
  ext x y
  simp only [Matrix.mul_apply, weyl, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul, add_assoc,
    AddChar.map_add_eq_mul, AddChar.add_apply]
  split_ifs <;> ring

/-! ### The mean over a subspace -/

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The mean of the stabilizer purity `|X|⁻¹ ∑ₚ |⟨ψ|W(p)|ψ⟩|⁴` over the uniformly distributed unit
vectors `ψ = V U e_a` of the range of an isometry `V`, with `U` Haar distributed. The mean linear
stabilizer entropy of the subspace is one minus this number. -/
noncomputable def meanStabilizerPurity (V : Matrix X Ω ℂ) (a : Ω) : ℝ :=
  ∫ U : unitaryGroup Ω ℂ, (Fintype.card X : ℝ)⁻¹ *
    ∑ p, ‖star (V *ᵥ ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)) ⬝ᵥ
      weyl p *ᵥ (V *ᵥ ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1))‖ ^ 4 ∂(unitaryHaar Ω)

/-- The mean stabilizer purity in terms of fourth-moment traces. -/
theorem meanStabilizerPurity_eq (V : Matrix X Ω ℂ) (a : Ω) :
    meanStabilizerPurity V a = (Fintype.card X : ℝ)⁻¹ *
      ((∑ p, fourthMomentTrace (Vᴴ * weyl p * V)) / (Fintype.card Ω * (Fintype.card Ω + 1) *
        (Fintype.card Ω + 2) * (Fintype.card Ω + 3))) := by
  have h (u : Ω → ℂ) (W : Matrix X X ℂ) :
      star (V *ᵥ u) ⬝ᵥ W *ᵥ (V *ᵥ u) = star u ⬝ᵥ (Vᴴ * W * V) *ᵥ u := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hc (A : Matrix Ω Ω ℂ) : Integrable (fun U : unitaryGroup Ω ℂ ↦
      ‖star ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1) ⬝ᵥ
        A *ᵥ ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)‖ ^ 4) (unitaryHaar Ω) := by
    have hu : Continuous fun U : unitaryGroup Ω ℂ ↦ (U : Matrix Ω Ω ℂ) *ᵥ Pi.single a (1 : ℂ) :=
      continuous_subtypeVal.matrix_mulVec continuous_const
    have hc' : Continuous fun U : unitaryGroup Ω ℂ ↦
        ‖star ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1) ⬝ᵥ
          A *ᵥ ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)‖ ^ 4 :=
      ((hu.star.dotProduct (continuous_const.matrix_mulVec hu)).norm).pow 4
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [meanStabilizerPurity, integral_const_mul]
  simp only [h]
  rw [integral_finsetSum _ fun p _ ↦ hc _]
  simp only [integral_norm_quadForm_pow_four, Finset.sum_div]

omit [AddCommGroup X] [DecidableEq X] [DecidableEq Ω] in
private theorem trace_compression (V : Matrix X Ω ℂ) (W : Matrix X X ℂ) :
    (Vᴴ * W * V).trace = (V * Vᴴ * W).trace := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- The sum of `|tr (Π W(p))|²` over all Weyl operators is `|X| D`. -/
theorem sum_norm_trace_compression_sq {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1) :
    ∑ p, ‖(Vᴴ * weyl p * V).trace‖ ^ 2 = (Fintype.card X : ℝ) * Fintype.card Ω := by
  have hQ : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hQt : (V * Vᴴ).trace = (Fintype.card Ω : ℂ) := by
    rw [Matrix.trace_mul_comm, hV, trace_one]
  simp only [trace_compression]
  rw [sum_norm_trace_mul_weyl_sq, conjTranspose_mul, conjTranspose_conjTranspose, hQ, hQt,
    Complex.natCast_re]

/-- The sum of `tr (Π W(p) Π W(p)ᴴ)` over all Weyl operators is `|X| D²`. -/
theorem sum_trace_compression_mul_conjTranspose {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1) :
    ∑ p, (Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ).trace.re =
      (Fintype.card X : ℝ) * (Fintype.card Ω : ℝ) ^ 2 := by
  have hQt : (V * Vᴴ).trace = (Fintype.card Ω : ℂ) := by
    rw [Matrix.trace_mul_comm, hV, trace_one]
  have e (p : X × AddChar X ℂ) : (Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ).trace =
      (Vᴴ * (weyl p * (V * Vᴴ) * (weyl p)ᴴ) * V).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [e]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_weyl_mul_mul_conjTranspose, hQt, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV,
    trace_smul, trace_one, smul_eq_mul]
  norm_cast
  ring

/-- The sum of the upper bounds of `fourthMomentTrace_compression_le` over all Weyl operators, for a
group of odd order. -/
theorem sum_compression_bound (hX : Odd (Fintype.card X)) {V : Matrix X Ω ℂ}
    (hV : Vᴴ * V = 1) :
    ∑ p, (((Fintype.card Ω : ℝ) ^ 2 + 6 * Fintype.card Ω + 8) * ‖(Vᴴ * weyl p * V).trace‖ ^ 2 +
        (2 * Fintype.card Ω + 6) * (Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ).trace.re +
        ‖(Vᴴ * (weyl p * weyl p) * V).trace‖ ^ 2) =
      3 * (Fintype.card X : ℝ) *
        ((Fintype.card Ω : ℝ) * (Fintype.card Ω + 1) * (Fintype.card Ω + 3)) := by
  set D : ℝ := (Fintype.card Ω : ℝ) with hD
  set d : ℝ := (Fintype.card X : ℝ) with hd
  have h1 : ∑ p, ‖(Vᴴ * weyl p * V).trace‖ ^ 2 = d * D := sum_norm_trace_compression_sq hV
  have h2 : ∑ p, (Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ).trace.re = d * D ^ 2 :=
    sum_trace_compression_mul_conjTranspose hV
  have h3 : ∑ p, ‖(Vᴴ * (weyl p * weyl p) * V).trace‖ ^ 2 = d * D := by
    rw [← h1]
    have hinj : Function.Injective fun p : X × AddChar X ℂ ↦ (p.1 + p.1, p.2 + p.2) := by
      intro p q h
      have h' := Prod.mk.inj h
      refine Prod.ext (add_self_injective_of_odd hX h'.1) (add_self_injective_of_odd ?_ h'.2)
      rwa [AddChar.card_eq]
    refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ fun p ↦ ?_
    rw [weyl_mul_self, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, norm_mul,
      AddChar.norm_apply, one_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
  ring

/-- The sum of the compression bounds over all Weyl operators, for a group of odd order. -/
theorem sum_fourthMomentTrace_le (hX : Odd (Fintype.card X)) {V : Matrix X Ω ℂ}
    (hV : Vᴴ * V = 1) :
    (∑ p, fourthMomentTrace (Vᴴ * weyl p * V)) +
        ∑ p, ‖(Vᴴ * weyl p * V).trace‖ ^ 2 *
          ((Fintype.card Ω : ℝ) ^ 2 - ‖(Vᴴ * weyl p * V).trace‖ ^ 2) ≤
      3 * Fintype.card X * (Fintype.card Ω * (Fintype.card Ω + 1) * (Fintype.card Ω + 3)) := by
  rw [← sum_compression_bound hX hV, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦
    fourthMomentTrace_compression_le hV (weyl_conjTranspose_mul_self p)

theorem norm_trace_compression_le {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1)
    (p : X × AddChar X ℂ) : ‖(Vᴴ * weyl p * V).trace‖ ≤ Fintype.card Ω := by
  have h := norm_trace_conjTranspose_mul_sq_le V (weyl p * V)
  rw [conjTranspose_mul, Matrix.mul_assoc Vᴴ (weyl p)ᴴ, ← Matrix.mul_assoc (weyl p)ᴴ,
    weyl_conjTranspose_mul_self, Matrix.one_mul, hV, trace_one, Complex.natCast_re, ← sq,
    ← Matrix.mul_assoc] at h
  exact abs_le_of_sq_le_sq' h (Nat.cast_nonneg _) |>.2

/-- **The mean stabilizer purity of a subspace.** If the Weyl operators are those of a group of odd
order, then the mean stabilizer purity of the unit vectors of a subspace of dimension `D` is at most
`3 / (D + 2)`. -/
theorem meanStabilizerPurity_le (hX : Odd (Fintype.card X)) {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1)
    (a : Ω) : meanStabilizerPurity V a ≤ 3 / (Fintype.card Ω + 2) := by
  have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX.pos
  have hD : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have h := sum_fourthMomentTrace_le hX hV
  have h0 : 0 ≤ ∑ p, ‖(Vᴴ * weyl p * V).trace‖ ^ 2 *
      ((Fintype.card Ω : ℝ) ^ 2 - ‖(Vᴴ * weyl p * V).trace‖ ^ 2) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (norm_trace_compression_le hV p) 2))
  rw [meanStabilizerPurity_eq, inv_mul_le_iff₀ hd, div_le_iff₀ (by positivity)]
  refine (by linarith : _ ≤ _).trans (le_of_eq ?_) (b := 3 * (Fintype.card X : ℝ) *
    (Fintype.card Ω * (Fintype.card Ω + 1) * (Fintype.card Ω + 3)))
  field_simp

/-- If the bound is attained, then every `|tr (Π W(p))|` is `0` or `D`. -/
theorem norm_trace_eq_zero_or_of_meanStabilizerPurity_eq (hX : Odd (Fintype.card X))
    {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1) (a : Ω)
    (h : meanStabilizerPurity V a = 3 / (Fintype.card Ω + 2)) (p : X × AddChar X ℂ) :
    ‖(Vᴴ * weyl p * V).trace‖ = 0 ∨ ‖(Vᴴ * weyl p * V).trace‖ = Fintype.card Ω := by
  have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX.pos
  have hD : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have h1 := sum_fourthMomentTrace_le hX hV
  have h2 (p : X × AddChar X ℂ) : 0 ≤ ‖(Vᴴ * weyl p * V).trace‖ ^ 2 *
      ((Fintype.card Ω : ℝ) ^ 2 - ‖(Vᴴ * weyl p * V).trace‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (norm_trace_compression_le hV p) 2))
  have h3 : ∑ p, fourthMomentTrace (Vᴴ * weyl p * V) =
      3 * Fintype.card X * (Fintype.card Ω * (Fintype.card Ω + 1) * (Fintype.card Ω + 3)) := by
    rw [meanStabilizerPurity_eq] at h
    field_simp at h
    linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ h2 p).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg fun p _ ↦ h2 p)) p (Finset.mem_univ p)
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp h5)
  · refine Or.inr ?_
    have h6 : ‖(Vᴴ * weyl p * V).trace‖ ^ 2 = (Fintype.card Ω : ℝ) ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) hD.le two_ne_zero).mp h6

/-- The range of the isometry `V` is a stabilizer code: every Weyl operator has trace of modulus `0`
or `D` over the subspace. A Weyl operator of the second kind acts on the subspace as a scalar, and
the projection is a combination of these operators. -/
def IsStabilizerCode (V : Matrix X Ω ℂ) : Prop :=
  ∀ p : X × AddChar X ℂ, ‖(Vᴴ * weyl p * V).trace‖ = 0 ∨
    ‖(Vᴴ * weyl p * V).trace‖ = Fintype.card Ω

/-- The diagonal of the projection onto a stabilizer code is constant on its support. -/
theorem IsStabilizerCode.diag_eq {V : Matrix X Ω ℂ} (h : IsStabilizerCode V)
    (hV : Vᴴ * V = 1) {x y : X}
    (hx : (V * Vᴴ) x x ≠ 0) (hy : (V * Vᴴ) y y ≠ 0) : (V * Vᴴ) x x = (V * Vᴴ) y y := by
  -- the diagonal, as a nonnegative function with sum `D`
  let q (z : X) : ℝ := ∑ w, ‖V z w‖ ^ 2
  have hq (z : X) : (V * Vᴴ) z z = (q z : ℂ) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, q, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq0 (z : X) : 0 ≤ q z := Finset.sum_nonneg fun w _ ↦ sq_nonneg _
  have hqD : ∑ z, q z = Fintype.card Ω := by
    have h1 : (V * Vᴴ).trace = (Fintype.card Ω : ℂ) := by
      rw [Matrix.trace_mul_comm, hV, trace_one]
    simp only [Matrix.trace, Matrix.diag_apply, hq] at h1
    exact_mod_cast h1
  let T (χ : AddChar X ℂ) : ℂ := ∑ z, (q z : ℂ) * χ z
  have hT (χ : AddChar X ℂ) : (Vᴴ * weyl (0, χ) * V).trace = T χ := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_weyl]
    simp only [add_zero, hq, T]
  -- a character with nonzero coefficient is constant on the support
  have hconst (χ : AddChar X ℂ) (hχ : T χ ≠ 0) (z : X) (hz : q z ≠ 0) :
      star (T χ) * χ z = Fintype.card Ω := by
    have hn : ‖T χ‖ = Fintype.card Ω := by
      have h1 := h (0, χ)
      rw [hT] at h1
      exact h1.resolve_left (norm_ne_zero_iff.mpr hχ)
    have hnorm (w : X) : ‖star (T χ) * χ w‖ = Fintype.card Ω := by
      rw [norm_mul, norm_star, AddChar.norm_apply, mul_one, hn]
    have hle (w : X) : (star (T χ) * χ w).re ≤ Fintype.card Ω :=
      (Complex.re_le_norm _).trans (hnorm w).le
    have hsum : ∑ w, q w * (Fintype.card Ω - (star (T χ) * χ w).re) = 0 := by
      have h1 : (∑ w, q w * (star (T χ) * χ w).re : ℝ) = (Fintype.card Ω : ℝ) ^ 2 := by
        have h2 : star (T χ) * T χ = ((Fintype.card Ω : ℝ) ^ 2 : ℝ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
        have h3 := congrArg Complex.re h2
        rw [Complex.ofReal_re] at h3
        rw [← h3]
        conv_rhs => rw [show star (T χ) * T χ = ∑ w, (q w : ℂ) * (star (T χ) * χ w) by
          conv_lhs => rw [show T χ = ∑ z, (q z : ℂ) * χ z from rfl]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by simp only [T]; ring]
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun w _ ↦ (Complex.re_ofReal_mul _ _).symm
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqD, h1]
      ring
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_nonneg (hq0 w) (sub_nonneg.mpr (hle w))).mp hsum z (Finset.mem_univ z)
    have h2 : (star (T χ) * χ z).re = Fintype.card Ω := by
      linarith [(mul_eq_zero.mp h1).resolve_left hz]
    have h3 : (star (T χ) * χ z).im = 0 := by
      have h4 := Complex.sq_norm (star (T χ) * χ z)
      rw [hnorm, Complex.normSq_apply, h2] at h4
      nlinarith
    exact Complex.ext (by rw [h2, Complex.natCast_re]) (by rw [h3, Complex.natCast_im])
  have hinv (z : X) : (Fintype.card X : ℂ) * q z = ∑ χ : AddChar X ℂ, star (χ z) * T χ := by
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 (w : X) : ∑ χ : AddChar X ℂ, star (χ z) * ((q w : ℂ) * χ w) =
        q w * if z = w then (Fintype.card X : ℂ) else 0 := by
      rw [← sum_star_addChar_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ ↦ by ring
    simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hx' : q x ≠ 0 := fun h0 ↦ hx (by rw [hq, h0, Complex.ofReal_zero])
  have hy' : q y ≠ 0 := fun h0 ↦ hy (by rw [hq, h0, Complex.ofReal_zero])
  have hXne : (Fintype.card X : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  rw [hq, hq]
  refine mul_left_cancel₀ hXne ?_
  rw [hinv, hinv]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  by_cases hχ : T χ = 0
  · rw [hχ, mul_zero, mul_zero]
  · have h1 := (hconst χ hχ x hx').trans (hconst χ hχ y hy').symm
    rw [mul_left_cancel₀ (star_ne_zero.mpr hχ) h1]

/-- If the bound is attained, then the diagonal of the projection onto the subspace is constant on
its support. -/
theorem diag_eq_of_meanStabilizerPurity_eq (hX : Odd (Fintype.card X)) {V : Matrix X Ω ℂ}
    (hV : Vᴴ * V = 1) (a : Ω) (h : meanStabilizerPurity V a = 3 / (Fintype.card Ω + 2)) {x y : X}
    (hx : (V * Vᴴ) x x ≠ 0) (hy : (V * Vᴴ) y y ≠ 0) : (V * Vᴴ) x x = (V * Vᴴ) y y :=
  IsStabilizerCode.diag_eq
    (fun p ↦ norm_trace_eq_zero_or_of_meanStabilizerPurity_eq hX hV a h p) hV hx hy

/-! ### Averages over a subgroup of shifts -/

theorem weyl_mul_weyl (p q : X × AddChar X ℂ) :
    weyl p * weyl q = p.2 q.1 • weyl (p.1 + q.1, p.2 + q.2) := by
  ext x y
  simp only [Matrix.mul_apply, weyl, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul,
    AddChar.map_add_eq_mul, AddChar.add_apply]
  have e : (x = y + q.1 + p.1) = (x = y + (p.1 + q.1)) := by
    rw [add_assoc, add_comm q.1]
  simp only [e]
  split_ifs <;> ring

theorem trace_weyl (p : X × AddChar X ℂ) :
    (weyl p).trace = if p = 0 then (Fintype.card X : ℂ) else 0 := by
  have h := trace_mul_weyl 1 p
  rw [Matrix.one_mul] at h
  rw [h]
  simp only [Matrix.one_apply, left_eq_add, ite_mul, one_mul, zero_mul]
  by_cases h1 : p.1 = 0
  · classical
    simp only [h1, ite_true, AddChar.sum_eq_ite, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      true_and]
  · simp [h1, Prod.ext_iff]

/-- If the projection onto a subspace is the average of the shifts by a subgroup, then the shifts in
the subgroup act trivially on the subspace and all other Weyl operators have trace zero on it. -/
theorem compression_of_shift_average {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1) (S : AddSubgroup X)
    [Fintype S] (hS : V * Vᴴ = (Fintype.card S : ℂ)⁻¹ • ∑ s : S, weyl ((s : X), 0))
    (p : X × AddChar X ℂ) :
    ((p.1 ∈ S ∧ p.2 = 0) → weyl p * V = V) ∧
      (¬(p.1 ∈ S ∧ p.2 = 0) → (Vᴴ * weyl p * V).trace = 0) := by
  constructor
  · intro hp
    have hSQ : weyl p * (V * Vᴴ) = V * Vᴴ := by
      rw [hS, Matrix.mul_smul, Finset.mul_sum]
      congr 1
      have hp' : p = (((⟨p.1, hp.1⟩ : S) : X), 0) := Prod.ext rfl hp.2
      rw [hp']
      simp only [weyl_mul_weyl, AddChar.zero_apply, one_smul, add_zero]
      exact Equiv.sum_comp (Equiv.addLeft (⟨p.1, hp.1⟩ : S))
        fun s : S ↦ weyl ((s : X), (0 : AddChar X ℂ))
    have hQV : V * Vᴴ * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    calc weyl p * V = weyl p * (V * Vᴴ) * V := by rw [Matrix.mul_assoc, hQV]
      _ = V := by rw [hSQ, hQV]
  · intro hp
    rw [trace_compression, hS, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum]
    simp only [weyl_mul_weyl, AddChar.zero_apply, one_smul, trace_weyl]
    rw [Finset.sum_eq_zero, smul_zero]
    intro s _
    rw [ite_eq_right_iff]
    intro h
    refine absurd ⟨?_, ?_⟩ hp
    · have h1 : (s : X) + p.1 = 0 := congrArg Prod.fst h
      rw [eq_neg_of_add_eq_zero_right h1]
      exact S.neg_mem s.property
    · simpa using congrArg Prod.snd h

/-- A subspace whose projection is the average of the shifts by a subgroup is a stabilizer code. -/
theorem isStabilizerCode_of_shift_average {V : Matrix X Ω ℂ} (hV : Vᴴ * V = 1) (S : AddSubgroup X)
    [Fintype S] (hS : V * Vᴴ = (Fintype.card S : ℂ)⁻¹ • ∑ s : S, weyl ((s : X), 0)) :
    IsStabilizerCode V := by
  intro p
  obtain ⟨h1, h2⟩ := compression_of_shift_average hV S hS p
  by_cases hp : p.1 ∈ S ∧ p.2 = 0
  · right
    rw [Matrix.mul_assoc, h1 hp, hV, trace_one, Complex.norm_natCast]
  · left
    rw [h2 hp, norm_zero]

/-- **Subspaces that attain the bound.** If the projection onto a subspace is the average of the
shifts by the elements of a subgroup, then its mean stabilizer purity is `3 / (D + 2)`. -/
theorem meanStabilizerPurity_eq_of_shift_average (hX : Odd (Fintype.card X)) {V : Matrix X Ω ℂ}
    (hV : Vᴴ * V = 1) (a : Ω) (S : AddSubgroup X) [Fintype S]
    (hS : V * Vᴴ = (Fintype.card S : ℂ)⁻¹ • ∑ s : S, weyl ((s : X), 0)) :
    meanStabilizerPurity V a = 3 / (Fintype.card Ω + 2) := by
  have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX.pos
  have hD : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  set Q := V * Vᴴ with hQdef
  have hQV : Q * V = V := by rw [hQdef, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hVQ : Vᴴ * Q = Vᴴ := by rw [hQdef, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  -- shifts by elements of the subgroup act trivially
  have hSQ (t : S) : weyl ((t : X), 0) * Q = Q := by
    rw [hS, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    simp only [weyl_mul_weyl, AddChar.zero_apply, one_smul, add_zero]
    exact Equiv.sum_comp (Equiv.addLeft t) fun s : S ↦ weyl ((s : X), (0 : AddChar X ℂ))
  have hQS (t : S) : Q * weyl ((t : X), 0) = Q := by
    rw [hS, Matrix.smul_mul, Finset.sum_mul]
    congr 1
    simp only [weyl_mul_weyl, AddChar.zero_apply, one_smul, add_zero]
    exact Equiv.sum_comp (Equiv.addRight t) fun s : S ↦ weyl ((s : X), (0 : AddChar X ℂ))
  -- the trace of a Weyl operator over the subspace
  have htr (p : X × AddChar X ℂ) (hp : ¬(p.1 ∈ S ∧ p.2 = 0)) : (Vᴴ * weyl p * V).trace = 0 :=
    (compression_of_shift_average hV S hS p).2 hp
  -- the square of a Weyl operator
  have hhalf (b : X) (hb : b + b ∈ S) : b ∈ S := by
    obtain ⟨m, hm⟩ := hX
    have h1 : b = -(m • (b + b)) := by
      refine eq_neg_of_add_eq_zero_left ?_
      have h2 : Fintype.card X • b = 0 := card_nsmul_eq_zero
      rw [← h2, hm]
      module
    rw [h1]
    exact S.neg_mem (S.nsmul_mem hb _)
  have htr2 (p : X × AddChar X ℂ) (hp : ¬(p.1 ∈ S ∧ p.2 = 0)) :
      (Vᴴ * (weyl p * weyl p) * V).trace = 0 := by
    rw [weyl_mul_self, Matrix.mul_smul, Matrix.smul_mul, trace_smul, htr _ ?_, smul_zero]
    rintro ⟨h1, h2⟩
    refine hp ⟨hhalf _ h1, ?_⟩
    have hc : Odd (Fintype.card (AddChar X ℂ)) := by rwa [AddChar.card_eq]
    exact add_self_injective_of_odd hc (by simpa using h2)
  have hkey (p : X × AddChar X ℂ) : fourthMomentTrace (Vᴴ * weyl p * V) =
      ((Fintype.card Ω : ℝ) ^ 2 + 6 * Fintype.card Ω + 8) * ‖(Vᴴ * weyl p * V).trace‖ ^ 2 +
        (2 * Fintype.card Ω + 6) * (Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ).trace.re +
        ‖(Vᴴ * (weyl p * weyl p) * V).trace‖ ^ 2 := by
    by_cases hχ : ∀ s : S, p.2 s = 1
    · -- the Weyl operator commutes with the projection
      have hcomm : weyl p * Q = Q * weyl p := by
        rw [hS, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [weyl_mul_weyl, weyl_mul_weyl, hχ, AddChar.zero_apply, add_comm p.1, add_comm p.2]
      have hWW : weyl p * (weyl p)ᴴ = 1 := mul_eq_one_comm.mp (weyl_conjTranspose_mul_self p)
      have hAA : Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ = 1 := by
        calc Vᴴ * weyl p * V * (Vᴴ * weyl p * V)ᴴ = Vᴴ * (weyl p * Q) * (weyl p)ᴴ * V := by
              simp only [hQdef, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = Vᴴ * Q * (weyl p * (weyl p)ᴴ) * V := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hWW, Matrix.mul_one, hVQ, hV]
      by_cases hp : p.1 ∈ S ∧ p.2 = 0
      · have hW : weyl p * V = V := by
          have h1 := hSQ ⟨p.1, hp.1⟩
          have h2 : ((p.1, 0) : X × AddChar X ℂ) = p := Prod.ext rfl hp.2.symm
          rw [show (((⟨p.1, hp.1⟩ : S) : X), (0 : AddChar X ℂ)) = p from h2] at h1
          rw [← hQV, ← Matrix.mul_assoc, h1]
        have hA : Vᴴ * weyl p * V = 1 := by rw [Matrix.mul_assoc, hW, hV]
        have hA2 : Vᴴ * (weyl p * weyl p) * V = 1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (weyl p), hW, hW, hV]
        rw [hA, hA2, fourthMomentTrace_one]
        simp only [conjTranspose_one, Matrix.mul_one, trace_one, Complex.norm_natCast,
          Complex.natCast_re]
        ring
      · have hsq : Vᴴ * weyl p * V * (Vᴴ * weyl p * V) = Vᴴ * (weyl p * weyl p) * V := by
          calc Vᴴ * weyl p * V * (Vᴴ * weyl p * V) = Vᴴ * (weyl p * Q) * weyl p * V := by
                simp only [hQdef, Matrix.mul_assoc]
            _ = Vᴴ * Q * (weyl p * weyl p) * V := by
                rw [hcomm]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [hVQ]
        have h4 : Vᴴ * weyl p * V * (Vᴴ * weyl p * V) * (Vᴴ * weyl p * V)ᴴ *
            (Vᴴ * weyl p * V)ᴴ = 1 := by
          rw [Matrix.mul_assoc (Vᴴ * weyl p * V), hAA, Matrix.mul_one, hAA]
        rw [fourthMomentTrace, h4, hAA, hsq, htr p hp, htr2 p hp]
        simp only [Matrix.mul_one, trace_one, Complex.natCast_re, norm_zero, zero_mul,
          Complex.zero_re]
        ring
    · -- the compression vanishes
      push Not at hχ
      obtain ⟨t, ht⟩ := hχ
      have h0 : Q * weyl p * Q = 0 := by
        have h1 : Q * weyl p * Q = p.2 t • (Q * weyl p * Q) := by
          calc Q * weyl p * Q = Q * (weyl p * weyl ((t : X), 0)) * Q := by
                rw [Matrix.mul_assoc Q (weyl p * _), Matrix.mul_assoc (weyl p), hSQ,
                  Matrix.mul_assoc]
            _ = p.2 t • (Q * (weyl ((t : X), 0) * weyl p) * Q) := by
                rw [weyl_mul_weyl, weyl_mul_weyl, AddChar.zero_apply, one_smul, add_comm p.1,
                  add_comm p.2, Matrix.mul_smul, Matrix.smul_mul]
            _ = _ := by rw [← Matrix.mul_assoc Q, hQS]
        have h2 : (1 - p.2 t) • (Q * weyl p * Q) = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
      have hA : Vᴴ * weyl p * V = 0 := by
        calc Vᴴ * weyl p * V = Vᴴ * (Q * weyl p * Q) * V := by
              rw [show Vᴴ * (Q * weyl p * Q) * V = Vᴴ * Q * weyl p * (Q * V) by
                simp only [Matrix.mul_assoc], hVQ, hQV]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hp : ¬(p.1 ∈ S ∧ p.2 = 0) := fun h ↦ ht (by rw [h.2, AddChar.zero_apply])
      rw [hA, htr2 p hp]
      simp [fourthMomentTrace]
  rw [meanStabilizerPurity_eq, Finset.sum_congr rfl fun p _ ↦ hkey p, sum_compression_bound hX hV]
  field_simp

end StabilizerEntropy
